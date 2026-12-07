#!/usr/bin/env python3
"""Bridge between the Quint spec and the Goose implementation.

  itf    ITF JSON (quint run --mbt)  -> spruce-trace-v1 steps   (model -> code)
  quint  spruce-trace-v1 trace       -> Quint replay module      (code -> model)
  build    compile a Goose root to an executable (one place for the flags)
  mbt      generate, replay through build/mbt with probes, validate; per seed
  tv       run build/system, validate its trace; per configuration
  controls mutate code and traces; every mutant must be detected
  witnesses require real simulation counterexamples, not just a nonzero exit

The wire codec mirrors src/wire.goose. Alpha is defined once on each side
(spec `alpha`, Goose `alpha`); this file never computes it.
"""
from __future__ import annotations

import argparse
import json
import os
import random
import shutil
import struct
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SPEC = ROOT / "spec"
GOOSE_FLAGS = ("-O2", "-DGS_DEBUG=1", "--standalone")   # GS_DEBUG keeps every runtime check
C_FLAGS, C_LIBS = ("-O2",), ("-lm", "-pthread")
MAGIC, VERSION = 0x31545053, 1
KINDS = ("Submit", "Take", "Complete", "Crash", "Restart")   # wire kinds 0..4
PROBE = 8                                                      # kind PROBE + k asks "enabled k?"
STEP = struct.Struct("<4i")                                    # Step { kind, w, job, ok }


@dataclass(frozen=True)
class Trace:
    workers: int
    jobs: int
    steps: tuple[tuple[int, int, int, int], ...]
    states: tuple[tuple[int, ...], ...]        # empty for MBT input

    @property
    def k(self) -> int:
        return 2 + self.workers + self.jobs


# ---- wire codec ---------------------------------------------------------------

def uleb(n: int) -> bytes:
    out = bytearray()
    while True:
        b, n = n & 0x7F, n >> 7
        out.append(b | (0x80 if n else 0))
        if not n:
            return bytes(out)


def frame(payload: bytes) -> bytes:
    return uleb(len(payload)) + payload


def unframe(b: bytes, pos: int) -> tuple[bytes, int]:
    n = shift = 0
    for i in range(pos, len(b)):
        n |= (b[i] & 0x7F) << shift
        shift += 7
        if not b[i] & 0x80:
            start, end = i + 1, i + 1 + n
            if end > len(b):
                raise ValueError("truncated frame")
            return b[start:end], end
    raise ValueError("unterminated length")


def i32s(payload: bytes) -> tuple[int, ...]:
    if len(payload) % 4:
        raise ValueError("i32 image length not a multiple of 4")
    return struct.unpack(f"<{len(payload) // 4}i", payload)


def encode(t: Trace) -> bytes:
    flat = [x for s in t.states for x in s]
    return (frame(struct.pack("<4i", MAGIC, VERSION, t.workers, t.jobs))
            + frame(b"".join(STEP.pack(*s) for s in t.steps))
            + frame(struct.pack(f"<{len(flat)}i", *flat)))


def decode(b: bytes) -> Trace:
    meta, p = unframe(b, 0)
    magic, version, workers, jobs = i32s(meta)
    if (magic, version) != (MAGIC, VERSION):
        raise ValueError("not spruce-trace-v1")
    raw, p = unframe(b, p)
    if len(raw) % STEP.size:
        raise ValueError("steps image length not a multiple of the record size")
    states_raw, p = unframe(b, p)
    if p != len(b):
        raise ValueError("trailing bytes")
    steps = tuple(STEP.iter_unpack(raw))
    flat, k = i32s(states_raw), 2 + workers + jobs
    if len(flat) % k:
        raise ValueError("states not a multiple of K")
    states = tuple(flat[i:i + k] for i in range(0, len(flat), k))
    if states and len(states) != len(steps) + 1:
        raise ValueError("need one state after init and one per step")
    return Trace(workers, jobs, steps, states)


# ---- model -> code: ITF to steps ------------------------------------------------

def _int(v) -> int:
    return int(v["#bigint"])


def _pick(picks: dict, name: str) -> int:
    v = picks[name]
    if v["tag"] != "Some":
        raise ValueError(f"nondet pick {name} missing")
    return _int(v["value"])


def from_itf(itf: dict, jobs: int, probes: int = 0, seed: int = 0) -> Trace:
    """Model steps in order. After each (and before the first), `probes`
    refusal probes drawn uniformly from every kind and from identities one
    beyond each end of the valid ranges."""
    states = itf["states"]
    slot_var = next(v for v in itf["vars"] if v.endswith("::slot"))
    workers = len(states[0][slot_var]["#map"])
    rng = random.Random(seed)
    probe = lambda: (PROBE + rng.randrange(len(KINDS)), rng.randint(-1, workers), rng.randint(-1, jobs), 1)
    steps = [probe() for _ in range(probes)]
    for s in states[1:]:
        picks = s["mbt::nondetPicks"]
        steps.append((KINDS.index(s["mbt::actionTaken"]), _pick(picks, "w"), _pick(picks, "j"), 1))
        steps += [probe() for _ in range(probes)]
    return Trace(workers, jobs, tuple(steps), ())


# ---- code -> model: trace to a Quint replay -------------------------------------

def args(kind: int, w: int, j: int) -> str:
    return ", ".join(map(str, (j,) if kind == 0 else (w, j) if kind in (1, 2) else (w,)))


def call(kind: int, w: int, j: int) -> str:
    return f"{KINDS[kind]}({args(kind, w, j)})"


def enabled(kind: int, w: int, j: int) -> str:
    return f"can{KINDS[kind]}({args(kind, w, j)})"


def observed(v) -> str:
    return f"alpha == [{', '.join(map(str, v))}]"


def balanced(runs: list[str]) -> str:
    """Sequence runs as a balanced `then` tree. `then` is associative, and a
    chain nests as deep as it is long, which exhausts the evaluator's
    recursion limit at a few hundred steps; the tree nests log2(n) deep."""
    if len(runs) == 1:
        return runs[0]
    mid = len(runs) // 2
    return f"then({balanced(runs[:mid])}, {balanced(runs[mid:])})"


def to_quint(t: Trace, spec: str, module: str = "replay") -> str:
    """`spec`: import path of supervisor.qnt, without suffix, relative to the output."""
    if not t.states:
        raise ValueError("trace has no states to validate")
    refused = [i for i, s in enumerate(t.steps) if not s[3] and s[0] < PROBE]
    if refused:
        raise ValueError(f"implementation refused step(s) {refused}: not a model behavior")
    # A leaf is a run plus the conditions that must hold after it. A probe adds
    # no run: its answer must agree with the model's guard in the state the
    # previous leaf reached, and the state must be unchanged.
    leaves = [("init", [observed(t.states[0]), "inv"])]
    for (kind, w, j, ok), v in zip(t.steps, t.states[1:]):
        if kind >= PROBE:
            guard = enabled(kind - PROBE, w, j)
            leaves[-1][1].extend([guard if ok else f"not({guard})", observed(v)])
        else:
            leaves.append((call(kind, w, j), [observed(v), "inv"]))
    runs = [f"expect({run}, {' and '.join(dict.fromkeys(conds))})" for run, conds in leaves]
    ws, js = (", ".join(map(str, range(n))) for n in (t.workers, t.jobs))
    return (f"// Generated by tools/spruce.py from an implementation trace. Do not edit.\n"
            f"module {module} {{\n"
            f"  import supervisor(WORKERS = Set({ws}), JOBS = Set({js})).* from \"{spec}\"\n"
            f"  run traceTest =\n    {balanced(runs)}\n}}\n")


def spec_import(out: Path) -> str:
    rel = os.path.relpath(SPEC / "supervisor", out.resolve().parent)
    return rel if rel.startswith(".") else f"./{rel}"


# ---- pipelines ----------------------------------------------------------------

def quint(*args: str, timeout=None) -> subprocess.CompletedProcess:
    return subprocess.run(["npx", "--no-install", "quint", *args], cwd=SPEC,
                          capture_output=True, text=True, timeout=timeout)


def classify_witness(code, result):
    """Quint's structured simulation result must attest to the violation."""
    if not isinstance(result, dict) or result.get("stage") != "running" or result.get("errors") != []:
        return "infrastructure-failure"
    if (code == 1 and result.get("status") == "violation" and
            isinstance(result.get("trace"), list) and result["trace"]):
        return "violated"
    if code == 0 and result.get("status") == "ok":
        return "not-violated"
    return "infrastructure-failure"


def cmd_witnesses(a):
    work = Path(a.work).resolve() / "witnesses"
    work.mkdir(parents=True, exist_ok=True)
    directory = Path(tempfile.mkdtemp(prefix="simulation-", dir=work))
    statuses = []
    for witness in ("neverRestarts", "neverAllDone"):
        output = directory / f"{witness}.json"
        result = {"witness": witness, "status": "infrastructure-failure"}
        try:
            r = quint("run", "instances.qnt", "--main=small", f"--invariant={witness}",
                      "--max-steps=40", "--max-samples=3000", "--seed=1", f"--out={output}", timeout=120)
            (directory / f"{witness}.log").write_text(r.stdout + r.stderr)
            result.update(exit_code=r.returncode, status=classify_witness(r.returncode, json.loads(output.read_text())))
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            result["reason"] = str(error)
        (directory / f"{witness}.result.json").write_text(json.dumps(result, indent=2) + "\n")
        statuses.append(result["status"])
        print(f"vacuity witness {witness}: {result['status']} — {directory}")
    return 2 if "infrastructure-failure" in statuses else int(any(s != "violated" for s in statuses))


def validate(trace_path: Path, work: Path) -> tuple[bool, str]:
    """code -> model: does the trace replay in the spec, state for state?"""
    try:
        qnt = work / f"{trace_path.stem}_replay.qnt"
        qnt.write_text(to_quint(decode(trace_path.read_bytes()), spec_import(qnt)))
    except ValueError as e:
        return False, str(e)
    r = quint("test", str(qnt), "--match=traceTest")
    return r.returncode == 0 and "1 passing" in r.stdout, r.stdout + r.stderr


def run(cmd: list[str], timeout: float = 120) -> tuple[int, str]:
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        return r.returncode, r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        return 124, f"timed out after {timeout}s: {' '.join(cmd)}"


def build(root: Path, out: Path) -> None:
    out.parent.mkdir(parents=True, exist_ok=True)
    c = out.with_suffix(".c")
    for cmd in ([os.environ.get("GOOSE", "goose"), *GOOSE_FLAGS, "-o", str(c), str(root)],
                [os.environ.get("CC", "gcc"), *C_FLAGS, str(c), "-o", str(out), *C_LIBS]):
        code, log = run(cmd, timeout=300)
        if code:
            raise RuntimeError(f"build failed: {' '.join(cmd)}\n{log}")


def mbt_case(seed: int, a, bin_dir: Path, work: Path) -> tuple[bool, str]:
    itf, steps, trace = (work / f"mbt-{seed}.{x}" for x in ("itf.json", "steps.bin", "trace.bin"))
    g = quint("run", "instances.qnt", f"--main={a.instance}", "--mbt", f"--max-steps={a.steps}",
              "--max-samples=1", f"--seed={seed}", "--invariant=inv", f"--out-itf={itf}")
    if g.returncode:
        return False, f"generation failed\n{g.stdout}{g.stderr}"
    steps.write_bytes(encode(from_itf(json.loads(itf.read_text()), a.jobs, a.probes, seed)))
    code, log = run([str(bin_dir / "mbt"), str(steps), str(trace)], timeout=a.timeout)
    return (validate(trace, work) if code == 0 else (False, log))


def tv_case(cfg: str, a, bin_dir: Path, work: Path) -> tuple[bool, str]:
    nw, nj, pm = cfg.split(":")
    trace = work / f"tv-{nw}w{nj}j{pm}p.trace.bin"
    code, log = run([str(bin_dir / "system"), nw, nj, pm, str(trace)], timeout=a.timeout)
    return (validate(trace, work) if code == 0 else (False, log))


def report(name: str, case, items, a) -> int:
    work, failures = Path(a.work), 0
    work.mkdir(parents=True, exist_ok=True)
    for x in items:
        ok, log = case(x, a, a.bin, work)
        failures += not ok
        print(f"{name} {x}: {'ok' if ok else 'FAIL'}")
        if not ok:
            print(log)
    return int(failures > 0)


# ---- controls: every check must be able to fail --------------------------------
# (name, file, original, replacement, detector). `original` must occur exactly
# once, so a refactor cannot silently turn a mutant into the unmutated program.

MUTANTS = (
    ("crash-loses-job", "core.goose", "    s.job[j] = JobSt.Ready;\n    s.crashes++;", "    s.crashes++;", "mbt"),
    ("take-ignores-busy", "core.goose", "has_w(s, e.w) && is_idle(s.slot[e.w]) && has_j", "has_w(s, e.w) && has_j", "mbt"),
    ("restart-uncounted", "core.goose", "    s.slot[e.w] = Slot.Idle;\n    s.restarts++;", "    s.slot[e.w] = Slot.Idle;", "mbt"),
    ("resubmit-allowed", "core.goose", "s.job[e.job] == JobSt.Unsubmitted else", "s.job[e.job] != JobSt.Running else", "mbt"),
    ("alpha-idle-down-swapped", "core.goose", "Idle => -1, Down => -2", "Idle => -2, Down => -1", "mbt"),
    ("complete-idle-regression", "core.goose", "has_w(s, e.w) && has_j(s, e.job) && held", "has_w(s, e.w) && held", "mbt"),
    ("crash-before-take", "shell.goose",
     "        qput(Rec { kind: TAKE, w: w, job: a.job });\n        assert(!poisoned(pm, a.job, a.attempt));",
     "        assert(!poisoned(pm, a.job, a.attempt));\n        qput(Rec { kind: TAKE, w: w, job: a.job });", "tv"),
)


def mutate(src: Path, dst: Path, file: str, old: str, new: str) -> None:
    shutil.rmtree(dst, ignore_errors=True)
    shutil.copytree(src, dst)
    text = (dst / file).read_text()
    if text.count(old) != 1:
        raise RuntimeError(f"mutant anchor in {file} occurs {text.count(old)} times, expected 1")
    (dst / file).write_text(text.replace(old, new))


def trace_mutants(t: Trace) -> dict[str, Trace]:
    """Edits of a valid trace that the validator must reject."""
    states = [list(s) for s in t.states]
    states[len(states) // 2][-1] ^= 1
    first_commit = next(i for i, s in enumerate(t.steps) if s[0] < PROBE)
    first_probe = next(i for i, s in enumerate(t.steps) if s[0] >= PROBE)
    flipped = list(t.steps)
    flipped[first_probe] = (*flipped[first_probe][:3], 1 - flipped[first_probe][3])
    return {
        "state-bit-flipped": Trace(t.workers, t.jobs, t.steps, tuple(map(tuple, states))),
        "step-dropped": Trace(t.workers, t.jobs, t.steps[:first_commit] + t.steps[first_commit + 1:],
                              t.states[:first_commit + 1] + t.states[first_commit + 2:]),
        "probe-answer-flipped": Trace(t.workers, t.jobs, tuple(flipped), t.states),
    }


def cmd_controls(a) -> int:
    work, escaped = Path(a.work) / "controls", 0
    work.mkdir(parents=True, exist_ok=True)
    seeds, cfgs = range(a.seed, a.seed + a.runs), ("3:9:2", "4:12:3")
    for name, file, old, new, detector in MUTANTS:
        bin_dir = work / name / "build"
        mutate(ROOT / "src", work / name / "src", file, old, new)
        build(work / name / "src" / f"{'mbt' if detector == 'mbt' else 'system'}.goose",
              bin_dir / ("mbt" if detector == "mbt" else "system"))
        case, items = (mbt_case, seeds) if detector == "mbt" else (tv_case, cfgs)
        caught = [x for x in items if not case(x, a, bin_dir, work / name)[0]]
        escaped += not caught
        print(f"mutant {name}: {'caught by ' + detector + ' ' + str(caught) if caught else 'ESCAPED'}")
    ok, log = mbt_case(a.seed, a, a.bin, work)
    if not ok:
        print(f"baseline MBT trace failed; cannot derive trace mutants\n{log}")
        return 1
    base = decode((work / f"mbt-{a.seed}.trace.bin").read_bytes())
    for name, t in trace_mutants(base).items():
        path = work / f"{name}.trace.bin"
        path.write_bytes(encode(t))
        rejected = not validate(path, work)[0]
        escaped += not rejected
        print(f"trace mutant {name}: {'rejected' if rejected else 'ACCEPTED'}")
    return int(escaped > 0)


def main(argv=None) -> int:
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    i = sub.add_parser("itf"); i.add_argument("itf"); i.add_argument("out"); i.add_argument("--jobs", type=int, required=True)
    i.add_argument("--probes", type=int, default=0); i.add_argument("--seed", type=int, default=0)
    q = sub.add_parser("quint"); q.add_argument("trace"); q.add_argument("out")
    bd = sub.add_parser("build"); bd.add_argument("root", type=Path); bd.add_argument("out", type=Path)
    w = sub.add_parser("witnesses")
    w.add_argument("--work", default=ROOT / "build" / "evidence")
    m, t, c = sub.add_parser("mbt"), sub.add_parser("tv"), sub.add_parser("controls")
    t.add_argument("configs", nargs="+", help="workers:jobs:poison-modulus")
    for s in (m, c):
        s.add_argument("--instance", default="medium"); s.add_argument("--jobs", type=int, default=5)
        s.add_argument("--runs", type=int, default=20); s.add_argument("--seed", type=int, default=1)
        s.add_argument("--steps", type=int, default=40)
        s.add_argument("--probes", type=int, default=3, help="refusal probes per model step")
    for s in (m, t, c):
        s.add_argument("--bin", type=Path, default=ROOT / "build")
        s.add_argument("--work", default=ROOT / "build" / "evidence")
        s.add_argument("--timeout", type=float, default=60)
    a = p.parse_args(argv)
    if a.cmd == "itf":
        Path(a.out).write_bytes(encode(from_itf(json.loads(Path(a.itf).read_text()), a.jobs, a.probes, a.seed)))
        return 0
    if a.cmd == "quint":
        Path(a.out).write_text(to_quint(decode(Path(a.trace).read_bytes()), spec_import(Path(a.out))))
        return 0
    if a.cmd == "build":
        build(a.root, a.out)
        return 0
    if a.cmd == "witnesses":
        return cmd_witnesses(a)
    if a.cmd == "mbt":
        return report("mbt seed", mbt_case, range(a.seed, a.seed + a.runs), a)
    if a.cmd == "tv":
        return report("tv", tv_case, a.configs, a)
    return cmd_controls(a)


if __name__ == "__main__":
    sys.exit(main())
