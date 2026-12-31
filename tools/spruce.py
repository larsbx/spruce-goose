#!/usr/bin/env python3
"""Bridge between the Quint spec and the Goose implementation.

  itf    ITF JSON (quint run --mbt)  -> spruce-trace-v1 steps   (model -> code)
  quint  spruce-trace-v1 trace       -> Quint replay module      (code -> model)
  build    compile a Goose root to an executable (one place for the flags)
  mbt      generate, replay through build/mbt with probes, validate; per seed
  lean     the same against the Lean model (proof/), and require its trace = Goose's
  qnt2lean regenerate proof/Supervisor/Quint.lean from spec/supervisor.qnt
  tv       run build/system, validate its trace; per configuration
  ptv      partial-log trace validation: outcomes only, TLC solves for the rest
  live     liveness under fairness (spec/liveness.qnt) with TLC, plus its controls;
           --large: the opt-in larger instances
  cover    one targeted MBT trace per coverage goal (spec/coverage.qnt); unreached fails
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
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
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


def to_quint(t: Trace, spec: str, module: str = "replay", live: bool = False) -> str:
    """`spec`: import path of supervisor.qnt, without suffix, relative to the output.
    `live`: the trace is a live run, so the shell's fairness obligations apply too:
    no Take enabled whenever the next event is taken from the queue, and the run
    ends settled (docs/design.md, "Liveness")."""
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
            if live and kind != 1:
                leaves[-1][1].append("not(takeEnabled)")
            leaves.append((call(kind, w, j), [observed(v), "inv"]))
    if live:
        leaves[-1][1].extend(["not(takeEnabled)", "settled"])
    runs = [f"expect({run}, {' and '.join(dict.fromkeys(conds))})" for run, conds in leaves]
    ws, js = (", ".join(map(str, range(n))) for n in (t.workers, t.jobs))
    return (f"// Generated by tools/spruce.py from an implementation trace. Do not edit.\n"
            f"module {module} {{\n"
            f"  import supervisor(WORKERS = Set({ws}), JOBS = Set({js})).* from \"{spec}\"\n"
            f"  run traceTest =\n    {balanced(runs)}\n}}\n")


def spec_import(out: Path) -> str:
    rel = os.path.relpath(SPEC / "supervisor", out.resolve().parent)
    return rel if rel.startswith(".") else f"./{rel}"


# ---- code -> model, partial logs: TLC solves for the hidden steps --------------

OBSERVED = (2, 3)                       # Complete, Crash: what the monitors report


def observe(t: Trace) -> list[tuple[int, int, int]]:
    """Project a trace onto the observer's view: outcomes only, no states."""
    return [(k, w, j if k == 2 else -1) for k, w, j, ok in t.steps if k in OBSERVED and ok]


def canonical(t: Trace) -> bool:
    """Whether a model behavior is already in the reduced search's order: every
    Submit first, and each hidden Take/Restart on w immediately followed, among
    observed events, by w's own."""
    steps = [(k, w) for k, w, _, ok in t.steps if k < PROBE and ok]
    kinds = [k for k, _ in steps]
    if 0 in kinds[next((i for i, k in enumerate(kinds) if k != 0), len(kinds)):]:
        return False
    for i, (k, w) in enumerate(steps):
        if k in (1, 4) and next((v for kk, v in steps[i + 1:] if kk in OBSERVED), None) != w:
            return False
    return True


def to_partial(obs: list[tuple[int, int, int]], workers: int, jobs: int, spec: str) -> str:
    """A Quint module whose behaviors are model behaviors that emit `obs` in order,
    interleaved with any hidden Submit/Take/Restart.

    Partial-order reduction, sound and complete for existence of such a
    behavior: guards are monotone in `submitted` and `ready`, and Take(w, _) /
    Restart(w) touch only w's slot (plus `ready` and `restarts`, which no guard
    reads), so every matching behavior can be reordered into one that submits
    all jobs first, in ascending order, and takes or restarts w only just
    before w's next observed event. TLC then searches that finite, small space
    exhaustively: "no violation of `unmatched`" means no model behavior emits
    the log, with no depth bound involved."""
    ws, js = (", ".join(map(str, range(n))) for n in (workers, jobs))
    lit = ", ".join(f"({k}, {w}, {j})" for k, w, j in obs) or ""
    return f"""// Generated by tools/spruce.py from an implementation trace. Do not edit.
module partial {{
  import supervisor(WORKERS = Set({ws}), JOBS = Set({js})).* from "{spec}"

  pure val OBS: List[(int, int, int)] = [{lit}]
  var idx: int

  def expected(k: int, w: int, j: int): bool = if (idx < length(OBS)) OBS[idx] == (k, w, j) else false
  def focus(w: int): bool = if (idx < length(OBS)) OBS[idx]._2 == w else false
  val primed: bool = submitted == JOBS
  def lowest(j: int): bool = JOBS.exclude(submitted).forall(x => j <= x)

  action tvInit = all {{ init, idx' = 0 }}
  action tvStep = {{
    nondet w = WORKERS.oneOf()
    nondet j = JOBS.oneOf()
    any {{
      all {{ lowest(j), Submit(j), idx' = idx }},
      all {{ primed, focus(w), Take(w, j), idx' = idx }},
      all {{ primed, focus(w), Restart(w), idx' = idx }},
      all {{ primed, expected(2, w, j), Complete(w, j), idx' = idx + 1 }},
      all {{ primed, expected(3, w, -1), Crash(w), idx' = idx + 1 }},
    }}
  }}

  // Violated exactly when some behavior has emitted the whole log.
  val unmatched: bool = idx < length(OBS)
}}
"""


def validate_partial(obs, workers: int, jobs: int, name: str, work: Path) -> tuple[bool, str]:
    qnt = work / f"{name}_partial.qnt"
    qnt.write_text(to_partial(obs, workers, jobs, spec_import(qnt)))
    v, log = tlc(str(qnt), "--main=partial", "--init=tvInit", "--step=tvStep", "--invariant=unmatched")
    if v is None:
        return False, f"verify did not decide\n{log}"
    return v, log if v else f"no model behavior emits this log (exhaustive TLC search)\n{log}"


def tlc(*args: str) -> tuple[bool | None, str]:
    """`quint verify --backend=tlc`: True on a violation, False on an exhaustive
    pass, None when TLC decided nothing (setup or tool failure)."""
    r = quint("verify", "--backend=tlc", *args)
    log = r.stdout + r.stderr
    if r.returncode != 0 and "[violation]" in log and "found a counterexample" in log:
        return True, log
    if r.returncode == 0 and "[ok] No violation found" in log:
        return False, log
    return None, log


# ---- liveness: Fair => every submitted job is eventually done -------------------
# label -> (main module, property, must hold, model mutant or None). A mutant is
# (original, replacement) in spec/supervisor.qnt; `original` occurs exactly once.

LIVE = {
    "small": ("liveSmall", "live", True, None),
    "medium": ("liveMedium", "live", True, None),
    "small without dispatch fairness": ("liveSmall", "withoutDispatch", False, None),
    "small without report fairness": ("liveSmall", "withoutReports", False, None),
    "small without restart fairness": ("liveSmall", "withoutRestarts", False, None),
    "small without any fairness": ("liveSmall", "unfair", False, None),
    "small, crash loses the job": ("liveSmall", "live", False,
     ("ready' = ready.union(Set(held(slot.get(w)))),", "ready' = ready,")),
}

# Opt-in (`make live-large`): the property only, on instances that take minutes each.
LIVE_LARGE = {
    "4 workers, 5 jobs, budget 1": ("live4w5j", "live", True, None),
    "3 workers, 6 jobs, budget 1": ("live3w6j", "live", True, None),
    "3 workers, 5 jobs, budget 2": ("live3w5jB2", "live", True, None),
}


def live_case(label: str, a, bin_dir: Path, work: Path) -> tuple[bool, str]:
    main, prop, holds, mutant = {**LIVE, **LIVE_LARGE}[label]
    spec = SPEC / "liveness.qnt"
    if mutant:
        src = (SPEC / "supervisor.qnt").read_text()
        if src.count(mutant[0]) != 1:
            return False, f"mutant anchor must occur exactly once: {mutant[0]!r}"
        d = work / "live" / re.sub(r"\W+", "-", label).strip("-")
        d.mkdir(parents=True, exist_ok=True)
        (d / "supervisor.qnt").write_text(src.replace(mutant[0], mutant[1]))
        shutil.copy(spec, d / "liveness.qnt")
        spec = d / "liveness.qnt"
    v, log = tlc(str(spec), f"--main={main}", "--init=liveInit", "--step=liveStep", f"--temporal={prop}")
    if v is None:
        return False, f"TLC did not decide\n{log}"
    return v != holds, log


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


def validate(trace_path: Path, work: Path, live: bool = False) -> tuple[bool, str]:
    """code -> model: does the trace replay in the spec, state for state? With
    `live`, also the shell's fairness obligations (see to_quint)."""
    try:
        qnt = work / f"{trace_path.stem}_{'live_' if live else ''}replay.qnt"
        qnt.write_text(to_quint(decode(trace_path.read_bytes()), spec_import(qnt), live=live))
    except ValueError as e:
        return False, str(e)
    r = quint("test", str(qnt), "--match=traceTest")
    return r.returncode == 0 and "1 passing" in r.stdout, r.stdout + r.stderr


def run(cmd: list[str], timeout: float = 120, cwd: Path | None = None) -> tuple[int, str]:
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, cwd=cwd)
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


def generate(itf: Path, gen: list[str], expect_violation: bool, seed: int, a,
             probes: int = 0) -> tuple[Trace | None, str]:
    """One model behavior from `quint run --mbt`, as model steps (plus probes)."""
    itf.unlink(missing_ok=True)
    g = quint("run", *gen, "--mbt", f"--max-steps={a.steps}", f"--seed={seed}", f"--out-itf={itf}")
    if bool(g.returncode) != expect_violation or not itf.exists():
        want = "a trace reaching the goal" if expect_violation else "a trace with inv intact"
        return None, f"generation did not produce {want}\n{g.stdout}{g.stderr}"
    return from_itf(json.loads(itf.read_text()), a.jobs, probes, seed), ""


def mbt_gen(a) -> list[str]:
    return ["instances.qnt", f"--main={a.instance}", "--max-samples=1", "--invariant=inv"]


def replay(name: str, gen: list[str], expect_violation: bool, seed: int, a, bin_dir: Path,
           work: Path) -> tuple[bool, str]:
    """Generate one model trace, replay it through build/mbt with probes, validate."""
    itf, steps, trace = (work / f"{name}.{x}" for x in ("itf.json", "steps.bin", "trace.bin"))
    model, log = generate(itf, gen, expect_violation, seed, a, a.probes)
    if model is None:
        return False, log
    steps.write_bytes(encode(model))
    driver = getattr(a, "driver", None) or bin_dir / "mbt"
    code, log = run([str(driver), str(steps), str(trace)], timeout=a.timeout)
    return (validate(trace, work) if code == 0 else (False, log))


def mbt_case(seed: int, a, bin_dir: Path, work: Path) -> tuple[bool, str]:
    return replay(f"mbt-{seed}", mbt_gen(a), False, seed, a, bin_dir, work)


LEAN_MODEL = ROOT / "proof" / ".lake" / "build" / "bin" / "lean_model"
THEOREMS = ("reachable_inv", "progress", "stuck_without_workers",
            "liveness", "stall_without_fairness", "livelock_without_crash_bound",
            "reach_iff", "quint_inv",
            "CoreRefines.core_refines", "CoreRefines.core_inv", "CoreRefines.core_never_aborts",
            "CoreRefines.core_step", "CoreRefines.core_alpha", "CoreRefines.next_take_accepted",
            "CoreRefines.next_take_eager", "CoreRefines.all_done_iff",
            "Live.shell_safe", "Live.shell_refines", "Live.shell_progress", "Live.shell_settled",
            "Live.shell_terminates", "Live.shell_infinite_runs_crash",
            "Sys.sys_safe", "Sys.sys_refines", "Sys.sys_settled",
            "Sys.sys_terminates", "Sys.sys_no_infinite_run", "Sys.sys_progress")
# The optimized core (`goose -O2` after BCE) against `Core`; top-level namespaces.
OPT_THEOREMS = ("OptRefines.next_take_ok", "OptRefines.check_ok'", "OptRefines.decode_ok",
                "OptRefines.apply_submit", "OptRefines.apply_take", "OptRefines.apply_complete",
                "OptRefines.apply_crash", "OptRefines.apply_restart",
                "OptCalls.receive_ok", "OptCalls.dispatch_ok",
                "OptThreads.alpha_ev", "OptThreads.emit_call", "OptThreads.monitor_obs",
                "OptSup.shellNew_ev", "OptSup.shellNew_abort", "OptSup.outer", "OptSup.sup_obs", "OptStart.start_obs",
                # the threads composed: a stuttering bisimulation, and the sys_* theorems across it
                "GooseLift.lift_reach", "GooseLift.lift_reach_conv", "GooseLift.lift_acc",
                "GooseLift.lift_step", "OptSystem.local_sup", "OptSystem.accepts_iff",
                "OptSystem.opt_sim", "OptSystem.opt_sim_conv", "OptSystem.opt_fuel",
                "OptSystem.opt_safe", "OptSystem.opt_no_fault", "OptSystem.opt_refines",
                "OptSystem.opt_settled", "OptSystem.opt_terminates",
                "OptSystem.opt_no_infinite_run", "OptSystem.opt_progress",
                # the same, with the optimized `main` draining the Logged queue
                "OptMain.main_start", "OptMain.main_gets", "OptMain.main_done",
                "OptWhole.main_safe", "OptWhole.main_trace", "OptWhole.main_terminates",
                "OptWhole.main_no_infinite_run", "OptWhole.main_progress", "OptWhole.main_settled",
                # `main` entire: its arguments, and the trace file
                "OptMain.seg_done", "OptArgs.parse_ev", "OptArgs.arg_ev", "OptArgs.save_ev", "OptArgs.trace_some",
                "OptArgs.main_usage", "OptArgs.main_badarg", "OptArgs.main_runs",
                # its file is the checker's format
                "OptWire.trace_wire", "OptWire.main_file",
                # and the join and the write, in the running system
                "OptFinal.final_safe", "OptFinal.final_terminates", "OptFinal.final_progress",
                "OptFinal.final_ends", "OptFinal.final_file",
                # the same, with no translated code in the statements
                "OptFinal.safe", "OptFinal.terminates", "OptFinal.no_deadlock", "OptFinal.ends",
                "OptFinal.writes")
# Every audited theorem by its full name.
AUDITED = tuple(f"Supervisor.{t}" for t in THEOREMS) + OPT_THEOREMS
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


QNT2LEAN = ROOT / "tools" / "qnt2lean.py"
QUINT_LEAN = ROOT / "proof" / "Supervisor" / "Quint.lean"
GOOSE2LEAN = ROOT / "tools" / "goose2lean.py"
CORE_LEAN = ROOT / "proof" / "Supervisor" / "Core.lean"
# The core's declarations the proof is about, in source order.
CORE_DECLS = ("MAXW", "MAXJ", "K_MAX", "SUBMIT", "TAKE", "COMPLETE", "CRASH", "RESTART", "STOP", "Rec", "Slot", "JobSt",
              "Sup", "Ev", "held", "is_idle", "is_down", "has_w", "has_j", "next_take", "all_done",
              "apply", "decode", "step", "check", "slot_code", "job_code", "alpha", "sup_new",
              "Shell", "shell_new", "finished", "receive", "dispatch")


THREADS_LEAN = ROOT / "proof" / "Supervisor" / "Threads.lean"
# The shell's threads: machines, functions inlined into them, and its own pure declarations.
THREAD_ARGS = ("--threads", "start,supervisor,monitor", "emit", "INIT,END,PROBE,Logged,poisoned,worker")
THREAD_DECLS = ("INIT", "END", "PROBE", "Logged", "poisoned", "worker", "monitor", "emit",
                "supervisor", "start")


def goose_translate(core: Path, translator: Path = GOOSE2LEAN, args: tuple = CORE_DECLS) -> tuple[str | None, str]:
    """Goose to Lean: the compiler parses (`goose --dump`), the translator maps the
    named declarations to Lean. (text, log); text is None on failure."""
    d = subprocess.run([os.environ.get("GOOSE", "goose"), "--dump", str(core)],
                       capture_output=True, text=True, timeout=120)
    if d.returncode:
        return None, d.stdout + d.stderr
    r = subprocess.run([sys.executable, "-I", str(translator), "-", *args],
                       input=d.stdout, capture_output=True, text=True, timeout=120)
    return (r.stdout if r.returncode == 0 else None), r.stderr


AST2LEAN = ROOT / "tools" / "ast2lean.py"
COREOPT_LEAN = ROOT / "proof" / "Supervisor" / "CoreOpt.lean"
# The core's specializations that code generation emits on their own in the live
# system (the rest are inlined into these or into the threads).
OPT_SPECS = ("decode", "apply", "check", "receive", "dispatch", "next_take")
# One program: the core's specializations and the threads'. Variables are renumbered
# densely per file: the core's keep the ids its proofs name (from 56), the threads' sit
# above them (from 200), so one store keeps them apart.
# `start` survives only as the block inlined into `main`, whose variables start at 400. It is
# printed on its own, and within `main`'s statements from `start` through `collect`; `main`
# entire contains those terms, its other variables from 600, and calls `parse_int` (from 700).
OPT_CORE = ("CoreOpt", "src/core.goose,src/shell.goose,src/system.goose,stdlib/std.goose", *OPT_SPECS, "worker",
            "monitor", "emit", "supervisor", "parse_int", "--inline=main:start", "--segment=main:start:collect",
            "--whole=main:600", "--queues=Rec,Logged",
            "--varbase=src/core.goose:56,src/shell.goose:200,src/system.goose:400,stdlib/std.goose:700")


def opt_translate(root: Path = ROOT, printer: Path = AST2LEAN, what: tuple = OPT_CORE) -> tuple[str | None, str]:
    """The live system as code generation receives it: `goose --ast-json` after the
    optimizer and BCE, at the build's inlining level, printed as `GS.E` terms."""
    with tempfile.TemporaryDirectory() as tmp:
        d = subprocess.run([os.environ.get("GOOSE", "goose"), "-O2", "--check", "--ast-json",
                            str(Path(tmp) / "sys"), "src/system.goose"],
                           capture_output=True, text=True, timeout=120, cwd=root)
        if d.returncode:
            return None, d.stdout + d.stderr
        r = subprocess.run([sys.executable, "-I", str(printer), str(Path(tmp) / "sys.opt.json"), "Opt", *what],
                           capture_output=True, text=True, timeout=120)
    return (r.stdout if r.returncode == 0 else None), r.stderr


def goose_translations(translator: Path = GOOSE2LEAN, root: Path = ROOT, printer: Path = AST2LEAN) -> list:
    """(source, (text, log), destination) for the core, the shell's threads, and the
    optimized core."""
    return [("src/core.goose", goose_translate(root / "src" / "core.goose", translator), CORE_LEAN),
            ("src/shell.goose", goose_translate(root / "src" / "shell.goose", translator,
                                                THREAD_ARGS + CORE_DECLS + THREAD_DECLS), THREADS_LEAN),
            ("src/system.goose -O2 (optimized core and threads)", opt_translate(root, printer), COREOPT_LEAN)]


def translate(spec: Path, translator: Path = QNT2LEAN) -> tuple[str | None, str]:
    """A Quint spec to Lean: Quint's own parser and type checker produce the JSON IR,
    the translator maps it to Lean. (text, log); text is None on failure."""
    with tempfile.TemporaryDirectory() as tmp:
        ir = Path(tmp) / "ir.json"          # --out: Node truncates a piped stdout at 64 KiB
        c = quint("compile", "--target=json", "--main=supervisor", f"--out={ir}", str(spec), timeout=300)
        if c.returncode or not ir.exists():
            return None, c.stdout + c.stderr
        r = subprocess.run([sys.executable, "-I", str(translator), str(ir), "supervisor", "init", "step", "inv"],
                           capture_output=True, text=True, timeout=120)
    return (r.stdout if r.returncode == 0 else None), r.stderr


def lean_audit(proof: Path) -> tuple[bool, str]:
    """Each main theorem exists and rests on the standard axioms only: `lake build`
    merely warns on `sorry`, which shows up here as `sorryAx`."""
    src = proof / ".lake" / "audit.lean"
    src.write_text("import Supervisor\n" + "".join(f"#print axioms {t}\n" for t in AUDITED))
    code, log = run(["lake", "env", "lean", str(src)], timeout=300, cwd=proof)
    found = {name: set(filter(None, (x.strip() for x in (axs or "").split(","))))
             for name, axs in re.findall(r"'([\w.']+)' (?:depends on axioms: \[(.*?)\]|does not depend)", log)}
    ok = code == 0 and set(found) == set(AUDITED) and all(v <= STANDARD_AXIOMS for v in found.values())
    return ok, log


def opt_diff(proof: Path) -> tuple[bool, str]:
    """Execute the optimized threads against what they should do (proof/OptDiff.lean)."""
    code, log = run(["lake", "env", "lean", "--run", "OptDiff.lean"], timeout=300, cwd=proof)
    return code == 0, log


def lean_kernels(proof: Path) -> tuple[bool, str]:
    """Re-check the built proofs outside the elaborator: `leanchecker` replays every
    module in Lean's kernel; `nanoda`, an independent kernel in Rust, checks the
    exported closure of the main theorems with only the standard axioms permitted."""
    code, log = run(["lake", "env", "leanchecker", "Supervisor"], timeout=600, cwd=proof)
    if code:
        return False, f"leanchecker failed\n{log}"
    export, config = proof / ".lake" / "theorems.export", proof / ".lake" / "nanoda.json"
    with export.open("w") as out:
        r = subprocess.run(["lake", "env", "leanexport", "Supervisor", "--",
                            *AUDITED], stdout=out, stderr=subprocess.PIPE,
                           text=True, timeout=600, cwd=proof)
    if r.returncode:
        return False, f"leanexport failed\n{r.stderr}"
    config.write_text(json.dumps({
        "export_file_path": str(export), "permitted_axioms": sorted(STANDARD_AXIOMS),
        "unpermitted_axiom_hard_error": False, "nat_extension": True, "string_extension": True,
        "num_threads": 4, "print_success_message": True}))
    code, log = run(["lake", "env", "nanoda_bin", str(config)], timeout=600, cwd=proof)
    return code == 0 and "with no typechecker errors" in log, log


def lean_case(seed: int, a, bin_dir: Path, work: Path) -> tuple[bool, str]:
    """The proved Lean model as the MBT target: its trace must pass the Quint
    replay and be byte-identical to the Goose implementation's on the same steps."""
    name = f"lean-{seed}"
    ok, log = replay(name, mbt_gen(a), False, seed, a, bin_dir, work)
    if not ok:
        return False, log
    steps, lean, goose = (work / f"{name}.{x}" for x in ("steps.bin", "trace.bin", "goose.trace.bin"))
    code, log = run([str(bin_dir / "mbt"), str(steps), str(goose)], timeout=a.timeout)
    same = code == 0 and lean.read_bytes() == goose.read_bytes()
    return same, "" if same else f"Lean model and Goose implementation traces differ\n{log}"


def goals() -> list[str]:
    """Coverage goals: every `val notG: bool = not(G)` in spec/coverage.qnt."""
    return re.findall(r"val not\w+: bool = not\((\w+)\)", (SPEC / "coverage.qnt").read_text())


def cover_case(goal: str, a, bin_dir: Path, work: Path) -> tuple[bool, str]:
    """Ask the simulator to violate not(goal): the trace ends where the goal holds."""
    gen = ["coverage.qnt", "--main=coverage", f"--max-samples={a.samples}",
           f"--invariant=not{goal[0].upper()}{goal[1:]}"]
    return replay(f"cover-{goal}", gen, True, a.seed, a, bin_dir, work)


def tv_case(cfg: str, a, bin_dir: Path, work: Path) -> tuple[bool, str]:
    nw, nj, pm = cfg.split(":")
    trace = work / f"tv-{nw}w{nj}j{pm}p.trace.bin"
    code, log = run([str(bin_dir / "system"), nw, nj, pm, str(trace)], timeout=a.timeout)
    return (validate(trace, work, live=True) if code == 0 else (False, log))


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
    ("outcome-from-wrong-worker", "shell.goose",
     "kind: if ok { COMPLETE } else { CRASH }, w: w,", "kind: if ok { COMPLETE } else { CRASH }, w: 0,", "tv"),
)


# The optimized supervisor's restart (specialization 7 of CoreOpt.lean): when, and the put.
RESTARTS = "(.bin .ge 0 (.var 250) (.lit (.int (0 : Int))))"
RESTART_PUT = "(.eff (.qput 0) [(.mk 0 [(.lit (.int (4 : Int))), (.var 250), (.lit (.int (-1 : Int)))])])"
# The two halves of the inlined `start` (specialization 6): the SUBMITs, the supervisor's spawn.
SUBMITS = "(.forN 407 (.var 405) sp6_b0)"
SPAWN_SUP = "(.eff (.spawn 7) [(.var 404), (.var 405), (.lit (.bool true)), (.var 406)])"

# `collect`'s test of a message's kind, in `main` (specialization 0).
DISPATCH = "(.decl [262, 263, 264] (.call 30 [(.addr (.var 204))]))"
TO_TAKE_STATE = ("(.ite (.bin .ge 0 (.var 262) (.lit (.int (0 : Int)))) (.blk [(.inl 10 (.blk [(.decl [265] "
                 "(.mk 0 [(.lit (.int (1 : Int))), (.var 262), (.var 263)])), (.decl [266] ")
# The head of the `collect` segment's own definition (`main_whole` repeats its statements).
SEGMENT = "([400, 401, 402], (.blk [(.decl [403] sp6.2), (.decl [408] (.arrLit [])), (.decl [409] (.arrLit [])), " \
          "(.decl [410] (.inl 35 (.blk "
LOGGED_KIND = "(.bin .ne 0 (.fld (.fld (.var 414) 0) 0)"


# Lean mutants, anchors in proof/ under the same exactly-once rule:
#   "proof:<File>"  the model or a fairness assumption is wrong: `lake build` fails in that file;
#   "differs:<File>" an optimized thread is wrong and the source is not, as if the optimizer or
#                   the printer had erred: that file fails, and OptDiff.lean executes a
#                   difference, so the proof did not merely reject an equivalent tree;
#   "audit"         a `sorry`: the build passes, the axiom audit and nanoda both refuse it;
#   "lean"          the proofs still build, the Lean trace fails conformance. (A Lean α
#                   mutant used to land here; since `alpha_spec` it fails in CoreDriver.lean.)
LEAN_MUTANTS = (
    ("lean-crash-loses-job", "Supervisor/Model.lean",
     "some { s with ready := upd s.ready j true, slot := upd s.slot w .down,",
     "some { s with slot := upd s.slot w .down,", "proof:Invariant"),
    ("lean-restart-unfair", "Supervisor/Liveness.lean",
     "  | .take .. | .complete .. | .restart _ => true\n  | .submit _ | .crash _ => false",
     "  | .take .. | .complete .. => true\n  | .submit _ | .crash _ | .restart _ => false", "proof:Liveness"),
    ("lean-parse-digit-bound", "Supervisor/CoreOpt.lean", "(.lit (.int (57 : Int)))", "(.lit (.int (56 : Int)))",
     "proof:OptArgs"),
    ("lean-parse-sign-unchecked", "Supervisor/CoreOpt.lean",
     "(.ite (.bin .eq 0 (.var 704) (.lit (.int (-9223372036854775808 : Int))))",
     "(.ite (.lit (.bool false))", "proof:OptArgs"),
    ("lean-save-sizes-swapped", "Supervisor/CoreOpt.lean",
     "(.pushU (.var 615) (.cast 32 true (.var 611))), (.pushU (.var 615) (.cast 32 true (.var 612)))",
     "(.pushU (.var 615) (.cast 32 true (.var 612))), (.pushU (.var 615) (.cast 32 true (.var 611)))", "proof:OptArgs"),
    ("lean-save-drops-states", "Supervisor/CoreOpt.lean",
     ", (.eff (.toBytes [4]) [(.val (.var 614)), (.addr (.var 616))])", "", "proof:OptArgs"),
    ("lean-usage-exits-zero", "Supervisor/CoreOpt.lean",
     "(.eff .exit [(.lit (.int (2 : Int)))])", "(.eff .exit [(.lit (.int (0 : Int)))])", "proof:OptArgs"),
    ("lean-main-skips-join", "Supervisor/CoreOpt.lean", ", (.eff .wait [(.var 403)])]", "]", "proof:OptArgs"),
    ("lean-uleb-one-short", "Supervisor/GooseSem.lean", "if n < 128 then", "if n < 127 then", "proof:OptWire"),
    ("lean-sorry", "Supervisor/Invariant.lean",
     "  | step e _ hs ih => exact apply_Inv ih hs", "  | step e _ hs ih => sorry", "audit"),
    ("lean-opt-sorry", "Supervisor/OptCalls.lean",
     "  | false => exact recv_unknown n sh r σ C e hd (hf rfl)", "  | false => sorry", "audit"),
    ("lean-alpha-idle-down-swapped", "Supervisor/Wire.lean",
     "| .idle => -1 | .down => -2", "| .idle => -2 | .down => -1", "proof:CoreDriver"),
    ("lean-lift-sorry", "Supervisor/OptSystem.lean", "      exact mobs_acc hz\n", "      sorry\n", "audit"),
    *((f"opt-{name}", "Supervisor/CoreOpt.lean", old, new, "differs:OptSup") for name, old, new in (
        ("restart-not-sent", f"[{RESTART_PUT}] (.lit .unit)", "[] (.lit .unit)"),
        ("restart-sent-after-dispatch",
         f"(.blk [(.ite {RESTARTS} (.blk [{RESTART_PUT}] (.lit .unit)) (.lit .unit))] (.loopE sp7_b12))",
         f"(.blk [(.loopE sp7_b12)] (.ite {RESTARTS} (.blk [{RESTART_PUT}] (.lit .unit)) (.lit .unit)))"),
        ("finished-ignores-restarts", "(.bin .eq 0 (.fld (.var 214) 2) (.lit (.int (0 : Int))))",
         "(.lit (.bool true))"),
        ("spawn-args-swapped", "(.eff (.spawn 32) [(.var 262), (.var 263),",
         "(.eff (.spawn 32) [(.var 263), (.var 262),"),
        ("worker-not-spawned", "(.eff (.spawn 32) [(.var 262), (.var 263), (.var 264), (.var 203)])",
         "(.lit .unit)"),
        ("take-logged-refused", "(.mk 0 [(.var 265), (.lit (.bool true)),",
         "(.mk 0 [(.var 265), (.lit (.bool false)),"),
        ("refusal-logged-accepted", "(.decl [252] (.var 249))", "(.decl [252] (.lit (.bool true)))"),
        ("end-logged-as-stop", "(.mk 0 [(.lit (.int (7 : Int)))", "(.mk 0 [(.lit (.int (6 : Int)))"),
        ("take-snapshot-stale", f"{DISPATCH}, {TO_TAKE_STATE}(.addr (.fld (.var 204) 0)))",
         f"(.decl [900] (.fld (.var 204) 0)), {DISPATCH}, {TO_TAKE_STATE}(.addr (.var 900)))"),
    )),
    *((f"opt-start-{name}", "Supervisor/CoreOpt.lean", old, new, "differs:OptStart") for name, old, new in (
        ("spawns-before-submitting", f"{SUBMITS}] {SPAWN_SUP}", f"{SPAWN_SUP}] {SUBMITS}"),
        ("submits-job-zero", "(.cast 32 true (.var 407))", "(.lit (.int (0 : Int)))"),
        ("sizes-swapped", "(.eff (.spawn 7) [(.var 404), (.var 405),", "(.eff (.spawn 7) [(.var 405), (.var 404),"),
    )),
    *((f"opt-collect-{name}", "Supervisor/CoreOpt.lean", old, new, "differs:OptMain") for name, old, new in (
        ("drains-the-wrong-queue", "(.eff (.qget 1) [])", "(.eff (.qget 0) [])"),
        ("runs-past-end", f"{LOGGED_KIND} (.lit (.int (7 : Int))))", f"{LOGGED_KIND} (.lit (.int (6 : Int))))"),
        ("records-init", f"{LOGGED_KIND} (.lit (.int (-1 : Int))))", "(.lit (.bool true))"),
        ("step-fields-swapped", "(.fld (.fld (.var 414) 0) 1), (.fld (.fld (.var 414) 0) 2)",
         "(.fld (.fld (.var 414) 0) 2), (.fld (.fld (.var 414) 0) 1)"),
        ("arrays-swapped", f"{SEGMENT}[(.decl [411] (.addr (.var 408))), (.decl [412] (.addr (.var 409)))",
         f"{SEGMENT}[(.decl [411] (.addr (.var 409))), (.decl [412] (.addr (.var 408)))"),
        ("counts-accepted", "(.and (.not (.fld (.var 414) 1))", "(.and (.fld (.var 414) 1)"),
    )),
)


# Refinement mutants: a change to the spec or to the translator must break the
# refinement proof (Refinement.lean) once the spec is re-translated.
# (name, file under ROOT, original, replacement)
REFINEMENT_MUTANTS = (
    ("spec-crash-drops-job", "spec/supervisor.qnt",
     "    ready' = ready.union(Set(held(slot.get(w)))),\n", "    ready' = ready,\n"),
    ("qnt2lean-exclude-as-union", "tools/qnt2lean.py",
     'return f"(fun y => {x(0)} y ∧ ¬{x(1)} y)"', 'return f"(fun y => {x(0)} y ∨ {x(1)} y)"'),
)


# Code mutants: a change to the Goose core or shell, or to their translator, must break
# the code-to-model proofs once both are re-translated.
CORE_MUTANTS = (
    ("core-crash-forgets-job", "src/core.goose",
     "    s.slot[e.w] = Slot.Down;\n    s.job[j] = JobSt.Ready;\n", "    s.slot[e.w] = Slot.Down;\n"),
    ("core-check-off-by-one", "src/core.goose",
     "assert(s.crashes - s.restarts == down);", "assert(s.crashes - s.restarts == down + 1);"),
    ("goose2lean-eager-and", "tools/goose2lean.py",
     "                if not s2:\n", "                if True:\n                    return s1 + s2, f\"({a} {op} {b})\"\n"),
    ("core-next-take-any-live-worker", "src/core.goose",
     "if is_idle(s.slot[i]) { w = i as i32; break; }", "if !is_down(s.slot[i]) { w = i as i32; break; }"),
    ("core-alpha-counters-swapped", "src/core.goose",
     "    out.push(s.crashes);\n    out.push(s.restarts);\n", "    out.push(s.restarts);\n    out.push(s.crashes);\n"),
    # the shell's decisions: each breaks Shell.lean
    ("shell-crash-not-restarted", "src/core.goose", "        return true, r.w;\n", "        return true, -1;\n"),
    ("shell-pending-not-counted", "src/core.goose", "        sh.pending++;\n", ""),
    ("shell-finished-ignores-restarts", "src/core.goose",
     "all_done(sh.s) && sh.pending == 0", "all_done(sh.s)"),
    # capacity and overflow: each is a real abort in the debug build
    ("core-alpha-out-one-short", "src/core.goose",
     "let K_MAX = 2 + MAXW + MAXJ;", "let K_MAX = 1 + MAXW + MAXJ;"),
    ("core-jobs-past-capacity", "src/core.goose", "nj >= 1 && nj <= MAXJ", "nj >= 1 && nj <= MAXJ + 1"),
    ("shell-pending-overflows", "src/core.goose",
     "        sh.pending++;\n", "        sh.pending = sh.pending + 2147483647 - 2147483646;\n"),
    # the threads: re-translated from shell.goose, each breaks System.lean
    ("thread-outcome-from-wrong-worker", "src/shell.goose",
     "kind: if ok { COMPLETE } else { CRASH }, w: w,", "kind: if ok { COMPLETE } else { CRASH }, w: 0,"),
    ("thread-take-snapshot-stale", "src/shell.goose",
     """            let w, j, a = dispatch(sh);
            guard w >= 0 else { break; }
            emit(Rec { kind: TAKE, w: w, job: j }, true, sh.s);
""", """            var before = sh.s;
            let w, j, a = dispatch(sh);
            guard w >= 0 else { break; }
            emit(Rec { kind: TAKE, w: w, job: j }, true, before);
"""),
    # the optimized core's printer: each breaks OptRefines.lean
    ("ast2lean-i32-as-i16", "tools/ast2lean.py", '"i32": 32', '"i32": 16'),
    ("ast2lean-lt-as-le", "tools/ast2lean.py", '"<": "lt"', '"<": "le"'),
)

PROOF_FILES = ("CoreRefines", "CoreDriver", "Shell", "Crash", "System", "Terminate", "OptRefines", "OptCalls",
               "OptThreads", "OptSup", "OptStart", "GooseLift", "OptSystem", "OptMain", "OptWhole",
               "OptArgs", "OptWire", "OptFinal")


def core_caught(name: str, file: str, old: str, new: str, work: Path) -> bool:
    """Re-translate the mutated core and shell, or both with the mutated translator,
    into a copy of proof/; a code-to-model proof must then fail to build."""
    root = work / name
    shutil.rmtree(root, ignore_errors=True)
    shutil.copytree(ROOT / "proof", root / "proof")
    shutil.copytree(ROOT / "src", root / "src")
    (root / file).parent.mkdir(parents=True, exist_ok=True)
    text = (ROOT / file).read_text()
    if text.count(old) != 1:
        raise RuntimeError(f"mutant anchor in {file} occurs {text.count(old)} times, expected 1")
    (root / file).write_text(text.replace(old, new))
    mutated = lambda tool: root / file if file == f"tools/{tool.name}" else tool
    for _, (lean, _log), dest in goose_translations(mutated(GOOSE2LEAN), root, mutated(AST2LEAN)):
        if lean is None:
            return False
        (root / "proof" / "Supervisor" / dest.name).write_text(lean)
    code, log = run(["lake", "build"], timeout=900, cwd=root / "proof")
    return code != 0 and any(f"Supervisor/{m}.lean" in log for m in PROOF_FILES)


def refinement_caught(name: str, file: str, old: str, new: str, work: Path) -> bool:
    """Re-translate with the mutated spec or translator into a copy of proof/; the
    refinement proof must then fail to build."""
    root = work / name
    shutil.rmtree(root, ignore_errors=True)
    shutil.copytree(ROOT / "proof", root / "proof")
    (root / file).parent.mkdir(parents=True, exist_ok=True)
    text = (ROOT / file).read_text()
    if text.count(old) != 1:
        raise RuntimeError(f"mutant anchor in {file} occurs {text.count(old)} times, expected 1")
    (root / file).write_text(text.replace(old, new))
    spec = root / file if file.startswith("spec/") else SPEC / "supervisor.qnt"
    translator = root / file if file.startswith("tools/") else QNT2LEAN
    lean, log = translate(spec, translator)
    if lean is None:
        return False
    (root / "proof" / "Supervisor" / "Quint.lean").write_text(lean)
    code, log = run(["lake", "build"], timeout=900, cwd=root / "proof")
    return code != 0 and "Supervisor/Refinement.lean" in log


# Shell mutants that stay safe but break a fairness obligation: (name, original,
# replacement in shell.goose, live configs). Caught only where the run ends,
# the safety replay passes, and the live replay fails: a hang does not count.
FAIR_MUTANTS = (
    ("dispatch-deferred-after-complete", "            let w, j, a = dispatch(sh);\n",
     "            guard !(r.kind == COMPLETE && held(sh.s.slot[(r.w + 1) % sh.s.slot.len]) >= 0) else { break; }\n"
     "            let w, j, a = dispatch(sh);\n",
     ("3:9:1", "4:12:3")),
    ("restart-never-sent",
     "        if restart >= 0 { qput(Rec { kind: RESTART, w: restart, job: -1 }); }\n",
     "        if restart >= 0 { sh.pending--; }\n", ("3:9:4", "4:12:4")),
)


def unfair(cfg: str, a, bin_dir: Path, work: Path) -> bool:
    """The run ends and is a model behavior, but the shell broke fairness."""
    nw, nj, pm = cfg.split(":")
    trace = work / f"tv-{nw}w{nj}j{pm}p.trace.bin"
    code, _ = run([str(bin_dir / "system"), nw, nj, pm, str(trace)], timeout=a.timeout)
    return code == 0 and validate(trace, work)[0] and not validate(trace, work, live=True)[0]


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


def ptv_case(cfg: str, a, bin_dir: Path, work: Path) -> tuple[bool, str]:
    """Run the live system, keep only the observer's view, and ask Apalache."""
    nw, nj, pm = cfg.split(":")
    trace = work / f"ptv-{nw}w{nj}j{pm}p.trace.bin"
    code, log = run([str(bin_dir / "system"), nw, nj, pm, str(trace)], timeout=a.timeout)
    if code:
        return False, log
    t = decode(trace.read_bytes())
    return validate_partial(observe(t), t.workers, t.jobs, trace.stem, work)


def partial_mutants(obs: list[tuple[int, int, int]], workers: int) -> dict[str, list]:
    """Edits of a valid observer log that no model behavior can emit."""
    first_done = next(o for o in obs if o[0] == 2)
    return {
        "completed-twice": obs + [first_done],          # exactly-once completion
        "crash-after-all-done": obs + [(3, 0, -1)],     # nothing left to hold
        "unknown-worker": [(2, workers, first_done[2])] + obs,
    }


LEAN_JOBS = min(3, os.cpu_count() or 1)     # one `lake build` alone is mostly one long file


def lean_caught(name: str, file: str, old: str, new: str, detector: str, a, work: Path) -> bool:
    """Build a mutated copy of proof/; whether `detector` (see LEAN_MUTANTS) refuses it."""
    proof = work / name / "proof"
    mutate(ROOT / "proof", proof, file, old, new)
    code, log = run(["lake", "build"], timeout=900, cwd=proof)
    if detector.startswith("proof:"):
        return code != 0 and f"Supervisor/{detector[6:]}.lean" in log
    if detector.startswith("differs:"):      # refused by the proof, and really different
        return code != 0 and f"Supervisor/{detector[8:]}.lean" in log and "differs: " in opt_diff(proof)[1]
    if detector == "audit":          # both axiom gates must refuse it on their own
        return code == 0 and not lean_audit(proof)[0] and not lean_kernels(proof)[0]
    la = argparse.Namespace(**{**vars(a), "driver": proof / ".lake" / "build" / "bin" / "lean_model"})
    return code == 0 and any(not lean_case(x, la, a.bin, work / name)[0] for x in range(a.seed, a.seed + a.runs))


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
    for name, old, new, fcfgs in FAIR_MUTANTS:
        bin_dir = work / name / "build"
        mutate(ROOT / "src", work / name / "src", "shell.goose", old, new)
        build(work / name / "src" / "system.goose", bin_dir / "system")
        caught = [x for x in fcfgs if unfair(x, a, bin_dir, work / name)]
        escaped += not caught
        print(f"fairness mutant {name}: {'caught ' + str(caught) if caught else 'ESCAPED'}")
    # Each builds its own copy of proof/, so they run side by side.
    with ThreadPoolExecutor(LEAN_JOBS) as pool:
        for (name, *_, detector), caught in zip(LEAN_MUTANTS, pool.map(lambda m: lean_caught(*m, a, work), LEAN_MUTANTS)):
            escaped += not caught
            print(f"mutant {name}: {'caught by ' + detector if caught else 'ESCAPED'}", flush=True)
        for (name, *_), caught in zip(CORE_MUTANTS, pool.map(lambda m: core_caught(*m, work), CORE_MUTANTS)):
            escaped += not caught
            print(f"mutant {name}: {'caught by code-to-model proof' if caught else 'ESCAPED'}", flush=True)
    for name, file, old, new in REFINEMENT_MUTANTS:
        caught = refinement_caught(name, file, old, new, work)
        escaped += not caught
        print(f"mutant {name}: {'caught by refinement proof' if caught else 'ESCAPED'}")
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
    # The coverage gate must fail on a goal no behavior reaches (`not(goal)` = true).
    unreachable = ["coverage.qnt", "--main=coverage", "--max-samples=200", "--invariant=true"]
    gated = not replay("cover-unreachable", unreachable, True, a.seed, a, a.bin, work)[0]
    escaped += not gated
    print(f"coverage control unreachable-goal: {'failed the gate' if gated else 'PASSED THE GATE'}")
    # Partial-log controls, from one live trace: the base is accepted, every edit rejected.
    ok, log = ptv_case("2:3:2", a, a.bin, work)
    if not ok:
        print(f"baseline partial log rejected; cannot derive mutants\n{log}")
        return 1
    base = decode((work / "ptv-2w3j2p.trace.bin").read_bytes())
    for name, obs in partial_mutants(observe(base), base.workers).items():
        rejected = not validate_partial(obs, base.workers, base.jobs, f"pmut-{name}", work)[0]
        escaped += not rejected
        print(f"partial-log mutant {name}: {'rejected' if rejected else 'ACCEPTED'}")
    # The reduction's completeness, empirically: outcome logs of unconstrained
    # model behaviors, hidden steps in arbitrary order, must all be explained.
    noncanonical = 0
    for seed in range(a.seed, a.seed + a.runs):
        t, log = generate(work / f"plog-{seed}.itf.json", mbt_gen(a), False, seed, a)
        explained = t is not None and validate_partial(observe(t), t.workers, t.jobs, f"plog-{seed}", work)[0]
        noncanonical += t is not None and not canonical(t)
        escaped += not explained
        print(f"model outcome log seed {seed}: {'explained' if explained else 'NOT EXPLAINED'}")
    if not noncanonical:
        escaped += 1
        print("model outcome logs: every behavior was already canonical; the control is vacuous")
    else:
        print(f"model outcome logs: {noncanonical}/{a.runs} from non-canonical behaviors")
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
    ln = sub.add_parser("lean")
    sub.add_parser("qnt2lean", help="regenerate proof/Supervisor/Quint.lean from the spec")
    sub.add_parser("goose2lean", help="regenerate proof/Supervisor/Core.lean from src/core.goose")
    pt = sub.add_parser("ptv")
    pt.add_argument("configs", nargs="+", help="workers:jobs:poison-modulus")
    lv = sub.add_parser("live")
    lv.add_argument("--large", action="store_true", help="the opt-in larger instances instead")
    cv = sub.add_parser("cover")
    cv.add_argument("goals", nargs="*", help="default: every goal in spec/coverage.qnt")
    cv.add_argument("--samples", type=int, default=5000, help="simulator runs per goal before giving up")
    t.add_argument("configs", nargs="+", help="workers:jobs:poison-modulus")
    for s in (m, c, cv, ln):
        s.add_argument("--instance", default="medium"); s.add_argument("--jobs", type=int, default=5)
        s.add_argument("--runs", type=int, default=20); s.add_argument("--seed", type=int, default=1)
        s.add_argument("--steps", type=int, default=40)
        s.add_argument("--probes", type=int, default=3, help="refusal probes per model step")
        s.add_argument("--driver", type=Path, help="replay target (default: <bin>/mbt), e.g. the Lean model")
    for s in (m, t, c, cv, pt, lv, ln):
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
    if a.cmd == "qnt2lean":
        lean, log = translate(SPEC / "supervisor.qnt")
        if lean is None:
            print(log)
            return 1
        QUINT_LEAN.write_text(lean)
        return 0
    if a.cmd == "goose2lean":
        for _, (lean, log), dst in goose_translations():
            if lean is None:
                print(log)
                return 1
            dst.write_text(lean)
        return 0
    if a.cmd == "lean":
        a.driver = a.driver or LEAN_MODEL
        for src, (lean, log), dst, cmd in (
                ("spec/supervisor.qnt", translate(SPEC / "supervisor.qnt"), QUINT_LEAN, "qnt2lean"),
                *((src, tl, dst, "goose2lean") for src, tl, dst in goose_translations())):
            fresh = lean is not None and lean == dst.read_text()
            print(f"lean translation of {src}: {'current' if fresh else 'STALE or FAILED'}")
            if not fresh:
                print(log or f"regenerate with: python3 tools/spruce.py {cmd}")
                return 1
        ok, log = lean_audit(ROOT / "proof")
        print(f"lean axioms {', '.join(AUDITED)}: {'standard only' if ok else 'FAIL'}")
        if not ok:
            print(log)
            return 1
        ok, log = lean_kernels(ROOT / "proof")
        checked = re.search(r"Checked \d+ declarations with no typechecker errors", log)
        print(f"lean kernels (leanchecker, nanoda): {checked.group(0) if ok and checked else 'FAIL'}")
        if not ok:
            print(log)
            return 1
        ok, log = opt_diff(ROOT / "proof")
        print(log.strip() if ok else f"optimized threads against their machines: FAIL\n{log}")
        if not ok:
            return 1
        return report("lean seed", lean_case, range(a.seed, a.seed + a.runs), a)
    if a.cmd == "tv":
        return report("tv", tv_case, a.configs, a)
    if a.cmd == "ptv":
        return report("ptv", ptv_case, a.configs, a)
    if a.cmd == "live":
        return report("live", live_case, LIVE_LARGE if a.large else LIVE, a)
    if a.cmd == "cover":
        return report("cover", cover_case, a.goals or goals(), a)
    return cmd_controls(a)


if __name__ == "__main__":
    sys.exit(main())
