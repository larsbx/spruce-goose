#!/usr/bin/env python3
"""Bounded, local Apalache checks over the closed Quint supervisor instances.

Quint compiles the exact source snapshot to JSON; the verified Apalache JAR
checks that IR directly. No Quint verify/server/download path is used.
Exit 0: all expectations met; 1: real safety counterexample or missed
negative control; 2: unavailable/inconclusive infrastructure.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

from fetch_apalache import ROOT, SPEC, InstallError, check_quint, ensure_install, load_pin, quint_home

INSTANCES = {"small": (2, 3), "medium": (3, 5)}
BOUNDS = {"partition": {"small": 8, "medium": 7},
          "accounting": {"small": 10, "medium": 10}}
INVARIANTS = ("partition", "accounting")
SAFE = "no-counterexample-within-bound"
COUNTEREXAMPLE = "counterexample"
INFRA = "infrastructure-failure"
SMT_TIMEOUT = 60
DEFAULT_TIMEOUT = 300
JAVA_HEAP = "-Xmx1024m"


@dataclass(frozen=True)
class Case:
    name: str
    instance: str
    invariant: str
    steps: int
    expected: str = SAFE
    mutation: tuple[str, str] | None = None


# Work on copies only. These are the two model-level analogues of the existing
# Goose mutation controls, plus the original model's two vacuity witnesses.
CONTROLS = (
    Case("crash-loses-job", "small", "partition", 3, COUNTEREXAMPLE,
         ("ready' = ready.union(Set(held(slot.get(w)))),", "ready' = ready,")),
    Case("restart-uncounted", "small", "accounting", 4, COUNTEREXAMPLE,
         ("restarts' = restarts + 1,", "restarts' = restarts,")),
    Case("restart-reachable", "small", "neverRestarts", 4, COUNTEREXAMPLE),
    Case("completion-reachable", "small", "neverAllDone", 9, COUNTEREXAMPLE),
)


class EvidenceError(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise EvidenceError(message)


def sha256(path):
    with path.open("rb") as data:
        return hashlib.file_digest(data, "sha256").hexdigest()


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def cases_for(selection, instance=None, steps=None):
    if selection == "controls":
        return list(CONTROLS)
    cases = [
        Case("baseline", i, inv, steps if steps is not None else BOUNDS[inv][i])
        for inv in (INVARIANTS if selection == "all" else (selection,))
        for i in (INSTANCES if instance is None else (instance,))
    ]
    return cases + list(CONTROLS) if selection == "all" else cases


def mutate_source(text, mutation):
    if mutation is None:
        return text
    old, new = mutation
    require(text.count(old) == 1, "model mutation anchor must occur exactly once")
    return text.replace(old, new)


def check_compiled(path, case):
    """Bind the solver entry points and concrete domains to the selected source."""
    ir = json.loads(path.read_text())
    require(ir["stage"] == "compiling" and ir["main"] == case.instance and ir["errors"] == [],
            "Quint compilation failed or returned the wrong main module")
    require(len(ir["modules"]) == 1 and ir["modules"][0]["name"] == case.instance,
            "expected one flattened module")
    decls = ir["modules"][0]["declarations"]
    prefix = case.instance + "::supervisor::"

    def expression(name, qualifier):
        matches = [d for d in decls if d.get("name") == name]
        require(len(matches) == 1 and matches[0]["kind"] == "def" and
                matches[0]["qualifier"] == qualifier, f"unexpected compiled binding: {name}")
        return matches[0]["expr"]

    for alias in ("init", "step"):
        expr = expression("q::" + alias, "action")
        require(expr["kind"] == "name" and expr["name"] == prefix + alias,
                f"wrong solver {alias} binding")
    expr = expression("q::inv", "val")
    require(expr["kind"] == "app" and expr["opcode"] == "and" and len(expr["args"]) == 1 and
            expr["args"][0]["kind"] == "name" and expr["args"][0]["name"] == prefix + case.invariant,
            "wrong solver invariant binding")
    for name, size in zip(("WORKERS", "JOBS"), INSTANCES[case.instance]):
        expr = expression(prefix + name, "pureval")
        require(expr["kind"] == "app" and expr["opcode"] == "Set" and
                all(arg["kind"] == "int" and type(arg["value"]) is int for arg in expr["args"]) and
                sorted(arg["value"] for arg in expr["args"]) == list(range(size)),
                f"unexpected concrete worker/job domain: {name}")


def parse_int(value):
    require(isinstance(value, dict) and set(value) == {"#bigint"} and
            isinstance(value["#bigint"], str) and re.fullmatch(r"-?(0|[1-9][0-9]*)", value["#bigint"]),
            "invalid ITF integer")
    return int(value["#bigint"])


def read_state(state, prefix, workers, jobs, index):
    require(type(state["#meta"]["index"]) is int and state["#meta"]["index"] == index,
            "nonconsecutive ITF state index")

    def read_set(name):
        vals = [parse_int(x) for x in state[prefix + name]["#set"]]
        require(len(vals) == len(set(vals)) and set(vals) <= jobs, "invalid ITF job set")
        return set(vals)

    slots = {}
    for key, value in state[prefix + "slot"]["#map"]:
        w, tag = parse_int(key), value["tag"]
        require(w not in slots and w in workers and tag in {"Idle", "Busy", "Down"},
                "invalid ITF slot")
        if tag == "Busy":
            job = parse_int(value["value"])
            require(job in jobs, "invalid ITF held job")
            slots[w] = job
        else:
            slots[w] = tag
    require(slots.keys() == workers, "incomplete ITF worker map")
    return (read_set("ready"), slots, read_set("done"), read_set("submitted"),
            parse_int(state[prefix + "crashes"]), parse_int(state[prefix + "restarts"]))


def invariant_holds(state, invariant, jobs):
    ready, slots, done, submitted, crashes, restarts = state
    if invariant == "partition":
        return all((j in ready) + sum(value == j for value in slots.values()) + (j in done)
                   == (j in submitted) for j in jobs)
    if invariant == "accounting":
        return crashes - restarts == sum(value == "Down" for value in slots.values())
    if invariant == "neverRestarts":
        return restarts == 0
    if invariant == "neverAllDone":
        return done != jobs
    raise EvidenceError("unknown invariant")


def validate_counterexample(path, case, violation_step):
    """Check the fresh ITF's shape, initial state and failing predicate independently.

    This is not a second reachability proof: Apalache determines the path.
    The extra check prevents a missing, unrelated or nonviolating trace from
    being counted as a counterexample, especially for expected-failure controls.
    """
    trace = json.loads(path.read_text())
    prefix = case.instance + "::supervisor::"
    workers_count, jobs_count = INSTANCES[case.instance]
    workers, jobs = set(range(workers_count)), set(range(jobs_count))
    names = {prefix + name for name in ("ready", "slot", "done", "submitted", "crashes", "restarts")}
    require(trace["#meta"]["format"] == "ITF" and set(trace["vars"]) == names and
            len(trace["vars"]) == len(names), "unexpected counterexample variables")
    require(0 <= violation_step <= case.steps and len(trace["states"]) == violation_step + 1,
            "counterexample trace does not match the bounded violation")
    states = [read_state(s, prefix, workers, jobs, i) for i, s in enumerate(trace["states"])]
    require(states[0] == (set(), {w: "Idle" for w in workers}, set(), set(), 0, 0),
            "counterexample does not begin at init")
    require(not invariant_holds(states[-1], case.invariant, jobs),
            "reported counterexample does not falsify the selected invariant")


def classify(code, log, trace, case):
    """A nonzero solver exit is not, by itself, an invariant violation."""
    clean = re.sub(r"\x1b\[[0-9;]*m", "", log)
    exits = re.findall(r"^EXITCODE: ([^\r\n]+)$", clean, re.MULTILINE)
    outcomes = re.findall(r"^The outcome is: (\w+)\s+I@", clean, re.MULTILINE)
    bounds = re.findall(r"^Checker reports no error up to computation length (\d+)\s+I@", clean, re.MULTILINE)
    violations = re.findall(r"^State (\d+): state invariant 0 violated\.\s+I@", clean, re.MULTILINE)
    checked = {int(n) for n in re.findall(r"^State (\d+): state invariant 0 holds\.\s+I@", clean, re.MULTILINE)}
    # In 0.62.4 an SMT timeout can return 0 and even print "no error".
    # The distinct SmtTimeout outcome (or an explicit uncertainty diagnostic)
    # must dominate those apparent success markers.
    uncertain = re.search(r"TIMEOUT\. Assuming|UNKNOWN\. Assuming", clean, re.IGNORECASE)
    if (code == 0 and exits == ["OK"] and outcomes == ["NoError"] and not uncertain and
            bounds == [str(case.steps)] and checked == set(range(case.steps + 1)) and
            not violations and not trace.exists()):
        return SAFE, "solver completed the requested bound", None
    if (code == 12 and exits == ["ERROR (12)"] and outcomes == ["Error"] and
            not bounds and not uncertain and len(violations) == 1 and trace.is_file()):
        try:
            step = int(violations[0])
            validate_counterexample(trace, case, step)
        except (EvidenceError, OSError, ValueError, KeyError, TypeError) as error:
            return INFRA, f"unvalidated counterexample: {error}", None
        return COUNTEREXAMPLE, "solver reported a state-invariant violation; ITF predicate checked", step
    return INFRA, f"no conclusive bounded safety result (exit={code}, outcome={outcomes}, exit marker={exits})", None


def clean_env():
    env = os.environ.copy()
    # Do not let ambient JVM or node options replace the verified JAR or alter
    # the selected config. The runtime binaries themselves remain trusted.
    for name in ("APALACHE_JAR", "JVM_ARGS", "JVM_GC_ARGS", "JAVA_TOOL_OPTIONS",
                 "JDK_JAVA_OPTIONS", "_JAVA_OPTIONS", "CLASSPATH", "NODE_OPTIONS",
                 "CONFIG_FILE", "SMT_ENCODING", "SMT_SOLVER", "OUT_DIR", "RUN_DIR"):
        env.pop(name, None)
    return env


def run_command(command, cwd, stdout, stderr, timeout, env):
    """Record process output, and terminate the entire process group on timeout."""
    with stdout.open("wb") as output:
        err_stream = stderr.open("wb") if stderr is not None else None
        try:
            process = subprocess.Popen(command, cwd=cwd, env=env, stdout=output,
                                       stderr=err_stream if err_stream else subprocess.STDOUT,
                                       stdin=subprocess.DEVNULL, start_new_session=True)
            try:
                return process.wait(timeout=timeout)
            except (subprocess.TimeoutExpired, KeyboardInterrupt):
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                process.wait()
                raise
        finally:
            if err_stream:
                err_stream.close()


def run_case(case, pin, jar, java, evidence, timeout, env):
    directory = Path(tempfile.mkdtemp(prefix=f"{case.instance}-{case.invariant}-{case.name}-", dir=evidence))
    source = directory / "source"
    source.mkdir()
    started = time.monotonic()
    result = {
        "case": case.name, "instance": case.instance, "invariant": case.invariant,
        "steps": case.steps, "expected": case.expected, "status": INFRA,
        "quint_version": pin["quint_version"], "apalache_version": pin["version"],
        "archive_sha256": pin["archive_sha256"], "jar_sha256": pin["files"]["lib/apalache.jar"]["sha256"],
        "smt_solver": "z3", "smt_timeout_seconds": SMT_TIMEOUT,
        "wall_timeout_seconds": timeout, "deadlock_check": False,
        "invariant_mode": "after", "mutation": case.mutation,
    }
    try:
        # Both the pristine source and the exact compiled input are fingerprinted.
        result["original_source_sha256"] = {}
        for name in ("instances.qnt", "supervisor.qnt"):
            data = (SPEC / name).read_bytes()
            result["original_source_sha256"][name] = hashlib.sha256(data).hexdigest()
            if name == "supervisor.qnt" and case.mutation:
                data = mutate_source(data.decode(), case.mutation).encode()
            (source / name).write_bytes(data)
        result["source_sha256"] = {name: sha256(source / name)
                                   for name in ("instances.qnt", "supervisor.qnt")}
        compiled = directory / "model.qnt.json"
        compile_command = [
            str(SPEC / "node_modules/.bin/quint"), "compile", str(source / "instances.qnt"),
            f"--main={case.instance}", "--target=json", "--flatten=true", "--init=init",
            "--step=step", f"--invariant={case.invariant}",
        ]
        result["compile_command"] = compile_command
        code = run_command(compile_command, source, compiled, directory / "compile.stderr.log", 60, env)
        result["compile_exit_code"] = code
        require(code == 0, f"Quint compilation failed (exit {code})")
        check_compiled(compiled, case)
        result["compiled_sha256"] = sha256(compiled)
        require(result["source_sha256"] == {name: sha256(source / name) for name in result["source_sha256"]},
                "source changed during compilation")
        require(sha256(jar) == result["jar_sha256"], "verified JAR changed before solver run")

        # Explicit empty config (no user's .apalache.json), fresh run directory,
        # fixed JAR and local Java process: no background RPC service or implicit
        # Quint download. This is the same JAR entry point as apalache-mc.
        config = directory / "apalache-config.json"
        write_json(config, {})
        result["config_sha256"] = sha256(config)
        output = directory / "apalache"
        with tempfile.TemporaryDirectory(prefix="runtime-", dir=directory) as temporary:
            tmp = Path(temporary)
            (tmp / "home").mkdir()
            (tmp / "java").mkdir()
            check_command = [
                java, JAVA_HEAP, f"-Duser.home={tmp / 'home'}", f"-Djava.io.tmpdir={tmp / 'java'}",
                "-jar", str(jar), f"--config-file={config}", f"--out-dir={tmp / 'output'}",
                f"--run-dir={output}", "check", "--init=q::init", "--next=q::step", "--inv=q::inv",
                f"--length={case.steps}", "--no-deadlock=true", "--algo=incremental",
                "--smt-solver=z3", "--smt-encoding=oopsla19", f"--timeout-smt={SMT_TIMEOUT}",
                "--tuning-options=search.invariant.mode=after", str(compiled),
            ]
            result["solver_command"] = check_command
            code = run_command(check_command, directory, directory / "solver.log", None, timeout, env)
            result["solver_exit_code"] = code
        require(sha256(compiled) == result["compiled_sha256"] and sha256(config) == result["config_sha256"],
                "compiled input or config changed during solver run")
        require(sha256(jar) == result["jar_sha256"], "verified JAR changed during solver run")
        trace = output / "violation1.itf.json"
        status, reason, step = classify(code, (directory / "solver.log").read_text(errors="replace"), trace, case)
        result.update(status=status, reason=reason)
        if step is not None:
            result.update(violation_step=step, counterexample=str(trace.relative_to(directory)),
                          counterexample_sha256=sha256(trace))
    except (EvidenceError, InstallError, OSError, ValueError, KeyError, TypeError,
            subprocess.SubprocessError) as error:
        result.update(status=INFRA, reason=str(error))
    if (directory / "solver.log").is_file():
        result["solver_log_sha256"] = sha256(directory / "solver.log")
    result["elapsed_seconds"] = round(time.monotonic() - started, 3)
    result["expectation_met"] = result["status"] == case.expected
    write_json(directory / "result.json", result)
    print(f"{case.instance} {case.invariant} {case.name} (bound {case.steps}): "
          f"{result['status']} [{'OK' if result['expectation_met'] else 'FAIL'}] — {directory}", flush=True)
    if not result["expectation_met"]:
        print(f"  {result['reason']}", flush=True)
    return result


def preflight(evidence, env):
    directory = Path(tempfile.mkdtemp(prefix="preflight-", dir=evidence))
    result = {"status": INFRA}
    try:
        pin = load_pin()
        check_quint(pin)
        launcher = ensure_install(quint_home(), pin, check_only=True)
        jar = launcher.parent.parent / "lib/apalache.jar"
        java = shutil.which("java")
        require(java is not None, "Java 21 or newer is required")
        code = run_command([java, "-version"], directory, directory / "java-version.log", None, 30, env)
        version = (directory / "java-version.log").read_text()
        match = re.search(r'version "(\d+)', version)
        require(code == 0 and match and int(match[1]) >= 21, "Java 21 or newer is required")
        cmd = [java, JAVA_HEAP, f"-Duser.home={directory}", "-jar", str(jar), "version"]
        code = run_command(cmd, directory, directory / "apalache-version.log", None, 30, env)
        require(code == 0 and (directory / "apalache-version.log").read_text().strip() == pin["version"],
                "Apalache runtime version differs from the pin")
        jar_hash = sha256(jar)
        require(jar_hash == pin["files"]["lib/apalache.jar"]["sha256"], "verified JAR changed during preflight")
        result.update(status="ready", quint_version=pin["quint_version"], apalache_version=pin["version"],
                      jar_sha256=jar_hash, archive_sha256=pin["archive_sha256"], java_version=version.strip())
        write_json(directory / "result.json", result)
        return pin, jar, java
    except (EvidenceError, InstallError, OSError, ValueError, KeyError, TypeError,
            subprocess.SubprocessError) as error:
        result["reason"] = str(error)
        write_json(directory / "result.json", result)
        print(f"Apalache preflight failed: {error} — {directory}", file=sys.stderr)
        return None


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("selection", choices=(*INVARIANTS, "controls", "all"))
    parser.add_argument("--instance", choices=tuple(INSTANCES), help="limit one invariant to this instance")
    parser.add_argument("--steps", type=int, help="override the bounded safety check depth")
    parser.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT, help="per-solver wall timeout (seconds)")
    parser.add_argument("--work", type=Path, default=ROOT / "build/evidence/solver")
    args = parser.parse_args(argv)
    if (args.instance is not None or args.steps is not None) and args.selection not in INVARIANTS:
        parser.error("--instance and --steps apply only to one invariant")
    if (args.steps is not None and not 0 <= args.steps <= 100) or args.timeout <= 0:
        parser.error("steps must be 0..100; timeout must be positive")
    evidence = args.work.resolve()
    evidence.mkdir(parents=True, exist_ok=True)
    env = clean_env()
    checked = preflight(evidence, env)
    if checked is None:
        return 2
    pin, jar, java = checked
    results = [run_case(c, pin, jar, java, evidence, args.timeout, env)
               for c in cases_for(args.selection, args.instance, args.steps)]
    return 2 if any(r["status"] == INFRA for r in results) else int(not all(r["expectation_met"] for r in results))


if __name__ == "__main__":
    sys.exit(main())
