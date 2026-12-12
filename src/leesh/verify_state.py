"""Compile a trusted, finite Python transition model and check schedules with TLC."""

from __future__ import annotations

import argparse
import dataclasses
import json
import os
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
from collections import deque
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path

from leesh.verify_induction import induct
from leesh.verify_infer import discover
from leesh.verify_model import Action, Cursor, Frame, Model, _key, _require_bool, _snapshot, explore
from leesh.verify_services import service_model


@dataclass
class Table:
    states: list[object]
    rows: list[dict[Action, int]]
    unsafe: set[int]
    count: int


def _compile(model: Model, stride: int, limit: int) -> Table:
    """Explore only legal prefixes. The same application state can have many schedules."""
    initial = (1, (0,) * len(model.actors))
    queue = deque([initial])
    visited = {initial}
    ids = {_key(model.initial): 1}
    states = [model.initial]
    rows: list[dict[Action, int]] = [{}]
    while queue:
        sid, cursor = queue.popleft()
        state = states[sid - 1]
        row = rows[sid - 1]
        for action, next_cursor in model.steps(state, cursor, stride):
            if action not in row:
                result = model.apply(state, action)
                key = _key(result)
                if key not in ids:
                    states.append(result)
                    rows.append({})
                    ids[key] = len(states)
                row[action] = ids[key]
            frame = (row[action], next_cursor)
            if frame not in visited:
                if len(visited) >= limit:
                    raise ValueError(f"--max-states {limit} exceeded, model incomplete")
                visited.add(frame)
                queue.append(frame)
    unsafe = {
        sid
        for sid, state in enumerate(states, 1)
        if not _require_bool(model.invariant(state), "invariant")
    }
    return Table(states, rows, unsafe, len(visited))


def _tuple(values: Iterator[str]) -> str:
    return "<<" + ", ".join(values) + ">>"


def _render(model: Model, table: Table, stride: int, check: bool) -> str:
    # No user-supplied names, strings or source text are interpolated into TLA+.
    rows = ",\n    ".join(
        _tuple(f"<<{a + 1}, {i + 1}, {dest}>>" for (a, i), dest in sorted(row.items()))
        for row in table.rows
    )
    order = (
        " /\\ ".join(
            f"(Delivered({b + 1}) > {j} => Delivered({a + 1}) > {i})"
            for (a, i), (b, j) in model.order
        )
        or "TRUE"
    )
    return rf"""---- MODULE LeeshState ----
EXTENDS Naturals
VARIABLES state, cursor, idempotent
Sizes == {_tuple(str(len(events)) for events in model.events)}
Stride == {stride}
Actions == <<
    {rows}
>>
Delivered(a) == cursor[a] \div Stride
Complete == \A a \in DOMAIN Sizes : Delivered(a) = Sizes[a]
Init == /\ state = 1
        /\ cursor = [a \in DOMAIN Sizes |-> 0]
        /\ idempotent = TRUE
Step(edge) ==
    LET a == edge[1]
        i == edge[2]
        retry == i = Delivered(a)
    IN /\ \/ i = Delivered(a) + 1
          \/ (retry /\ cursor[a] % Stride < Stride - 1)
       /\ state' = edge[3]
       /\ cursor' = [cursor EXCEPT ![a] = IF retry THEN @ + 1 ELSE i * Stride]
       /\ idempotent' = ({"retry => state' = state" if check else "TRUE"})
Next == \/ \E j \in DOMAIN Actions[state] : Step(Actions[state][j])
        \/ (Complete /\ UNCHANGED <<state, cursor, idempotent>>)
Safe == state \notin {{{", ".join(map(str, sorted(table.unsafe)))}}}
Ordered == {order}
Idempotent == idempotent
====
"""


_CONFIG = "INIT Init\nNEXT Next\nINVARIANT Safe Ordered Idempotent\n"


def _tlc(folder: Path, jar: Path | None, timeout: int, expected: int) -> str:
    command = ["java", "-cp", str(jar.resolve()), "tlc2.TLC"] if jar else ["tlc"]
    result = subprocess.run(
        [*command, "-workers", "1", "-config", "LeeshState.cfg", "LeeshState.tla"],
        cwd=folder,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    output = result.stdout + result.stderr
    if result.returncode == 0 and "Model checking completed. No error has been found" in output:
        count = re.search(r"([0-9,]+) distinct states? found", output)
        if not count or int(count[1].replace(",", "")) != expected:
            raise RuntimeError(f"TLC state count disagrees with Python ({expected})")
        return ""
    if not re.search(
        r"Error: (?:Invariant (Safe|Ordered|Idempotent) is violated|Deadlock reached)", output
    ):
        raise RuntimeError(f"TLC failed ({result.returncode})\n{output[-3000:]}")
    return output


def _frames(output: str) -> list[Frame]:
    frames = []
    for block in re.split(r"(?m)^State \d+:", output):
        state = re.search(r"(?m)^/\\ state = (\d+)", block)
        cursor = re.search(r"/\\ cursor = <<([\d,\s]+)>>", block)
        if state and cursor:
            frames.append((int(state[1]), tuple(map(int, cursor[1].split(",")))))
    if not frames:
        raise RuntimeError(f"TLC returned an unreadable trace\n{output[-2000:]}")
    return frames


@dataclass(frozen=True)
class Trace:
    failure: str
    retries: int
    check_idempotency: bool
    cursors: list[list[int]]
    steps: list[dict[str, object]]


def _explain(model: Model, path: list[Cursor], stride: int, check: bool) -> Trace:
    """Re-execute the reported schedule on Python, independently of the generated table."""
    state = model.initial
    cursor = (0,) * len(model.actors)
    if stride < 1 or type(stride) is not int or type(check) is not bool:
        raise ValueError("invalid trace options")
    if any(type(p) is not int or p < 0 for frame in path for p in frame):
        raise ValueError("invalid cursor in trace")
    if not path or path[0] != cursor:
        raise ValueError("invalid initial cursor in trace")
    steps: list[dict[str, object]] = [{"initial": _snapshot(state)}]
    changed = False
    for target in path[1:]:
        action = next((a for a, c in model.steps(state, cursor, stride) if c == target), None)
        if action is None:
            raise ValueError(f"trace contains a disabled or invalid step {target}")
        actor, index = action
        result = model.apply(state, action)
        attempt = target[actor] % stride
        changed = check and attempt > 0 and _key(result) != _key(state)
        steps.append(
            {
                "actor": model.actors[actor],
                "event": _snapshot(model.events[actor][index]),
                "index": index,
                "retry": attempt,
                "state": _snapshot(result),
            }
        )
        state, cursor = result, target
    if not _require_bool(model.invariant(state), "invariant"):
        failure = "Safe"
    elif any(
        cursor[b] // stride > j and cursor[a] // stride <= i for (a, i), (b, j) in model.order
    ):
        failure = "Ordered"
    elif changed:
        failure = "Idempotent"
    elif any(
        p // stride < len(events) for p, events in zip(cursor, model.events, strict=True)
    ) and not any(model.steps(state, cursor, stride)):
        failure = "Deadlock"
    else:
        raise ValueError("counterexample did not reproduce in Python")
    return Trace(failure, stride - 1, check, [list(c) for c in path], steps)


def _report(trace: Trace) -> int:
    print(f"FAIL {trace.failure} (reproduced in Python)")
    for i, step in enumerate(trace.steps):
        print(f"  {i}. {json.dumps(step, ensure_ascii=False)}")
    return 1


def _run(args: argparse.Namespace) -> int:
    path = args.model.resolve()
    if bool(args.storage) != bool(args.service):
        raise ValueError("--service NAME requires --storage register or atomic")
    if args.induct and (args.infer or args.service or args.discover):
        raise ValueError("use --induct alone or with --explore")
    if (args.infer or args.explore or args.induct) and (
        args.replay
        or args.emit_only
        or args.retries is not None
        or args.check_idempotency
        or args.out
    ):
        raise ValueError("scheduler options require a scheduled model")
    if args.infer:
        print(json.dumps({"candidates": [dataclasses.asdict(t) for t in discover(path)]}, indent=2))
        return 0
    if args.induct and args.binary is None:
        raise ValueError("run leesh verify state for native induction")
    if args.induct and not args.explore:
        return induct(path, args.binary, [])
    if not args.allow_exec:
        raise ValueError("pass --allow-exec only for trusted Python models")
    if min(args.max_states, args.timeout) < 1:
        raise ValueError("--max-states and --timeout must be positive")
    sys.path.insert(0, str(path.parent))
    if args.explore:
        result = explore(path, runpy.run_path(str(path)), args.max_states)
        print(json.dumps(result, indent=2))
        if result["status"] != "closed":
            return 1
        return induct(path, args.binary, result["reachable_facts"]) if args.induct else 0
    if args.service:
        if args.retries is not None or args.check_idempotency:
            raise ValueError("service steps cannot be retried individually")
        print(f"Assuming one shared {args.storage} store for {args.service}")
        model = service_model(
            path, args.service, runpy.run_path(str(path)), atomic=args.storage == "atomic"
        )
    else:
        model = Model.load(path, discover=args.discover)
    if args.replay:
        if args.retries is not None or args.check_idempotency:
            raise ValueError("--replay uses the recorded retry and idempotency settings")
        trace = json.loads(args.replay.read_text(encoding="utf-8"))
        if args.service and (trace["retries"] or trace["check_idempotency"]):
            raise ValueError("service traces cannot contain retries")
        replay = _explain(
            model,
            [tuple(c) for c in trace["cursors"]],
            trace["retries"] + 1,
            trace["check_idempotency"],
        )
        if dataclasses.asdict(replay) != trace:
            raise ValueError("replay differs from recorded counterexample")
        return _report(replay)
    check = args.check_idempotency
    retries = args.retries if args.retries is not None else int(check)
    if retries < 0 or (check and retries == 0):
        raise ValueError("use nonnegative --retries and at least one for idempotency")
    stride = retries + 1
    table = _compile(model, stride, args.max_states)
    print(
        f"Compiled {len(table.states)} application states, {table.count} reachable configurations"
    )
    with tempfile.TemporaryDirectory(prefix="leesh-state-") as work:
        folder = Path(work)
        files = {
            "LeeshState.tla": _render(model, table, stride, check),
            "LeeshState.cfg": _CONFIG,
            "states.json": json.dumps(
                {
                    "actors": model.actors,
                    "events": [[_snapshot(e) for e in events] for events in model.events],
                    "states": list(map(_snapshot, table.states)),
                },
                indent=2,
            )
            + "\n",
        }
        for name, text in files.items():
            (folder / name).write_text(text, encoding="utf-8")
        out = args.out or (Path("verify-state") if args.emit_only else None)
        if out:
            out.mkdir(parents=True, exist_ok=True)
            for name in files:
                shutil.copyfile(folder / name, out / name)
        if args.emit_only:
            print(f"Generated {out}/LeeshState.tla (TLC not run)")
            return 0
        output = _tlc(folder, args.tlc_jar, args.timeout, table.count)
        if output:
            frames = _frames(output)
            trace = _explain(model, [cursor for _, cursor in frames], stride, check)
            for (sid, _), step in zip(frames, trace.steps, strict=True):
                if not 1 <= sid <= len(table.states) or _snapshot(
                    table.states[sid - 1]
                ) != step.get("state", step.get("initial")):
                    raise RuntimeError("Python replay diverged from TLC's state trace")
            if out:
                (out / "counterexample.json").write_text(
                    json.dumps(dataclasses.asdict(trace), indent=2) + "\n", encoding="utf-8"
                )
            return _report(trace)
        print(f"PASS TLC checked all bounded schedules (retry limit {retries} per event)")
        return 0


def main(argv: list[str] | None = None, binary: Path | None = None) -> int:
    parser = argparse.ArgumentParser(prog="leesh verify state", description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("--allow-exec", action="store_true", help="execute trusted model code")
    parser.add_argument("--retries", type=int, help="maximum redeliveries of each event")
    parser.add_argument(
        "--check-idempotency", action="store_true", help="reject state-changing retries"
    )
    parser.add_argument("--max-states", type=int, default=10_000)
    parser.add_argument("--timeout", type=int, default=60, help="TLC timeout in seconds")
    parser.add_argument(
        "--out", type=Path, help="save generated model, state map and failure trace"
    )
    parser.add_argument("--tlc-jar", type=Path, default=os.getenv("LEESH_TLC_JAR"))
    source = parser.add_mutually_exclusive_group()
    source.add_argument(
        "--infer", action="store_true", help="inspect transition paths without importing Python"
    )
    source.add_argument(
        "--discover", action="store_true", help="dispatch ACTORS to local typed functions"
    )
    source.add_argument(
        "--explore", action="store_true", help="compute repeatable transition closure"
    )
    source.add_argument("--service", metavar="NAME", help="model a read/update/write coroutine")
    parser.add_argument("--storage", choices=("register", "atomic"))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--emit-only", action="store_true")
    mode.add_argument("--replay", type=Path, help="re-execute a recorded schedule without TLC")
    parser.add_argument(
        "--induct", action="store_true", help="prove invariant preservation using Dafny"
    )
    args = parser.parse_args(argv)
    args.binary = binary
    original = sys.path[:]
    try:
        return _run(args)
    except (Exception, SystemExit) as exc:
        print(f"leesh verify state: {type(exc).__name__}: {exc}", file=sys.stderr)
        return 2
    finally:
        sys.path[:] = original


if __name__ == "__main__":
    raise SystemExit(main())
