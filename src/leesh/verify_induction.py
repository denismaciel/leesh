"""Generate Python assertions for the base case and each transition step."""

from __future__ import annotations

import ast
import json
import subprocess
import tempfile
import tokenize
from pathlib import Path

from leesh.verify_infer import discover


def _harness(path: Path, facts: list[str]) -> tuple[str, list[str]]:
    with tokenize.open(path) as stream:
        source = stream.read()
    tree = ast.parse(source)
    steps = discover(path)
    states = {s.state for s in steps}
    if len(states) != 1:
        raise ValueError("induction requires one local state type with typed transitions")
    state = states.pop()
    functions = {s.name: s for s in tree.body if isinstance(s, ast.FunctionDef)}
    if "invariant" in functions:
        facts = ["invariant(state)", *facts]
    if not facts:
        raise ValueError("define invariant(state) or use --explore to discover candidates")
    if "leesh_induct_" in source:
        raise ValueError("reserved prefix leesh_induct_ in model")
    if len({s.name for s in steps}) != len(steps):
        raise ValueError("ambiguous transition definitions")
    # Keep model imports identical in the isolated proof project. No workspace
    # modules or external implementations can be copied into it implicitly.
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom):
            modules = [node.module if not node.level else None]
        elif isinstance(node, ast.Import):
            modules = [alias.name for alias in node.names]
        else:
            continue
        if not set(modules) <= {"dataclasses", "enum", "typing", "__future__", "leesh_core"}:
            raise ValueError("induction currently requires a self-contained model")
        if "leesh_core" in modules and any(
            (base / "leesh_core.py").exists() or (base / "leesh_core").exists()
            for base in (path.parent, *path.parents)
        ):
            raise ValueError("local leesh_core may shadow the runtime")
    predicate = " and ".join(f"({f})" for f in facts)
    names = ["leesh_induct_initial"]
    code = [
        source,
        f"""
def leesh_induct_valid(state: {state}) -> bool:
    return {predicate}

def leesh_induct_initial() -> bool:
    assert leesh_induct_valid(INITIAL)
    return True
""",
    ]
    for step in steps:
        fn = functions[step.name]
        params = fn.args.posonlyargs + fn.args.args
        if (
            fn.args.vararg
            or fn.args.kwarg
            or fn.args.kwonlyargs
            or any(p.annotation is None for p in params)
        ):
            raise ValueError(f"{fn.name} requires typed positional parameters")
        args = [f"leesh_induct_arg{i}" for i in range(len(params))]
        signature = ", ".join(
            f"{name}: {ast.unparse(p.annotation)}"
            for name, p in zip(args, params, strict=True)
            if p.annotation is not None
        )
        name = f"leesh_induct_step_{step.name}"
        names.append(name)
        # A declared alternative outcome represents a rejected event, hence
        # only successful record returns need a new invariant check.
        check = "assert leesh_induct_valid(leesh_induct_next)"
        if fn.returns and ast.unparse(fn.returns).strip("'\\\"") != state:
            check = f"if isinstance(leesh_induct_next, {state}):\n            {check}"
        code.append(f"""
def {name}({signature}) -> bool:
    if leesh_induct_valid({args[0]}):
        leesh_induct_next = {fn.name}({", ".join(args)})
        {check}
    return True
""")
    return "\n".join(code), names


def induct(path: Path, binary: Path, facts: list[str]) -> int:
    source, names = _harness(path, facts)
    with tempfile.TemporaryDirectory(prefix="leesh-induct-") as work:
        root = Path(work)
        (root / "pyproject.toml").write_text('[project]\nname="machine"\nversion="0.0.0"\n')
        (root / "machine.py").write_text(source, encoding="utf-8")
        report = root / "report.json"
        command = [
            str(binary.resolve()),
            "verify",
            "check",
            "--auto",
            "--forbid-all-axioms",
            "--report",
            str(report),
            "machine.py",
        ]
        for name in names:
            command.extend(["--function", name])
        proc = subprocess.run(command, cwd=root, text=True, capture_output=True, check=False)
        if not report.exists():
            raise ValueError(proc.stdout + proc.stderr or "no induction report")
        rows = json.loads(report.read_text())["targets"]
        if {r["target"] for r in rows} != {f"machine.py::{n}" for n in names}:
            raise ValueError("induction did not check every requested target")
        if proc.returncode or any(r["status"] != "passed" or not r["verified"] for r in rows):
            print(proc.stdout + proc.stderr)
            return 1 if any(r["status"] == "failed" for r in rows) else 2
        print(f"PASS Dafny checked INITIAL and {len(names) - 1} transition(s) by induction")
        return 0
