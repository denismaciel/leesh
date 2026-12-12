"""Inspect typed record transitions without executing the source module."""

from __future__ import annotations

import ast
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Outcome:
    line: int
    when: tuple[str, ...]
    result: str
    updates: tuple[tuple[str, str], ...] | None
    unchanged: tuple[str, ...] | None


@dataclass(frozen=True)
class Transition:
    name: str
    line: int
    state: str
    outcomes: tuple[Outcome, ...]
    incomplete: bool


def _types(node: ast.expr) -> tuple[str, ...]:
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.BitOr):
        return _types(node.left) + _types(node.right)
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return _types(ast.parse(node.value, mode="eval").body)
    return (ast.unparse(node),)


def _paths(
    fn: ast.FunctionDef, state: str, fields: tuple[str, ...], replacements: set[str]
) -> tuple[tuple[Outcome, ...], bool]:
    """Collect path conditions only for direct guard/return trees."""
    todo: list[tuple[list[ast.stmt], tuple[str, ...]]] = [(fn.body, ())]
    paths: list[Outcome] = []
    incomplete = False
    while todo:
        if len(todo) + len(paths) > 256:
            return tuple(paths), True
        body, conditions = todo.pop()
        if not body:
            incomplete = True
            continue
        stmt, rest = body[0], body[1:]
        if isinstance(stmt, ast.If):
            guard = ast.unparse(stmt.test)
            todo.append((stmt.orelse + rest, (*conditions, f"not ({guard})")))
            todo.append((stmt.body + rest, (*conditions, guard)))
        elif isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant):
            todo.append((rest, conditions))
        elif isinstance(stmt, ast.Return) and stmt.value is not None:
            value = stmt.value
            updates: dict[str, str] | None = None
            if isinstance(value, ast.Name) and value.id == state:
                updates = {}
            elif (
                isinstance(value, ast.Call)
                and ast.unparse(value.func) in replacements
                and len(value.args) == 1
                and isinstance(value.args[0], ast.Name)
                and value.args[0].id == state
                and all(k.arg in fields for k in value.keywords)
            ):
                updates = {k.arg: ast.unparse(k.value) for k in value.keywords if k.arg}
            paths.append(
                Outcome(
                    stmt.lineno,
                    conditions,
                    ast.unparse(value),
                    tuple(updates.items()) if updates is not None else None,
                    tuple(f for f in fields if f not in updates) if updates is not None else None,
                )
            )
        else:
            incomplete = True
    return tuple(paths), incomplete


def discover(path: Path) -> tuple[Transition, ...]:
    """Local, directly annotated record-in / record-out top-level functions."""
    module = ast.parse(path.read_bytes(), str(path))
    records = {}
    replacements = set()
    for node in module.body:
        if isinstance(node, ast.ClassDef):
            records[node.name] = tuple(
                f.target.id
                for f in node.body
                if isinstance(f, ast.AnnAssign) and isinstance(f.target, ast.Name)
            )
        elif isinstance(node, ast.ImportFrom) and node.module == "dataclasses":
            replacements.update(a.asname or a.name for a in node.names if a.name == "replace")
        elif isinstance(node, ast.Import):
            replacements.update(
                f"{a.asname or a.name}.replace" for a in node.names if a.name == "dataclasses"
            )
    result = []
    for fn in module.body:
        if not isinstance(fn, ast.FunctionDef) or fn.returns is None:
            continue
        params = fn.args.posonlyargs + fn.args.args
        if not params or not params[0].annotation:
            continue
        (name, *others) = _types(params[0].annotation)
        if others or name not in records or name not in _types(fn.returns):
            continue
        paths, incomplete = _paths(fn, params[0].arg, records[name], replacements)
        result.append(Transition(fn.name, fn.lineno, name, paths, incomplete))
    return tuple(result)
