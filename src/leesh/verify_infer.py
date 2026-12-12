"""Inspect typed record transitions without executing the source module."""

from __future__ import annotations

import ast
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Outcome:
    line: int
    when: tuple[str, ...]
    bindings: tuple[tuple[str, str], ...]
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
    preserves: tuple[str, ...]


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
    type Bindings = tuple[tuple[str, str], ...]
    todo: list[tuple[list[ast.stmt], tuple[str, ...], Bindings]] = [(fn.body, (), ())]
    paths: list[Outcome] = []
    incomplete = False
    while todo:
        if len(todo) + len(paths) > 256:
            return tuple(paths), True
        body, conditions, bindings = todo.pop()
        if not body:
            incomplete = True
            continue
        stmt, rest = body[0], body[1:]
        if isinstance(stmt, ast.If):
            guard = ast.unparse(stmt.test)
            todo.append((stmt.orelse + rest, (*conditions, f"not ({guard})"), bindings))
            todo.append((stmt.body + rest, (*conditions, guard), bindings))
        elif isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant):
            todo.append((rest, conditions, bindings))
        elif (
            isinstance(stmt, ast.Assign)
            and len(stmt.targets) == 1
            and isinstance(stmt.targets[0], ast.Name)
            and stmt.targets[0].id != state
            and stmt.targets[0].id not in replacements
        ):
            binding = (stmt.targets[0].id, ast.unparse(stmt.value))
            todo.append((rest, conditions, (*bindings, binding)))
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
                    bindings,
                    ast.unparse(value),
                    tuple(updates.items()) if updates is not None else None,
                    tuple(f for f in fields if f not in updates) if updates is not None else None,
                )
            )
        else:
            incomplete = True
    return tuple(paths), incomplete


def _records(module: ast.Module) -> dict[str, tuple[str, ...]]:
    return {
        node.name: tuple(
            f.target.id
            for f in node.body
            if isinstance(f, ast.AnnAssign) and isinstance(f.target, ast.Name)
        )
        for node in module.body
        if isinstance(node, ast.ClassDef)
    }


def discover(path: Path) -> tuple[Transition, ...]:
    """Inspect direct record annotations, resolving simple imports from the same source tree."""
    module = ast.parse(path.read_bytes(), str(path))
    records = _records(module)
    replacements = set()
    imports = {}
    root = next((p for p in path.resolve().parents if p.name == "src"), path.parent)
    for node in module.body:
        if isinstance(node, ast.ImportFrom) and node.module and not node.level:
            if node.module == "dataclasses":
                replacements.update(a.asname or a.name for a in node.names if a.name == "replace")
            else:
                for alias in node.names:
                    imports[alias.asname or alias.name] = (node.module, alias.name)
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
        if others or name not in _types(fn.returns):
            continue
        if name not in records and name in imports:
            mod, original = imports[name]
            target = root.joinpath(*mod.split(".")).with_suffix(".py")
            if target.is_file() and target.resolve().is_relative_to(root.resolve()):
                found = _records(ast.parse(target.read_bytes(), str(target)))
                if original in found:
                    records[name] = found[original]
        if name not in records:
            continue
        paths, incomplete = _paths(fn, params[0].arg, records[name], replacements)
        preserved = tuple(
            field
            for field in records[name]
            if not incomplete
            and paths
            and all(p.unchanged is not None and field in p.unchanged for p in paths)
        )
        result.append(Transition(fn.name, fn.lineno, name, paths, incomplete, preserved))
    return tuple(result)
