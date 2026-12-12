"""Prove branch redundancy in a small pure int/bool Python subset without executing it.

Only small top-level functions whose parameters (positional or keyword-only, no defaults)
are `int`/`bool`, whose result is `int`/`bool` or a string literal in every `return`, and
whose body uses assignments, `if`, `return` and side-effect-free arithmetic/boolean
expressions are analysed. String results are encoded injectively as ints in the isolated
copies; witnesses show the original labels. Everything else is reported as `unknown`.
Proof obligations are copied into an isolated harness module and discharged by
`leesh verify check --auto --forbid-all-axioms`.
The analysed module is parsed, never imported or executed, and never modified.

Every proof is cross-checked with a bounded concrete search on an interpreter for the
subset; a contradiction downgrades the verdict to `unknown`. `significant` requires a
concrete input on which removing each arm changes the result.
"""

from __future__ import annotations

import ast
import copy
import itertools
import json
import subprocess
import tempfile
import tokenize
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from pathlib import Path

from leesh.pytest_verify import _DAFNY_RESERVED_WORDS

__all__ = ["analyze"]

_PREFIX = "leesh_cx_"
_CANARY = f"{_PREFIX}canary"
_TYPES = frozenset({"int", "bool"})
_REFLECTIVE = frozenset(
    {
        "__builtins__",
        "__import__",
        "builtins",
        "compile",
        "eval",
        "exec",
        "globals",
        "importlib",
        "locals",
        "vars",
    }
)
_SEARCH_LIMIT = 4096
_ARMS = ("then", "else")
# Bounds checked before any cloning so harness size, recursion and search cost stay small.
_MAX_NODES = 400
_MAX_DEPTH = 48
_MAX_BRANCHES = 24
_MAX_VALUES = 48
# Literals must fit the translator's integer literal; witnesses stop at this many bits.
_LITERAL = 2**63
_WITNESS_BITS = 256

Key = tuple[int, int]
Value = int | bool


class _Unsupported(Exception):
    """The function lies outside the proven-safe subset."""


class _TooLarge(Exception):
    """A concrete evaluation exceeded the witness size bound; it yields no evidence."""


@dataclass
class _Branch:
    key: Key
    line: int
    has_else: bool
    variants: dict[str, ast.FunctionDef | None]
    seen: set[bool] = field(default_factory=set)
    witness: dict[str, str] = field(default_factory=dict)


@dataclass
class _Subject:
    index: int
    name: str
    fn: ast.FunctionDef
    params: list[tuple[str, str]]
    ret: str
    branches: list[_Branch]
    labels: list[str] | None = None

    def show(self, value: Value) -> str:
        if self.labels is not None and type(value) is int:
            return repr(self.labels[value])
        return repr(value)


def _key(node: ast.stmt) -> Key:
    return (node.lineno, node.col_offset)


def _body(fn: ast.FunctionDef) -> list[ast.stmt]:
    body = fn.body
    if (
        body
        and isinstance(body[0], ast.Expr)
        and isinstance(body[0].value, ast.Constant)
        and isinstance(body[0].value.value, str)
    ):
        return body[1:]
    return body


def _ifs(fn: ast.FunctionDef | ast.AsyncFunctionDef) -> list[ast.If]:
    return sorted((n for n in ast.walk(fn) if isinstance(n, ast.If)), key=_key)


# ---------------------------------------------------------------------------
# Subset validation
# ---------------------------------------------------------------------------


def _module_problem(tree: ast.Module) -> str | None:
    """Conservatively reject modules that could change what `int`/`bool` mean."""
    for node in ast.walk(tree):
        names: list[str] = []
        if isinstance(node, ast.Name):
            if node.id in _REFLECTIVE:
                return f"module uses {node.id}"
            if not isinstance(node.ctx, ast.Load):
                names.append(node.id)
        elif isinstance(node, ast.alias):
            if node.name == "*":
                return "star import may shadow int or bool"
            if node.name.split(".")[0] in _REFLECTIVE:
                return f"module imports {node.name}"
            names.append(node.asname or node.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and (node.module or "").split(".")[0] in _REFLECTIVE:
            return f"module imports from {node.module}"
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) or (
            isinstance(node, (ast.ExceptHandler, ast.MatchAs, ast.MatchStar)) and node.name
        ):
            if node.name is not None:
                names.append(node.name)
        elif isinstance(node, ast.MatchMapping) and node.rest:
            names.append(node.rest)
        elif isinstance(node, (ast.Global, ast.Nonlocal)):
            names.extend(node.names)
        elif isinstance(node, ast.Attribute) and node.attr == "modules":
            return "module reaches into sys.modules"
        if shadowed := _TYPES.intersection(names):
            return f"module may rebind {sorted(shadowed)[0]}"
    return None


def _contract_problem(lines: list[str], fn: ast.FunctionDef) -> str | None:
    """Contracts are not modelled yet, so a witness could violate a precondition."""
    above: list[str] = []
    idx = fn.lineno - 2
    while idx >= 0 and lines[idx].strip().startswith("#"):
        above.append(lines[idx])
        idx -= 1
    end = fn.end_lineno or fn.lineno
    if any("#@" in raw or "# @" in raw for raw in [*above, *lines[fn.lineno - 1 : end]]):
        return "#@ contracts are not modelled by complexity analysis"
    return None


def _ident(name: str) -> None:
    if (
        name in _TYPES
        or name.startswith(("_", _PREFIX))
        or name in _DAFNY_RESERVED_WORDS
        or name in ("True", "False", "None")
    ):
        raise _Unsupported(f"identifier {name!r} is reserved or may shadow")


def _annotation(node: ast.expr | None) -> str:
    if isinstance(node, ast.Name) and node.id in _TYPES:
        return node.id
    raise _Unsupported("parameters and result must be annotated int or bool")


def _type(node: ast.expr, env: dict[str, str], assigned: set[str]) -> str:
    if isinstance(node, ast.Constant):
        if type(node.value) is bool:
            return "bool"
        if type(node.value) is int and -_LITERAL <= node.value < _LITERAL:
            return "int"
    elif isinstance(node, ast.Name):
        if node.id not in assigned:
            raise _Unsupported(f"{node.id} may be unbound or global")
        return env[node.id]
    elif isinstance(node, ast.UnaryOp):
        operand = _type(node.operand, env, assigned)
        if isinstance(node.op, ast.Not) and operand == "bool":
            return "bool"
        if isinstance(node.op, (ast.USub, ast.UAdd)) and operand == "int":
            return "int"
    elif isinstance(node, ast.BinOp):
        if (
            isinstance(node.op, (ast.Add, ast.Sub, ast.Mult))
            and _type(node.left, env, assigned) == "int"
            and _type(node.right, env, assigned) == "int"
        ):
            return "int"
    elif isinstance(node, ast.BoolOp):
        if all(_type(v, env, assigned) == "bool" for v in node.values):
            return "bool"
    elif isinstance(node, ast.Compare) and len(node.ops) == 1:
        left = _type(node.left, env, assigned)
        right = _type(node.comparators[0], env, assigned)
        op = node.ops[0]
        if left == right and isinstance(op, (ast.Eq, ast.NotEq)):
            return "bool"
        if left == right == "int" and isinstance(op, (ast.Lt, ast.LtE, ast.Gt, ast.GtE)):
            return "bool"
    elif isinstance(node, ast.IfExp) and _type(node.test, env, assigned) == "bool":
        body = _type(node.body, env, assigned)
        if body == _type(node.orelse, env, assigned):
            return body
    raise _Unsupported(f"unsupported expression {ast.unparse(node)!r}")


def _bind(name: str, kind: str, env: dict[str, str]) -> None:
    _ident(name)
    if env.setdefault(name, kind) != kind:
        raise _Unsupported(f"{name} changes type")


def _block(
    stmts: list[ast.stmt], env: dict[str, str], assigned: set[str], ret: str
) -> tuple[set[str], bool]:
    """Return names definitely assigned on fall-through and whether every path returns."""
    done = False
    for stmt in stmts:
        if done:
            raise _Unsupported(f"unreachable statement at line {stmt.lineno}")
        if isinstance(stmt, ast.Return):
            if stmt.value is None or _type(stmt.value, env, assigned) != ret:
                raise _Unsupported(f"return at line {stmt.lineno} must yield {ret}")
            done = True
        elif isinstance(stmt, ast.Assign):
            if len(stmt.targets) != 1 or not isinstance(stmt.targets[0], ast.Name):
                raise _Unsupported("only single-name assignment is supported")
            _bind(stmt.targets[0].id, _type(stmt.value, env, assigned), env)
            assigned = assigned | {stmt.targets[0].id}
        elif isinstance(stmt, ast.AnnAssign):
            if not isinstance(stmt.target, ast.Name) or stmt.value is None:
                raise _Unsupported("annotated assignment needs a name and a value")
            kind = _annotation(stmt.annotation)
            if _type(stmt.value, env, assigned) != kind:
                raise _Unsupported(f"{stmt.target.id} value does not match annotation")
            _bind(stmt.target.id, kind, env)
            assigned = assigned | {stmt.target.id}
        elif isinstance(stmt, ast.AugAssign):
            target = stmt.target
            if (
                not isinstance(target, ast.Name)
                or not isinstance(stmt.op, (ast.Add, ast.Sub, ast.Mult))
                or target.id not in assigned
                or env[target.id] != "int"
                or _type(stmt.value, env, assigned) != "int"
            ):
                raise _Unsupported("only int += -= *= on assigned names are supported")
        elif isinstance(stmt, ast.If):
            if _type(stmt.test, env, assigned) != "bool":
                raise _Unsupported(f"condition at line {stmt.lineno} must be bool")
            then_names, then_done = _block(stmt.body, env, set(assigned), ret)
            else_names, else_done = _block(stmt.orelse, env, set(assigned), ret)
            if then_done and else_done:
                done = True
            elif then_done:
                assigned = else_names
            elif else_done:
                assigned = then_names
            else:
                assigned = then_names & else_names
        elif not isinstance(stmt, ast.Pass):
            kind = type(stmt).__name__
            raise _Unsupported(f"unsupported statement {kind} at line {stmt.lineno}")
    return assigned, done


def _validate(fn: ast.FunctionDef) -> tuple[list[tuple[str, str]], str]:
    if fn.decorator_list:
        raise _Unsupported("decorated functions are not analysed")
    if getattr(fn, "type_params", None):
        raise _Unsupported("generic functions are not analysed")
    args = fn.args
    if args.posonlyargs or args.kwonlyargs or args.vararg or args.kwarg or args.defaults:
        raise _Unsupported("only plain positional parameters without defaults are supported")
    params = [(a.arg, _annotation(a.annotation)) for a in args.args]
    ret = _annotation(fn.returns)
    env: dict[str, str] = {}
    for name, kind in params:
        _bind(name, kind, env)
    if len(env) != len(params):
        raise _Unsupported("duplicate parameter")
    body = _body(fn)
    if not body:
        raise _Unsupported("empty function")
    _, done = _block(body, env, set(env), ret)
    if not done:
        raise _Unsupported("not every path returns a value")
    return params, ret


# ---------------------------------------------------------------------------
# Variants and harness
# ---------------------------------------------------------------------------


def _terminates(stmts: list[ast.stmt]) -> bool:
    if not stmts:
        return False
    last = stmts[-1]
    if isinstance(last, ast.Return):
        return True
    return isinstance(last, ast.If) and _terminates(last.body) and _terminates(last.orelse)


def _splice(
    stmts: list[ast.stmt], key: Key, make: Callable[[ast.If], list[ast.stmt]]
) -> list[ast.stmt]:
    out: list[ast.stmt] = []
    for stmt in stmts:
        if isinstance(stmt, ast.If):
            if _key(stmt) == key:
                out.extend(make(stmt))
                if _terminates(out):
                    break  # code after an unconditional arm is dead in the variant
                continue
            stmt.body = _splice(stmt.body, key, make) or [ast.Pass()]
            stmt.orelse = _splice(stmt.orelse, key, make)
        out.append(stmt)
    return out


def _derive(
    fn: ast.FunctionDef, name: str, key: Key, make: Callable[[ast.If], list[ast.stmt]]
) -> ast.FunctionDef:
    new = copy.deepcopy(fn)
    new.name = name
    new.decorator_list = []
    new.body = _splice(_body(new), key, make) or [ast.Pass()]
    return ast.fix_missing_locations(new)


def _variant(fn: ast.FunctionDef, name: str, key: Key, remove: str) -> ast.FunctionDef | None:
    if remove == "then":
        new = _derive(fn, name, key, lambda s: list(s.orelse))
    else:
        new = _derive(fn, name, key, lambda s: list(s.body))
    try:
        _validate(new)
    except _Unsupported:
        return None
    return new


def _reach(fn: ast.FunctionDef, name: str, key: Key, negate: bool) -> ast.FunctionDef:
    """Assert the guard's value right before it, so all earlier guards are assumptions."""

    def make(stmt: ast.If) -> list[ast.stmt]:
        test = copy.deepcopy(stmt.test)
        claim = ast.UnaryOp(op=ast.Not(), operand=test) if negate else test
        return [ast.Assert(test=claim, msg=None), stmt]

    new = _derive(fn, name, key, make)
    new.returns = ast.Name(id="bool", ctx=ast.Load())
    for node in ast.walk(new):
        if isinstance(node, ast.Return):
            node.value = ast.Constant(True)
    return ast.fix_missing_locations(new)


def _name(subject: _Subject, branch: int | None = None, kind: str = "") -> str:
    base = f"{_PREFIX}{subject.index}"
    return base + ("_f" if branch is None else f"_{branch}_{kind}")


def _harness(subjects: list[_Subject]) -> tuple[str, list[str]]:
    defs: list[str] = [
        f"def {_CANARY}({_PREFIX}p: bool) -> bool:\n    assert {_PREFIX}p\n    return True\n"
    ]
    targets: list[str] = []
    for subject in subjects:
        orig = _name(subject)
        defs.append(ast.unparse(subject.fn))
        signature = ", ".join(f"{p}: {t}" for p, t in subject.params)
        call = ", ".join(p for p, _ in subject.params)
        for k, branch in enumerate(subject.branches):
            for kind, negate in (("dead", True), ("implied", False)):
                target = _name(subject, k, kind)
                defs.append(ast.unparse(_reach(subject.fn, target, branch.key, negate)))
                targets.append(target)
            for remove, variant in branch.variants.items():
                if variant is None:
                    continue
                target = _name(subject, k, remove)
                defs.append(ast.unparse(variant))
                defs.append(
                    f"def {target}({signature}) -> bool:\n"
                    f"    assert {orig}({call}) == {variant.name}({call})\n"
                    "    return True\n"
                )
                targets.append(target)
    return "\n\n".join(defs) + "\n", targets


def _prove(binary: Path, source: str, targets: list[str], timeout: int) -> dict[str, bool] | str:
    if not binary.is_file():
        return f"verifier binary not found: {binary}"
    names = [_CANARY, *targets]
    with tempfile.TemporaryDirectory(prefix="leesh-complexity-") as work:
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
        try:
            proc = subprocess.run(
                command, cwd=root, text=True, capture_output=True, check=False, timeout=timeout
            )
        except subprocess.TimeoutExpired:
            return f"verifier timed out after {timeout}s"
        except OSError as error:
            return f"cannot launch verifier: {error}"
        if not report.exists():
            return (proc.stdout + proc.stderr).strip()[-500:] or "verifier wrote no report"
        try:
            rows = json.loads(report.read_text(encoding="utf-8"))["targets"]
            status = {r["target"]: (r["status"], r["verified"]) for r in rows}
        except (ValueError, KeyError, TypeError) as error:
            return f"unreadable verifier report: {error}"
    if set(status) != {f"machine.py::{n}" for n in names}:
        return "verifier did not report every requested target"
    if status[f"machine.py::{_CANARY}"] != ("failed", False):
        return "verifier accepted or skipped a false canary assertion; proofs may be vacuous"
    return {n: status[f"machine.py::{n}"] == ("passed", True) for n in targets}


# ---------------------------------------------------------------------------
# Concrete interpreter for the validated subset (never runs the analysed module)
# ---------------------------------------------------------------------------


def _arith(op: ast.operator, left: int, right: int) -> int:
    # Checked before multiplying, so repeated squaring cannot allocate huge integers.
    if max(left.bit_length(), right.bit_length()) > _WITNESS_BITS or (
        isinstance(op, ast.Mult) and left.bit_length() + right.bit_length() > _WITNESS_BITS
    ):
        raise _TooLarge
    if isinstance(op, ast.Add):
        return left + right
    if isinstance(op, ast.Sub):
        return left - right
    return left * right


def _eval(node: ast.expr, env: dict[str, Value]) -> Value:
    if isinstance(node, ast.Constant):
        if isinstance(node.value, int):
            return node.value
        raise _Unsupported(f"unsupported constant {node.value!r}")
    if isinstance(node, ast.Name):
        return env[node.id]
    if isinstance(node, ast.UnaryOp):
        value = _eval(node.operand, env)
        if isinstance(node.op, ast.Not):
            return not value
        return -value if isinstance(node.op, ast.USub) else value
    if isinstance(node, ast.BinOp):
        return _arith(node.op, int(_eval(node.left, env)), int(_eval(node.right, env)))
    if isinstance(node, ast.BoolOp):
        if isinstance(node.op, ast.And):
            return all(_eval(v, env) for v in node.values)
        return any(_eval(v, env) for v in node.values)
    if isinstance(node, ast.IfExp):
        return _eval(node.body if _eval(node.test, env) else node.orelse, env)
    if isinstance(node, ast.Compare):
        left, right, op = _eval(node.left, env), _eval(node.comparators[0], env), node.ops[0]
        if isinstance(op, ast.Eq):
            return left == right
        if isinstance(op, ast.NotEq):
            return left != right
        if isinstance(op, ast.Lt):
            return left < right
        if isinstance(op, ast.LtE):
            return left <= right
        if isinstance(op, ast.Gt):
            return left > right
        return left >= right
    raise _Unsupported(f"unsupported expression {ast.unparse(node)!r}")


def _exec(
    stmts: list[ast.stmt], env: dict[str, Value], seen: dict[Key, set[bool]] | None
) -> tuple[bool, Value | None]:
    for stmt in stmts:
        if isinstance(stmt, ast.Return) and stmt.value is not None:
            return True, _eval(stmt.value, env)
        if isinstance(stmt, ast.If):
            test = bool(_eval(stmt.test, env))
            if seen is not None:
                seen.setdefault(_key(stmt), set()).add(test)
            done, value = _exec(stmt.body if test else stmt.orelse, env, seen)
            if done:
                return True, value
        elif isinstance(stmt, ast.Assign) and isinstance(stmt.targets[0], ast.Name):
            env[stmt.targets[0].id] = _eval(stmt.value, env)
        elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
            env[stmt.target.id] = _eval(stmt.value, env) if stmt.value else 0
        elif isinstance(stmt, ast.AugAssign) and isinstance(stmt.target, ast.Name):
            name = stmt.target.id
            env[name] = _arith(stmt.op, int(env[name]), int(_eval(stmt.value, env)))
    return False, None


def _call(
    fn: ast.FunctionDef,
    params: list[tuple[str, str]],
    args: tuple[Value, ...],
    seen: dict[Key, set[bool]] | None = None,
) -> Value:
    done, value = _exec(_body(fn), dict(zip((p for p, _ in params), args, strict=True)), seen)
    if not done or value is None:
        raise _Unsupported("validated function fell through")
    return value


def _candidates(domains: list[list[Value]]) -> Iterator[tuple[Value, ...]]:
    """Vary one dimension, then pairs, then everything, so no parameter is starved."""
    base = tuple(domain[0] for domain in domains)
    yield base
    for i, domain in enumerate(domains):
        for value in domain:
            yield (*base[:i], value, *base[i + 1 :])
    for i, j in itertools.combinations(range(len(domains)), 2):
        for left, right in itertools.product(domains[i], domains[j]):
            args = list(base)
            args[i], args[j] = left, right
            yield tuple(args)
    yield from itertools.product(*domains)


def _inputs(subject: _Subject) -> Iterator[tuple[Value, ...]]:
    consts = {
        n.value
        for n in ast.walk(subject.fn)
        if isinstance(n, ast.Constant) and type(n.value) is int
    }
    near = [c + d for c in sorted(consts, key=lambda v: (abs(v), v)) for d in (0, 1, -1)]
    int_values: list[Value] = list(dict.fromkeys([0, 1, -1, 2, -2, *near]))[:_MAX_VALUES]
    domains: list[list[Value]] = [
        [False, True] if t == "bool" else int_values for _, t in subject.params
    ]
    emitted: set[tuple[Value, ...]] = set()
    for args in _candidates(domains):
        if args not in emitted:
            emitted.add(args)
            yield args
            if len(emitted) >= _SEARCH_LIMIT:
                return


def _search(subject: _Subject) -> None:
    for args in _inputs(subject):
        seen: dict[Key, set[bool]] = {}
        try:
            base = _call(subject.fn, subject.params, args, seen)
        except _TooLarge:
            continue  # no evidence from inputs whose evaluation exceeds the size bound
        shown = ", ".join(f"{p}={v!r}" for (p, _), v in zip(subject.params, args, strict=True))
        for branch in subject.branches:
            branch.seen |= seen.get(branch.key, set())
            for remove, variant in branch.variants.items():
                if variant is None or remove in branch.witness:
                    continue
                try:
                    other = _call(variant, subject.params, args)
                except _TooLarge:
                    continue
                if other != base or type(other) is not type(base):
                    branch.witness[remove] = (
                        f"({shown}) gives {subject.show(base)}, variant gives {subject.show(other)}"
                    )


# ---------------------------------------------------------------------------
# Verdicts
# ---------------------------------------------------------------------------


def _row(
    line: int, function: str, status: str, reason: str, remove: str | None = None
) -> dict[str, object]:
    return {
        "line": line,
        "function": function,
        "status": status,
        "reason": reason,
        "remove": remove,
    }


def _verdict(subject: _Subject, k: int, proved: dict[str, bool]) -> dict[str, object]:
    branch = subject.branches[k]
    fn, line = subject.name, branch.line

    def ok(kind: str) -> bool:
        return proved.get(_name(subject, k, kind), False)

    def clash(evidence: str) -> dict[str, object]:
        return _row(line, fn, "unknown", f"proof contradicted by concrete input {evidence}")

    if ok("dead"):
        if True in branch.seen:
            return clash("reaching the guard with a true condition")
        return _row(line, fn, "unreachable", "condition is false on every path reaching it", "then")
    if ok("implied"):
        if False in branch.seen:
            return clash("reaching the guard with a false condition")
        reason = "condition is implied by prior guards on every path reaching it"
        return _row(line, fn, "implied", reason, "else" if branch.has_else else None)
    for remove in _ARMS:
        if ok(remove):
            if remove in branch.witness:
                return clash(branch.witness[remove])
            if remove == "then" or branch.has_else:
                reason = f"removing the {remove}-arm preserves results"
                return _row(line, fn, "equivalent", reason, remove)
            reason = "running the then-arm unconditionally preserves results"
            return _row(line, fn, "equivalent", reason, None)
    if all(arm in branch.witness for arm in _ARMS):
        drop = "removing the else-arm" if branch.has_else else "dropping the guard"
        reason = (
            f"removing the then-arm: {branch.witness['then']}; {drop}: {branch.witness['else']}"
        )
        return _row(line, fn, "significant", reason)
    return _row(line, fn, "unknown", "not proved and no behavioral witness in bounded search")


def _bounds(fn: ast.FunctionDef) -> None:
    """Reject large or deep functions before any recursion, cloning or harness generation."""
    nodes = 0
    stack: list[tuple[ast.AST, int]] = [(fn, 0)]
    while stack:
        node, depth = stack.pop()
        nodes += 1
        if nodes > _MAX_NODES or depth > _MAX_DEPTH:
            raise _Unsupported(f"function exceeds {_MAX_NODES} AST nodes or depth {_MAX_DEPTH}")
        stack.extend((child, depth + 1) for child in ast.iter_child_nodes(node))
    if len(_ifs(fn)) > _MAX_BRANCHES:
        raise _Unsupported(f"function has more than {_MAX_BRANCHES} branches")


def _encode(fn: ast.FunctionDef) -> list[str] | None:
    """Map string-literal results injectively to ints on the copy; labels are not inferred."""
    if fn.returns is None or (isinstance(fn.returns, ast.Name) and fn.returns.id in _TYPES):
        return None
    labels: list[str] = []
    returns = sorted((n for n in ast.walk(fn) if isinstance(n, ast.Return)), key=_key)
    for node in returns:
        value = node.value
        if not (isinstance(value, ast.Constant) and isinstance(value.value, str)):
            raise _Unsupported("results other than int/bool must be string literals")
        if value.value not in labels:
            labels.append(value.value)
        node.value = ast.copy_location(ast.Constant(labels.index(value.value)), value)
    if not labels:
        raise _Unsupported("no string-literal results")
    fn.returns = ast.Name(id="int", ctx=ast.Load())
    return labels


def _subject(index: int, fn: ast.FunctionDef, lines: list[str], problem: str | None) -> _Subject:
    if problem:
        raise _Unsupported(problem)
    _bounds(fn)
    if contract := _contract_problem(lines, fn):
        raise _Unsupported(contract)
    base = copy.deepcopy(fn)
    base.body = _body(base)
    base.name = f"{_PREFIX}{index}_f"
    args = base.args
    if any(default is not None for default in args.kw_defaults):
        raise _Unsupported("keyword-only parameters with defaults are not analysed")
    # Isolated copies only: keyword-only inputs become positional for uniform harness calls.
    args.args = [*args.args, *args.kwonlyargs]
    args.kwonlyargs, args.kw_defaults = [], []
    labels = _encode(base)
    params, ret = _validate(base)
    subject = _Subject(index, fn.name, base, params, ret, [], labels)
    for k, node in enumerate(_ifs(base)):
        key = _key(node)
        variants = {
            remove: _variant(base, _name(subject, k, f"{remove}_v"), key, remove)
            for remove in _ARMS
        }
        subject.branches.append(_Branch(key, node.lineno, bool(node.orelse), variants))
    return subject


def analyze(path: Path, binary: Path, *, timeout: int = 30) -> list[dict[str, object]]:
    """Classify each `if` in supported top-level functions of `path`; never executes `path`."""
    with tokenize.open(path) as stream:
        source = stream.read()
    tree = ast.parse(source, filename=str(path))
    lines = source.splitlines()
    problem = _module_problem(tree)
    rows: list[dict[str, object]] = []
    subjects: list[_Subject] = []
    for stmt in tree.body:
        if not isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)) or not _ifs(stmt):
            continue
        try:
            if isinstance(stmt, ast.AsyncFunctionDef):
                raise _Unsupported("async functions are not analysed")
            subjects.append(_subject(len(subjects), stmt, lines, problem))
        except _Unsupported as error:
            rows.extend(
                _row(n.lineno, stmt.name, "unknown", f"unsupported: {error}") for n in _ifs(stmt)
            )
    for subject in subjects:
        # One run per function: a slow or failing function cannot sink the others.
        source_text, targets = _harness([subject])
        proved = _prove(binary, source_text, targets, timeout)
        if isinstance(proved, str):
            rows.extend(
                _row(b.line, subject.name, "unknown", f"proof tool failure: {proved}")
                for b in subject.branches
            )
            continue
        _search(subject)
        rows.extend(_verdict(subject, k, proved) for k in range(len(subject.branches)))
    return sorted(rows, key=lambda r: (str(r["line"]).zfill(12), str(r["function"])))
