"""Model a single-register read, pure update and write without invoking the service.

As with explicit transition models, module setup and the synchronous update
and invariant are trusted Python. They must be deterministic and side-effect free.
"""

from __future__ import annotations

import ast
import inspect
import tokenize
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Any, cast

from leesh.verify_model import Model, _key, _require_bool


@dataclass(frozen=True)
class _Register:
    value: object
    version: int
    pending: tuple[tuple[int, object] | None, ...]
    stale: bool = False


def _assignment(stmt: ast.stmt) -> tuple[str, ast.expr]:
    match stmt:
        case ast.Assign(targets=[ast.Name(id=name)], value=value):
            return name, value
    raise ValueError("service requires simple assignments")


def _awaited(expr: ast.expr, repository: str, method: str) -> list[ast.expr]:
    match expr:
        case ast.Await(
            value=ast.Call(
                func=ast.Attribute(value=ast.Name(id=base), attr=attr), args=args, keywords=[]
            )
        ) if (base, attr) == (repository, method):
            return args
    raise ValueError(f"expected await {repository}.{method}(...) on the same repository")


def _helper(path: Path, name: str, data: dict[str, Any]) -> str:
    with tokenize.open(path) as source:
        tree = ast.parse(source.read(), filename=str(path))
    definitions = [
        f
        for f in tree.body
        if isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef)) and f.name == name
    ]
    match definitions:
        case [ast.AsyncFunctionDef(decorator_list=[], args=params, body=body) as service]:
            pass
        case _:
            raise ValueError("expected one undecorated top-level async service")
    loaded = data.get(name)
    if (
        not inspect.isfunction(loaded)
        or not inspect.iscoroutinefunction(loaded)
        or loaded.__code__.co_firstlineno != service.lineno
        or Path(loaded.__code__.co_filename).resolve() != path.resolve()
    ):
        raise ValueError("service binding does not match the selected source")
    if (
        len(params.args) != 2
        or params.posonlyargs
        or params.kwonlyargs
        or params.vararg
        or params.kwarg
        or params.defaults
    ):
        raise ValueError("expected service(repository, argument) without defaults")
    repository, argument = (p.arg for p in params.args)
    if len(body) not in (2, 3) or not isinstance(body[-1], ast.Expr):
        raise ValueError("expected get, update and save only")
    state, read = _assignment(body[0])
    if _awaited(read, repository, "get"):
        raise ValueError("repository.get must read one shared register without a key")
    saved = _awaited(body[-1].value, repository, "save")
    if len(saved) != 1:
        raise ValueError("repository.save requires one value")
    update = saved[0]
    names = [repository, argument, state]
    if len(body) == 3:
        result, update = _assignment(body[1])
        names.append(result)
        if not isinstance(saved[0], ast.Name) or saved[0].id != result:
            raise ValueError("service must save the update result")
    match update:
        case ast.Call(
            func=ast.Name(id=helper), args=[ast.Name(id=first), ast.Name(id=second)], keywords=[]
        ):
            if (first, second) != (state, argument):
                raise ValueError("update must receive the read value and service argument in order")
        case _:
            raise ValueError("expected a direct call to a synchronous update")
    if (
        len(set(names)) != len(names)
        or helper in names
        or loaded.__globals__.get(helper) is not data.get(helper)
    ):
        raise ValueError("ambiguous service binding")
    return helper


def _callback(data: dict[str, Any], name: str, arity: int) -> Callable[..., object]:
    fn = data.get(name)
    if not inspect.isfunction(fn) or any(
        predicate(value)
        for value in (fn, inspect.unwrap(fn))
        for predicate in (
            inspect.iscoroutinefunction,
            inspect.isgeneratorfunction,
            inspect.isasyncgenfunction,
        )
    ):
        raise ValueError(f"{name} must be a synchronous function")
    try:
        inspect.signature(fn).bind(*([None] * arity))
    except TypeError as exc:
        raise ValueError(f"{name} must accept {arity} positional arguments") from exc
    return fn


def service_model(path: Path, name: str, data: dict[str, Any], *, atomic: bool) -> Model:
    if type(atomic) is not bool:
        raise ValueError("service storage must explicitly select register or atomic")
    helper = _helper(path, name, data)
    update = _callback(data, helper, 2)
    if "ORDER" in data or "enabled" in data:
        raise ValueError("service models do not support ORDER or enabled")
    for key, value in data.items():
        if value is update:
            continue
        if (
            key == "transition"
            and inspect.isfunction(value)
            and value.__module__ == "leesh_core.contracts"
            and value.__name__ == "transition"
        ):
            continue
        if key == "transition" or (
            inspect.isfunction(value) and vars(value).get("__leesh_transition__") is True
        ):
            raise ValueError("service model contains an unrelated transition")
    check = _callback(data, "invariant", 1) if "invariant" in data else None
    actors = data.get("ACTORS")
    if "INITIAL" not in data or type(actors) is not dict or not actors:
        raise ValueError("service model requires INITIAL and nonempty ACTORS")
    initial = data["INITIAL"]
    _key(initial)
    for actor, calls in actors.items():
        if type(actor) is not str or not actor or type(calls) is not tuple or not calls:
            raise ValueError("each actor needs a name and a nonempty tuple of calls")
        if any(type(call) is not tuple or len(call) != 1 for call in calls):
            raise ValueError("each service call must be a one-argument tuple")
        _key(calls)
    names = tuple(actors)

    def valid(value: object) -> bool:
        return check is None or _require_bool(check(value), "invariant")

    if atomic:
        return Model(
            initial,
            names,
            tuple(actors.values()),
            lambda value, _, call: update(value, cast(tuple[object], call)[0]),
            lambda *_: True,
            valid,
            (),
        )

    events = tuple(
        tuple((op, arg) for (arg,) in calls for op in ("get", "save")) for calls in actors.values()
    )

    def step(state: object, actor: str, event: object) -> _Register:
        assert isinstance(state, _Register)
        op, arg = cast(tuple[str, object], event)
        i = names.index(actor)
        pending = list(state.pending)
        if op == "get":
            if pending[i] is not None:
                raise ValueError("overlapping service calls for one actor")
            pending[i] = (state.version, update(state.value, arg))
            return _Register(state.value, state.version, tuple(pending), state.stale)
        entry = pending[i]
        if entry is None:
            raise ValueError("save before get")
        version, value = entry
        pending[i] = None
        # A concurrent write invalidates the read even if the value changed back.
        return _Register(
            value, state.version + 1, tuple(pending), state.stale or version != state.version
        )

    def safe(state: object) -> bool:
        assert isinstance(state, _Register)
        return valid(state.value) and not state.stale

    return Model(
        _Register(initial, 0, (None,) * len(names)), names, events, step, lambda *_: True, safe, ()
    )
