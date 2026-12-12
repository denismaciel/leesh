"""Finite closure of repeatable, typed Python record transitions."""

from __future__ import annotations

import dataclasses
import inspect
import itertools
import runpy
import types
from collections.abc import Callable, Iterator
from enum import Enum, Flag
from inspect import isfunction
from pathlib import Path
from typing import Any, get_args, get_origin, get_type_hints
from uuid import UUID

from leesh.verify_infer import discover

type Cursor = tuple[int, ...]
type Action = tuple[int, int]  # actor and event, both zero-based
type Frame = tuple[int, Cursor]  # one-based application state and actor positions


def _key(value: object) -> object:
    """Preserve type distinctions even in nested values (True == 1 in Python)."""
    if isinstance(value, Enum):
        return type(value), id(value)
    if value is None or type(value) in (str, bool, int, UUID):
        return type(value), value
    if type(value) is tuple:
        return tuple, tuple(map(_key, value))
    if type(value) is frozenset:
        return frozenset, frozenset(map(_key, value))
    if (
        dataclasses.is_dataclass(value)
        and not isinstance(value, type)
        and vars(type(value))["__dataclass_params__"].frozen
    ):
        return type(value), tuple(_key(getattr(value, f.name)) for f in dataclasses.fields(value))
    raise ValueError(f"unsupported mutable or opaque model value of type {type(value).__name__}")


def _snapshot(value: object) -> str:
    """Stable across hash seeds, including sets nested inside frozen records."""
    if isinstance(value, Enum):
        return f"{type(value).__qualname__}.{value.name}"
    if type(value) is frozenset:
        return "frozenset([" + ", ".join(sorted(map(_snapshot, value))) + "])"
    if type(value) is tuple:
        return "(" + ", ".join(map(_snapshot, value)) + (",)" if len(value) == 1 else ")")
    if dataclasses.is_dataclass(value) and not isinstance(value, type):
        fields = ", ".join(
            f"{f.name}={_snapshot(getattr(value, f.name))}" for f in dataclasses.fields(value)
        )
        return f"{type(value).__qualname__}({fields})"
    return repr(value)


def _safety_check(data: dict[str, Any]) -> Callable[[object], bool] | None:
    check = data.get("invariant")
    if (
        isfunction(check)
        and check.__module__ == "leesh_core.contracts"
        and check.__name__ == "invariant"
    ):
        check = None
    elif "invariant" in data and not callable(check):
        raise ValueError("invariant must be callable")
    if "is_valid_state" in data:
        if check is not None:
            raise ValueError("define only one of invariant or is_valid_state")
        check = data["is_valid_state"]
        if not callable(check):
            raise ValueError("is_valid_state must be callable")
    return check


def _require_bool(value: object, name: str) -> bool:
    if type(value) is not bool:
        raise ValueError(f"{name} must return bool")
    return value


@dataclasses.dataclass(frozen=True)
class Model:
    initial: object
    actors: tuple[str, ...]
    events: tuple[tuple[object, ...], ...]
    transition: Callable[[object, str, object], object]
    enabled: Callable[[object, str, object], bool]
    invariant: Callable[[object], bool]
    order: tuple[tuple[Action, Action], ...]

    @classmethod
    def load(cls, path: Path, *, discover: bool = False) -> Model:
        data = runpy.run_path(str(path))
        actors = data.get("ACTORS")
        if not isinstance(actors, dict) or not actors:
            raise ValueError("ACTORS must map actor names to nonempty event tuples")
        for actor, events in actors.items():
            if type(actor) is not str or not actor or type(events) is not tuple or not events:
                raise ValueError("each actor needs a name and a nonempty tuple of events")
            _key(events)
        transitions = {
            value
            for value in data.values()
            if isfunction(value) and vars(value).get("__leesh_transition__") is True
        }
        if discover:
            machine = Machine.load(path, data)
            for events in actors.values():
                for event in events:
                    machine.validate(event)
            if (
                "transition" in data
                and getattr(data["transition"], "__module__", "") != "leesh_core.contracts"
            ):
                raise ValueError("ambiguous named transition with --discover")
            data["transition"] = machine.transition
            transitions.clear()
        if len(transitions) > 1:
            raise ValueError("model contains multiple decorated transitions")
        named = data.get("transition")
        if (
            isfunction(named)
            and named.__module__ == "leesh_core.contracts"
            and named.__name__ == "transition"
        ):
            del data["transition"]
        if transitions:
            step = transitions.pop()
            if "transition" in data and data["transition"] is not step:
                raise ValueError("model defines both named and decorated transitions")
            data["transition"] = step
        if "INITIAL" not in data or not callable(data.get("transition")):
            raise ValueError("model must define INITIAL and transition(state, actor, event)")
        _key(data["INITIAL"])
        names = tuple(actors)

        def action(ref: tuple[str, int]) -> Action:
            name, index = ref
            if name not in actors or type(index) is not int or not 0 <= index < len(actors[name]):
                raise ValueError(f"invalid ORDER reference {ref!r}")
            return names.index(name), index

        order = tuple((action(a), action(b)) for a, b in data.get("ORDER", ()))
        if any(a == b for a, b in order):
            raise ValueError("ORDER requires distinct events")
        return cls(
            data["INITIAL"],
            names,
            tuple(actors.values()),
            data["transition"],
            data.get("enabled", lambda *_: True),
            _safety_check(data) or (lambda _: True),
            order,
        )

    def steps(self, state: object, cursor: Cursor, stride: int) -> Iterator[tuple[Action, Cursor]]:
        for actor, position in enumerate(cursor):
            count, attempts = divmod(position, stride)
            options = []
            if count < len(self.events[actor]):
                options.append((count, (count + 1) * stride))
            if count and attempts + 1 < stride:
                options.append((count - 1, position + 1))
            for index, next_position in options:
                event = self.events[actor][index]
                if _require_bool(self.enabled(state, self.actors[actor], event), "enabled"):
                    yield (actor, index), (*cursor[:actor], next_position, *cursor[actor + 1 :])

    def apply(self, state: object, action: Action) -> object:
        actor, index = action
        return self.transition(state, self.actors[actor], self.events[actor][index])


type Event = tuple[object, ...]


def _domain(annotation: object) -> tuple[object, ...]:
    if annotation is bool:
        return (False, True)
    if (
        isinstance(annotation, type)
        and issubclass(annotation, Enum)
        and not issubclass(annotation, Flag)
    ):
        return tuple(annotation)
    raise ValueError("supply ACTIONS for arguments outside bool and enum domains")


@dataclasses.dataclass(frozen=True)
class Machine:
    initial: object
    functions: dict[str, Callable[..., object]]
    errors: dict[str, tuple[type, ...]]
    keywords: dict[str, tuple[int, tuple[str, ...]]]

    @classmethod
    def load(cls, path: Path, data: dict[str, Any]) -> Machine:
        initial = data["INITIAL"]
        state = type(initial)
        _key(initial)
        if not dataclasses.is_dataclass(initial) or data.get(state.__name__) is not state:
            raise ValueError("INITIAL must be a local frozen dataclass instance")
        functions = {}
        errors = {}
        keywords = {}
        for step in discover(path):
            if step.state != state.__name__:
                continue
            fn = data[step.name]
            original = inspect.unwrap(fn)
            if (
                step.name in functions
                or not inspect.isfunction(fn)
                or not inspect.isfunction(original)
                or original.__name__ != step.name
                or Path(original.__code__.co_filename).resolve() != path.resolve()
                or original.__code__.co_firstlineno > step.line
            ):
                raise ValueError(f"ambiguous transition {step.name}")
            hints = get_type_hints(fn, globalns=data)
            sig = inspect.signature(fn)
            params = tuple(sig.parameters.values())
            if (
                not params
                or hints.get(params[0].name) is not state
                or any(p.kind in (p.VAR_KEYWORD, p.VAR_POSITIONAL) for p in params)
            ):
                raise ValueError(f"unsupported signature for {step.name}")
            names = tuple(p.name for p in params if p.kind == p.KEYWORD_ONLY)
            if names:
                keywords[step.name] = (len(params) - len(names), names)
            result = hints["return"]
            variants = get_args(result) if get_origin(result) is types.UnionType else (result,)
            if state not in variants or not all(isinstance(t, type) for t in variants):
                raise ValueError(f"unsupported result for {step.name}")
            functions[step.name] = fn
            errors[step.name] = tuple(t for t in variants if t is not state)
        if not functions:
            raise ValueError("no local transitions discovered for INITIAL")
        if any(
            isfunction(fn)
            and vars(fn).get("__leesh_transition__") is True
            and fn not in functions.values()
            for fn in data.values()
        ):
            raise ValueError("decorated transition outside discovered actions")
        return cls(initial, functions, errors, keywords)

    def actions(self, data: dict[str, Any], limit: int) -> tuple[Event, ...]:
        if "ACTIONS" in data:
            actions = data["ACTIONS"]
            if type(actions) is not tuple or not actions or len(actions) > limit:
                raise ValueError("expected a nonempty ACTIONS tuple within --max-states")
            for event in actions:
                self.validate(event)
            if set(self.functions) != {event[0] for event in actions}:
                raise ValueError("ACTIONS must cover every discovered transition")
            return actions
        inferred: list[Event] = []
        for name, fn in self.functions.items():
            hints = get_type_hints(fn, globalns=data)
            domains = [_domain(hints.get(p)) for p in list(inspect.signature(fn).parameters)[1:]]
            if any(not domain for domain in domains):
                raise ValueError("empty argument domain")
            for args in itertools.product(*domains):
                if len(inferred) >= limit:
                    raise ValueError("action domain exceeds --max-states")
                inferred.append((name, *args))
        return tuple(inferred)

    def _arguments(
        self, name: str, values: tuple[object, ...]
    ) -> tuple[tuple[object, ...], dict[str, object]]:
        """Events supply values in declaration order, including keyword-only slots."""
        if name not in self.keywords:
            return values, {}
        start, names = self.keywords[name]
        if len(values) > start + len(names):
            raise ValueError(f"too many arguments for {name}")
        return values[:start], dict(zip(names, values[start:], strict=False))

    def validate(self, event: object) -> None:
        if (
            type(event) is not tuple
            or not event
            or type(event[0]) is not str
            or event[0] not in self.functions
        ):
            raise ValueError("expected a discovered (function_name, *args) event")
        _key(event)
        fn = self.functions[event[0]]
        positional, keywords = self._arguments(event[0], (self.initial, *event[1:]))
        args = inspect.signature(fn).bind(*positional, **keywords)
        args.apply_defaults()
        hints = get_type_hints(fn)
        for key, value in args.arguments.items():
            hint = hints.get(key)
            allowed = get_args(hint) if get_origin(hint) is types.UnionType else (hint,)
            if type(value) not in allowed:
                raise ValueError(f"{event[0]} requires a supported exact type for {key}")

    def apply(self, state: object, event: Event) -> tuple[object, bool]:
        name, *args = event
        if not isinstance(name, str):
            raise ValueError("invalid action")
        positional, keywords = self._arguments(name, (state, *args))
        result = self.functions[name](*positional, **keywords)
        if type(result) is type(self.initial):
            return result, False
        if type(result) in self.errors[name]:
            return state, True
        raise ValueError(f"{name} returned an undeclared outcome")

    def transition(self, state: object, actor: str, event: object) -> object:
        if type(event) is not tuple:
            raise ValueError("invalid event")
        return self.apply(state, event)[0]


def _facts(states: list[object]) -> Iterator[str]:
    """Mine implications over the closed reachable set, excluding vacuous antecedents."""
    first = states[0]
    if not dataclasses.is_dataclass(first):
        raise ValueError("expected a dataclass")
    fields = dataclasses.fields(first)
    for tag in fields:
        groups: dict[str, list[object]] = {}
        for state in states:
            value = getattr(state, tag.name)
            if isinstance(value, Enum) or type(value) is bool:
                groups.setdefault(_snapshot(value), []).append(state)
        for label, group in sorted(groups.items()):
            if len(group) == len(states):
                continue
            for field in fields:
                if field is tag:
                    continue
                values = [getattr(s, field.name) for s in group]
                prefix = f"state.{tag.name} != {label} or state.{field.name}"
                if any(getattr(s, field.name) is None for s in states) and all(
                    v is not None for v in values
                ):
                    yield f"{prefix} is not None"
                elif all(v is None for v in values) and any(
                    getattr(s, field.name) is not None for s in states
                ):
                    yield f"{prefix} is None"


def explore(path: Path, data: dict[str, Any], limit: int) -> dict[str, Any]:
    """Check initiation and closure under every action, without a depth cutoff."""
    if any(k in data for k in ("enabled", "ORDER", "ACTORS")):
        raise ValueError("exploration requires repeatable actions without scheduler constraints")
    machine = Machine.load(path, data)
    actions = machine.actions(data, limit)
    invariant = _safety_check(data)
    states = [machine.initial]
    indices = {_key(machine.initial): 0}
    parents: dict[int, tuple[int, str]] = {}
    edges = []
    for index, state in enumerate(states):
        if invariant is not None and not _require_bool(invariant(state), "invariant"):
            trace = []
            current = index
            while current:
                previous, label = parents[current]
                trace.append({"event": label, "state": _snapshot(states[current])})
                current = previous
            return {"status": "violation", "initial": _snapshot(states[0]), "trace": trace[::-1]}
        if len(edges) + len(actions) > 1_000_000:
            raise ValueError("one million edges exceeded, closure incomplete")
        for event in actions:
            result, rejected = machine.apply(state, event)
            key = _key(result)
            if key not in indices:
                if len(states) >= limit:
                    raise ValueError("--max-states exceeded, closure incomplete")
                indices[key] = len(states)
                parents[len(states)] = (index, _snapshot(event))
                states.append(result)
            edges.append((index, _snapshot(event), indices[key], rejected))
    return {
        "status": "closed",
        "checked_invariant": invariant is not None,
        "transitions": list(machine.functions),
        "domain": "explicit" if "ACTIONS" in data else "inferred",
        "states": list(map(_snapshot, states)),
        "edges": edges,
        "reachable_facts": list(_facts(states)),
    }
