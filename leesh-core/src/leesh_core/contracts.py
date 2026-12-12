"""Executable predicates for records, pure functions and state changes."""

from collections.abc import Callable
from dataclasses import dataclass
from functools import wraps
from inspect import isfunction, signature
from typing import dataclass_transform, get_type_hints


class ContractError(ValueError):
    """A value, argument or result violated a declared predicate."""


def invariant[T](predicate: Callable[[T], bool]) -> Callable[[T], bool]:
    vars(predicate)["__leesh_invariant__"] = True
    return predicate


@dataclass_transform(frozen_default=True)
def record[T](cls: type[T]) -> type[T]:
    """Freeze a plain record and check all its predicates after initialization."""
    if cls.__bases__ != (object,) or "__init__" in vars(cls) or "__post_init__" in vars(cls):
        raise TypeError("record requires a plain class without custom initialization")
    checks = tuple(
        name
        for name, value in vars(cls).items()
        if isfunction(value) and vars(value).get("__leesh_invariant__")
    )
    hints = get_type_hints(cls)

    def validate(self: T) -> None:
        for name, expected in hints.items():
            if expected in (int, str, bool, float) and type(getattr(self, name)) is not expected:
                raise TypeError(f"{name} must be {expected.__name__}")
        for name in checks:
            if getattr(self, name)() is not True:
                raise ContractError(f"{cls.__name__}.{name} failed")

    type.__setattr__(cls, "__post_init__", validate)
    return dataclass(frozen=True, slots=True)(cls)


def _contract(kind: str, predicate: Callable[..., bool]):
    def decorate[**P, R](function: Callable[P, R]) -> Callable[P, R]:
        sig = signature(function)
        name = function.__name__ if isfunction(function) else type(function).__name__
        if kind == "transition" and not sig.parameters:
            raise TypeError("transition requires a state parameter")

        @wraps(function)
        def checked(*args: P.args, **kwargs: P.kwargs) -> R:
            bound = sig.bind(*args, **kwargs)
            bound.apply_defaults()
            values = tuple(bound.arguments.values())
            if kind == "requires" and predicate(*values) is not True:
                raise ContractError(f"{name} precondition failed")
            result = function(*args, **kwargs)
            if kind == "ensures" and predicate(result) is not True:
                raise ContractError(f"{name} postcondition failed")
            if kind == "transition" and predicate(values[0], result) is not True:
                raise ContractError(f"{name} transition failed")
            return result

        if kind == "transition":
            vars(checked)["__leesh_transition__"] = True
        return checked

    return decorate


def requires(predicate: Callable[..., bool]):
    """Receive all bound arguments in declaration order, including defaults."""
    return _contract("requires", predicate)


def ensures[R](predicate: Callable[[R], bool]):
    """Receive the returned value."""
    return _contract("ensures", predicate)


def transition[S](predicate: Callable[[S, S], bool]):
    """Receive the first argument (old state) and the returned state."""
    return _contract("transition", predicate)
