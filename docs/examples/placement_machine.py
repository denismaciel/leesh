"""One pure decision per transition. No Leesh imports."""

from dataclasses import dataclass, replace
from enum import Enum


class Status(Enum):
    DRAFT = "draft"
    QUOTED = "quoted"
    BOUND = "bound"


@dataclass(frozen=True)
class Placement:
    status: Status
    selection: int | None


INITIAL = Placement(Status.DRAFT, None)


def quote(state: Placement) -> Placement:
    if state.status != Status.DRAFT:
        return state
    return replace(state, status=Status.QUOTED, selection=1)


def bind(state: Placement) -> Placement:
    if state.status != Status.QUOTED or state.selection is None:
        return state
    return replace(state, status=Status.BOUND)


def invariant(state: Placement) -> bool:
    return state.status != Status.BOUND or state.selection is not None
