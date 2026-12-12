"""Small immutable values. No runtime dependency on Leesh or a solver."""

from dataclasses import dataclass

from .collections import (
    FrozenMap as FrozenMap,
)
from .collections import (
    SortedTuple as SortedTuple,
)
from .collections import (
    UniqueTuple as UniqueTuple,
)
from .contracts import (
    ContractError as ContractError,
)
from .contracts import (
    ensures as ensures,
)
from .contracts import (
    invariant as invariant,
)
from .contracts import (
    record as record,
)
from .contracts import (
    requires as requires,
)
from .contracts import (
    transition as transition,
)


@record
class PositiveInt:
    value: int

    @invariant
    def positive(self) -> bool:
        return self.value > 0


@record
class NonEmptyString:
    value: str

    @invariant
    def nonempty(self) -> bool:
        return len(self.value) > 0


@dataclass(frozen=True, slots=True)
class Ok[T]:
    value: T


@dataclass(frozen=True, slots=True)
class Err[E]:
    error: E


type Result[T, E] = Ok[T] | Err[E]


def positive_int(raw: object) -> Result[PositiveInt, str]:
    """Parse an untrusted scalar without coercing booleans or strings."""
    if isinstance(raw, int) and not isinstance(raw, bool):
        if raw <= 0:
            return Err("expected a positive integer")
        return Ok(PositiveInt(raw))
    return Err("expected an integer")


def nonempty_string(raw: object) -> Result[NonEmptyString, str]:
    """Validate a nonempty string, preserving whitespace verbatim."""
    if not isinstance(raw, str):
        return Err("expected a string")
    if not raw:
        return Err("expected a nonempty string")
    return Ok(NonEmptyString(raw))
