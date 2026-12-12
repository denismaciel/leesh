"""Immutable snapshots. Elements and values are borrowed, as in a tuple."""

from collections.abc import Iterable, Iterator, Mapping
from dataclasses import dataclass
from itertools import pairwise
from types import MappingProxyType
from typing import Protocol, Self


class _Ordered(Protocol):
    def __le__(self, other: Self, /) -> bool: ...


@dataclass(frozen=True, slots=True, eq=False, init=False)
class FrozenMap[K, V](Mapping[K, V]):
    _data: Mapping[K, V]

    def __init__(self, source: Mapping[K, V] | Iterable[tuple[K, V]]) -> None:
        object.__setattr__(self, "_data", MappingProxyType(dict(source)))

    def __getitem__(self, key: K) -> V:
        return self._data[key]

    def __iter__(self) -> Iterator[K]:
        return iter(self._data)

    def __len__(self) -> int:
        return len(self._data)


class SortedTuple[T: _Ordered](tuple[T, ...]):
    __slots__ = ()

    def __new__(cls, source: Iterable[T]):
        values = tuple(source)
        if any(not a <= b for a, b in pairwise(values)):
            raise ValueError("expected nondecreasing values")
        return super().__new__(cls, values)


class UniqueTuple[T](tuple[T, ...]):
    __slots__ = ()

    def __new__(cls, source: Iterable[T]):
        values = tuple(source)
        if len(set(values)) != len(values):
            raise ValueError("expected distinct hashable values")
        return super().__new__(cls, values)
