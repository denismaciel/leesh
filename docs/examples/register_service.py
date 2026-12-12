"""Model a single register. Leesh never needs a repository instance."""

from typing import Protocol


class Repository(Protocol):
    async def get(self) -> int: ...
    async def save(self, value: int) -> None: ...


INITIAL = 0
ACTORS = {"first": ((1,),), "second": ((2,),)}


def add(value: int, amount: int) -> int:
    return value + amount


async def increment(repository: Repository, amount: int) -> None:
    state = await repository.get()
    updated = add(state, amount)
    await repository.save(updated)
