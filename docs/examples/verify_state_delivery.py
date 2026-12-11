"""Model two workers delivering the same invoice and one worker indexing it."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Ledger:
    paid: frozenset[str] = frozenset()
    indexed: frozenset[str] = frozenset()
    charges: int = 0


INITIAL = Ledger()
ACTORS = {
    "primary": ("invoice-1", "invoice-2"),
    "backup": ("invoice-1",),
    "indexer": ("invoice-2",),
}
ORDER = ((("primary", 1), ("indexer", 0)),)


def enabled(state: Ledger, actor: str, event: str) -> bool:
    return actor != "indexer" or event in state.paid


def transition(state: Ledger, actor: str, event: str) -> Ledger:
    if actor == "indexer":
        return Ledger(state.paid, state.indexed | {event}, state.charges)
    if event in state.paid:
        return state
    return Ledger(state.paid | {event}, state.indexed, state.charges + 1)


def invariant(state: Ledger) -> bool:
    return state.charges == len(state.paid) and state.indexed <= state.paid
