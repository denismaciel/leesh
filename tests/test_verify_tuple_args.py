"""Fixed tuple unpacking in positional workspace call arguments."""

from __future__ import annotations

import pytest
from conftest import Project
from test_verify_results import verify


@pytest.mark.parametrize("valid", [True, False])
def test_narrowed_tuple_and_keyword_default(project: Project, valid: bool) -> None:
    source = """\
from dataclasses import dataclass

@dataclass(frozen=True)
class Rejected:
    code: int

def score(start: int, n: int, flag: bool, /, *, bias: int = 3) -> int:
    return start + (n if flag else 0) + bias

def outer(outcome: tuple[int, bool] | Rejected) -> int:
    if isinstance(outcome, Rejected):
        return 0
    result = score(10, *outcome)
    assert result == 13 + (outcome[0] if outcome[1] else 0)
    return score(1, *outcome, bias=1)
"""
    status, output = verify(project, source if valid else source.replace("== 13", "== 12"))
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


def test_multiple_expansions_keep_order(project: Project) -> None:
    status, output = verify(
        project,
        """\
def encode(a: int, b: int, c: int, d: int, e: int) -> int:
    return a + 2 * b + 3 * c + 4 * d + 5 * e

def outer(first: tuple[int, int], second: tuple[int, int]) -> int:
    result = encode(*first, 7, *second)
    assert result == first[0] + 2 * first[1] + 21 + 4 * second[0] + 5 * second[1]
    return result
""",
    )
    assert status == 0 and "PASS" in output, output


@pytest.mark.parametrize(
    ("annotation", "call"),
    [
        ("list[int]", "take(*pair)"),
        ("tuple[int, ...]", "take(*pair)"),
        ("tuple[int, int]", "take(*(pair[1], pair[0]))"),
        ("tuple[int, str]", "take(*pair)"),
        ("tuple[int, int]", "take(1, *pair)"),
        ("tuple[int, int]", "take(*pair, b=1)"),
        ("tuple[int, int]", "take(*pair, **{})"),
        ("tuple[int, int] | None", "take(*pair)"),
    ],
)
def test_invalid_or_unsupported_unpacking(project: Project, annotation: str, call: str) -> None:
    status, output = verify(
        project,
        f"""\
def take(a: int, b: int, *, extra: int = 0) -> int:
    return a + b + extra

def outer(pair: {annotation}) -> int:
    return {call}
""",
    )
    assert status == 1 and "BLOCKED" in output, output


@pytest.mark.parametrize("argument", ["*make(n)", "*pair"])
def test_unpacking_cannot_erase_producer_failure(project: Project, argument: str) -> None:
    binding = "" if argument == "*make(n)" else "pair = make(n)\n    "
    status, output = verify(
        project,
        f"""\
def make(n: int) -> tuple[int, int]:
    if n < 0:
        raise ValueError()
    return (n, n)

def ignore(a: int, b: int) -> int:
    return 0

def outer(n: int) -> int:
    {binding}return ignore({argument})
""",
    )
    diagnostic = "BLOCKED" if not binding else "assertion might not hold"
    assert status == 1 and diagnostic in output, output


def test_unpacking_cannot_change_sequence_class(project: Project) -> None:
    status, output = verify(
        project,
        """\
def take(a: list[int], b: int) -> bool:
    return a == [b]

def outer(pair: tuple[tuple[int, ...], int]) -> bool:
    return take(*pair)
""",
    )
    assert status == 1 and "positional unpacking" in output, output
