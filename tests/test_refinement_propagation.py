"""Refinement facts at Python call boundaries remain proof obligations."""

from __future__ import annotations

import pytest
from conftest import Project
from test_verify_results import verify

RECORDS = """\
from leesh_core import record, invariant, PositiveInt
from dataclasses import dataclass

@record
class Count:
    value: int

    @invariant
    def valid(self) -> bool:
        return self.value >= 0

@record
class Ticket:
    count: Count
    priority: PositiveInt

@dataclass(frozen=True)
class Envelope:
    ticket: Ticket
    previous: Ticket | None

"""


def generated(project: Project) -> str:
    return next(project.root.rglob("outer.dfy.gen")).read_text()


def test_nested_record_inputs_and_returns(project: Project) -> None:
    status, output = verify(
        project,
        RECORDS
        + """\
def forward(e: Envelope) -> Envelope:
    return e

def outer(e: Envelope) -> Count:
    saved = forward(e)
    assert saved.ticket.priority.value > 0
    if saved.previous is not None:
        assert saved.previous.count.value >= 0
    return saved.ticket.count
""",
    )
    assert status == 0 and "PASS" in output, output
    code = generated(project)
    assert "requires e.ticket.count.value >= 0" in code
    assert "ensures result.ticket.priority.value > 0" in code
    assert "ensures result.value >= 0" in code


def test_nested_sequences_tuples_and_optional_records(project: Project) -> None:
    status, output = verify(
        project,
        RECORDS
        + """\
def forward(
    xs: tuple[tuple[Count, PositiveInt | None], ...]
) -> tuple[tuple[Count, PositiveInt | None], ...]:
    return xs

def outer(xs: tuple[tuple[Count, PositiveInt | None], ...]) -> None:
    ys = forward(xs)
    if len(ys) > 0:
        a, b = ys[0]
        assert a.value >= 0
        if b is not None:
            assert b.value > 0
""",
    )
    assert status == 0 and "PASS" in output, output
    code = generated(project)
    assert "ensures (forall" in code and ".1.Some?" in code


def test_method_return_supplies_checked_sequence_elements(project: Project) -> None:
    status, output = verify(
        project,
        RECORDS
        + """\
def build(n: int) -> list[Count]:
    out: list[Count] = []
    #@ invariant forall j :: 0 <= j < |out| ==> out[j].value >= 0
    for i in range(n):
        out.append(Count(1))
    return out

def outer(n: int) -> None:
    xs = build(n)
    if len(xs) > 0:
        assert xs[0].value >= 0
""",
    )
    assert "PASS" in output and status == 0, output


@pytest.mark.parametrize("expr", ["Count(n)", "Ticket(Count(n), PositiveInt(1)).count"])
def test_failed_constructor_cannot_supply_a_postcondition(project: Project, expr: str) -> None:
    status, output = verify(
        project,
        RECORDS
        + f"""\
def bad(n: int) -> Count:
    return {expr}

def outer(n: int) -> Count:
    return bad(n)
""",
    )
    assert status == 1 and "FAIL" in output and "assertion might not hold" in output, output


def test_raising_return_only_refines_success(project: Project) -> None:
    status, output = verify(
        project,
        RECORDS
        + """\
def outer(n: int) -> Count:
    if n < 0:
        raise ValueError()
    return Count(n)
""",
    )
    assert status == 0 and "PASS" in output, output
    assert "result.Ok? ==> (result.value.value >= 0)" in generated(project)


FROZEN = """\
from dataclasses import dataclass

@dataclass(frozen=True)
class Quote:
    premium: int

    def __post_init__(self) -> None:
        if self.premium <= 0:
            raise ValueError("invalid premium")

"""


def test_frozen_guard_propagates(project: Project) -> None:
    status, output = verify(
        project,
        FROZEN
        + """\
def forward(q: Quote) -> Quote:
    return q

def outer(q: Quote) -> Quote:
    assert forward(q).premium > 0
    return q
""",
    )
    assert status == 0 and "PASS" in output, output
    code = generated(project)
    assert "requires q.premium > 0" in code and "ensures result.premium > 0" in code


def test_frozen_guard_still_checked_at_constructor(project: Project) -> None:
    status, output = verify(
        project,
        FROZEN
        + """\
def forward(q: Quote) -> Quote:
    return q

def outer(n: int) -> Quote:
    return forward(Quote(n))
""",
    )
    assert status == 1 and "FAIL" in output and "assertion might not hold" in output, output


@pytest.mark.parametrize("change", ["mutable", "normalization", "generator"])
def test_unstable_guard_supplies_no_fact(project: Project, change: str) -> None:
    source = FROZEN
    if change == "mutable":
        source = source.replace("frozen=True", "frozen=False")
    elif change == "normalization":
        source += "        object.__setattr__(self, 'premium', 0)\n"
    else:
        source = source.replace('"invalid premium"', "(yield 1)")
    status, output = verify(
        project, source + "\ndef outer(q: Quote) -> None:\n    assert q.premium > 0\n"
    )
    assert status == 1 and "PASS" not in output, output


def test_recursive_plain_dataclass_stops_at_back_edge(project: Project) -> None:
    status, output = verify(
        project,
        "from __future__ import annotations\n"
        + RECORDS
        + """\
@dataclass(frozen=True)
class Node:
    count: Count
    child: Node | None

def outer(node: Node) -> None:
    assert node.count.value >= 0
""",
    )
    assert status == 0 and "PASS" in output, output
