"""Eager, two-generator min/max traversals."""

from __future__ import annotations

import pytest
from conftest import Project
from test_verify_results import verify

METHOD = """\
def score(a: int, b: int) -> int:
    result = a
    for n in [b]:
        result += n
    return result

"""


@pytest.mark.parametrize("op", ["min", "max"])
def test_method_over_set_product(project: Project, op: str) -> None:
    status, output = verify(
        project,
        METHOD
        + f"""\
def outer(xs: frozenset[int], ys: frozenset[int]) -> int:
    return {op}((score(a, b) for a in xs for b in ys), default=0)
""",
    )
    assert status == 0 and "PASS" in output, output
    code = next(project.root.rglob("outer.dfy.gen")).read_text()
    assert code.count(":= score(") == 1
    assert code.count(":= Py'Order(xs)") == code.count(":= Py'Order(ys)") == 1
    assert (
        code.index(":= Py'Order(xs)") < code.index("while index'") < code.index(":= Py'Order(ys)")
    )


@pytest.mark.parametrize(("op", "first"), [("min", 4), ("max", 4), ("max", 7)])
def test_first_item_wins_key_tie(project: Project, op: str, first: int) -> None:
    status, output = verify(
        project,
        f"""\
def outer() -> int:
    best = {op}((x for row in [[4, 7]] for x in row), key=lambda x: 0)
    assert best == {first}
    return best
""",
    )
    if first == 4:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize("op", ["min", "max"])
def test_filtered_empty_default(project: Project, op: str) -> None:
    status, output = verify(
        project,
        f"""\
def outer() -> int:
    best = {op}((x for row in [[2]] for x in row if x > 2), default=7)
    assert best == 7
    return best
""",
    )
    assert status == 0 and "PASS" in output, output


@pytest.mark.parametrize(
    ("expr", "diagnostic"),
    [
        ("min(x for row in rows for x in row)", "precondition"),
        ("max((x for row in [[1]] for x in row), default=xs[0])", "index out of range"),
        ("max((score(x, xs[0]) for row in rows for x in row), default=0)", "index out of range"),
        ("min((score(x, 0) for row in rows for x in row))", "precondition"),
        ("max((x for row in rows for x in row), key=lambda x: xs[0])", "total key projection"),
        ("min((x for row in rows for x in row for _ in xs), default=0)", "one or two generators"),
    ],
)
def test_failure_cannot_disappear(project: Project, expr: str, diagnostic: str) -> None:
    status, output = verify(
        project,
        METHOD
        + f"""\
def outer(rows: list[list[int]], xs: list[int]) -> int:
    return {expr}
""",
    )
    assert status == 1 and diagnostic in output, output


def test_real_key_tie_across_rows(project: Project) -> None:
    status, output = verify(
        project,
        """\
def outer() -> int:
    best = max((x for row in [[(3, 5)], [(3, 9)]] for x in row), key=lambda x: x[0])
    assert best[1] == 5
    return best[1]
""",
    )
    assert status == 0 and "PASS" in output, output
