from __future__ import annotations

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
MODEL = "src/example/domains/orders/model.py"


@pytest.mark.parametrize(
    "call",
    [
        "push(values, 1)",
        "heapq.heapify(values)",
        "return heapq.heappop(values)",
        "bisect.insort_left(values, 1)",
        "bisect.insort(a=values, x=1)",
        "operator.setitem(values, 0, 1)",
        "operator.delitem(values, 0)",
        "list.append(values, 1)",
        "list.__setitem__(values, 0, 1)",
    ],
)
def test_mutating_functions(project: Project, call: str) -> None:
    source = f"""\
        import bisect, heapq, operator
        from heapq import heappush as push

        def calculate(rows: list[int]):
            values = rows
            {call}
        """
    assert project.lint(CORE, source).count("LIT204") == 1


@pytest.mark.parametrize(
    "expression",
    [
        "rows[0].pop()",
        "rows[:][0].pop()",
        "list(rows)[0].pop()",
        "rows.copy()[0].pop()",
        "index['a'].pop()",
        "index.get('a', []).pop()",
        "index['a'][0].pop('key')",
    ],
)
def test_mutation_inside_expression(project: Project, expression: str) -> None:
    source = f"""\
        def calculate(rows: list[list[int]], index: dict[str, list[dict[str, int]]]):
            return {expression}
        """
    assert project.lint(CORE, source).count("LIT204") == 1


@pytest.mark.parametrize(
    "statement",
    [
        "heapq.heappush(rows.copy(), 1)",
        "operator.setitem(list(rows), 0, 1)",
        "heapq.nsmallest(2, rows)",
        "heappush = print; heappush(rows, 1)",
        "list = Other; list.append(rows, 1)",
        "own = list(); own.append(rows)",
        "local: list[list[int]] = []; local.append(rows)",
        "return rows[0].copy().pop()",
        "return rows[0].add(1)",
        "return orders[0].pop()",
        "orders[0].clear()",
    ],
)
def test_mutation_avoids_false_positives(project: Project, statement: str) -> None:
    source = f"""\
        import heapq, operator
        from heapq import heappush
        def calculate(rows: list[list[int]], orders: list[Order]):
            {statement}
        """
    assert "LIT204" not in project.lint(CORE, source)


@pytest.mark.parametrize(
    ("expression", "mutable"),
    [
        ("list()", True),
        ("queue()", True),
        ("tuple(list())", False),
        ("custom()", False),
    ],
)
def test_lambda_factory(project: Project, expression: str, mutable: bool) -> None:
    source = f"""\
        from dataclasses import dataclass, field
        from collections import deque as queue
        @dataclass(frozen=True)
        class Record:
            values: object = field(default_factory=lambda: {expression})
        """
    assert ("LIT205" in project.lint(MODEL, source)) is mutable


def test_nested_readonly_interfaces(project: Project) -> None:
    source = """\
        from collections.abc import Mapping, Sequence

        def calculate(rows: Mapping[str, Sequence[tuple[list[int], ...]]]):
            values = rows["a"][0][0]
            return values.pop()
        """
    assert project.lint(CORE, source).count("LIT204") == 1


def test_shadowed_factory(project: Project) -> None:
    source = """\
        from dataclasses import dataclass, field

        list = tuple

        @dataclass(frozen=True)
        class Record:
            values: object = field(default_factory=lambda: list())
        """
    assert "LIT205" not in project.lint(MODEL, source)


@pytest.mark.parametrize(
    "statement",
    [
        "return [row.pop() for row in rows]",
        "return [row.pop() for row in groups.values()]",
        "for row in rows:\n                value = row.pop()",
    ],
)
def test_mutation_in_loop(project: Project, statement: str) -> None:
    source = f"""\
        def calculate(rows: list[list[int]], groups: dict[str, list[int]]):
            {statement}
        """
    assert project.lint(CORE, source).count("LIT204") == 1


def test_mapping_iteration_yields_keys(project: Project) -> None:
    source = """\
        def calculate(groups: dict[Order, list[int]]):
            return [order.pop() for order in list(groups)]
        """
    assert "LIT204" not in project.lint(CORE, source)
