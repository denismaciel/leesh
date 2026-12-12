"""Existing Literal annotations constrain inputs and remain obligations on callers."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project


def verify(project: Project, source: str) -> str:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({"logic.py": source})
    result = project.run(
        "verify", "check", "--auto", "--forbid-all-axioms", "--dafny", dafny, "logic.py"
    )
    return result.stdout + result.stderr


def test_record_domains_checked_at_calls(project: Project) -> None:
    output = verify(
        project,
        """
        from typing import Literal
        from dataclasses import dataclass

        Label = Literal["red", "blue"]

        @dataclass(frozen=True)
        class Row:
            color: Label
            count: Literal[1, 2] | None

        def lookup(row: Row) -> int:
            weights = {"red": 1, "blue": 2}
            if row.count is not None:
                assert row.count > 0
            return weights[row.color]

        def good() -> int:
            return lookup(Row("blue", None))

        def invalid() -> int:
            return lookup(Row("green", 1))
    """,
    )
    assert "PASS logic::lookup " in output and "PASS logic::good " in output, output
    assert "FAIL logic::invalid " in output and "precondition" in output, output


def test_literal_keys_preserve_duplicate_writes(project: Project) -> None:
    output = verify(
        project,
        """
        ITEMS: tuple[tuple[str, int], ...] = (("a", 1), ("b", 2), ("c", 3), ("a", 4))

        def check(n: int) -> int:
            values = {key: value + n for key, value in ITEMS}
            assert values["a"] == 4 + n
            return values["b"] + values["c"]

        def overwritten(xs: list[int]) -> int:
            values = {key: xs[0] if value == 1 else value for key, value in ITEMS}
            return values["a"]
    """,
    )
    assert "PASS logic::check" in output, output
    assert "FAIL logic::overwritten" in output and "index out of range" in output, output


def test_nested_record_domains_cross_calls(project: Project) -> None:
    output = verify(
        project,
        """
        from typing import Literal
        from dataclasses import dataclass

        @dataclass(frozen=True)
        class Item:
            key: Literal["a", "b"]

        @dataclass(frozen=True)
        class Batch:
            items: tuple[Item, ...]

        def read(item: Item) -> int:
            return {"a": 1, "b": 2}[item.key]

        def first(batch: Batch | None) -> int:
            if batch is None or not batch.items:
                return 0
            return read(batch.items[0])

        def bad() -> int:
            return first(Batch((Item("unknown"),)))
    """,
    )
    assert "PASS logic::first " in output, output
    assert "FAIL logic::bad " in output and "precondition" in output, output


@pytest.mark.parametrize("valid", [True, False])
def test_union_of_field_and_property(project: Project, valid: bool) -> None:
    output = verify(
        project,
        f"""
        from dataclasses import dataclass

        @dataclass(frozen=True)
        class Stored:
            ready: bool

        @dataclass(frozen=True)
        class Computed:
            count: int

            @property
            def ready(self) -> bool:
                return self.count > 0

        def ready(item: Computed | Stored) -> bool:
            return item.ready

        def check(n: int, b: bool) -> None:
            assert ready(Computed(n)) == (n > 0)
            assert ready(Stored(b)) == {"b" if valid else "(not b)"}
        """,
    )
    assert ("PASS logic::check" if valid else "FAIL logic::check") in output, output


def test_builtin_record_has_no_source_annotations(project: Project) -> None:
    output = verify(
        project,
        """
        from email.headerregistry import Address

        def first_domain(addresses: tuple[Address, ...]) -> str:
            return addresses[0].domain if addresses else ""
        """,
    )
    assert "PASS logic::first_domain " in output, output


def test_domains_reach_filter_helpers_and_mapping_values(project: Project) -> None:
    output = verify(
        project,
        """
        from typing import Literal
        from dataclasses import dataclass

        @dataclass(frozen=True)
        class Row:
            color: Literal["red", "blue"]
            unused: Literal[1, 2]

        def selected(row: Row) -> bool:
            return {"red": True, "blue": False}[row.color]

        def keep(groups: dict[str, tuple[Row, ...]]) -> list[Row]:
            if "a" not in groups:
                return []
            return [row for row in groups["a"] if selected(row)]

        def bad() -> list[Row]:
            return keep({"a": (Row("green", 1),)})
        """,
    )
    assert "PASS logic::keep " in output, output
    assert "FAIL logic::bad " in output and "precondition" in output, output
