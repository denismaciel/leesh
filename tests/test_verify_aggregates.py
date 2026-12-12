"""Checked collection builtins and module-qualified numeric calls."""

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


def test_materialized_values(project: Project) -> None:
    output = verify(
        project,
        """
        def check(ns: list[int], a: str | None, b: str | None) -> None:
            assert any(ns) == any(n != 0 for n in ns)
            assert all(ns) == all(n != 0 for n in ns)
            assert any((a, b)) == (bool(a) or bool(b))
            assert all((a, b)) == (bool(a) and bool(b))
            assert all([]) and not any(())
            assert all("abc") and not any("")
    """,
    )
    assert "PASS logic::check" in output, output


@pytest.mark.parametrize(
    "expr", ["any((True, xs[0]))", "all([False, xs[0]])", "sum(xs, start=xs[0])"]
)
def test_eager_inputs_are_checked(project: Project, expr: str) -> None:
    output = verify(
        project,
        f"""
        def check(xs: list[int]) -> None:
            value = {expr}
            assert value == value
    """,
    )
    assert "FAIL logic::check" in output and "index out of range" in output, output


def test_sums(project: Project) -> None:
    output = verify(
        project,
        """
        from decimal import Decimal as D

        def check(nums: list[int], prices: list[D | None]) -> None:
            assert sum(nums, 9) == sum(nums) + 9
            assert sum((n for n in nums), start=4) == sum((n for n in nums)) + 4
            kept = [p for p in prices if p is not None]
            assert sum(kept, D(1)) == D(1) + sum(kept)
    """,
    )
    assert "PASS logic::check" in output, output


def test_mixed_float_decimal(project: Project) -> None:
    output = verify(
        project,
        """
        from decimal import Decimal

        def check(nums: list[float]) -> Decimal:
            return sum(nums, Decimal(0))
    """,
    )
    assert "BLOCKED logic.py::check" in output and "sum start" in output, output


def test_integer_bounds(project: Project) -> None:
    output = verify(
        project,
        """
        import math as bounds
        from math import floor as down

        def check(x: float) -> None:
            assert bounds.floor(x) <= x
            assert down(x) > x - 1
            assert down(-1.5) == -2
            assert bounds.ceil(x) >= x
    """,
    )
    assert "PASS logic::check" in output, output


def test_imported_alias_is_resolved(project: Project) -> None:
    output = verify(
        project,
        """
        import json as codec

        def check(s: str) -> str:
            return codec.dumps(s, indent=2)
    """,
    )
    assert "unsupported stdlib call `json.dumps(...)`" in output, output
