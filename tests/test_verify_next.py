from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"


def verify(project: Project, source: str) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({CORE: source})
    result = project.run(
        "verify", "check", "--auto", "--out", str(project.root / "out"), "--dafny", dafny, CORE
    )
    return result.returncode, result.stdout + result.stderr


def test_enumerated_index_or_length_is_a_checked_bound(project: Project) -> None:
    status, output = verify(
        project,
        """
        def lookup(xs: list[int], key: int) -> int:
            pos = next((i for i, n in enumerate(xs) if n == key), len(xs))
            return xs[pos] if pos < len(xs) else 0
    """,
    )
    assert status == 0 and "PASS" in output, output
    code = next((project.root / "out").rglob("lookup.dfy.gen")).read_text()
    assert "ensures result == next'default || (exists" in code


@pytest.mark.parametrize(
    ("source", "default"),
    [("enumerate(xs)", "-1"), ("[(99, key)]", "len(xs)")],
)
def test_projection_and_default_need_actual_bounds(
    project: Project, source: str, default: str
) -> None:
    status, output = verify(
        project,
        f"""
        def lookup(xs: list[int], key: int) -> int:
            pos = next((i for i, n in {source} if n == key), {default})
            assert 0 <= pos <= len(xs)
            return pos
    """,
    )
    assert status == 1 and "assertion might not hold" in output, output


def test_default_is_evaluated_under_caller_guard(project: Project) -> None:
    status, output = verify(
        project,
        """
        def lookup(xs: list[int], n: int) -> int:
            if not xs:
                return 0
            return next((n for n in xs if n > 0), xs[0])
    """,
    )
    assert status == 0 and "PASS" in output, output


@pytest.mark.parametrize("source", ["(n for n in [1])", "iter([1])"])
def test_immediate_match_does_not_remove_default_check(project: Project, source: str) -> None:
    status, output = verify(
        project,
        f"""
        def lookup(xs: list[int]) -> int:
            return next({source}, xs[0])
    """,
    )
    assert status == 1 and "index out of range" in output, output


def test_projection_can_capture_result(project: Project) -> None:
    status, output = verify(
        project,
        """
        def lookup(xs: list[int], result: int) -> int:
            pos = next((i for i, n in enumerate(xs) if n == result), len(xs))
            assert 0 <= pos <= len(xs)
            return pos
    """,
    )
    assert status == 0 and "PASS" in output, output


@pytest.mark.parametrize("source", ["(n for n in [1])", "iter([1])"])
def test_computed_none_cannot_erase_index_check(project: Project, source: str) -> None:
    status, output = verify(
        project,
        f"""
        def lookup(xs: list[int]) -> int | None:
            return next({source}, None if xs[0] else None)
    """,
    )
    assert status == 1, output
    assert "computed None" in output or "index out of range" in output, output


def test_default_refers_to_outer_binding(project: Project) -> None:
    status, output = verify(
        project,
        """
        def lookup(xs: list[int], item: int) -> int:
            value = next((item for item in xs), item)
            if not xs:
                assert value == item
            return value
    """,
    )
    assert status == 0 and "PASS" in output, output
