from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
TEST = "tests/test_orders.py"


@pytest.fixture
def dafny() -> str:
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


def test_prove_then_break_imported_function(project: Project, dafny: str) -> None:
    project.write(
        {
            CORE: "def next_id(n: int) -> int:\n    return n + 1\n",
            TEST: """\
            from hypothesis import given, strategies as st
            from example.domains.orders.core import next_id

            @given(n=st.integers(min_value=0))
            def test_next(n: int):
                actual = next_id(n)
                assert actual > 0
                assert actual == n + 1
        """,
        }
    )
    args = ("verify", "check", "--python-tests", "--dafny", dafny, str(project.root / "tests"))
    passed = project.run(*args)
    assert passed.returncode == 0, passed.stderr
    assert "PASS tests/test_orders::test_next" in passed.stdout
    project.write({CORE: "def next_id(n: int) -> int:\n    return n + 2\n"})
    failed = project.run(*args)
    assert failed.returncode == 1, failed.stdout
    assert "tests/test_orders.py:8 " in failed.stderr
    assert "assertion might not hold" in failed.stderr
    assert "test_next.hypothesis.inner_test(n=" in failed.stderr


def test_independent_targets_and_explicit_selection(project: Project, dafny: str) -> None:
    project.write(
        {
            TEST: """\
        def test_square(n: int) -> None:
            assert n * n >= 0

        def test_skip(n: int) -> None:
            if n > 0:
                assert False
    """
        }
    )
    args = ("verify", "check", "--python-tests", "--dafny", dafny, TEST)
    result = project.run(*args)
    assert result.returncode == 1
    assert "1 passed, 0 failed, 1 blocked" in result.stdout
    assert "unconditional assert" in result.stderr
    assert project.run(*args, "--function", "test_square").returncode == 0
    assert project.run(*args, "--function", "test_typo").returncode == 2
    assert project.run(*args, "--changed").returncode == 2


def test_auto_discovery_and_axiom_rejection(project: Project, dafny: str) -> None:
    project.write(
        {
            CORE: """\
        #@ assume_pure
        def opaque(x: int) -> int:
            ...

        def caller(x: int) -> int:
            return opaque(x)

        def square(x: int) -> int:
            assert x * x >= 0
            return x * x
    """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, str(project.root / "src"))
    assert result.returncode == 1, result.stdout + result.stderr
    assert "PASS example/domains/orders/core::square" in result.stdout
    assert "trusted axiom" in result.stderr
    assert "1 passed, 0 failed, 2 blocked" in result.stdout


def test_filtered_union_projection_after_merging(project: Project, dafny: str) -> None:
    project.write(
        {
            CORE: """\
        from dataclasses import dataclass

        @dataclass(frozen=True)
        class Link:
            item_id: int

        @dataclass(frozen=True)
        class Missing:
            pass

        @dataclass(frozen=True)
        class Entry:
            ref: Link | Missing

        def ids(entries: tuple[Entry, ...]) -> tuple[int, ...]:
            return tuple(e.ref.item_id for e in entries if isinstance(e.ref, Link))
    """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "PASS" in result.stdout


def test_trivial_function_is_not_counted_as_a_proof(project: Project, dafny: str) -> None:
    project.write({CORE: "def identity(n: int) -> int:\n    return n\n"})
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "0 passed, 0 failed, 0 blocked, 1 without obligations" in result.stdout
