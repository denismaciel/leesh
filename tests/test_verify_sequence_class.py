"""List and tuple equality requires more than identical sequence contents."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project


@pytest.mark.parametrize(
    ("expr", "expected"),
    [
        ("items == [n]", "PASS"),
        ("items == (n,)", "BLOCKED"),
        ("pair == (n,)", "PASS"),
        ("pair == [n]", "BLOCKED"),
        ("pair != (n,)", "FAIL"),
        ("mixed == [n]", "BLOCKED"),
        ("tuple(items) == pair", "PASS"),
        ("tuple(items) == list(pair)", "BLOCKED"),
    ],
)
def test_preserve_sequence_class(project: Project, expr: str, expected: str) -> None:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write(
        {
            "core.py": f"""
                def singleton(n: int) -> tuple[int, ...]:
                    return (n,)

                def check(n: int, flag: bool) -> int:
                    items = [n]
                    value = singleton(n)
                    pair = value
                    mixed = items if flag else pair
                    assert {expr}
                    return n
            """
        }
    )
    result = project.run(
        "verify", "check", "--auto", "--function", "check", "--dafny", dafny, "core.py"
    )
    output = result.stdout + result.stderr
    assert expected + " " in output, output


@pytest.mark.parametrize(
    "implementation",
    [
        "return [1]",
        "return build((1,))",
        "return build(xs=(1,))",
    ],
)
def test_incompatible_annotation_stays_blocked(project: Project, implementation: str) -> None:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write(
        {
            "core.py": f"""
                def build(xs: list[int]) -> tuple[int, ...]:
                    assert xs == [1]
                    return tuple(xs)

                def run() -> tuple[int, ...]:
                    {implementation}

                def check() -> bool:
                    assert run() == (1,)
                    return True
            """
        }
    )
    result = project.run(
        "verify", "check", "--auto", "--function", "check", "--dafny", dafny, "core.py"
    )
    output = result.stdout + result.stderr
    assert "BLOCKED " in output and "changes Python sequence class" in output, output


@pytest.mark.parametrize(
    ("expr", "expected"),
    [
        ("left == (n,) and right == [n]", "PASS"),
        ("left == [n]", "BLOCKED"),
        ("right == (n,)", "BLOCKED"),
        ("row.values == tuple(row.values)", "PASS"),
        ("row.values == list(row.values)", "BLOCKED"),
    ],
)
def test_unpack_and_fields(project: Project, expr: str, expected: str) -> None:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write(
        {
            "core.py": f"""
                from dataclasses import dataclass

                @dataclass(frozen=True)
                class Row:
                    values: tuple[int, ...]

                def check(n: int, row: Row) -> int:
                    left = [n]
                    right = (n,)
                    left, right = right, left
                    assert {expr}
                    return n
            """
        }
    )
    result = project.run(
        "verify", "check", "--auto", "--function", "check", "--dafny", dafny, "core.py"
    )
    output = result.stdout + result.stderr
    assert expected + " " in output, output


@pytest.mark.parametrize(
    ("expr", "expected"),
    [
        ("items == pair", "BLOCKED"),
        ("items == (n,)", "BLOCKED"),
        ("pair == [n]", "BLOCKED"),
        ("items == items", "PASS"),
        ("pair == pair", "PASS"),
    ],
)
def test_optional_sequence_class(project: Project, expr: str, expected: str) -> None:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write(
        {
            "core.py": f"""
                from typing import Optional

                def check(n: int, items: list[int] | None, pair: Optional[tuple[int, ...]]) -> int:
                    assert {expr}
                    return n
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "core.py")
    output = result.stdout + result.stderr
    assert expected + " " in output, output
