"""Fixed tuple patterns preserve guards and check payload access."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project


def verify(project: Project, source: str) -> str:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({"pairs.py": source})
    result = project.run(
        "verify", "check", "--auto", "--forbid-all-axioms", "--dafny", dafny, "pairs.py"
    )
    return result.stdout + result.stderr


@pytest.mark.parametrize("wrong", [True, False])
def test_tuple_with_variant_guard(project: Project, wrong: bool) -> None:
    source = """
        from dataclasses import dataclass
        from enum import Enum

        class Action(Enum):
            read = "r"
            skip = "s"

        @dataclass(frozen=True)
        class Present:
            data: str

        @dataclass(frozen=True)
        class Empty:
            pass

        def read(action: Action, item: Present | Empty) -> str:
            match action, item:
                case Action.read, Present(data=s) if len(s) > 0:
                    assert action == Action.read
                    return s[0]
                case _, Empty():
                    return ""
                case _:
                    return "-"
    """
    output = verify(project, source.replace("> 0", ">= 0") if wrong else source)
    assert ("1 failed" if wrong else "1 passed") in output, output


def test_nested_tuple_exhaustiveness(project: Project) -> None:
    output = verify(
        project,
        """
        def missing(pair: tuple[int, tuple[int, bool]]) -> int:
            match pair:
                case a, (b, True):
                    return a + b
    """,
    )
    assert "1 failed" in output and "assertion might not hold" in output, output


@pytest.mark.parametrize("pattern", ["x, *rest", "x, y, z", "x, x", "pair, _"])
def test_unsupported_patterns_stay_blocked(project: Project, pattern: str) -> None:
    output = verify(
        project,
        f"""
        def check(pair: tuple[int, int]) -> int:
            match pair:
                case {pattern}:
                    assert False
                    return 1
                case _:
                    return 0
    """,
    )
    assert "1 blocked" in output, output


def test_none_slot_reaches_singleton_pattern(project: Project) -> None:
    output = verify(
        project,
        """
        def check(pair: tuple[None, int]) -> int:
            match pair:
                case None, _:
                    assert False
                    return 1
                case _:
                    return 0
        """,
    )
    assert "1 failed" in output and "assertion might not hold" in output, output
