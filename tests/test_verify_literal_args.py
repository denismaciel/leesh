"""Use runtime typing.Literal choices without treating arbitrary aliases as tuples."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project


def verify(project: Project, source: str) -> str:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write(
        {
            "choices.py": """
            import typing as t
            Shade = t.Literal["red", "blue", "red"]
        """,
            "logic.py": source,
        }
    )
    result = project.run(
        "verify", "check", "--auto", "--forbid-all-axioms", "--dafny", dafny, "logic.py"
    )
    return result.stdout + result.stderr


def test_literal_argument_order_and_duplicates(project: Project) -> None:
    output = verify(
        project,
        """
        from typing import Literal, get_args as options
        from choices import Shade as Color

        def check() -> None:
            values = options(Color)
            assert len(values) == 2
            assert values[0] == "red"
            assert values[1] == "blue"
            assert options(Literal["a"])[0] == "a"

        def wrong() -> None:
            assert options(Color)[0] == "blue"
    """,
    )
    assert "PASS logic::check " in output, output
    assert "FAIL logic::wrong " in output, output


def test_reject_runtime_alias_and_shadowed_value(project: Project) -> None:
    output = verify(
        project,
        """
        from typing import Literal, get_args
        from choices import Shade
        type Alias = Literal["a", "b"]

        def alias() -> int:
            return len(get_args(Alias))

        def shadow(Shade: str) -> int:
            return len(get_args(Shade))
    """,
    )
    assert "BLOCKED logic.py::alias" in output, output
    assert "BLOCKED logic.py::shadow" in output, output
