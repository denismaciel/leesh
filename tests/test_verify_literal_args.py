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


def test_generic_sequence_choices(project: Project) -> None:
    output = verify(
        project,
        """
        from typing import get_args
        from choices import Shade

        def first[T](values: tuple[T, ...]) -> T:
            assert len(values) > 0
            return values[0]

        def check() -> None:
            assert first(get_args(Shade)) == "red"
            assert first((2, 1)) == 2

        def wrong() -> None:
            assert first(get_args(Shade)) == "blue"

        def unsafe(values: tuple[str, ...]) -> str:
            return first(values)
    """,
    )
    assert "PASS logic::check " in output, output
    for target in ("wrong", "unsafe"):
        assert f"FAIL logic::{target} " in output, output


def test_generic_raising_helper_keeps_failure(project: Project) -> None:
    output = verify(
        project,
        """
        from typing import get_args
        from choices import Shade

        def pick[T](values: tuple[T, ...], index: int) -> T:
            if index < 0 or index >= len(values):
                raise ValueError("outside range")
            return values[index]

        def check() -> None:
            value = pick(get_args(Shade), 1)
            assert value == "blue"

        def wrong() -> None:
            value = pick(get_args(Shade), 2)
            assert value == "blue"
    """,
    )
    assert "PASS logic::check " in output, output
    assert "FAIL logic::wrong " in output, output


def test_literal_arguments_keep_tuple_semantics(project: Project) -> None:
    output = verify(
        project,
        """
        from typing import get_args
        from choices import Shade

        def check() -> None:
            values = get_args(Shade)
            assert values == ("red", "blue")

        def mismatch() -> list[str]:
            return get_args(Shade)
    """,
    )
    assert "PASS logic::check " in output, output
    assert "BLOCKED logic.py::mismatch" in output, output
