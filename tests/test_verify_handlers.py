"""One protected call. The fallback runs only for an error it catches."""

from __future__ import annotations

import textwrap

import pytest
from conftest import Project
from test_verify_results import verify

HELPER = """\
def positive(n: int) -> int:
    if n <= 0:
        raise ValueError("nonpositive")
    return n

"""


@pytest.mark.parametrize("handler", ["ValueError", "(TypeError, ValueError)", "Exception"])
@pytest.mark.parametrize("valid", [True, False])
def test_catch_and_continue(project: Project, handler: str, valid: bool) -> None:
    code, output = verify(
        project,
        HELPER
        + textwrap.dedent(f"""\
        def outer(n: int) -> int:
            try:
                x = positive(n)
            except {handler}:
                x = {1 if valid else 0}
            return 10 // x
        """),
    )
    assert code == int(not valid) and ("1 passed" if valid else "FAIL") in output, output


@pytest.mark.parametrize("valid", [True, False])
def test_protected_return(project: Project, valid: bool) -> None:
    code, output = verify(
        project,
        HELPER
        + textwrap.dedent(f"""\
        def outer(n: int) -> int:
            try:
                return positive(n)
            except ValueError:
                assert n <= {0 if valid else -1}
                return 0
        """),
    )
    assert code == int(not valid) and ("1 passed" if valid else "FAIL") in output, output


@pytest.mark.parametrize(
    "handler", ["TypeError", "ValueError as exc", "LookupError", "* ValueError"]
)
@pytest.mark.parametrize("expr", ["Kind(raw)", "UUID(raw)"])
def test_no_fallback_for_wrong_handler(project: Project, expr: str, handler: str) -> None:
    status, output = verify(
        project,
        f"""\
        from enum import StrEnum
        from uuid import UUID
        class Kind(StrEnum):
            A = "a"
            B = "b"

        def outer(raw: str) -> {expr.split("(")[0]} | None:
            try:
                return {expr}
            except {handler}:
                return None
        """,
    )
    assert status == 1 and "BLOCKED" in output and "handler" in output, output


def test_shadowed_handler(project: Project) -> None:
    code, output = verify(
        project,
        HELPER
        + textwrap.dedent("""\
        def outer(n: int, ValueError: int) -> int:
            try:
                return positive(n)
            except ValueError:
                return 0
        """),
    )
    assert code == 1 and "shadowed" in output, output


def test_different_error_family(project: Project) -> None:
    code, output = verify(
        project,
        HELPER.replace("ValueError", "TypeError")
        + textwrap.dedent("""\
        def outer(n: int) -> int:
            try:
                return positive(n)
            except ValueError:
                return 0
        """),
    )
    assert code == 1 and "exception family" in output, output
