"""Lambdas passed as callbacks must be total on their declared domains."""

from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project

PRELUDE = """\
from collections.abc import Callable

def apply(x: int, f: Callable[[int], int]) -> int:
    return f(x)
"""


def check(project: Project, source: str) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({"lambda_checks.py": PRELUDE + "\n" + textwrap.dedent(source)})
    p = project.run(
        "verify",
        "check",
        "--auto",
        "--forbid-all-axioms",
        "--function",
        "check",
        "--dafny",
        dafny,
        "lambda_checks.py",
    )
    return p.returncode, p.stdout + p.stderr


@pytest.mark.parametrize("valid", [True, False])
def test_distinct_lambdas_and_parameter_shadowing(project: Project, valid: bool) -> None:
    code, output = check(
        project,
        f"""\
        def add_one(n: int) -> int:
            return n + 1

        def check(x: int) -> int:
            left = apply(x, lambda x: add_one(x))
            right = apply(x, lambda x, /: x - 1)
            assert left - right == {2 if valid else 3}
            return left
        """,
    )
    if valid:
        assert code == 0 and "1 passed" in output, output
    else:
        assert code == 1 and "assertion might not hold" in output, output


def test_multiple_and_zero_arguments(project: Project) -> None:
    code, output = check(
        project,
        """\
        def both(f: Callable[[str, int], int], initial: Callable[[], int]) -> int:
            return f("hello", initial())

        def check() -> int:
            result = both(lambda text, x: len(text) + x, lambda: 4)
            assert result == 9
            return result
        """,
    )
    assert code == 0 and "1 passed" in output, output


@pytest.mark.parametrize("guard", ["", " if x != 0 else 0"])
def test_total_even_when_called_only_at_one(project: Project, guard: str) -> None:
    code, output = check(
        project,
        f"""\
        def check() -> int:
            return apply(1, lambda x: 10 // x{guard})
        """,
    )
    if guard:
        assert code == 0 and "1 passed" in output, output
    else:
        assert code == 1 and "FAIL" in output and "precondition could not be proved" in output, (
            output
        )


@pytest.mark.parametrize(
    ("callback", "reason"),
    [
        ("lambda x: x + offset", "captures"),
        ("lambda x: x + late", "captures"),
        ("lambda x: x + len('a')", "captures"),
        ("lambda x=1: x", "positional signature"),
        ("lambda *, x: x", "positional signature"),
        ("lambda x, y: x", "positional signature"),
        ("lambda *args: 1", "positional signature"),
        ("lambda x: str(x)", "lambda callback result"),
        ("lambda x: (y := x)", "pure expression"),
        ("lambda x: risky(x)", "non-raising"),
        ("lambda apply: apply(2)", "non-callable lambda parameter"),
    ],
)
def test_block_unmodeled_lambda(project: Project, callback: str, reason: str) -> None:
    code, output = check(
        project,
        f"""\
        late = 41

        def risky(n: int) -> int:
            if n < 0:
                raise ValueError()
            return n

        def check(offset: int, len: int) -> int:
            result = apply(2, {callback})
            late = 7
            return result
        """,
    )
    assert code == 1 and "BLOCKED" in output and reason in output, output


def test_optional_callback_result(project: Project) -> None:
    code, output = check(
        project,
        """\
        def maybe(f: Callable[[int], int | None]) -> int | None:
            return f(4)

        def check() -> bool:
            assert maybe(lambda x: None) is None
            assert maybe(lambda x: x + 1) == 5
            return True
        """,
    )
    assert code == 0 and "1 passed" in output, output
