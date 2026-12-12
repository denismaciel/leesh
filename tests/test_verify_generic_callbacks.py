"""Infer callback result types and check optional calls on their executed branch."""

from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project

PRELUDE = """\
from collections.abc import Callable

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


@pytest.mark.parametrize("expected", [True, False])
def test_generic_callbacks(project: Project, expected: bool) -> None:
    code, output = check(
        project,
        f"""\
        def transform[T](n: int, fn: Callable[[int], T]) -> T:
            return fn(n)

        def positive(n: int) -> bool:
            return n > 0

        def check() -> bool:
            assert transform(3, lambda n: n + 4) == 7
            assert transform(3, positive) == {expected}
            return True
        """,
    )
    assert code == int(not expected) and ("1 passed" if expected else "FAIL") in output, output


def test_inconsistent_results(project: Project) -> None:
    code, output = check(
        project,
        """\
        def first[T](f: Callable[[int], T], g: Callable[[int], T]) -> T:
            return f(0)

        def check() -> int:
            return first(lambda x: x, lambda x: x > 0)
        """,
    )
    assert code == 1 and "inconsistent generic result types" in output, output


@pytest.mark.parametrize("callback", ["lambda x: 10 // x", "parse"])
@pytest.mark.parametrize("guard", [True, False])
def test_optional_branch(project: Project, callback: str, guard: bool) -> None:
    code, output = check(
        project,
        f"""\
        def optional[T](raw: object, f: Callable[[object], T]) -> T | None:
            return None if raw is None else f(raw)

        def parse(x: int) -> int:
            if x == 0:
                raise ValueError()
            return 10 // x

        def check(n: int | None) -> bool:
            if n is not None and n == 0 and {guard}:
                return True
            result = optional(n, {callback})
            if n is None:
                assert result is None
            else:
                assert result == 10 // n
            return True
        """,
    )
    assert code == int(not guard) and ("1 passed" if guard else "FAIL") in output, output


@pytest.mark.parametrize("body", ["f(x) if x is None else None", "f(x)"])
def test_other_control_flow(project: Project, body: str) -> None:
    code, output = check(
        project,
        f"""\
        def other[T](x: object, f: Callable[[object], T]) -> T | None:
            return {body}

        def check() -> bool:
            result = other(None, lambda x: 1)
            assert result is None
            return True
        """,
    )
    assert code == 1 and "1 passed" not in output, output


@pytest.mark.parametrize("shadow", ["parse", "optional"])
def test_later_local_binding(project: Project, shadow: str) -> None:
    code, output = check(
        project,
        f"""\
        def optional[T](x: object, f: Callable[[object], T]) -> T | None:
            return f(x) if x is not None else None

        def parse(n: int) -> int:
            return n

        def check() -> bool:
            result = optional(1, parse)
            {shadow} = 3
            return True
        """,
    )
    assert code == 1 and "shadowed" in output, output


@pytest.mark.parametrize("guard", [True, False])
def test_optional_choice(project: Project, guard: bool) -> None:
    code, output = check(
        project,
        f"""\
        from typing import Literal, get_args
        Item = Literal["red", "blue"]

        def optional[T](x: object, f: Callable[[object], T]) -> T | None:
            return f(x) if x is not None else None

        def choose[T](raw: object, options: tuple[T, ...]) -> T:
            for item in options:
                if raw == item:
                    return item
            raise ValueError()

        def check(s: str | None) -> bool:
            if s is not None and s != "red" and {guard}:
                return True
            result = optional(s, lambda x: choose(x, get_args(Item)))
            assert result == s
            return True
        """,
    )
    assert code == int(not guard) and ("1 passed" if guard else "FAIL") in output, output


@pytest.mark.parametrize("lookup", ['{"key": None}', "{}"])
def test_optional_dynamic_null(project: Project, lookup: str) -> None:
    code, output = check(
        project,
        f"""\
        def optional[T](x: object, f: Callable[[object], T]) -> T | None:
            return f(x) if x is not None else None

        def check() -> bool:
            data: dict[str, object] = {lookup}
            result = optional(data.get("key"), lambda x: 7)
            assert result is None
            return True
        """,
    )
    assert code == 0 and "1 passed" in output, output


def test_optional_evaluates_argument(project: Project) -> None:
    code, output = check(
        project,
        """\
        def optional[T](x: object, f: Callable[[object], T]) -> T | None:
            return f(x) if x is not None else None

        def check(n: int) -> bool:
            result = optional(1 // n, lambda x: 7)
            return True
        """,
    )
    assert code == 1 and "FAIL" in output, output
