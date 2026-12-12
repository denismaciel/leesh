from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"


def emit(project: Project, source: str) -> str:
    project.manifest("[verify]\nforbid_auto_axioms = true\n")
    project.write({CORE: source})
    out = project.root / "verify-out"
    result = project.run("verify", "gen", "--out", str(out), CORE)
    assert result.returncode == 0, result.stdout + result.stderr
    return (out / "example/domains/orders/core.dfy.gen").read_text()


def verify(project: Project, *, succeeds: bool) -> None:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    result = project.run("verify", "check", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    if succeeds:
        assert result.returncode == 0, output
        assert "PASS" in output
    else:
        assert result.returncode == 1, output
        assert "assertion might not hold" in output, output


def test_assertions_narrow_and_verify_implicit_none(project: Project) -> None:
    generated = emit(
        project,
        """\
        #@ verify
        def property_test(x: int) -> None:
            assert x * x >= 0, "square"
            assert x == x

        #@ verify
        #@ requires x is not None
        def unwrap(x: int | None) -> int:
            assert x is not None
            return x + 1

        #@ verify
        def increment(x: int) -> None:
            y = x
            y += 1
            assert y > x
        """,
    )
    assert "function property_test" in generated
    assert "method increment" in generated
    assert generated.count("assert assert_test_") == 4
    verify(project, succeeds=True)


@pytest.mark.parametrize("operation", ["y = x", "y = x\n    y += 1"])
def test_assert_is_proved_in_functions_and_methods(project: Project, operation: str) -> None:
    generated = emit(
        project,
        f"#@ verify\ndef bad(x: int) -> None:\n    {operation}\n    assert y > 0\n",
    )
    assert "assert assert_test_" in generated
    verify(project, succeeds=False)


def test_prove_unreachable_in_function_and_method(project: Project) -> None:
    generated = emit(
        project,
        """\
        import typing as t
        from typing import assert_never as absurd

        #@ verify
        def exhaustive(x: int) -> int:
            if x < 0:
                return -x
            if x >= 0:
                return x
            absurd(x)

        #@ verify
        def exhaustive_method(x: int) -> int:
            y = x
            y += 1
            if y > x:
                return y
            t.assert_never(y)
        """,
    )
    assert generated.count("assert false;") == 2
    verify(project, succeeds=True)


@pytest.mark.parametrize("operation", ["y = x", "y = x\n    y += 1"])
def test_partial_match_fails_at_assert_never(project: Project, operation: str) -> None:
    generated = emit(
        project,
        "from typing import assert_never\n"
        "#@ verify\n"
        "def incomplete(x: int) -> int:\n"
        f"    {operation}\n"
        "    match y:\n"
        "        case 0:\n"
        "            return 0\n"
        "        case _ as missing:\n"
        "            assert_never(missing)\n",
    )
    assert "assert false;" in generated
    verify(project, succeeds=False)


def test_unsupported_assertion_cannot_be_ignored(project: Project) -> None:
    project.write(
        {CORE: "#@ verify\ndef bad(x: int) -> int:\n    assert eval('x')\n    return x\n"}
    )
    result = project.run("verify", "gen", CORE)
    assert result.returncode != 0
    assert "eval" in result.stdout + result.stderr


def test_terminal_false_and_capture_in_exhaustive_union(project: Project) -> None:
    generated = emit(
        project,
        """\
        from dataclasses import dataclass
        from typing import assert_never

        @dataclass(frozen=True)
        class Ok:
            value: int

        @dataclass(frozen=True)
        class Error:
            detail: str

        #@ verify
        def value_or_zero(result: Ok | Error) -> int:
            match result:
                case Ok(value=value):
                    return value
                case Error():
                    return 0
                case _ as impossible:
                    assert_never(impossible)

        #@ verify
        def total(x: int) -> int:
            if x == x:
                return x
            assert False, "unreachable"
        """,
    )
    assert generated.count("assert false;") == 2
    verify(project, succeeds=True)


def test_unit_assertion_helper_keeps_call_preconditions(project: Project) -> None:
    generated = emit(
        project,
        """\
        #@ verify
        #@ requires x > 0
        def guard(x: int) -> None:
            assert x > 0

        #@ verify
        def call(x: int) -> int:
            guard(x)
            return x

        #@ verify
        def call_method(x: int) -> int:
            y = x
            y += 1
            guard(y)
            return y
        """,
    )
    assert "guard(x)" in generated
    assert "guard(y)" in generated
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    result = project.run("verify", "check", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    assert result.returncode == 1, output
    assert output.count("precondition") >= 2, output


def test_nested_boolean_comparisons_are_not_dafny_chains(project: Project) -> None:
    generated = emit(
        project,
        """\
        #@ verify
        def equivalence(answer: bool | None, a: int, b: int) -> None:
            assert (answer is False) == (answer == False)
            assert (a < b) == (b > a)
        """,
    )
    assert "(a < b) == (b > a)" in generated
    verify(project, succeeds=True)
