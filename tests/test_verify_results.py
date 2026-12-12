from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
HELPER = """\
def positive(n: int) -> int:
    if n <= 0:
        raise ValueError("nonpositive")
    return n

"""


def verify(project: Project, source: str) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({CORE: textwrap.dedent(source)})
    result = project.run("verify", "check", "--auto", "--function", "outer", "--dafny", dafny, CORE)
    return result.returncode, result.stdout + result.stderr


@pytest.mark.parametrize(
    "body",
    [
        "return positive(n * n + 1)",
        "return positive(n) if n > 0 else 0",
        "x = positive(n * n + 1)\nassert x > 0\nreturn x",
        "return positive(positive(n * n + 1))",
        "if n > 0:\n    value: int = positive(n)\n    return value\nreturn 0",
        "if n <= 0:\n    raise TypeError()\nreturn positive(n)",
    ],
)
def test_success_where_helper_is_evaluated(project: Project, body: str) -> None:
    status, output = verify(
        project, HELPER + "def outer(n: int) -> int:\n" + textwrap.indent(body, "    ")
    )
    assert status == 0 and "PASS" in output, output


@pytest.mark.parametrize(
    "body",
    [
        "return positive(n)",
        "return positive(n) if n >= 0 else 0",
        "x = positive(n)\nreturn 1",
        "_ = positive(n)\nreturn 1",
        "if n >= 0:\n    value: int = positive(n)\n    return value\nreturn 0",
        "if n < 0:\n    raise TypeError()\nreturn positive(n)",
    ],
)
def test_err_is_not_a_value(project: Project, body: str) -> None:
    status, output = verify(
        project, HELPER + "def outer(n: int) -> int:\n" + textwrap.indent(body, "    ")
    )
    assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize("valid", [True, False])
def test_enum_cast_inside_record(project: Project, valid: bool) -> None:
    status, output = verify(
        project,
        f"""\
        from dataclasses import dataclass
        from enum import StrEnum

        class Reason(StrEnum):
            MISSING = "missing"
            DENIED = "denied"

        class Response(StrEnum):
            MISSING = "missing"
            DENIED = "{"denied" if valid else "different"}"

        @dataclass(frozen=True)
        class Decision:
            reason: Response

        def outer(reason: Reason) -> Decision:
            return Decision(Response(reason.value))
    """,
    )
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


def test_cannot_optimize_away_raising_call(project: Project) -> None:
    status, output = verify(
        project,
        """\
        from dataclasses import dataclass

        @dataclass(frozen=True)
        class Record:
            value: int

        def make(n: int) -> Record:
            if n < 0:
                raise ValueError()
            return Record(n)

        def outer(n: int) -> int:
            if make(n):
                return 1
            return 0
    """,
    )
    assert status == 1 and ("BLOCKED" in output or "assertion might not hold" in output), output


def test_unbound_results_do_not_compare_as_data(project: Project) -> None:
    status, output = verify(
        project, HELPER + "def outer(n: int) -> bool:\n    return positive(n) == positive(n)\n"
    )
    assert status == 1 and "bind a raising call" in output, output


@pytest.mark.parametrize("valid", [True, False])
def test_local_inside_imperative_body(project: Project, valid: bool) -> None:
    status, output = verify(
        project,
        HELPER
        + textwrap.dedent(f"""\
        def outer(xs: list[int]) -> int:
            count = 0
            for n in xs:
                value = positive({"n * n + 1" if valid else "n"})
                count += value
            return count
    """),
    )
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "body", ["positive(n)", "x = positive(n)\nif n == 0:\n    raise ValueError()"]
)
def test_python_test_still_observes_propagated_errors(project: Project, body: str) -> None:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write(
        {
            CORE: HELPER
            + "def validate(n: int) -> None:\n"
            + textwrap.indent(body, "    ")
            + "\n\ndef test_check(n: int) -> None:\n    _ = validate(n)\n    assert True\n"
        }
    )
    result = project.run("verify", "check", "--python-tests", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    assert result.returncode == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize("argument", ["n * n + 1", "n"])
def test_match_checks_helper_success(project: Project, argument: str) -> None:
    status, output = verify(
        project,
        HELPER
        + f"""def outer(n: int) -> int:
    match positive({argument}):
        case 1:
            return 1
        case other:
            assert other > 1
            return other
""",
    )
    if argument == "n":
        assert status == 1 and "assertion might not hold" in output, output
    else:
        assert status == 0 and "PASS" in output, output


@pytest.mark.parametrize("cutoff, valid", [(1, True), (0, False), (-1, False)])
def test_conditional_enum_parser(project: Project, cutoff: int, valid: bool) -> None:
    status, output = verify(
        project,
        f"""\
        from dataclasses import dataclass
        from enum import StrEnum

        class Reason(StrEnum):
            MISSING = "missing"
            DENIED = "denied"

        @dataclass(frozen=True)
        class Decision:
            reason: Reason | None

        def parse(n: int) -> str:
            if n < 0:
                raise ValueError()
            return "missing" if n > 0 else "invalid"

        def outer(n: int) -> Decision:
            return Decision(Reason(parse(n)) if n >= {cutoff} else None)
        """,
    )
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


def test_text_error_propagates_through_enum(project: Project) -> None:
    status, output = verify(
        project,
        """\
        from enum import StrEnum

        class Reason(StrEnum):
            MISSING = "missing"
            DENIED = "denied"

        def parse(n: int) -> str:
            if n <= 0:
                raise ValueError("nonpositive")
            return "missing" if 10 // n > 0 else "denied"

        def outer(n: int) -> Reason:
            return Reason(parse(n))
        """,
    )
    assert status == 0 and "1 passed" in output, output
    generated = next(project.root.rglob("outer.dfy.gen")).read_text()
    assert "match parse(n)" in generated
    assert "case Err(" in generated and "=> Err(error'" in generated
    assert generated.count("parse(n)") == 1


@pytest.mark.parametrize("duration", ["timedelta({}, 0)", "timedelta(seconds={})"])
@pytest.mark.parametrize("offset", [True, False])
@pytest.mark.parametrize("safe", [True, False])
def test_duration_arguments(project: Project, duration: str, offset: bool, safe: bool) -> None:
    arg = "positive(1)" if safe else "positive(n)"
    expr = duration.format(arg)
    result = "datetime" if offset else "timedelta"
    status, output = verify(
        project,
        "from datetime import datetime, timedelta\n"
        + HELPER
        + f"def outer(n: int, now: datetime) -> {result}:\n"
        + f"    return {'now + ' if offset else ''}{expr}\n",
    )
    assert (status == 0) == safe and "BLOCKED" not in output, output


@pytest.mark.parametrize("expr", ["", "now + "])
def test_duplicate_duration_argument(project: Project, expr: str) -> None:
    status, output = verify(
        project,
        "from datetime import datetime, timedelta\n"
        + HELPER
        + f"def outer(n: int, now: datetime) -> {'datetime' if expr else 'timedelta'}:\n"
        + f"    return {expr}timedelta(positive(n), days=1)\n",
    )
    assert status != 0 and "duplicate timedelta argument" in output, output
