"""Plain Enum member identity and its optional boolean payload are distinct."""

from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project


def verify(project: Project, source: str) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({"core.py": textwrap.dedent(source)})
    result = project.run(
        "verify", "check", "--auto", "--function", "check", "--dafny", dafny, "core.py"
    )
    return result.returncode, result.stdout + result.stderr


@pytest.mark.parametrize("valid", [True, False])
def test_boolean_enum_roundtrip(project: Project, valid: bool) -> None:
    status, output = verify(
        project,
        f"""\
        from enum import Enum

        class Answer(Enum):
            NO = False
            YES = True

        def check(value: bool) -> Answer:
            result = Answer(value)
            assert result.value {"==" if valid else "!="} value
            assert Answer.NO
            assert Answer.NO is not Answer.YES
            return result
        """,
    )
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize("valid", [True, False])
def test_nullable_boolean_roundtrip(project: Project, valid: bool) -> None:
    status, output = verify(
        project,
        f"""\
        import enum

        class Answer(enum.Enum):
            EMPTY = None
            YES = True
            NO = False

        def check(answer: Answer) -> Answer:
            result = Answer(answer.value)
            assert result is {" " if valid else "not "}answer
            assert Answer(None) is Answer.EMPTY
            assert Answer.YES.value == True
            assert Answer.NO.value == False
            assert Answer.EMPTY.value is None
            return result
        """,
    )
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "extra",
    [
        "ALIAS = True",
        "ONE = 1",
        "OTHER = 'True'",
        "OTHER = bool(1)",
        "def __bool__(self) -> bool: return False",
        "@property\ndef value(self) -> bool: return False",
        "def _missing_(cls, value: int) -> bool: return True",
    ],
)
def test_unsupported_boolean_enum_stays_blocked(project: Project, extra: str) -> None:
    status, output = verify(
        project,
        "from enum import Enum\nclass Answer(Enum):\n    YES = True\n    NO = False\n"
        + textwrap.indent(extra, "    ")
        + "\n\ndef check(answer: Answer) -> bool:\n    return answer is Answer.YES\n",
    )
    assert status == 1 and "BLOCKED" in output and "non-literal" in output, output


@pytest.mark.parametrize("value", ['"True"', "1", "None"])
def test_unsupported_conversion(project: Project, value: str) -> None:
    status, output = verify(
        project,
        f"""\
        from enum import Enum

        class Answer(Enum):
            YES = True
            NO = False

        def check() -> Answer:
            return Answer({value})
        """,
    )
    assert status == 1 and "unsupported boolean enum constructor" in output, output


def test_total_bool_cast_in_helper(project: Project) -> None:
    status, output = verify(
        project,
        """\
        from enum import Enum

        class Answer(Enum):
            YES = True
            NO = False
            UNKNOWN = None

        def convert(value: bool) -> Answer:
            return Answer(value)

        def check(value: bool) -> bool:
            assert convert(value).value == value
            return convert(value) is Answer.YES
        """,
    )
    assert status == 0 and "PASS" in output, output


def test_reject_text_parser_for_bool_enum(project: Project) -> None:
    status, output = verify(
        project,
        """\
        from enum import Enum

        class Answer(Enum):
            YES = True
            NO = False

        def check(text: str) -> Answer | None:
            try:
                return Answer(text)
            except ValueError:
                return None
        """,
    )
    assert status == 1 and "BLOCKED" in output, output
