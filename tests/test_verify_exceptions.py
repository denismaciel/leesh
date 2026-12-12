from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
HELPER = "src/example/domains/orders/validation.py"
VALIDATION = """\
    class FieldError(ValueError):
        def __init__(self, errors: tuple[tuple[str, str], ...]) -> None:
            super().__init__(
                "; ".join(f"{path}: {message}" if path else message for path, message in errors)
            )
            self.errors = errors

    def checked(text: str) -> str:
        if not text:
            raise FieldError((("", "missing"), ("name", "expected text")))
        return text
"""
OUTER = """\
    from example.domains.orders.validation import checked

    def outer(text: str) -> str:
        value = checked(text)
        assert value == text
        if value == "reserved":
            raise ValueError()
        return value
"""


@pytest.fixture
def dafny() -> str:
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


def verify(project: Project, dafny: str, validation: str = VALIDATION) -> tuple[int, str]:
    project.write({HELPER: validation, CORE: OUTER})
    result = project.run(
        "verify",
        "check",
        "--auto",
        "--function",
        "outer",
        "--out",
        str(project.root / "out"),
        "--dafny",
        dafny,
        CORE,
    )
    return result.returncode, result.stdout + result.stderr


def test_propagation_retains_class_message_and_original_pairs(project: Project, dafny: str) -> None:
    status, output = verify(project, dafny)
    assert status == 0 and "PASS" in output, output
    code = next((project.root / "out").rglob("outer.dfy.gen")).read_text()
    assert "case Err(err) => Err(err)" in code
    assert 'ValueError("", "builtins.ValueError", false, [], None)' in code
    assert (
        'ValueError("missing; name: expected text", '
        '"example.domains.orders.validation.FieldError", '
        'true, [("", "missing"), ("name", "expected text")], None)' in code
    )


def test_plain_subclass_retains_empty_argument(project: Project, dafny: str) -> None:
    status, output = verify(
        project,
        dafny,
        """\
        class TextError(ValueError):
            pass

        class EmptyError(TextError):
            pass

        def checked(text: str) -> str:
            if not text:
                raise EmptyError("")
            return text
    """,
    )
    assert status == 0, output
    code = next((project.root / "out").rglob("outer.dfy.gen")).read_text()
    assert 'validation.EmptyError", true, [], None)' in code


@pytest.mark.parametrize("text", ["", "reserved", "safe"])
def test_propagated_base_and_subclass_still_fail_python_tests(
    project: Project, dafny: str, text: str
) -> None:
    test = "tests/test_validation.py"
    project.write(
        {
            CORE: OUTER,
            HELPER: VALIDATION,
            test: f"""\
        from example.domains.orders.core import outer

        def test_valid():
            value = outer({text!r})
            assert value == {text!r}
    """,
        }
    )
    result = project.run("verify", "check", "--python-tests", "--dafny", dafny, test)
    output = result.stdout + result.stderr
    if text == "safe":
        assert result.returncode == 0 and "PASS" in output, output
    else:
        assert result.returncode == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "change",
    [
        ("self.errors = errors", "self.errors = errors[::-1]"),
        ("self.errors = errors", "self.errors = errors\n            extra()"),
        ('"; ".join', '", ".join'),
        ('("name", "expected text")', '("name", text)'),
        ('("name", "expected text")', '("name", 123)'),
        ('("name", "expected text")', '("bad",)'),
        ("class FieldError", "super = fake\n    class FieldError"),
        ("class FieldError", "ValueError = fake\n    class FieldError"),
        ("class FieldError", "@custom\n    class FieldError"),
        ("FieldError(ValueError)", "FieldError(ValueError, Other)"),
        ("FieldError(ValueError)", "FieldError(Other, ValueError)"),
        ('("name", "expected text")))', '("name", "expected text"))) from cause'),
    ],
)
def test_unmodeled_subclass_is_blocked(
    project: Project, dafny: str, change: tuple[str, str]
) -> None:
    status, output = verify(project, dafny, VALIDATION.replace(*change))
    assert status == 1 and "BLOCKED" in output and "ValueError" in output, output


ENUM_ERROR = """\
    from enum import StrEnum

    class Reason(StrEnum):
        EMPTY = "empty"
        RESERVED = "reserved"

    class Other(StrEnum):
        EMPTY = "empty"

    class TextError(ValueError):
        def __init__(self, reason: Reason) -> None:
            self.code = reason
            super().__init__("required" if reason == Reason.EMPTY else "unavailable")

    def checked(text: str) -> str:
        if not text:
            raise TextError(Reason.EMPTY)
        if text == "reserved":
            raise TextError(Reason.RESERVED)
        return text
"""


def test_enum_payload_preserves_both_messages_and_members(project: Project, dafny: str) -> None:
    status, output = verify(project, dafny, ENUM_ERROR)
    assert status == 0 and "PASS" in output, output
    code = next((project.root / "out").rglob("outer.dfy.gen")).read_text()
    for message, member in [("required", "EMPTY"), ("unavailable", "RESERVED")]:
        assert (
            f'ValueError("{message}", "example.domains.orders.validation.TextError", true, [], '
            'Some(("code", "example.domains.orders.validation.Reason", '
            f'"{member}", "{member.lower()}")))'
        ) in code


@pytest.mark.parametrize(
    "change",
    [
        ("self.code = reason", "self.code = reason\n            extra()"),
        ("self.code = reason", "self.args = reason"),
        ("reason == Reason.EMPTY", "reason != Reason.EMPTY"),
        ("reason == Reason.EMPTY", "reason == Reason.UNKNOWN"),
        ('else "unavailable"', "else message()"),
        ('RESERVED = "reserved"', 'RESERVED = "empty"'),
        ('RESERVED = "reserved"', "RESERVED = auto()"),
        ("TextError(Reason.EMPTY)", "TextError(Other.EMPTY)"),
        ("TextError(Reason.EMPTY)", "TextError(Reason.UNKNOWN)"),
        ("TextError(Reason.EMPTY)", "TextError(text)"),
        ("TextError(Reason.EMPTY)", "TextError(Reason.EMPTY) from cause"),
        ("if not text:", "Reason = text\n        if not text:"),
    ],
)
def test_unmodeled_enum_payload_is_blocked(
    project: Project, dafny: str, change: tuple[str, str]
) -> None:
    status, output = verify(project, dafny, ENUM_ERROR.replace(*change))
    assert status == 1 and "BLOCKED" in output, output


@pytest.mark.parametrize(
    ("first", "second"),
    [
        ("TypeError", "ValueError"),
        ("ValueError", "TypeError"),
        ("TypeError", "LookupError"),
    ],
)
def test_incompatible_errors_keep_their_own_type(
    project: Project, dafny: str, first: str, second: str
) -> None:
    project.write(
        {
            CORE: f"""
                def choose(n: int) -> int:
                    if n < 0:
                        raise {first}("negative")
                    if n == 0:
                        raise {second}("zero")
                    return n
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    assert "BLOCKED" in output and "mixed exception families" in output, output


def test_exception_arguments_cannot_disappear(project: Project, dafny: str) -> None:
    project.write(
        {
            CORE: """
                def validate(n: int) -> int:
                    if n <= 0:
                        raise TypeError("negative", 1 // n)
                    return n
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    assert "BLOCKED" in output and "unsupported exception payload" in output, output
