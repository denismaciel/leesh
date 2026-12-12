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


CONTEXT = """\
    from enum import StrEnum

    class Reason(StrEnum):
        INVALID = "invalid"
        FINISHED = "finished"

    class ServiceError(Exception):
        status: int = 500
        retryable: bool = True

        def __init__(self, message: str, **context: object) -> None:
            super().__init__(message)
            self.context = context

    class StateError(ServiceError):
        status = 409
        code = "CONFLICT"

        def __init__(self, reason: Reason, message: str) -> None:
            super().__init__(message, reason=reason.value)
            self.reason = reason

    class RequestError(ServiceError):
        def __init__(self, message: str = "required", **context: object) -> None:
            super().__init__(message, **context)

    def validate(items: list[Reason], n: int) -> int:
        if n < 0:
            raise ValueError("negative")
        if items:
            raise StateError(items[0], "invalid state")
        if not n:
            raise RequestError(count=n, labels=["first"], active=False)
        return n
"""


def verify_context(project: Project, dafny: str, source: str) -> tuple[int, str]:
    project.write({CORE: source})
    result = project.run(
        "verify",
        "check",
        "--auto",
        "--function",
        "validate",
        "--out",
        str(project.root / "out"),
        "--dafny",
        dafny,
        CORE,
    )
    return result.returncode, result.stdout + result.stderr


def test_context_errors_keep_enum_argument_metadata_and_named_values(
    project: Project, dafny: str
) -> None:
    status, output = verify_context(project, dafny, CONTEXT)
    assert status == 0 and "PASS" in output, output
    code = next((project.root / "out").rglob("validate.dfy.gen")).read_text()
    assert 'PythonException("negative", "builtins.ValueError"' in code
    assert 'PythonException("invalid state", "example.domains.orders.core.StateError"' in code
    assert 'Some(("reason", "example.domains.orders.core.Reason", (match items[0]' in code
    assert '("reason", Some(Reason_value(items[0]))' in code
    assert '("status", None, Some(409)' in code
    assert '("code", Some("CONFLICT")' in code
    assert '("retryable", None, None, Some(true)' in code
    assert 'PythonException("required", "example.domains.orders.core.RequestError"' in code
    assert '("count", None, Some(n)' in code
    assert '("labels", None, None, None, Some(["first"])' in code
    assert '("active", None, None, Some(false)' in code


@pytest.mark.parametrize(
    "change",
    [
        ("self.context = context", "self.context = {}"),
        ("self.reason = reason", "self.reason = Reason.FINISHED"),
        ("reason=reason.value", "reason=reason.name"),
        ("message, **context)", "message)"),
        ("status = 409", "status = compute()"),
        ("items[0]", "Reason.MISSING"),
        ("items[0]", '"invalid"'),
        ("count=n", "count={1: n}"),
        ("count=n", "**values"),
        ("active=False)", "active=False) from cause"),
        ("active=False)", "active=False, self=n)"),
        ("raise ValueError", "raise TypeError"),
    ],
)
def test_incomplete_exception_context_blocks_proof(
    project: Project, dafny: str, change: tuple[str, str]
) -> None:
    status, output = verify_context(project, dafny, CONTEXT.replace(*change))
    assert status == 1 and "BLOCKED" in output, output


@pytest.mark.parametrize("change", [("count=n", "count=1 // n"), ("items[0]", "items[1]")])
def test_exception_payload_still_checks_preconditions(
    project: Project, dafny: str, change: tuple[str, str]
) -> None:
    status, output = verify_context(project, dafny, CONTEXT.replace(*change))
    assert status == 1 and "FAIL" in output and "BLOCKED" not in output, output
