"""Callbacks must not become trusted total functions from annotations alone."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project


@pytest.fixture
def dafny() -> str:
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


@pytest.mark.parametrize("module", ["typing", "collections.abc"])
@pytest.mark.parametrize("valid", [True, False])
def test_named_callback_is_checked_at_each_call(
    project: Project, dafny: str, module: str, valid: bool
) -> None:
    project.write(
        {
            "helpers.py": f"""\
                from {module} import Callable

                type Measure = Callable[[str], int]

                def measure(text: str) -> int:
                    return len(text)

                def apply(text: str, fn: Measure) -> int:
                    return fn(text)
            """,
            "test_apply.py": f"""\
                from helpers import apply, measure

                def test_length(text: str) -> None:
                    assert apply(text, measure) == len(text) + {0 if valid else 1}
            """,
        }
    )
    result = project.run("verify", "check", "--python-tests", "--dafny", dafny, "test_apply.py")
    output = result.stdout + result.stderr
    if valid:
        assert result.returncode == 0 and "PASS" in output, output
    else:
        assert result.returncode == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    ("annotation", "body", "reason"),
    [
        ("Callable[[str], int]", 'return callback("hi")', "no statically verified"),
        ("Callable[[], int]", "return callback()", "no statically verified"),
        ("Callable[..., int]", "return callback()", "explicit list"),
        ("Callable[[str], int] | None", "return int(callback == None)", "optional callback"),
        ("Callable[[str], int]", "return int(callback == callback)", "opaque value"),
    ],
)
def test_unknown_callback_is_not_assumed_safe(
    project: Project, dafny: str, annotation: str, body: str, reason: str
) -> None:
    project.write(
        {
            "core.py": f"""\
                from typing import Callable

                def run(callback: {annotation}) -> int:
                    {body}
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "core.py")
    output = result.stdout + result.stderr
    assert result.returncode == 1 and "BLOCKED" in output and reason in output, output


@pytest.mark.parametrize("valid", [True, False])
def test_constant_callback_table(project: Project, dafny: str, valid: bool) -> None:
    project.write(
        {
            "core.py": f"""\
                from collections.abc import Callable

                type Measure = Callable[[str], int]

                def measure(text: str) -> int:
                    return len(text)

                TABLE: dict[str, Measure] = {{"size": measure}}

                def check(text: str) -> int:
                    fn = TABLE.get("size")
                    if fn is None:
                        return -1
                    length = fn(text)
                    assert length == len(text) + {0 if valid else 1}
                    return length
            """
        }
    )
    result = project.run(
        "verify", "check", "--auto", "--dafny", dafny, "core.py", "--function", "check"
    )
    output = result.stdout + result.stderr
    if valid:
        assert result.returncode == 0 and "PASS" in output, output
    else:
        assert result.returncode == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    ("definition", "reason"),
    [
        ("def f(x: str) -> int: return 1", "matching positional signature"),
        ("def f(*, x: int) -> int: return x", "unsupported callback signature"),
        ("def f(x: int) -> int: return 1 // x", "subset constraints"),
    ],
)
def test_callback_body_and_signature_must_verify(
    project: Project, dafny: str, definition: str, reason: str
) -> None:
    project.write(
        {
            "test_apply.py": f"""\
                from typing import Callable

                {definition}

                def apply(x: int, fn: Callable[[int], int]) -> int:
                    return fn(x)

                def test_apply(x: int) -> None:
                    assert apply(x, f) == apply(x, f)
            """
        }
    )
    result = project.run("verify", "check", "--python-tests", "--dafny", dafny, "test_apply.py")
    output = result.stdout + result.stderr
    assert result.returncode == 1 and reason in output, output


@pytest.mark.parametrize("valid", [True, False])
def test_generic_constructor_callback(project: Project, dafny: str, valid: bool) -> None:
    project.write(
        {
            "models.py": """\
                from dataclasses import dataclass

                @dataclass(frozen=True, slots=True)
                class Title:
                    value: str
            """,
            "core.py": f"""\
                from collections.abc import Callable
                from dataclasses import dataclass
                from models import Title

                @dataclass(frozen=True)
                class Parsed[T]:
                    item: T

                def parse[T](text: str, constructor: Callable[[str], T]) -> Parsed[T]:
                    return Parsed(constructor(text))

                def check(text: str) -> Parsed[Title]:
                    parsed = parse(text, constructor=Title)
                    assert len(parsed.item.value) == len(text) + {0 if valid else 1}
                    return parsed
            """,
        }
    )
    result = project.run(
        "verify", "check", "--auto", "--function", "check", "--dafny", dafny, "core.py"
    )
    output = result.stdout + result.stderr
    if valid:
        assert result.returncode == 0 and "PASS" in output, output
    else:
        assert result.returncode == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    ("options", "body", "reason"),
    [
        ("", "if self.value < 0: raise ValueError()", "assertion might not hold"),
        ("", "print(self.value)", "unrecognized __post_init__"),
        (", kw_only=True", "pass", "matching positional signature"),
    ],
)
def test_constructor_callback_requires_total_checked_body(
    project: Project, dafny: str, options: str, body: str, reason: str
) -> None:
    project.write(
        {
            "core.py": f"""\
                from typing import Callable
                from dataclasses import dataclass

                @dataclass(frozen=True{options})
                class Number:
                    value: int

                    def __post_init__(self) -> None:
                        {body}

                def apply(n: int, constructor: Callable[[int], Number]) -> Number:
                    return constructor(n)

                def check(n: int) -> Number:
                    return apply(n, Number)
            """,
        }
    )
    result = project.run(
        "verify", "check", "--auto", "--function", "check", "--dafny", dafny, "core.py"
    )
    output = result.stdout + result.stderr
    assert result.returncode == 1 and reason in output, output
