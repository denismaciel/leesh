"""Checked callback maps with an explicit input guard."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

CLASSES = "(list, tuple, set, frozenset)"
PARSER = """\
def list_values[T](raw: object, parse: Callable[[object], T]) -> tuple[T, ...]:
    if not isinstance(raw, (list, tuple, set, frozenset)):
        raise ValueError((("", "Input should be a valid list"),))
    return tuple(parse(item) for item in raw)
"""


def verify(
    project: Project,
    parser: str = PARSER,
    *,
    callback: str = "lambda x: x + 1",
    input_type: str = "list[int]",
    check: str = "len(values) == len(xs)",
) -> str:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    source = f"""\
from collections.abc import Callable

{parser}

def increment(value: int) -> int:
    return value + 1

def outer(xs: {input_type}) -> tuple[int, ...]:
    values = list_values(xs, {callback})
    assert {check}
    return values
"""
    project.write({"core.py": source})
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
        "core.py",
    )
    return result.stdout + result.stderr


@pytest.mark.parametrize(
    ("classes", "callback", "input_type"),
    [
        (CLASSES, "lambda x: x + 1", "list[int]"),
        ("list", "increment", "list[int]"),
        ("(list, tuple)", "increment", "tuple[int, ...]"),
    ],
)
def test_preserves_length_and_order(
    project: Project, classes: str, callback: str, input_type: str
) -> None:
    output = verify(
        project,
        PARSER.replace(CLASSES, classes),
        callback=callback,
        input_type=input_type,
        check="len(values) == len(xs) and (not xs or values[0] == xs[0] + 1)",
    )
    assert "PASS " in output, output


def test_wrong_mapped_value_fails(project: Project) -> None:
    output = verify(project, check="not xs or values[0] == xs[0]")
    assert "FAIL " in output, output


def test_unsafe_callback_fails(project: Project) -> None:
    output = verify(project, callback="lambda x: 1 // x")
    assert "FAIL " in output, output


@pytest.mark.parametrize(
    ("classes", "input_type"),
    [
        ("list", "tuple[int, ...]"),
        (CLASSES, "set[int]"),
        (CLASSES, "frozenset[int]"),
    ],
)
def test_unordered_or_rejected_inputs(project: Project, classes: str, input_type: str) -> None:
    output = verify(project, PARSER.replace(CLASSES, classes), input_type=input_type)
    assert "BLOCKED " in output and "known ordered input" in output, output


def test_dynamic_object_must_be_a_list(project: Project) -> None:
    output = verify(project, input_type="object", callback="lambda x: 1", check="len(values) >= 0")
    assert "FAIL " in output and "assertion might not hold" in output, output


def test_parameter_names_do_not_matter(project: Project) -> None:
    renamed = PARSER.replace("raw", "data").replace("parse", "convert").replace("item", "element")
    output = verify(project, renamed)
    assert "PASS " in output, output


@pytest.mark.parametrize(
    "parser",
    [
        PARSER.replace("not isinstance", "isinstance"),
        PARSER.replace("isinstance(raw", "isinstance(parse"),
        PARSER.replace("parse", "tuple"),
        PARSER.replace(CLASSES, "tuple"),
        PARSER.replace("item in raw", "item in raw if item"),
        PARSER.replace("item in raw", "item in raw for y in raw"),
        PARSER.replace("parse(item) for item", "parse(parse) for parse"),
        PARSER.replace("parse(item)", "parse(raw)"),
        PARSER.replace("tuple(parse(item)", "list(parse(item)"),
        PARSER.replace('("", "Input should be a valid list")', '(yield "oops")'),
        PARSER.replace('("", "Input should be a valid list")', "(tuple := list)"),
        "tuple = list\n" + PARSER,
        "isinstance = bool\n" + PARSER,
        "@unknown\n" + PARSER,
        "#@ verify\n" + PARSER,
        PARSER.replace("    return tuple", "    #@ assert false\n    return tuple"),
    ],
)
def test_near_misses_do_not_bypass_parser(project: Project, parser: str) -> None:
    output = verify(project, parser)
    assert "BLOCKED " in output, output
