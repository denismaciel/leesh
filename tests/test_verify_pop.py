"""Private map updates and Python's eager pop defaults."""

from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project

HELPERS = """\
def copied(raw: dict[str, str]) -> dict[str, str]:
    return {key: value for key, value in raw.items()}

def borrowed(raw: dict[str, str]) -> dict[str, str]:
    return raw

def checked(value: str | None) -> str:
    if value is None:
        raise ValueError()
    return value

"""


def verify(project: Project, body: str, helpers: str = HELPERS) -> str:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    source = helpers + "def outer(raw: dict[str,str]) -> str:\n" + textwrap.indent(body, "    ")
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
    ("contents", "expected"),
    [
        ('{"from_":"X","from":"Y"}', '"X"'),
        ('{"from_":"","from":"Y"}', '""'),
        ('{"from":"Y"}', '"Y"'),
        ('{"extra":"1"}', "None"),
    ],
)
def test_default_is_removed_even_when_primary_exists(
    project: Project, contents: str, expected: str
) -> None:
    output = verify(
        project,
        f"""\
data = {contents}
value = data.pop("from_", data.pop("from", None))
assert "from_" not in data
assert "from" not in data
assert value == {expected}
return value or ""
""",
    )
    assert "PASS " in output, output


def test_fresh_comprehension_helper_is_not_an_alias(project: Project) -> None:
    output = verify(
        project,
        """\
data = copied(raw)
value = data.pop("x", None)
assert "x" not in data
if "x" in raw:
    assert value == raw["x"]
return value or ""
""",
    )
    assert "PASS " in output, output


def test_nested_default_is_checked_before_parser(project: Project) -> None:
    output = verify(
        project,
        """\
data = {"from":"Y"}
value = checked(data.pop("from_", data.pop("from", None)))
assert value == "Y"
return value
""",
    )
    assert "PASS " in output, output


@pytest.mark.parametrize(
    "body",
    [
        """\
data = {"a":"x","b":"y"}
value = data.pop("a", data.pop("b", None))
assert "b" in data
return ""
""",
        'data = {"b":"x"}\nvalue = checked(data.pop("missing",None))\nreturn value',
        'data = {"a":"x"}\nvalue = data.pop("a", None)\nreturn data["a"]',
    ],
)
def test_unsafe_uses_fail(project: Project, body: str) -> None:
    output = verify(project, body)
    assert "FAIL " in output, output


@pytest.mark.parametrize(
    "body",
    [
        'value = raw.pop("x",None)',
        'data = raw\nvalue = data.pop("x",None)',
        'data = borrowed(raw)\nvalue = data.pop("x",None)',
        'data = {"x":"y"}\nalias = data\nvalue = data.pop("x",None)',
        'data = {"x":"y"}\nalias = [data]\nvalue = data.pop("x",None)',
        'data = {"x":"y"}\nobserve = lambda: data\nvalue = data.pop("x",None)',
        'data = {"x":"y"}\nvalue = data.pop("x",raw.pop("x",None))',
        'data = {"x":"y"}\nvalue = data.pop("x")',
        'data = {"x":"y"}\nvalue = data.pop("x",raw["x"])',
        'data = {"x":"y"}\nvalue = data.pop(raw["key"],None)',
        'data = {"x":"y"}\nvalue = raw and data.pop("x",None)',
    ],
)
def test_borrowing_and_unmodeled_operands_are_blocked(project: Project, body: str) -> None:
    output = verify(project, body + '\nreturn ""')
    assert "BLOCKED " in output, output


def test_dynamic_text_parser_with_fresh_map(project: Project) -> None:
    output = verify(
        project,
        """\
data: dict[str,object] = {"from":"old","from_":"new"}
value = text_value(data.pop("from_",data.pop("from",None)))
assert value == "new"
assert len(data)==0
return value
""",
        """\
def text_value(raw: object) -> str:
    if not isinstance(raw, str):
        raise ValueError()
    return raw

""",
    )
    assert "PASS " in output, output


def test_builtin_shadow_cannot_hide_raising_parser(project: Project) -> None:
    output = verify(
        project,
        """\
data = {"a":"x"}
value = str(data.pop("a",None))
return value
""",
        """\
def str(raw: str | None) -> str:
    raise ValueError()

""",
    )
    assert "BLOCKED " in output, output


def test_pure_sequence_callback_preserves_the_original_map(project: Project) -> None:
    helpers = (
        HELPERS
        + """\
from collections.abc import Callable

def parse_all[T](raw: object, parse: Callable[[object], T]) -> tuple[T, ...]:
    if not isinstance(raw, (list, tuple)):
        raise ValueError()
    return tuple(parse(item) for item in raw)

def parse(raw: dict[str, str]) -> str:
    remaining = "untouched"
    data = copied(raw)
    if "new" not in data and "old" not in data:
        return ""
    value = checked(data.pop("new", data.pop("old", None)))
    assert "new" not in data and "old" not in data
    assert remaining == "untouched"
    return value

"""
    )
    output = verify(
        project,
        """\
parsed = parse_all([raw], parse)
assert len(parsed) == 1
if "new" in raw:
    assert parsed[0] == raw["new"]
return parsed[0]
""",
        helpers,
    )
    assert "PASS " in output, output
    code = next((project.root / "out").rglob("outer.dfy.gen")).read_text()
    assert "function parse(" in code and "method parse(" not in code


def test_discarded_pop_callback_still_checks_nested_error(project: Project) -> None:
    helpers = (
        HELPERS
        + """\
def parse(raw: dict[str, str]) -> str:
    data = copied(raw)
    _ = checked(data.pop("new", data.pop("old", None)))
    return "unchecked"

"""
    )
    output = verify(project, "return parse(raw)", helpers)
    assert "FAIL " in output and "assertion might not hold" in output, output


def test_method_pop_still_updates_local_map(project: Project) -> None:
    output = verify(
        project,
        """\
for x in [1]:
    assert x == x
data = {"new":"a", "old":"b"}
value = checked(data.pop("new", data.pop("old", None)))
assert value == "a"
assert len(data) == 0
return value
""",
    )
    assert "PASS " in output, output


def test_inline_obligation_after_pop_sees_updated_binding(project: Project) -> None:
    output = verify(
        project,
        """\
data = {"x":"a"}
value = data.pop("x", None)
#@ assert "x" in data
return value or ""
""",
    )
    assert "FAIL " in output and "assertion might not hold" in output, output


def test_inline_obligation_after_nested_pop_sees_both_removals(project: Project) -> None:
    output = verify(
        project,
        """\
data = {"x":"a", "y":"b"}
value = data.pop("x", data.pop("y", None))
#@ assert "x" !in data && "y" !in data
return value or ""
""",
    )
    assert "PASS " in output, output
