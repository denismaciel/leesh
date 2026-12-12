"""Timezone presence is independent of the datetime's instant and UTC offset."""

from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project

from leesh.verify_diff import diff_module


@pytest.fixture
def dafny() -> str:
    binary = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not binary:
        pytest.skip("Dafny unavailable")
    return binary


def verify(project: Project, dafny: str, body: str, helpers: str = "") -> str:
    source = (
        "from datetime import datetime, timedelta, UTC\n"
        "from dataclasses import dataclass\n"
        "@dataclass(frozen=True)\n"
        "class Record:\n"
        "    observed: datetime | None\n"
        + helpers
        + "def outer(a: datetime, b: datetime, record: Record) -> bool:\n"
        + textwrap.indent(body, "    ")
    )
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


def test_presence_on_optional_fields_and_parameters(project: Project, dafny: str) -> None:
    output = verify(
        project,
        dafny,
        """\
assert (None is a.tzinfo) == (not present(a))
if record.observed is not None:
    assert present(record.observed) == (record.observed.tzinfo is not None)
return False if a.tzinfo is None else True
""",
        """\
def present(dt: datetime) -> bool:
    return dt.tzinfo is not None
""",
    )
    assert "PASS " in output, output
    generated = next((project.root / "out").rglob("outer.dfy.gen"))
    report = diff_module(project.root / "core.py", dafny_bin=dafny, dfy_gen_path=generated)
    assert report.has_divergences and "tzinfo presence" in report.errors[0]


@pytest.mark.parametrize(
    "test", ["a.tzinfo is None", "a.tzinfo is not None", "(a.tzinfo is None) == (b.tzinfo is None)"]
)
def test_inputs_have_independent_presence(project: Project, dafny: str, test: str) -> None:
    output = verify(project, dafny, f"assert {test}\nreturn True")
    assert "FAIL " in output and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "test",
    [
        "a <= b",
        "a == b",
        "Record(a) == Record(b)",
        "a in {b}",
        "a + timedelta(days=1) == b",
        "a.replace(tzinfo=UTC).tzinfo is None",
        "a.astimezone(UTC).tzinfo is None",
        "a.timestamp() == 0",
    ],
)
def test_mixed_models_block(project: Project, dafny: str, test: str) -> None:
    output = verify(project, dafny, f"return a.tzinfo is None or {test}")
    assert "BLOCKED " in output, output


def test_timezone_replacement_in_helper_is_not_an_identity(project: Project, dafny: str) -> None:
    output = verify(
        project,
        dafny,
        """\
updated = with_utc(a)
assert (updated.tzinfo is None) == (a.tzinfo is None)
return True
""",
        """\
def with_utc(dt: datetime) -> datetime:
    return dt.replace(tzinfo=UTC)
""",
    )
    assert "BLOCKED " in output and "tzinfo presence cannot" in output, output


@pytest.mark.parametrize(
    "normalization",
    [
        "a.astimezone(UTC) if a.tzinfo is not None else a.replace(tzinfo=UTC)",
        "a.replace(tzinfo=UTC) if a.tzinfo is None else a.astimezone(UTC)",
        "a if a.tzinfo is not None else a.replace(tzinfo=UTC)",
    ],
)
def test_utc_timestamp_normalization(project: Project, dafny: str, normalization: str) -> None:
    output = verify(project, dafny, f"dt = {normalization}\nassert dt == a\nreturn dt < b")
    assert "PASS " in output, output


@pytest.mark.parametrize(
    "body",
    [
        "dt = b if a.tzinfo is not None else a.replace(tzinfo=UTC)\nreturn dt < a",
        "dt = a if a.tzinfo is not None else a.replace(tzinfo=UTC)\nreturn dt.tzinfo is None",
        "UTC = 2\ndt = a if a.tzinfo is not None else a.replace(tzinfo=UTC)\nreturn dt < b",
    ],
)
def test_utc_normalization_near_miss(project: Project, dafny: str, body: str) -> None:
    output = verify(project, dafny, body)
    assert "BLOCKED " in output, output
