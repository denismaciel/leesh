"""A complex sequence must leave a usable index trigger for any/all."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project


def test_quantified_fallback_sequences(project: Project) -> None:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write(
        {
            "logic.py": """\
                def active(values: list[int] | None) -> bool:
                    return any(x > 0 for x in values or [])

                def positive(xs: list[int], ys: list[int], first: bool) -> bool:
                    return all(x > 0 for x in (xs if first else ys))

                def unsafe(rows: list[list[int]] | None) -> bool:
                    return all(row[0] > 0 for row in rows or [])
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "logic.py")
    output = result.stdout + result.stderr
    assert "PASS logic::active" in output and "PASS logic::positive" in output, output
    assert "FAIL logic::unsafe" in output and "index out of range" in output, output
    assert "Could not find a trigger" not in output
