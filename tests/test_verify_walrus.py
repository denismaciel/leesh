"""Walrus bindings are local to the successful iteration in the supported subset."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project, binary_path

from leesh.verify_diff import checked_main


@pytest.fixture
def dafny() -> str:
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


def verify(project: Project, dafny: str, source: str) -> tuple[int, str]:
    project.write({"walrus_cases.py": source})
    result = project.run(
        "verify", "check", "--auto", "--forbid-all-axioms", "--dafny", dafny, "walrus_cases.py"
    )
    return result.returncode, result.stdout + result.stderr


def test_filter_bindings_match_python(project: Project, dafny: str) -> None:
    project.write(
        {
            "walrus_values.py": """\
                def increments(xs: list[int]) -> list[int]:
                    return [y for x in xs if (y := x + 1) and y > 0]

                def cleaned(xs: list[str]) -> set[str]:
                    return {part for x in xs if (part := x.strip())}

                def lookup() -> list[int]:
                    scores = {1: 0, 3: 7}
                    return [v for k in [3, 2, 1] if (v := scores.get(k)) is not None]

                def first_disjunct(xs: list[int]) -> set[int]:
                    return {v for x in xs if (v := x) < 0 or v > 1}

                def checked_type(xs: list[int]) -> set[int]:
                    return {v for x in xs if isinstance(v := x, int) and v}

                def projected(xs: list[int]) -> dict[int, int]:
                    return {x: y for x in xs if (y := x - 1) > 0}

                def staged(xs: list[int]) -> list[int]:
                    return [z for x in xs if (y := x + 1) if (z := y * 2) > 0]

                def generated(xs: list[int]) -> int:
                    return sum(y for x in xs if (y := x - 1) > 0)
            """
        }
    )
    args = [
        str(project.root / "walrus_values.py"),
        "--dafny",
        dafny,
        "--samples",
        "12",
        "--allow-exec",
    ]
    assert checked_main(args, binary_path()) == 0


@pytest.mark.parametrize("guard", ["row and ", ""])
def test_assignment_obligations_follow_guard(project: Project, dafny: str, guard: str) -> None:
    code, output = verify(
        project,
        dafny,
        f"""\
        def heads(rows: list[list[int]]) -> set[int]:
            return {{v for row in rows if {guard}(v := row[0]) is not None}}
        """,
    )
    if guard:
        assert code == 0 and "1 passed" in output, output
    else:
        assert code == 1 and "index out of range" in output, output


@pytest.mark.parametrize(
    "source",
    [
        """\
        def escaped(xs: list[int]) -> int:
            ys = [v for x in xs if (v := x)]
            return v
        """,
        """\
        def rebound(xs: list[int], v: int) -> list[int]:
            return [v for x in xs if (v := x)]
        """,
        """\
        v = 5
        def stale(xs: list[int]) -> list[int]:
            return [v for x in xs if v if (v := x)]
        """,
        """\
        v = 5
        def read_before_write(xs: list[int]) -> list[int]:
            return [v for x in xs if (v := v + x)]
        """,
    ],
)
def test_nonlocal_effects_blocked(project: Project, dafny: str, source: str) -> None:
    code, output = verify(project, dafny, source)
    assert code != 0 and "escapes or shadows" in output, output


def test_conditional_write_cannot_supply_element(project: Project, dafny: str) -> None:
    code, output = verify(
        project,
        dafny,
        """\
        def skipped(xs: list[int]) -> list[int]:
            return [v for x in xs if x or (v := x)]
        """,
    )
    assert code != 0 and "unsupported expression" in output, output
