"""Model builtin searches and preserve the exception on absent index targets."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project, binary_path

from leesh.verify_diff import checked_main


def verify(project: Project, source: str) -> str:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({"logic.py": source})
    result = project.run(
        "verify", "check", "--auto", "--forbid-all-axioms", "--dafny", dafny, "logic.py"
    )
    return result.stdout + result.stderr


def test_search_bounds_and_missing_values(project: Project) -> None:
    output = verify(
        project,
        """
        def guarded(s: str, sub: str) -> int:
            if sub in s:
                return s.rindex(sub)
            return s.find(sub)

        def unchecked(s: str, sub: str) -> int:
            return s.index(sub)

        def boundaries(s: str) -> None:
            assert s.find("", len(s) + 1) == -1
            assert s.rfind("", -1) == len(s)
            assert s.count("", len(s) + 1) == 0
            assert s.count("") == len(s) + 1

        def wrong(s: str) -> None:
            assert s.count("") == len(s)
    """,
    )
    for name in ("guarded", "boundaries"):
        assert f"PASS logic::{name} " in output, output
    for name in ("unchecked", "wrong"):
        assert f"FAIL logic::{name} " in output, output


def test_collection_search_requires_sequence_and_membership(project: Project) -> None:
    output = verify(
        project,
        """
        from collections.abc import Iterable
        from enum import Enum

        class State(Enum):
            first = "a"
            second = "b"

        def safe(values: list[State], item: State) -> int:
            if values.count(item):
                return values.index(item)
            return -1

        def unsafe(values: tuple[str, ...], item: str) -> int:
            return values.index(item)

        def unknown(values: Iterable[int]) -> int:
            return values.count(2)

        def opaque(values: list[object]) -> int:
            return values.index("x")
    """,
    )
    assert "PASS logic::safe " in output, output
    assert "FAIL logic::unsafe " in output, output
    assert "BLOCKED logic.py::unknown" in output, output
    assert "BLOCKED logic.py::opaque" in output, output


def test_search_matches_python(project: Project) -> None:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write(
        {
            "search.py": """
            def windows(s: str, a: int, b: int) -> tuple[int, int, int, int, int]:
                text = "aaaa" + s + "éé"
                return (text.find("aa", a, b), text.rfind("é", a, b),
                        text.count("aa", a, b), text.count("", a, b), text.rfind("", a, b))

            def positions(xs: list[int], n: int) -> tuple[int, int]:
                if n in xs:
                    return xs.index(n), xs.count(n)
                return -1, xs.count(n)
        """,
        }
    )
    args = [str(project.root / "search.py"), "--dafny", dafny, "--samples", "48", "--allow-exec"]
    assert checked_main(args, binary_path()) == 0
