"""Open object inputs retain concrete frozen records and unknown alternatives."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project


def check(project: Project, source: str) -> str:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({"logic.py": source})
    result = project.run(
        "verify", "check", "--auto", "--forbid-all-axioms", "--dafny", dafny, "logic.py"
    )
    return result.stdout + result.stderr


def test_dynamic_record_receiver(project: Project) -> None:
    output = check(
        project,
        """
        from dataclasses import dataclass

        @dataclass(frozen=True)
        class Row:
            count: int

            @classmethod
            def read(cls, raw: object) -> int:
                if isinstance(raw, cls):
                    return raw.count
                return 0

        def check(n: int) -> None:
            assert Row.read(Row(n)) == n
            assert Row.read("other") == 0

        def wrong(n: int) -> None:
            assert Row.read(Row(n)) == 0

        def open_domain(raw: object) -> None:
            assert isinstance(raw, Row)

        def payload(raw: object) -> None:
            if isinstance(raw, Row):
                assert raw.count > 0
        """,
    )
    assert "PASS logic::check " in output, output
    for target in ("wrong", "open_domain", "payload"):
        assert f"FAIL logic::{target} " in output, output


def test_distinct_classes_keep_their_own_payload(project: Project) -> None:
    output = check(
        project,
        """
        from dataclasses import dataclass

        @dataclass(frozen=True)
        class ABC:
            value: int

        @dataclass(frozen=True)
        class Abc:
            value: int

        def check(raw: object) -> None:
            if isinstance(raw, ABC):
                assert not isinstance(raw, Abc)
                assert raw.value == raw.value
            if isinstance(raw, Abc):
                assert not isinstance(raw, ABC)
                assert raw.value == raw.value

        def wrong(raw: object) -> None:
            if isinstance(raw, ABC):
                assert isinstance(raw, Abc)
        """,
    )
    assert "PASS logic::check " in output, output
    assert "FAIL logic::wrong " in output, output


def test_reject_ambiguous_runtime_checks(project: Project) -> None:
    output = check(
        project,
        """
        from dataclasses import dataclass

        @dataclass(frozen=True)
        class Row:
            count: int

        @dataclass
        class Mutable:
            count: int

        def shadowed(raw: object, Row: int) -> bool:
            return isinstance(raw, Row)

        def mutable(raw: object) -> bool:
            return isinstance(raw, Mutable)
        """,
    )
    assert "BLOCKED logic.py::shadowed" in output, output
    assert "BLOCKED logic.py::mutable" in output, output


def test_group_narrows_only_inside_checked_branch(project: Project) -> None:
    output = check(
        project,
        """
        from dataclasses import dataclass

        @dataclass(frozen=True)
        class A:
            n: int

        @dataclass(frozen=True)
        class B:
            k: int

        type Choice = A | B

        def parse(raw: object) -> Choice:
            if isinstance(raw, (B, A)):
                return raw
            return A(0)

        def keep_value(n: int) -> None:
            assert parse(A(n)) == A(n)
            assert parse(B(n)) == B(n)
            assert parse("unrecognized") == A(0)

        def wrong(n: int) -> None:
            assert parse(B(n)) == A(0)

        def outside(raw: object) -> Choice:
            if isinstance(raw, (A, B)):
                return A(0)
            return raw

        def nested(raw: object) -> None:
            if isinstance(raw, (A, B)):
                if isinstance(raw, A):
                    assert raw.n == raw.n
                if isinstance(raw, B):
                    assert raw.k == raw.k
        """,
    )
    assert "PASS logic::keep_value " in output, output
    assert "FAIL logic::wrong " in output, output
    assert "BLOCKED logic.py::outside " in output, output
    assert "PASS logic::nested " in output, output


def test_dynamic_group_in_mapping(project: Project) -> None:
    output = check(
        project,
        """
        from dataclasses import dataclass

        @dataclass(frozen=True)
        class Record:
            value: int

        def read(data: dict[str, object]) -> str | Record:
            v = data.get("key")
            if isinstance(v, (Record, str)):
                return v
            return "absent"

        def missing() -> None:
            data: dict[str, object] = {}
            assert read(data) == "absent"

        def wrong(data: dict[str, object]) -> None:
            assert read(data) == "absent"
        """,
    )
    assert "PASS logic::missing " in output, output
    assert "FAIL logic::wrong " in output, output
