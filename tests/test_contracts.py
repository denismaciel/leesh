from __future__ import annotations

import pytest
from conftest import ManifestError, Project

CORE = "src/example/domains/orders/core.py"
SHELL = "src/example/domains/orders/service.py"
ADAPTER = "src/example/domains/orders/persistence/repository.py"


@pytest.mark.parametrize(
    "flag",
    [
        "strict_typing",
        "domain_modeling",
        "record_style",
        "immutable_signatures",
        "python_quality",
    ],
)
def test_flag_is_boolean(project: Project, flag: str) -> None:
    project.manifest(f'[workspace]\n{flag} = "true"\n')
    with pytest.raises(ManifestError, match=flag):
        project.lint(CORE, "")


def test_type_ignores_are_comments(project: Project) -> None:
    source = """
        from typing import no_type_check as bypass
        @bypass
        def compute() -> str:
            text = "# type: ignore"
            x = 1  # type: ignore[attr-defined]
            return text  # type: ignore
    """
    assert project.lint(CORE, source) == []
    project.manifest("[workspace]\nstrict_typing=true")
    assert project.lint(CORE, source) == ["LIT210", "LIT210"]
    assert [f.line for f in project.findings()] == [4, 7]


@pytest.mark.parametrize("path", [SHELL, ADAPTER])
def test_outer_api(project: Project, path: str) -> None:
    project.manifest("[workspace]\nstrict_typing=true")
    assert project.lint(
        path,
        """
        class Service:
            def read(self, key: str) -> str: ...
            def write(self, *args, **kwargs) -> None: ...
        def public(x: int): ...
        def _private(x): ...
    """,
    ) == ["LIT217", "LIT217"]


def test_signature_types(project: Project) -> None:
    source = """
        from collections.abc import Callable, Mapping
        type Payload = Mapping[str, object]
        type Rows = tuple[list[int], ...]
        def convert(data: Payload, rows: "Rows", callback: Callable[[], list[int]]) -> set[str]: ...
        def _private(xs: list[int]) -> list[int]: ...
    """
    project.manifest("[workspace]\nstrict_typing=true")
    assert project.lint(CORE, source) == []
    project.manifest("[workspace]\nimmutable_signatures=true")
    assert sorted(project.lint(CORE, source)) == ["LIT213", "LIT214", "LIT215"]
    assert project.lint(SHELL, source) == []


@pytest.mark.parametrize(
    ("cases", "expected"),
    [
        ("case Paid(): return 1", True),
        ("case Paid() if valid: return 1\ncase Unpaid(): return 0", True),
        ("case Paid(): return 1\ncase _: return 0", True),
        ("case Paid() | Unpaid(): return 1", False),
        (
            "case Paid(): return 1\ncase Unpaid(): return 0\n"
            "case _ as unreachable: assert_never(unreachable)",
            False,
        ),
        ("case Paid(): return 1\ncase Unpaid(): return 0\ncase _: assert_never(value)", False),
        ("case Paid(): return 1\ncase Unpaid(): return 0\ncase _: return -1", True),
    ],
)
def test_closed_union(project: Project, cases: str, expected: bool) -> None:
    from textwrap import indent

    project.manifest("[workspace]\nstrict_typing=true")
    source = """from dataclasses import dataclass
from typing import assert_never
@dataclass(frozen=True)
class Paid: pass
@dataclass(frozen=True)
class Unpaid: pass
type State = Paid | Unpaid
def describe(value: State) -> int:
    match value:
""" + indent(cases, "        ")
    assert project.lint(CORE, source) == (["LIT216"] if expected else [])


def test_domain_decisions(project: Project) -> None:
    project.manifest("[workspace]\ndomain_modeling=true")
    assert project.lint(
        CORE,
        """
        from enum import StrEnum
        class State(StrEnum):
            OPEN = "open"
        def transfer(source: int, target: int) -> tuple[bool, str | None]: ...
        def choose(*, source: int, target: int) -> int: ...
        def read(state: State) -> int:
            if state == 'open': return 1
            if state == State.OPEN: return 2
            return 0
    """,
    ) == ["LIT409", "LIT407", "LIT411"]
    assert project.lint(
        SHELL,
        """
        def send(*, dry_run: bool) -> None:
            if not dry_run: deliver()
        def forward(enabled: bool) -> None: send(dry_run=enabled)
    """,
    ) == ["LIT412"]


def test_record_style_independent_of_modeling(project: Project) -> None:
    source = """
        from dataclasses import KW_ONLY, dataclass, field
        @dataclass(frozen=True)
        class Outcome:
            success: bool
            error: str | None
        @dataclass(frozen=True, slots=True)
        class Good:
            _: KW_ONLY
            status: int
        @dataclass(frozen=True, slots=True)
        class AlsoGood:
            value: int = field(kw_only=True)
    """
    assert project.lint(CORE, source) == []
    project.manifest("[workspace]\nrecord_style=true")
    assert project.lint(CORE, source) == ["LIT408", "LIT410"]
    project.manifest("[workspace]\ndomain_modeling=true")
    assert project.lint(CORE, source) == ["LIT413"]


def test_only_direct_initialization_is_exempt(project: Project) -> None:
    assert (
        project.lint(
            CORE,
            """
        from dataclasses import dataclass
        @dataclass(frozen=True)
        class Item:
            value: int
            def __post_init__(self) -> None:
                object.__setattr__(self, "value", 1)
                def later() -> None:
                    object.__setattr__(self, "value", 2)
    """,
        ).count("LIT205")
        == 1
    )
