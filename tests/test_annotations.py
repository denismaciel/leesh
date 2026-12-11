from __future__ import annotations

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
PORT = "src/example/domains/orders/ports.py"
SHELL = "src/example/domains/orders/service.py"


@pytest.mark.parametrize(
    "alias",
    [
        "Row = dict[str, Any]",
        'Row: TypeAlias = "dict[str, Any]"',
        'type Row = tuple["Any", ...]',
        "type Row = tuple[Row, ...] | Any",
        "type Row = tuple[dict, ...]",
        "type Row = Iterable",
        "type Row = Callable",
    ],
)
def test_untyped_alias_chains(project: Project, alias: str) -> None:
    source = f"""\
        from collections.abc import Callable, Iterable
        from typing import Any, TypeAlias
        {alias}
        type Rows = tuple[Row, ...]
        def summarize(rows: "Rows") -> int: ...
    """
    assert project.lint(CORE, source) == ["LIT209"]


def test_recursive_generics_and_metadata_are_safe(project: Project) -> None:
    source = """\
        from typing import Annotated, Any, Literal
        type Tree = tuple[Tree, ...] | int
        type Tag = Annotated[Literal["Any", "bool", "list"], Any]
        Flags = tuple[bool, ...]
        def plan(tree: Tree, flags: Flags, tag: Tag) -> int: ...
    """
    assert project.lint(CORE, source) == []


def test_aliases_preserve_layer_policies(project: Project) -> None:
    source = """\
        from dataclasses import dataclass
        from typing import IO
        type State = tuple[list[int], ...]
        type Enabled = bool | None
        type Streams = tuple[IO[str], ...]
        @dataclass(frozen=True)
        class Record:
            values: State
        def plan(flag: Enabled, streams: Streams) -> int: ...
    """
    assert sorted(project.lint(CORE, source)) == ["LIT205", "LIT207", "LIT401"]


def test_protocol_attributes_and_receivers(project: Project) -> None:
    source = """\
        from typing import Any, Protocol
        class Reader(Protocol):
            data: Any
            def read(self, /, key: str) -> str: ...
            @classmethod
            def make(cls) -> str: ...
            @staticmethod
            def parse(self) -> str: ...
            def write(self: Any, *, cls) -> None: ...
        def run(self) -> int: ...
    """
    assert project.lint(PORT, source) == ["LIT209"] * 5


@pytest.mark.parametrize("layer", [CORE, PORT])
def test_local_any_and_open_callback_are_opt_in(project: Project, layer: str) -> None:
    source = """\
        from collections.abc import Callable
        from typing import Any
        type Callback = Callable[..., int]
        type Raw = tuple[Any, ...]
        def process(cb: Callback, typed: Callable[[int], str]) -> int:
            if cb():
                values: Raw = ()
            return 0
    """
    assert project.lint(layer, source) == []
    project.manifest("[workspace]\nstrict_typing = true\n")
    assert sorted(project.lint(layer, source)) == ["LIT211", "LIT211", "LIT212", "LIT212"]
    assert project.lint(SHELL, source) == []


def test_callbacks_do_not_store_results_and_scalar_unions_are_not_flags(project: Project) -> None:
    source = """\
        from collections.abc import Callable
        from dataclasses import dataclass
        from typing import Union
        type Parse = Callable[[list[int]], set[int]]
        type Scalar = str | int | bool | None
        @dataclass(frozen=True)
        class Parser:
            parse: Parse
        def convert(value: Scalar) -> Union[int, bool]: ...
    """
    assert project.lint(CORE, source) == []


def test_explicit_alias_definitions_are_checked_even_without_local_users(project: Project) -> None:
    project.manifest("[workspace]\nstrict_typing=true")
    assert project.lint(
        CORE,
        """
        from typing import Any, TypeAlias
        type Payload = tuple[Any, ...]
        Legacy: TypeAlias = "dict[str, Any]"
    """,
    ) == ["LIT211", "LIT211"]
