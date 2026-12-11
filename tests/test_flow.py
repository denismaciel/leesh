from __future__ import annotations

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
SERVICE = "src/example/domains/orders/service.py"
BOUNDARY = "src/example/app/main.py"
QUALITY = "[workspace]\npython_quality = true\n"


@pytest.mark.parametrize(
    ("handler", "swallows"),
    [
        ("if flag:\n    return None\nraise", True),
        ("if flag:\n    raise\nelse:\n    raise KeyError() from exc", False),
        ("if flag:\n    raise", True),
        ("if False:\n    return None\nraise", False),
        ("try:\n    return None\nfinally:\n    raise", False),
        ("try:\n    raise\nfinally:\n    return None", True),
        ("match flag:\n    case 1:\n        raise\n    case _:\n        raise", False),
        ("for item in items:\n    break\nraise", False),
        ("for item in items:\n    return item\nraise", True),
        ("def nested():\n    return None\nraise", False),
    ],
)
def test_handler_exits(project: Project, handler: str, swallows: bool) -> None:
    body = handler.replace("\n", "\n        ")
    source = f"""\
def run():
    try:
        work()
    except Exception as exc:
        {body}
"""
    assert project.lint(SERVICE, source) == (["LIT307"] if swallows else [])


def test_broad_suppress(project: Project) -> None:
    source = """\
        from contextlib import suppress as ignore
        def run():
            with ignore(ValueError, Exception):
                work()
            with ignore(KeyError):
                work()
            with other.suppress(Exception):
                work()
        """
    assert project.lint(SERVICE, source) == []
    project.manifest(QUALITY)
    assert project.lint(SERVICE, source) == ["LIT307"]
    assert project.lint(BOUNDARY, source) == []


def test_nested_function_does_not_inherit_constructor_exemption(project: Project) -> None:
    project.manifest("[workspace]\nstrict = true\n")
    source = """\
        from dataclasses import dataclass
        @dataclass(frozen=True)
        class Positive:
            value: int
            def __post_init__(self) -> None:
                if self.value <= 0:
                    raise ValueError()
                def callback() -> None:
                    raise ValueError()
        """
    assert project.lint(CORE, source) == ["LIT405"]


def test_chain_exception_in_same_handler_scope(project: Project) -> None:
    source = """\
        def run():
            try:
                work()
            except ValueError as exc:
                def nested():
                    raise KeyError()
                if flag:
                    raise KeyError()
                if x:
                    raise KeyError() from exc
                if y:
                    raise KeyError() from None
                if z:
                    raise exc
                try:
                    work()
                except TypeError as other:
                    raise other
                raise
        """
    assert project.lint(SERVICE, source) == []
    project.manifest(QUALITY)
    assert project.lint(SERVICE, source) == ["LIT310"]


def test_zip_policy(project: Project) -> None:
    source = """\
        from builtins import zip as pair
        def run(a, b, opts):
            zip(a, b)
            pair(*a)
            zip(a)
            zip(a, b, strict=True)
            zip(a, b, strict=False)
            zip(a, b, **opts)
            other.zip(a, b)
        def local(zip):
            zip(a, b)
        """
    assert project.lint(SERVICE, source) == []
    project.manifest(QUALITY)
    assert project.lint(SERVICE, source) == ["LIT311", "LIT311"]


def test_simple_implicit_return(project: Project) -> None:
    source = """\
        def missing(ok: bool) -> int:
            if ok:
                return 1
        async def missing_async(ok: bool) -> list[int]:
            if ok:
                return [1]
        def complete(ok: bool) -> int:
            if ok:
                return 1
            else:
                raise ValueError()
        def optional(ok: bool) -> int | None:
            if ok:
                return 1
        def unknown(ok: bool):
            if ok:
                return 1
        def exits(ok: bool) -> int:
            if ok:
                return 1
            else:
                never_returns()
        def placeholder() -> int: ...
        """
    assert project.lint(SERVICE, source) == []
    project.manifest(QUALITY)
    assert project.lint(SERVICE, source) == ["LIT312", "LIT312"]


def test_import_executed_calls(project: Project) -> None:
    source = """\
        from pathlib import Path
        from typing import TYPE_CHECKING
        from subprocess import run as invoke
        import logging
        import requests
        logger = logging.getLogger(__name__)
        here = Path(__file__).resolve()
        source = Path(__file__).read_text()
        lazy = (open(name) for name in paths)
        callback = lambda: open('a')
        if TYPE_CHECKING:
            open('b')
        if __name__ == '__main__':
            invoke(['command'])
        class Config:
            value = open('c')
        def run(value=invoke(['example'])):
            open('d')
        data = requests.get(url)
        """
    assert project.lint(BOUNDARY, source) == []
    project.manifest(QUALITY)
    assert project.lint(BOUNDARY, source) == ["LIT313"] * 4
    assert project.lint(CORE, "data = open('a')\n") == ["LIT202"]


def test_boundary_input_assertion(project: Project) -> None:
    project.manifest(QUALITY)
    source = """
        from typing import Any
        def parse(value: object) -> str:
            "Decode an input."
            assert isinstance(value, str)
            return value
        def read(value: Any) -> int:
            assert isinstance(value, int)
            return value
        def internal(value: int | None) -> int:
            assert isinstance(value, int)
            return value
    """
    assert project.lint(BOUNDARY, source) == ["LIT314", "LIT314"]
    assert project.lint(SERVICE, source) == []
