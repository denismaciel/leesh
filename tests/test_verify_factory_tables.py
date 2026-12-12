from __future__ import annotations

import pytest
from conftest import Project
from test_verify_results import verify

TABLE = """\
from collections.abc import Callable
from dataclasses import dataclass

@dataclass(frozen=True, kw_only=True)
class A:
    pass

@dataclass(frozen=True, kw_only=True)
class B:
    pass

type Choice = A | B
FACTORIES: dict[str, Callable[[], Choice]] = {"a": A, "b": B}

def outer(key: str) -> Choice:
    if key not in FACTORIES:
        return A()
    item = FACTORIES[key]()
    if key == "b":
        assert isinstance(item, B)
    return item
"""


@pytest.mark.parametrize("valid", [True, False])
def test_factory_variant(project: Project, valid: bool) -> None:
    status, output = verify(project, TABLE if valid else TABLE.replace("item, B", "item, A"))
    assert (status == 0) == valid, output


def test_factory_requires_key(project: Project) -> None:
    status, output = verify(project, TABLE.replace("key not in FACTORIES", 'key == ""'))
    assert status != 0, output
