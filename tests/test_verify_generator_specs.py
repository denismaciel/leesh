from __future__ import annotations

import pytest
from conftest import Project
from test_verify_results import verify

TYPES = """\
from dataclasses import dataclass

@dataclass(frozen=True)
class Ready:
    number: int

@dataclass(frozen=True)
class Waiting:
    pass

type Item = Ready | Waiting

"""


@pytest.mark.parametrize("valid", [True, False])
def test_first_narrowed_item(project: Project, valid: bool) -> None:
    status, output = verify(
        project,
        TYPES
        + f"""
def outer(items: tuple[Item, ...]) -> Ready | None:
    chosen = next((x for x in items if isinstance(x, Ready)), None)
    if chosen is not None:
        assert len(items) > {0 if valid else 1}
    return chosen
""",
    )
    assert (status == 0) == valid and "BLOCKED" not in output, output


def test_dictionary_of_narrowed_items(project: Project) -> None:
    status, output = verify(
        project,
        TYPES
        + """
def outer(items: tuple[Item, ...]) -> dict[int, Ready]:
    return {x.number: x for x in items if isinstance(x, Ready)}
""",
    )
    assert status == 0, output
