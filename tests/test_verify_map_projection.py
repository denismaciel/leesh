from __future__ import annotations

import pytest
from conftest import Project
from test_verify_results import verify

PROJECT = """\
def parse(n: int) -> int:
    if n == 0:
        raise ValueError()
    return 10 // n

def outer(n: int) -> dict[str, int]:
    src: dict[str, int] = {"key": n}
    result: dict[str, int] = {}
    if n != 0:
        for key, value in src.items():
            result[key] = parse(value)
    if n != 0:
        assert "key" in result
    else:
        assert len(result) == 0
    return result
"""


@pytest.mark.parametrize("valid", [True, False])
def test_project_checks_values_in_branch(project: Project, valid: bool) -> None:
    source = PROJECT if valid else PROJECT.replace("n != 0", "n >= 0")
    status, output = verify(project, source)
    assert (status == 0) == valid, output


@pytest.mark.parametrize("valid", [True, False])
def test_quantify_keys(project: Project, valid: bool) -> None:
    source = """
    def outer() -> bool:
        table: dict[int, int] = {1: -1}
        assert all(k > 0 for k in table)
        return True
    """
    status, output = verify(project, source if valid else source.replace("k >", "k <"))
    assert (status == 0) == valid, output


def test_filtered_dynamic_keys(project: Project) -> None:
    status, output = verify(
        project,
        """
    from collections.abc import Mapping

    def outer(raw: object) -> dict[str, object]:
        if not isinstance(raw, Mapping):
            return {}
        return {key: value for key, value in raw.items() if isinstance(key, str)}
    """,
    )
    assert status == 0, output
