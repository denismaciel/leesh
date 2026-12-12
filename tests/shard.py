"""Run one 1-based file shard of pytest, e.g. python tests/shard.py 2/5 -q."""

from __future__ import annotations

import sys
from dataclasses import dataclass

import pytest


@dataclass(frozen=True)
class FileShard:
    index: int
    count: int

    def pytest_collection_modifyitems(
        self, config: pytest.Config, items: list[pytest.Item]
    ) -> None:
        # Keep module fixtures and parametrizations together. Use pytest's
        # actual collection so new directories and *_test.py files participate.
        files = sorted({item.path for item in items})
        selected = set(files[self.index - 1 :: self.count])
        removed = [item for item in items if item.path not in selected]
        items[:] = [item for item in items if item.path in selected]
        config.hook.pytest_deselected(items=removed)


def main(args: list[str]) -> int:
    try:
        index, count = map(int, args[0].split("/"))
        if not 1 <= index <= count:
            raise ValueError
    except (IndexError, ValueError):
        print("Expected a shard INDEX/COUNT with 1 <= INDEX <= COUNT", file=sys.stderr)
        return pytest.ExitCode.USAGE_ERROR
    return pytest.main(args[1:], plugins=[FileShard(index, count)])


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
