"""Check the CI file split against real pytest collection and exit codes."""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

import pytest
from shard import main

SCRIPT = Path(__file__).with_name("shard.py")


def run(root: Path, shard: str, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(SCRIPT), shard, "-q", *args],
        cwd=root,
        env={**os.environ, "PYTEST_DISABLE_PLUGIN_AUTOLOAD": "1"},
        text=True,
        capture_output=True,
        check=False,
    )


@pytest.mark.parametrize("spec", ["", "0/5", "6/5", "1/0", "1/2/3", "one/two"])
def test_invalid_shard(spec: str) -> None:
    assert main([spec]) == pytest.ExitCode.USAGE_ERROR


def test_file_partition(tmp_path: Path) -> None:
    nested = tmp_path / "nested"
    nested.mkdir()
    (nested / "example_test.py").write_text(
        "import pytest\n@pytest.mark.parametrize('i', [1, 2])\ndef test_cases(i): assert i > 0\n"
    )
    (tmp_path / "test_first.py").write_text("def test_one(): pass\n")
    (tmp_path / "test_last.py").write_text("def test_two(): pass\n")
    groups = []
    for spec in ("1/2", "2/2"):
        result = run(tmp_path, spec, "--collect-only")
        assert result.returncode == 0, result.stdout + result.stderr
        groups.append([line for line in result.stdout.splitlines() if "::" in line])
    assert groups == [
        [
            "nested/example_test.py::test_cases[1]",
            "nested/example_test.py::test_cases[2]",
            "test_last.py::test_two",
        ],
        ["test_first.py::test_one"],
    ]


def test_shard_propagates_pytest_exit_status(tmp_path: Path) -> None:
    (tmp_path / "test_a.py").write_text("def test_ok(): pass\n")
    (tmp_path / "test_b.py").write_text("def test_bad(): assert False\n")
    assert run(tmp_path, "1/3").returncode == pytest.ExitCode.OK
    assert run(tmp_path, "2/3").returncode == pytest.ExitCode.TESTS_FAILED
    assert run(tmp_path, "3/3").returncode == pytest.ExitCode.NO_TESTS_COLLECTED
