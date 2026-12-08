from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"


def test_verify_inspect_reports_ready_and_blocked(project: Project) -> None:
    project.write(
        {
            CORE: (
                "def clamp_positive(value: int) -> int:\n"
                "    if value < 0:\n"
                "        return 0\n"
                "    return value\n\n"
                "def unsupported_eval(code: str) -> int:\n"
                "    return eval(code)\n"
            )
        }
    )

    result = project.run("verify", "inspect", CORE)
    assert result.returncode == 0
    assert "READY" in result.stdout
    assert "clamp_positive" in result.stdout
    assert "BLOCKED" in result.stdout
    assert "unsupported_eval" in result.stdout


def test_verify_gen_writes_dfy_gen_file(project: Project) -> None:
    project.write(
        {
            CORE: (
                "#@ verify\n"
                "#@ ensures result >= 0\n"
                "def clamp_positive(value: int) -> int:\n"
                "    if value < 0:\n"
                "        return 0\n"
                "    return value\n"
            )
        }
    )

    out_dir = project.root / "verify-out"
    result = project.run("verify", "gen", "--out", str(out_dir), CORE)
    assert result.returncode == 0
    generated = out_dir / "example/domains/orders/core.dfy.gen"
    assert generated.is_file()
    text = generated.read_text()
    assert "function clamp_positive" in text
    assert "ensures result >= 0" in text


def test_verify_check_empty_workspace_auto_discovery(project: Project) -> None:
    project.write({CORE: "VALUE = 1\n"})

    result = project.run("verify", "check")
    assert result.returncode == 0
    assert "No files with #@ verify" in result.stdout


def test_verify_config_section_is_validated_by_check(project: Project) -> None:
    project.manifest(
        '[verify]\nout_dir = "verify"\njobs = 2\ntimeout_seconds = 15\nforbid_auto_axioms = true\n'
    )
    project.write({CORE: "VALUE = 1\n"})

    assert project.run("check").returncode == 0

    project.manifest("[verify]\nunknown_option = true\n")
    bad = project.run("check")
    assert bad.returncode == 2
    assert "LIT003" in bad.stderr


def test_verify_check_runs_dafny_when_available(project: Project) -> None:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("dafny not installed in test environment")

    project.write(
        {
            CORE: (
                "#@ verify\n"
                "#@ ensures result >= 0\n"
                "#@ ensures value >= 0 ==> result == value\n"
                "def clamp_positive(value: int) -> int:\n"
                "    if value < 0:\n"
                "        return 0\n"
                "    return value\n"
            )
        }
    )

    result = project.run("verify", "check", "--dafny", dafny)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "PASS" in result.stdout
