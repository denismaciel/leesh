"""Launch the Rust executable bundled in the installed Python package."""

from __future__ import annotations

import os
import subprocess
import sys
from collections.abc import Sequence
from pathlib import Path

from leesh.complexity_cli import main as complexity_main
from leesh.verify_diff import checked_main
from leesh.verify_state import main as state_main


def _binary_path() -> Path:
    name = "leesh-rust.exe" if os.name == "nt" else "leesh-rust"
    return Path(__file__).parent / "_bin" / name


def main(argv: Sequence[str] | None = None) -> int:
    """Forward CLI arguments and standard streams to the bundled executable."""
    args = list(sys.argv[1:] if argv is None else argv)
    if args[:2] == ["verify", "state"]:
        return state_main(args[2:], _binary_path())
    if args[:2] == ["verify", "diff"]:
        return checked_main(args[2:], _binary_path())
    if args[:1] == ["complexity"] and "--prove" in args:
        return complexity_main(args[1:], _binary_path())
    binary = _binary_path()
    if not binary.is_file():
        print(
            f"leesh: bundled executable missing: {binary}. "
            "Reinstall leesh at the same version or Git tag with your Python package manager.",
            file=sys.stderr,
        )
        return 2

    command = [str(binary), *args]
    try:
        if argv is None and os.name != "nt":
            os.execv(str(binary), command)
        return subprocess.run(command, check=False).returncode
    except OSError as error:
        print(f"leesh: cannot launch bundled executable {binary}: {error}", file=sys.stderr)
        return 2
