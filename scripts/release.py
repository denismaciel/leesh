"""Stamp the release checkout and verify the distributions before publication."""

from __future__ import annotations

import argparse
import base64
import csv
import hashlib
import io
import os
import re
import subprocess
import sys
import tempfile
import tomllib
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    "x86_64-unknown-linux-musl": "manylinux_2_28_x86_64.musllinux_1_2_x86_64",
    "aarch64-unknown-linux-musl": "manylinux_2_28_aarch64.musllinux_1_2_aarch64",
    "x86_64-apple-darwin": "macosx_10_13_x86_64",
    "aarch64-apple-darwin": "macosx_11_0_arm64",
    "x86_64-pc-windows-msvc": "win_amd64",
}


def run(*args: str, cwd: Path = ROOT) -> None:
    subprocess.run(args, cwd=cwd, check=True)


def stamp(tag: str) -> None:
    """Set only the local package version in the two manifests and their locks."""
    if not re.fullmatch(r"v(?:0|[1-9][0-9]*)(?:\.(?:0|[1-9][0-9]*)){2}", tag) or tag == "v0.0.0":
        raise SystemExit("Expected a release tag like v1.2.3")
    for package, files in (
        ("leesh", ("pyproject.toml", "uv.lock")),
        ("leesh-rust", ("rust/Cargo.toml", "rust/Cargo.lock")),
    ):
        marker = f'name = "{package}"\nversion = "0.0.0"'
        for filename in files:
            path = ROOT / filename
            text = path.read_text(encoding="utf-8")
            if text.count(marker) != 1:
                raise SystemExit(f"Missing unique development version for {package} in {filename}")
            path.write_text(
                text.replace(marker, marker.replace("0.0.0", tag[1:])), encoding="utf-8"
            )


def version() -> str:
    project = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))["project"][
        "version"
    ]
    rust = tomllib.loads((ROOT / "rust/Cargo.toml").read_text(encoding="utf-8"))["package"][
        "version"
    ]
    if project != rust:
        raise SystemExit("Python and Rust versions differ")
    if not re.fullmatch(r"\d+\.\d+\.\d+", project):
        raise SystemExit("Expected X.Y.Z shared Python/Cargo version")
    tag = os.environ.get("RELEASE_TAG", f"v{project}")
    if tag and tag != f"v{project}":
        raise SystemExit(f"Tag {tag!r} does not match v{project}")
    return project


def verify_wheel(path: Path, binary: Path | None = None) -> None:
    """Check install metadata, permissions and RECORD for the actual distribution."""
    tag = "-".join(path.stem.split("-")[-3:])
    with zipfile.ZipFile(path) as wheel:
        names = wheel.namelist()
        if len(set(names)) != len(names):
            raise SystemExit("Duplicate wheel members")
        if any(name.startswith("lint_it/") for name in names):
            raise SystemExit("Wheel contains the removed lint_it package")
        entry_points = next(name for name in names if name.endswith(".dist-info/entry_points.txt"))
        if "lint-it =" in wheel.read(entry_points).decode():
            raise SystemExit("Wheel installs the removed lint-it CLI")
        metadata = next(name for name in names if name.endswith(".dist-info/WHEEL"))
        data = wheel.read(metadata).decode()
        python_tag, abi_tag, platforms = tag.split("-")
        expected_tags = {f"Tag: {python_tag}-{abi_tag}-{item}" for item in platforms.split(".")}
        actual_tags = {line for line in data.splitlines() if line.startswith("Tag:")}
        if "Root-Is-Purelib: false" not in data or actual_tags != expected_tags:
            raise SystemExit("Native wheel metadata does not match filename")
        native = [name for name in names if name.startswith("leesh/_bin/")]
        if len(native) != 1 or not wheel.getinfo(native[0]).external_attr >> 16 & 0o111:
            raise SystemExit("Expected one executable bundled binary")
        if binary is not None and wheel.read(native[0]) != binary.read_bytes():
            raise SystemExit("Wheel did not bundle the verified binary")
        record = metadata.removesuffix("WHEEL") + "RECORD"
        rows = list(csv.reader(io.StringIO(wheel.read(record).decode())))
        if {row[0] for row in rows} != set(names):
            raise SystemExit("Wheel RECORD does not cover all members")
        for name, digest, size in rows:
            if name == record:
                if digest or size:
                    raise SystemExit("RECORD must not hash itself")
                continue
            content = wheel.read(name)
            actual = base64.urlsafe_b64encode(hashlib.sha256(content).digest()).rstrip(b"=")
            if digest != f"sha256={actual.decode()}" or size != str(len(content)):
                raise SystemExit(f"Invalid RECORD: {name}")


def check() -> None:
    current = version()
    with tempfile.TemporaryDirectory(prefix="leesh-release-check-") as temporary:
        work = Path(temporary)
        run("uv", "build", "--no-sources", "--out-dir", str(work / "dist"))
        artifacts = sorted((work / "dist").glob("*.whl")) + sorted((work / "dist").glob("*.tar.gz"))
        if len(artifacts) != 2:
            raise SystemExit("Expected one wheel and one sdist")
        for index, artifact in enumerate(artifacts):
            if artifact.suffix == ".whl":
                verify_wheel(artifact)
            environment = work / f"venv-{index}"
            run("uv", "venv", "--python", sys.executable, str(environment), cwd=work)
            python = environment / ("Scripts/python.exe" if os.name == "nt" else "bin/python")
            run(
                "uv",
                "pip",
                "install",
                "--python",
                str(python),
                "--no-deps",
                str(artifact),
                cwd=work,
            )
            run(
                str(python),
                "-I",
                "-c",
                f"from importlib.metadata import version; assert version('leesh') == {current!r}",
                cwd=work,
            )
            run(str(python), "-I", "-m", "leesh", "rules", cwd=work)
            scripts = environment / ("Scripts" if os.name == "nt" else "bin")
            for command in ("leesh",):
                executable = command + (".exe" if os.name == "nt" else "")
                run(str(scripts / executable), "rules", cwd=work)


def verify_distribution(target: str) -> None:
    current = version()
    wheel = ROOT / "dist" / f"leesh-{current}-py3-none-{TARGETS[target]}.whl"
    verify_wheel(wheel, Path(os.environ["LEESH_NATIVE_BINARY"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("stamp").add_argument("tag")
    commands.add_parser("check")
    commands.add_parser("verify").add_argument("target", choices=TARGETS)
    args = parser.parse_args()
    if args.command == "stamp":
        stamp(args.tag)
    elif args.command == "verify":
        verify_distribution(args.target)
    else:
        check()
