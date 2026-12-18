"""Verify native artifact selection and integrity without network access."""

from __future__ import annotations

import os
import shutil
import struct
import subprocess
import tomllib
import zipfile
from pathlib import Path
from unittest.mock import Mock

import pytest

import build_backend
from scripts import release


@pytest.fixture(autouse=True)
def clean_environment(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.delenv("LEESH_NATIVE_TARGET", raising=False)
    monkeypatch.delenv("LEESH_NATIVE_BINARY", raising=False)


@pytest.mark.parametrize(
    ("system", "machine", "target", "tag"),
    [
        (
            "Linux",
            "x86_64",
            "x86_64-unknown-linux-musl",
            "manylinux_2_28_x86_64.musllinux_1_2_x86_64",
        ),
        (
            "Linux",
            "aarch64",
            "aarch64-unknown-linux-musl",
            "manylinux_2_28_aarch64.musllinux_1_2_aarch64",
        ),
        ("Darwin", "x86_64", "x86_64-apple-darwin", "macosx_10_13_x86_64"),
        ("Darwin", "arm64", "aarch64-apple-darwin", "macosx_11_0_arm64"),
        ("Windows", "AMD64", "x86_64-pc-windows-msvc", "win_amd64"),
    ],
)
def test_native_platform(
    monkeypatch: pytest.MonkeyPatch, system: str, machine: str, target: str, tag: str
) -> None:
    monkeypatch.setattr(build_backend.platform, "system", lambda: system)
    monkeypatch.setattr(build_backend.platform, "machine", lambda: machine)
    assert build_backend.native_platform() == (target, tag)


def test_unsupported_platform(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(build_backend.platform, "system", lambda: "Linux")
    monkeypatch.setattr(build_backend.platform, "machine", lambda: "riscv64")
    with pytest.raises(RuntimeError, match=r"does not yet ship.*riscv64"):
        build_backend.native_platform()


def test_explicit_target_overrides_host(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(build_backend.platform, "system", lambda: "Linux")
    monkeypatch.setattr(build_backend.platform, "machine", lambda: "riscv64")
    monkeypatch.setenv("LEESH_NATIVE_TARGET", "aarch64-apple-darwin")
    assert build_backend.native_platform() == ("aarch64-apple-darwin", "macosx_11_0_arm64")


def test_unsupported_explicit_target(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("LEESH_NATIVE_TARGET", "unknown-target")
    with pytest.raises(RuntimeError, match="Unsupported LEESH_NATIVE_TARGET: unknown-target"):
        build_backend.native_platform()


@pytest.mark.parametrize(
    ("target", "filename"),
    [
        ("x86_64-unknown-linux-musl", "leesh-rust"),
        ("x86_64-pc-windows-msvc", "leesh-rust.exe"),
    ],
)
def test_local_binary_override(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, target: str, filename: str
) -> None:
    source = tmp_path / "compiled binary"
    source.write_bytes(b"local executable")
    source.chmod(0o600)
    monkeypatch.setenv("LEESH_NATIVE_BINARY", str(source))
    compile_rust = Mock(side_effect=AssertionError("use the supplied executable"))
    monkeypatch.setattr(build_backend.subprocess, "run", compile_rust)
    result = build_backend.bundle_binary(tmp_path, target)
    assert result == tmp_path / "src" / "leesh" / "_bin" / filename
    assert result.read_bytes() == source.read_bytes()
    if os.name != "nt":
        assert result.stat().st_mode & 0o777 == 0o755
    compile_rust.assert_not_called()


def test_source_build_uses_locked_checkout(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    binary = tmp_path / "rust/target/release/leesh-rust"
    binary.parent.mkdir(parents=True)
    binary.write_bytes(b"compiled")
    compile_rust = Mock()
    monkeypatch.setattr(build_backend.subprocess, "run", compile_rust)
    result = build_backend.bundle_binary(tmp_path / "stage", "x86_64-unknown-linux-musl")
    assert result.read_bytes() == b"compiled"
    args = compile_rust.call_args.args[0]
    assert args[:2] == ["cargo", "build"]
    assert "--locked" in args and "rust/Cargo.toml" in args
    assert compile_rust.call_args.kwargs["check"]


def test_source_build_fails_closed(tmp_path, monkeypatch):
    stale = tmp_path / "rust/target/release/leesh-rust"
    stale.parent.mkdir(parents=True)
    stale.write_bytes(b"stale")
    monkeypatch.chdir(tmp_path)
    monkeypatch.setattr(
        build_backend.subprocess, "run", Mock(side_effect=subprocess.CalledProcessError(1, "cargo"))
    )
    with pytest.raises(subprocess.CalledProcessError):
        build_backend.bundle_binary(tmp_path, "x86_64-unknown-linux-musl")
    assert not (tmp_path / "src/leesh/_bin/leesh-rust").exists()


def test_cross_build_requires_explicit_executable(tmp_path, monkeypatch):
    monkeypatch.setenv("LEESH_NATIVE_TARGET", "aarch64-apple-darwin")
    with pytest.raises(RuntimeError, match="require LEESH_NATIVE_BINARY"):
        build_backend.bundle_binary(tmp_path, "aarch64-apple-darwin")


@pytest.mark.parametrize("target", ["aarch64-apple-darwin", "x86_64-unknown-linux-musl"])
def test_cross_platform_wheel_preserves_editable_binary(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, target: str
) -> None:
    """Release staging must not replace the executable used by local developers."""
    package = tmp_path / "src/leesh"
    (package / "_bin").mkdir(parents=True)
    (package / "__init__.py").write_text("")
    host_binary = package / "_bin/leesh-rust"
    host_binary.write_bytes(b"host executable")
    target_binary = tmp_path / "macos-executable"
    payload = elf_executable() if "linux" in target else b"macOS executable"
    target_binary.write_bytes(payload)
    (tmp_path / "pyproject.toml").write_text(
        '[project]\nname = "leesh"\nversion = "1.2.3"\n'
        '[project.scripts]\nleesh = "leesh._native:main"\n'
        '[build-system]\nrequires = ["uv_build==0.12.4"]\nbuild-backend = "uv_build"\n'
        '[tool.uv.build-backend]\nmodule-name = "leesh"\nsource-exclude = ["_bin/**"]\n'
    )
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("LEESH_NATIVE_BINARY", str(target_binary))
    monkeypatch.setenv("LEESH_NATIVE_TARGET", target)
    destination = tmp_path / "dist"
    destination.mkdir()
    filename = build_backend.build_wheel(str(destination))
    assert filename.endswith(f"-py3-none-{release.TARGETS[target]}.whl")
    release.verify_wheel(destination / filename, target_binary)
    assert host_binary.read_bytes() == b"host executable"
    with zipfile.ZipFile(destination / filename) as wheel:
        assert wheel.read("leesh/_bin/leesh-rust") == payload


def elf_executable(
    machine: int = 62, extra_type: int | None = None, dynamic_needed: bool = False
) -> bytes:
    """Small ELF fixture containing executable and optional dynamic segments."""
    count = 1 + (extra_type is not None)
    size = 64 + 56 * count + 32
    ident = b"\x7fELF\x02\x01\x01" + bytes(9)
    data = bytearray(
        struct.pack(
            "<16sHHIQQQIHHHHHH",
            ident,
            3,
            machine,
            1,
            0x400000 + 64 + 56 * count,
            64,
            0,
            0,
            64,
            56,
            count,
            0,
            0,
            0,
        )
    )
    data.extend(struct.pack("<IIQQQQQQ", 1, 5, 0, 0x400000, 0, size, size, 4096))
    if extra_type is not None:
        data.extend(
            struct.pack("<IIQQQQQQ", extra_type, 4, size - 32, 0x400000 + size - 32, 0, 32, 32, 8)
        )
    data.extend(struct.pack("<qQqQ", int(dynamic_needed), 1, 0, 0))
    return bytes(data)


@pytest.mark.parametrize(
    ("machine", "target"), [(62, "x86_64-unknown-linux-musl"), (183, "aarch64-unknown-linux-musl")]
)
@pytest.mark.parametrize("static_pie", [False, True])
def test_static_elf_accepts_both_architectures(tmp_path, machine, target, static_pie):
    binary = tmp_path / "binary"
    binary.write_bytes(elf_executable(machine, 2 if static_pie else None))
    build_backend.verify_static_linux(binary, target)


@pytest.mark.parametrize(
    "data",
    [
        b"not ELF",
        elf_executable()[:100],
        elf_executable(183),
        elf_executable(extra_type=3),
        elf_executable(extra_type=2, dynamic_needed=True),
    ],
)
def test_portable_tag_rejects_unproven_executable(tmp_path, data):
    binary = tmp_path / "binary"
    binary.write_bytes(data)
    with pytest.raises(RuntimeError):
        build_backend.verify_static_linux(binary, "x86_64-unknown-linux-musl")


@pytest.mark.parametrize("tag", ["v0.0.0", "v01.2.3", "1.2.3", "v1.2", "v1.2.3rc1", "v1.2.3\n"])
def test_invalid_release_tag_is_rejected(tag):
    with pytest.raises(SystemExit, match="release tag"):
        release.stamp(tag)


def test_release_stamps_only_local_packages(tmp_path, monkeypatch):
    (tmp_path / "rust").mkdir()
    for package, manifest, lock in (
        ("leesh", "pyproject.toml", "uv.lock"),
        ("leesh-rust", "rust/Cargo.toml", "rust/Cargo.lock"),
    ):
        for filename in (manifest, lock):
            path = tmp_path / filename
            shutil.copyfile(release.ROOT / filename, path)
            # Also run in a release checkout, where the package has already been stamped.
            text = path.read_text().replace(
                f'name = "{package}"\nversion = "{release.version()}"',
                f'name = "{package}"\nversion = "0.0.0"',
            )
            path.write_text(text)
    monkeypatch.setattr(release, "ROOT", tmp_path)
    monkeypatch.setenv("RELEASE_TAG", "v1.2.3")
    release.stamp("v1.2.3")
    assert release.version() == "1.2.3"
    for name, lock in (("leesh", "uv.lock"), ("leesh-rust", "rust/Cargo.lock")):
        packages = tomllib.loads((tmp_path / lock).read_text())["package"]
        assert [p["version"] for p in packages if p["name"] == name] == ["1.2.3"]
    monkeypatch.setenv("RELEASE_TAG", "v1.2.4")
    with pytest.raises(SystemExit, match="does not match"):
        release.version()


def test_stamp_rejects_missing_marker(tmp_path, monkeypatch):
    monkeypatch.setattr(release, "ROOT", tmp_path)
    (tmp_path / "pyproject.toml").write_text('name = "other"\nversion = "0.0.0"')
    with pytest.raises(SystemExit, match="unique development version"):
        release.stamp("v1.2.3")
