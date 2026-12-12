# Development

Leesh is implemented in Rust (`rust/`) and packaged with a thin Python launcher shim (`src/leesh/`) for PyPI and `uvx` distribution.

## Environment

Enter the Nix development shell for the pinned Rust toolchain (`1.100.0` via `rust-toolchain.toml`), Python, and `uv`:

```bash
nix develop
```

Without Nix, install Rust matching `rust-toolchain.toml`, a C compiler and `make` (for jemalloc on Unix), Python 3.12+, and `uv`.

## Building and testing

Build the native binary locally and point the Python launcher at it during development:

```bash
cargo build --locked --release --manifest-path rust/Cargo.toml
export LEESH_NATIVE_BINARY="$PWD/rust/target/release/leesh-rust"
make dev
make check
make test
```

Makefile targets:

| Target | What it runs |
| --- | --- |
| `make dev` | `uv sync --locked` |
| `make check` | `ruff format --check`, `ruff check`, `ty check` |
| `make test` | `pytest` and `leesh check` |
| `make build` | `uv build --no-sources` |
| `make release-check` | Verify built wheel and sdist in clean environments |
| `make release-prepare RUN_ID=<id>` | Generate `native-artifacts.json` from a native workflow run |

### Reproduce a Python CI shard

Python 3.12 and 3.13 run `make test` once each. The Python 3.14 job runs
pytest on five parallel workers with the pinned Dafny solver. Each worker
collects the full suite and runs every fifth file in sorted path order,
starting at its one-based shard number. This keeps module fixtures and
parametrized cases together. A failed or empty shard fails CI. The first
shard also checks Unicode data, runs `leesh check` and runs the
[proof smoke tests](../benchmarks/proofs/README.md).

After building and setting `LEESH_NATIVE_BINARY` as above, reproduce shard
two from the repository root with Python 3.14.

```bash
export UV_PYTHON=3.14
make dev
uv run --no-sync leesh verify setup
export LEESH_DAFNY="$HOME/.cache/leesh/dafny/4.11.0/dafny/dafny"
uv run --no-sync python tests/shard.py 2/5 -q --tb=short
```

Append `--collect-only` to see the selected tests without executing them.
Run `make test` for the whole suite locally.

### Rust checks

To run Rust checks directly:

```bash
cargo test --locked --release --manifest-path rust/Cargo.toml
cargo clippy --locked --release --manifest-path rust/Cargo.toml --all-targets -- -D warnings
cargo fmt --manifest-path rust/Cargo.toml --check
```

## Rules and documentation

Rules live in `rust/src/rules/` and are documented in `rust/src/registry.json`. After editing `rust/src/registry.json`, rebuild the binary and regenerate the rule reference:

```bash
uv run leesh rules --format markdown > docs/rules.md
```

## Installing from Git or source

Git and source-distribution installs download the matching release binary and verify its pinned SHA-256 against `native-artifacts.json`; installed packages run offline:

```bash
uv add --dev 'leesh @ git+https://github.com/denismaciel/leesh.git@v0.23.0'
```

## Further reading

- [Native Rust implementation and profiling](../rust/README.md)
- [Performance benchmarks](../benchmarks/README.md)
- [Packaging and release process](releasing.md)
