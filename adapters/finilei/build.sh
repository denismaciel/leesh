#!/usr/bin/env bash
# Build against a trusted Finilei 0.6.0 checkout without modifying it.
set -euo pipefail
source_root=$(realpath "${1:?expected a Finilei 0.6.0 checkout}")
output=${2:?expected an output binary path}
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
grep -qx 'version = "0.6.0"' "$source_root/Cargo.toml" || { echo "expected Finilei 0.6.0" >&2; exit 1; }
for name in ir syntax check; do
    export CARGO_MANIFEST_DIR="$source_root/crates/finilei-$name"
    rustc --edition 2024 --crate-type rlib --crate-name "finilei_$name" \
        "$CARGO_MANIFEST_DIR/src/lib.rs" -L "$build" --out-dir "$build" \
        --extern finilei_syntax --extern finilei_ir
done
rustc --edition 2024 "$(dirname "$0")/main.rs" -L "$build" --extern finilei_check --extern finilei_ir -o "$output"
