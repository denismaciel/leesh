.PHONY: dev check test build release-check

dev:
	uv sync --locked

check: dev
	uv run --no-sync ruff format --check .
	uv run --no-sync ruff check .
	uv run --no-sync ty check

test: dev
	uv run --no-sync pytest
	uv run --no-sync leesh check

build:
	uv build --no-sources

release-check: dev
	uv run --no-sync python scripts/release.py check
