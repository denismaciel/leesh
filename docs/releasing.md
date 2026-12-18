# Releasing Leesh

Push a new numeric `vX.Y.Z` tag on a commit already merged into `main`.
For example, from an up-to-date main checkout, publish 0.32.1 with one command.

```bash
git push origin HEAD:refs/tags/v0.32.1
```

The tag sets the version. Leave the development placeholder `0.0.0` in the
Python and Cargo manifests and lockfiles. The workflow updates those four
files only in the build checkouts. It never writes to the repository.

## What runs

1. The release workflow checks that the tag points to a commit on canonical
   main. It runs the full CI suite and builds distributions in parallel.
2. Each platform builds the locked Rust sources, tests the executable and
   packages it into a wheel. The job checks the bundled bytes, metadata,
   executable permissions and RECORD, then runs the installed CLI. Linux
   x86-64 also builds the source distribution and builds its wheel from it.
3. After all checks pass, a separate job downloads the five wheels and one
   source distribution from this run. It publishes only to PyPI with
   attestations. There is no GitHub Release or separate binary download.

Pull requests changing the workflow, build backend or release script rehearse
packaging with `v0.0.1`. The publish job only runs on tag pushes. The trusted
publisher for `leesh` is bound to `denismaciel/leesh`, `release.yml` and the
`pypi` environment, which only admits `v*` tags. Only the publisher can request
an identity token. It checks out no code and runs no package builds.

If a runner fails before upload, rerun failed jobs on the same workflow run.
Never move a tag or overwrite a published file. For a bad published release,
merge a fix and push a new version. Keep historical GitHub releases available
for clients pinned to older versions.

## Local checks

See [development](development.md) for the developer toolchain. With
`LEESH_NATIVE_BINARY` set to a portable executable, run `make release-check`
to install and test the wheel and source distribution in clean environments.
Linux release wheels require a static musl executable of the right architecture.
The build backend checks ELF headers, the executable entry point and the absence
of a dynamic loader and shared dependencies. A locally compiled Linux host
binary uses a generic platform tag.

Regenerate `THIRD_PARTY_NOTICES.txt` with
`uv run python scripts/generate_notices.py` when changing dependencies or the
Rust toolchain.
