set -euo pipefail
# This job's verdict is whatever these tools say, so they are pinned by version and by the hash of the
# file pip installs.  Unpinned, a release that renames a message or adds a rule turns a red tree green
# or a green tree red with no commit here: the pull request that added this job records one such case,
# where `ruff format --check` was read for a phrase ruff 0.17.3 no longer prints.  `--only-binary`
# keeps pip to the wheels those hashes name, and `--no-index --find-links` to the ones the job's wheel
# steps put in $RUNNER_TEMP/pip-wheels, out of the Actions cache or from PyPI (tools/oft/README.md,
# "The wheels in the Actions cache").
#
# The versions and hashes are NOT written here.  dev/stream/uv.lock is what resolves this package's
# environment, so the list the job installs is a group of dev/stream/pyproject.toml (`ci`) exported
# from that lock.  Written out here instead, the list is a second copy of the lock, and the copy
# drifts: it pinned pytest 8.4.2 while the lock resolved 9.2.0, a major apart, under a comment
# claiming the two agreed (the quality review of pull request 496, round 5).  Raise a version with
# `uv lock --upgrade-package <name>` in dev/stream and this job takes it with no edit, once that
# change is on the base: the lock is the base's (base/dev/stream), as the checker that reads these
# tools is, since a package installed here runs in every later step of the job (a wheel's .pth file
# runs at each start of python), the base's steps among them.  The other jobs that install the `ci`
# group (stream_outside_tests, stream_alone_tests and stream_whole_tree_tests) run no step of the
# base's and read the change's own lock, by dev/stream/ci/install-ci-group.sh.
#
# uv itself is the one pin the workflow writes, because uv is what reads the lock and so cannot come
# out of it: it resolves this repository's dependencies rather than being one of them.  The job's key
# step writes it to $RUNNER_TEMP/uv-requirement.txt.  It is installed for its own sake too -- uv
# builds the environment a box runs from (src/ossv/tools.py, install_package), and without it a
# deploy falls back to `python3 -m venv` and pip and resolves afresh; tests/test_ossv_tools.py takes
# the same branch, so a job without uv proves only the fallback.  The hash is the manylinux x86_64
# wheel, which is what a GitHub runner takes.
python -m pip install --quiet --no-index --find-links "$RUNNER_TEMP/pip-wheels" --require-hashes \
  --only-binary=:all: -r "$RUNNER_TEMP/uv-requirement.txt"
# `--locked`: refuse to re-resolve AND fail when the lock no longer matches pyproject.toml, so a `ci`
# group changed without `uv lock` fails the job instead of quietly installing the old list.  `--frozen`
# alone is only the first half: measured, an unlocked `ci` dependency exports the stale set and exits 0,
# while `--locked` exits 2 with "The lockfile at uv.lock needs to be updated" (496, round 5.2, R5-3).
uv export --project base/dev/stream --locked --only-group ci --no-emit-project \
  --output-file "$RUNNER_TEMP/stream-tools-requirements.txt"
python -m pip install --quiet --no-index --find-links "$RUNNER_TEMP/pip-wheels" --require-hashes \
  --only-binary=:all: -r "$RUNNER_TEMP/stream-tools-requirements.txt"
ruff --version && uv --version && python -m pytest --version
