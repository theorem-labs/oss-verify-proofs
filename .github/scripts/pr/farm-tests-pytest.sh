set -euo pipefail
# the stream_tools job's install step says why everything else comes from dev/stream/uv.lock's `ci`
# group, with --locked
python -m pip install --quiet --no-index --find-links "$RUNNER_TEMP/pip-wheels" --require-hashes \
  --only-binary=:all: -r "$RUNNER_TEMP/uv-requirement.txt"
uv export --project dev/stream --locked --only-group ci --no-emit-project \
  --output-file "$RUNNER_TEMP/stream-tools-requirements.txt"
python -m pip install --quiet --no-index --find-links "$RUNNER_TEMP/pip-wheels" --require-hashes \
  --only-binary=:all: -r "$RUNNER_TEMP/stream-tools-requirements.txt"
python -m pytest --version
