set -euo pipefail
# uv's pin, pr.yml's workflow-level UV_REQUIREMENT (its comment says why uv is pinned), as two lines, as the stream
# jobs' key steps write it
printf '%s \\\n    %s\n' "${UV_REQUIREMENT% *}" "${UV_REQUIREMENT#* }" > "$RUNNER_TEMP/uv-requirement.txt"
python -m pip install --quiet --require-hashes --only-binary=:all: -r "$RUNNER_TEMP/uv-requirement.txt"
uv export --project head/dev/stream --locked --only-group ci --no-emit-project \
  --output-file "$RUNNER_TEMP/stream-tools-requirements.txt"
python -m pip install --quiet --require-hashes --only-binary=:all: \
  -r "$RUNNER_TEMP/stream-tools-requirements.txt"
python -m pytest --version
