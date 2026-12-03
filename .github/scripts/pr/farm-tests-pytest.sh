set -euo pipefail
# the stream_tools job's install step says why uv is pinned here and everything else comes from
# dev/stream/uv.lock's `ci` group, with --locked
cat > "$RUNNER_TEMP/uv-requirement.txt" <<'UV_REQUIREMENT'
uv==0.13.6 \
    --hash=sha256:22759b8895e1103578de6fb4cd27e94b4399d021023378d29f01333717751fba
UV_REQUIREMENT
python -m pip install --quiet --require-hashes --only-binary=:all: -r "$RUNNER_TEMP/uv-requirement.txt"
uv export --project dev/stream --locked --only-group ci --no-emit-project \
  --output-file "$RUNNER_TEMP/stream-tools-requirements.txt"
python -m pip install --quiet --require-hashes --only-binary=:all: \
  -r "$RUNNER_TEMP/stream-tools-requirements.txt"
python -m pytest --version
