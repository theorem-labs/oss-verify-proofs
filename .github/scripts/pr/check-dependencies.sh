set -euo pipefail
python -m pip install --quiet --require-hashes -r base/tools/oft/requirements.txt
python -m pip install --quiet --require-hashes --target "$RUNNER_TEMP/pydeps" -r base/tools/oft/requirements.txt
