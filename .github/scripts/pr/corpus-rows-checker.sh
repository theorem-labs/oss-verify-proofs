set -euo pipefail
[[ "$BASE" =~ ^[0-9a-f]{40}$ ]] || { echo "::error::the plan named no base commit ('$BASE')"; exit 1; }
checker_of() {
  local out
  out=$(PYTHONPATH=base/tools python -c 'import sys; from oft import keys
print(keys.checker(sys.argv[1], sys.argv[2]))' head "$1") || return 1
  [[ "$out" =~ ^[0-9a-f]{64}$ ]] || return 1
  echo "$out"
}
head_sha=$(git -C head rev-parse HEAD)
from=$(checker_of "$BASE") ||
  { echo "::error::the base's tools could not compute keys.checker of the base $BASE"; exit 1; }
to=$(checker_of "$head_sha") ||
  { echo "::error::the base's tools could not compute keys.checker of this head $head_sha"; exit 1; }
echo "keys.checker of the base $BASE (the base's tools): $from"
echo "keys.checker of this head $head_sha (the base's tools): $to"
[ "$from" = "$to" ] || {
  echo "::error::this change moves keys.checker ($from to $to) and adds corpus rows: put the rows in a pull request of their own"
  exit 1; }
