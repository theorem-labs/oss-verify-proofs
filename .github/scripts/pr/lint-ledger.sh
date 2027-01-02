set -euo pipefail
# tools older than oft ledger judge only the two trees, in the lint step
[ -f base/tools/oft/ledger.py ] || { echo "the base's tools have no oft ledger"; exit 0; }
# base..HEAD as commits and trees, without file contents (11 MiB for main and proofs/make, where one
# checkout of either is 4.6 GB); git fetches the few finding.yaml and unpatched.yaml the ledger reads, and
# release.yaml at the tip and where the tip's history meets the base
# GitHub at times fails to serve an old tree of main ("bad tree object", then "bad pack header"; seen four
# times on 2026-11-02, each passing on a re-run), so the fetch is tried 3 times, 30 s then 90 s apart.  A
# failed try can leave the clone unshallowed, and --unshallow on a complete clone is an error, so each try
# asks git whether the clone is still shallow.
for attempt in 1 2 3; do
  unshallow=()
  [ "$(git -C head rev-parse --is-shallow-repository)" = true ] && unshallow=(--unshallow)
  if git -C head fetch --no-tags --filter=blob:none "${unshallow[@]}" origin "$BASE" "$(git -C head rev-parse HEAD)"; then
    break
  fi
  [ "$attempt" = 3 ] && { echo "::error::the history fetch failed 3 times"; exit 1; }
  echo "::warning::the history fetch failed (attempt $attempt of 3); GitHub's intermittent tree-serving fault of 2026-11-02 (bad tree object) is the known cause; trying again"
  sleep $((attempt == 1 ? 30 : 90))
done
ledger_base="$BASE"
if [ "$ROUTED" != true ]; then
  # No base to compare with (the base step): the ledger reads the tip's whole history, judged from a commit
  # with no files and no history (made here, never pushed), so every commit of the tip is in BASE..TIP and
  # every record is held from its anchor on.  It fails closed: a record whose runs were recorded again
  # under a later runner image (which a base would have let through) is a finding here, and a run of the
  # push once its base can be fetched again judges it from that base.
  ledger_base="$(git -C head -c user.name=pr.yml -c user.email=pr.yml@invalid commit-tree \
    "$(git -C head hash-object -t tree -w /dev/null)" -m "no base: the tip's whole history is the change")"
  echo "no base to compare with: the findings ledger reads the tip's whole history"
fi
PYTHONPATH=base/tools python -m oft --root head ledger --base "$ledger_base"
