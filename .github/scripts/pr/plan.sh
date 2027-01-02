set -euo pipefail
# The base supplies both the guard and the read set. Check before an omitted release.yaml can mean no plan. The
# interface this script needs is named here: a guard that implements another, or answers anything but true, stops.
guard=base/tools/publish/checkout_inputs.py
if [ -e "$guard" ]; then
  narrow=$(python3 "$guard" --narrowing checkout-inputs/1)
  [ "$narrow" = true ] || { echo "::error::$guard --narrowing checkout-inputs/1 answered '$narrow', not true"; exit 1; }
  python3 base/tools/publish/pr_checkout.py plan
fi
# On theorem-labs/oss-verify-proofs, release-check.yml checks a push to main on that commit alone: the parts
# whose content key the push changes, the same parts this run would check.  So this run plans none (an empty
# plan: no check job, no draft), and lint, tests and controls still run in full (the reach step's fast filter
# starts every slow job whole on a push).
# It gives every answer the required job reads: no unit, no deferred check, and the base's tools.
if [ "${GITHUB_REPOSITORY:-}" = theorem-labs/oss-verify-proofs ] && [ "${GITHUB_EVENT_NAME:-}" = push ]; then
  echo '{"all": false, "units": [], "check_units": [], "parts": [], "jobs": []}' > "$RUNNER_TEMP/plan.json"
  { echo "units=0"; echo "deferred=false"; echo "tools=base"; } >> "$GITHUB_OUTPUT"
  echo "### no part planned: release-check.yml checks a push to main" >> "$GITHUB_STEP_SUMMARY"
  echo "no part planned: release-check.yml checks a push to main, on that commit alone"
  exit 0
fi
if [ ! -e head/release.yaml ]; then
  echo 'plan=[]' >> "$GITHUB_OUTPUT"; echo "units=0" >> "$GITHUB_OUTPUT"
  echo "deferred=false" >> "$GITHUB_OUTPUT"; echo "tools=base" >> "$GITHUB_OUTPUT"; exit 0
fi
# Which tools plan and, with them, lint and check.  The base's, so that a change cannot judge itself --
# except for the one change they cannot read at all: a change that brings the tools and the facts those
# tools read together, where the base's tools read no proof of any fuzz target, so their plan would check
# no proof while saying it checked everything it planned.  (They may still read some fuzz targets: a
# project whose project.yaml and harness.yaml have the base's shape loads, while its proofs, in a layout the
# base does not know, do not; the count is of fuzz targets with a proof.)
#
# A change may not name itself for that.  The base names it, in base/tools/oft/migration-pin.yaml, by a
# digest of the change's tools/ and theories/ (below): setting that file is its own reviewed pull
# request, or on theorem-labs/oss-verify-proofs a commit below the release, which counts for that release alone
# (RELEASE_PIN), and the pin is compared with this tree before anything of the change runs.  Two counts must
# agree with it: the base's tools read no fuzz target with a proof in this tree, and the change's own read
# some.  The counts are a symptom, not the authority -- the pin is -- and neither count says the facts are
# sound: what judges the tree is the lint, the plan and the check that follow, by the pinned tools.
# What the pin names: every file of tools/ and theories/ of this tree, with its mode, its object id and its
# path, in git's order, and the attributes git checks those files out with (a .gitattributes change alters
# the bytes without changing a blob, as keys.CHECKOUT_ATTRIBUTES says), digested.  The pin file itself is
# left out, since its own content is what the digest would otherwise have to predict.  This is the pull
# request's merge commit, so it is the tree the jobs read, not the branch's; with an argument, that commit's.
head_digest() {
  local files
  files=$(git -C head ls-tree -r "${1:-HEAD}" -- tools theories \
    | grep -v $'\ttools/oft/migration-pin\\.yaml$')
  { echo "$files"
    cut -f2 <<< "$files" | git -C head check-attr --stdin --source="${1:-HEAD}" \
      text eol crlf filter ident working-tree-encoding
  } | sha256sum | cut -d' ' -f1
}
# The tree a deferred check's pin names (below): every file of this tree, with its mode, its object id and its
# path, in git's order, the pin file left out as above, digested.  tools/oft/ci/pin-digests.sh prints both
# digests of a commit, for the pull request that sets the pin.
tree_digest() {
  git -C head ls-tree -r HEAD | { grep -v $'\ttools/oft/migration-pin\\.yaml$' || [ $? -eq 1 ]; } \
    | sha256sum | cut -d' ' -f1
}
# The pin, read once: digest, check, tree and check_of_record, one line each ('' for a key it does not
# have, and for a base with no pin file or a pin of another schema); a value that is not one line of text
# fails, rather than read as some other answer, and a digest that is not 64 hexadecimal characters is ''
# (nothing else names a tree of tools/ and theories/).
pinned() {
  python - <<'PY'
import sys, yaml
try:
    pin = yaml.safe_load(open("base/tools/oft/migration-pin.yaml")) or {}
except FileNotFoundError:
    pin = {}
if not isinstance(pin, dict) or pin.get("schema") != "oss-fuzz-theorems/migration-pin/1":
    pin = {}
for key in ("digest", "check", "tree", "check_of_record"):
    value = pin.get(key)
    if value is None:
        value = ""
    if not isinstance(value, str) or "\n" in value or "\r" in value:
        sys.exit("the base's migration pin: %s is not one line of text" % key)
    if key == "digest" and not (len(value) == 64 and set(value) <= set("0123456789abcdef")):
        value = ""
    print(value)
PY
}
# A count is a reading only when the probe exits 0 and prints one number: a probe that fails, or prints
# anything else, read nothing.  It counts the fuzz targets of this tree that have a statement with a proof,
# as the tools at PYTHONPATH load them.
cat > "$RUNNER_TEMP/count-units.py" <<'PY'
from oft import facts
print(sum(1 for h in facts.load("head").harnesses() if any(s.proof for s in h.statements.values())))
PY
count() {
  local out
  out=$(PYTHONPATH="$1" python "$RUNNER_TEMP/count-units.py") || return 1
  case "$out" in ''|*[!0-9]*) return 1 ;; esac
  echo "$out"
}
if [ "${GITHUB_REPOSITORY:-}" = theorem-labs/oss-verify-proofs ] && [ "${RELEASE_PIN:-}" != true ]; then
  # a pin stays on public main after its release, where it authorizes no other change (the plan job's base step says
  # which merge is a release's): the four empty lines of a base with no pin
  printf '\n\n\n\n' > "$RUNNER_TEMP/pin.txt"
else
  pinned > "$RUNNER_TEMP/pin.txt" || { echo "::error::the base's migration pin cannot be read"; exit 1; }
fi
# each value exactly as the pin has it: `deferred ` is another word
{ IFS= read -r pin; IFS= read -r pin_check; IFS= read -r pin_tree; IFS= read -r pin_record; } \
  < "$RUNNER_TEMP/pin.txt"
tools=base/tools
if [ -n "$pin" ]; then
  here=$(head_digest)
  echo "the base pins the tools and theories of one change: $pin; this change has $here"
  if [ "$pin" = "$here" ]; then
    # The count is of fuzz targets with a proof, so the pinned change takes its own tools exactly when the
    # base's tools read no proof in this tree, however many fuzz targets of their shape they still load.
    base_units=$(count base/tools) ||
      { echo "::error::the base's tools could not count the fuzz targets of this tree"; exit 1; }
    echo "fuzz targets with a proof in this tree, read by the base's tools: $base_units"
    if [ "$base_units" -eq 0 ]; then
      # only now does any code of the change run: the base pinned this very tree, and its own tools read
      # no proof in it
      head_units=$(count head/tools) || head_units=
      echo "read by the change's own tools: ${head_units:-(no count)}"
      if [ -n "$head_units" ] && [ "$head_units" -gt 0 ]; then
        tools=head/tools
        echo "::notice::the base pins this change's tools, its own tools read no proof in this tree, and"\
          "the change's read $head_units fuzz target(s) with a proof: this change's tools plan every part"\
          "of it, lint it and check it"
      else
        # A plan from here would check no proof, and the run would report that it checked everything it
        # planned.
        echo "::error::the base pins this change's tools, and no tools read a proof in this tree:"\
          "the base's read $base_units and the change's own ${head_units:-gave no count}, so a plan here"\
          "would check no proof"
        exit 1
      fi
    else
      echo "::notice::the base's tools read $base_units fuzz target(s) with a proof in this tree, so they"\
        "judge it, pin or no pin"
    fi
  fi
fi
# The pin may defer a proof check, too: the pin's `check: deferred` names a check of record outside this
# workflow (`check_of_record`), because every part of a whole tree does not fit in a merge queue group's
# 325 minutes (a release line's join; a change that re-keys every part of the corpus).  Then every part is
# planned below (`deferred`, which the elsewhere step reads), and the elsewhere step decides whether a check
# job runs: where the base lists dev/stream/data/corpus-checks.tsv, only on a pass row of every planned part
# at its key here (the pin's own line holds none); where it lists none (theorem-labs/oss-verify-proofs),
# on the pin's line (that step says why).
# Only for the tree the pin names (`tree`, the whole tree but the pin file), and the tree alone says it:
# a deferral turns off the check jobs, not the rules that judge the tree, so it holds whichever tools the
# digest above named, the base's or the change's own.  Any other tree -- a commit merged into the base
# after the pin, or another change -- is planned below; with the pinned tools it fails instead,
# before a check job is planned, since those tools were pinned for the tree the pin names.
deferred=false
case "$pin_check" in
  '') ;;
  deferred)
    here_tree=$(tree_digest)
    echo "the base pins tree ${pin_tree:-(none)} for a deferred check; this tree is $here_tree"
    if [ "$pin_tree" = "$here_tree" ]; then
      [ -n "$pin_record" ] || {
        echo "::error::the base pins a deferred check of this tree and names no check of record"; exit 1; }
      deferred=true
      echo "::notice::the base pins this tree for a deferred check: every part is planned, and the"\
        "elsewhere step decides the deferral; the check of record: $pin_record"
    elif [ "$tools" = head/tools ]; then
      echo "::error::the base pins tree ${pin_tree:-(none)} for a deferred check, and this tree is $here_tree"
      exit 1
    else
      echo "::notice::the base pins another tree for a deferred check: this tree is checked here as usual,"\
        "but for the build parts a merge queue group defers by key (below)"
    fi ;;
  *)
    echo "::error::the base's migration pin says check '$pin_check', neither deferred nor empty"; exit 1 ;;
esac
echo "tools=${tools%%/*}" >> "$GITHUB_OUTPUT"
echo "deferred=$deferred" >> "$GITHUB_OUTPUT"
# The plan job's plan step needs no more than `tools` (PLAN_TOOLS_ONLY): the keys job runs this script whole for the
# plan (tools/oft/README.md, "keys").
[ -z "${PLAN_TOOLS_ONLY:-}" ] || exit 0
# The `oft plan` call below runs as `bounded NAME OUT timeout -k <grace> <n> COMMAND...`: it writes the call's
# output to OUT and reads the bound <n> from the timeout words, so the call line holds its bound once.  A
# status of 124 (timeout ended the call) or 137 (the call ignored SIGTERM and was killed <grace> s later)
# after at least <n> s is the bound's: the step fails with an error that names the call and a re-run as the
# remedy.  Any other status is the call's own and ends the step as before (a 137 sooner is a kill from
# elsewhere, such as the kernel's out-of-memory killer).  No later step of this job runs after a failure, so
# none reads a partial output.  The bound: 600 s, 13 times the longest plan step of 150 plan jobs on
# ubuntu-24.04 (44 s).  With timeout's 10 s of grace the call ends by 610 s, and with the read of main below
# (its fetch and digest, 125 s at most) the job's other steps keep more than 17 of its 30 minutes (Dispatch
# issue OSSV-878).
bounded() {
  local name=$1 out=$2 bound=$6 start=$SECONDS rc=0
  shift 2
  "$@" > "$out" || rc=$?
  if { [ "$rc" -eq 124 ] || [ "$rc" -eq 137 ]; } && [ $((SECONDS - start)) -ge "$bound" ]; then
    echo "::error::$name did not end within its bound of $bound s, so it was stopped. A slow runner is the usual cause: re-run the job. If the re-run is stopped too, $name is slow on this change."
    exit 1
  fi
  return "$rc"
}
# 20 jobs, as before: each job pays about 2 minutes of checkout, base worktree, cache and image before its
# first proof (measured: median 125 s outside the check step), so more jobs buy a shorter
# full re-check for more billed 16-core minutes (64 jobs: about 2.2 hours of that per full re-check against
# 40 minutes; 256: 9 hours).
# Content keys (tools/oft/keys.py): each part of each harness has the key of what its check reads, with
# the statements this run checks (the base's, unless KIND is release), this change's proofs,
# counterexamples and findings (in either layout), and the checker the check jobs run.  On the runner a part
# is checked when its key differs from its key at the base and it is not deferred by key (below), so a change
# to the tools or the workflows checks nothing there.  With no base to compare with (not routed: the base
# step), no part has a key to equal, and every part is checked; oft plan refuses that for a change that is
# not a release, which judges by the base's statements.
# The route of each half.  In this repository alone, judging tools that
# hold the launcher (oft/ci/launch) send the checks to the build service, and the run asks for every part of
# every unit: `oft plan --every --route` writes the halves, with a second half by the checked tree's tools
# for a merge queue group or a release pull request that changes a checker file (plan.halves).  --base then
# names only the statements of a change that is not a release.  Tools before the launcher take no --route:
# their one half is on the runner, but for the change that brings the launcher (a checker file) in a merge
# queue group or a release pull request, whose tree's half alone is on the service, and which the base's
# tools plan with no base: every part.
args=(--pr-kind "$KIND" --max-jobs 20)
event=${GITHUB_EVENT_NAME:-}
if [ "$event" = pull_request ] && [ "$KIND" = release ]; then event=release_pull_request; fi
here=false route=false brings=false
[ "${GITHUB_REPOSITORY_ID:-}" != 1425069221 ] || here=true
if [ "$here" = true ] && [ -f "$tools/oft/ci/launch" ]; then
  route=true
  args+=(--every --route "$RUNNER_TEMP/halves.json" --event "$event" --base-tools base/tools
    --head-tools head/tools --changed "$RUNNER_TEMP/changed.txt" --judge "${tools%%/*}")
elif [ "$here" = true ] && [ "$tools" = base/tools ] && [ -f head/tools/oft/ci/launch ] &&
  { [ "$event" = merge_group ] || [ "$event" = release_pull_request ]; }; then
  brings=true
fi
if [ "$tools" = base/tools ]; then
  # the base's tools judge this change: --base when the base step routed it, but for a release whose every
  # part is planned anyway
  if [ "$ROUTED" != true ]; then
    echo "no base to compare with: every part is planned"
  elif [ "$KIND" != release ] || { [ "$route" = false ] && [ "$brings" = false ]; }; then
    args+=(--base "$BASE")
  fi
else
  # the change's own tools judge it (the base pins them, above): the base is left out, since its keys say
  # what the old tools read of this tree, which is nothing, and --tools HEAD keys every part by the
  # checker the check jobs run, so every part is checked
  args+=(--tools HEAD)
fi
# A merge queue group at another tree than the one the base pins for a deferred check: oft plan leaves out
# each build part with a pass row at its own key in the base's dev/stream/data/corpus-checks.tsv, among the
# rows plan.corpus_passes counts, and checks every other part.  A key holds the checker that keys it
# (keys.checker), so a pass at the key is a pass under this checker.  Only while this group's tools/ and
# theories/ are the base's and main's: a group behind an entry that changes them holds that entry's tools in
# its base too.  The fetch of main is this step's one read of a branch, so it runs only after every other guard
# holds.  It names the branch by its full ref, refs/heads/main, since git takes a tag named main before a branch of
# that name.
# The by-key guard's read of main: main's commit and its digest, `<commit> <digest>` on one line, or a failure.
main_read() {
  git -C head fetch -q --no-tags --depth=1 origin refs/heads/main &&
    main_commit=$(git -C head rev-parse --verify -q 'FETCH_HEAD^{commit}') &&
    main_digest=$(head_digest "$main_commit") &&
    echo "$main_commit $main_digest"
}
by_key=false
if [ "$deferred" = false ] && [ "$pin_check" = deferred ] && [ "$tools" = base/tools ] \
    && [ "${GITHUB_EVENT_NAME:-}" = merge_group ] && [ "$ROUTED" = true ]; then
  if [ -z "$pin_record" ]; then
    echo "::notice::the base's pin names no check of record for its deferred check:"\
      "no part is deferred by key"
  elif [ ! -f base/dev/stream/data/corpus-checks.tsv ]; then
    echo "::notice::the base's dev/stream/data/corpus-checks.tsv cannot be read: no part is deferred by key"
  elif ! group_digest=$(head_digest) || [ "$group_digest" != "$(head_digest "$BASE")" ]; then
    echo "::notice::this group's tools/ or theories/ are not the base's: no part is deferred by key"
  # The read of main: its fetch, then the digest of its tools/ and theories/, whose check-attr fetches main's
  # .gitattributes from origin when this blobless clone does not hold it.  Both are reads of origin, so they run
  # together under one bound, in a shell of their own that the bound ends whole (declare -f hands it both
  # functions), and a read the bound ends defers no part, as a failed one does.  120 s: more than 50 times the
  # 2.2 s that the two took together in a clone of this job's shape from GitHub, with main's .gitattributes
  # fetched on demand.
  elif ! main_answer=$(timeout -k 5 120 bash --noprofile --norc -o pipefail \
      -c "$(declare -f head_digest main_read); main_read"); then
    echo "::notice::main could not be fetched or read: no part is deferred by key"
  else
    main_commit=${main_answer% *} main_digest=${main_answer#* }
    echo "the by-key guard fetched main at $main_commit: its tools/ and theories/ digest is $main_digest, and"\
      "this group's is $group_digest"
    if [ "$main_digest" != "$group_digest" ]; then
      echo "::notice::this group's tools/ or theories/ are not main's: no part is deferred by key"
    else
      args+=(--corpus-checks base/dev/stream/data/corpus-checks.tsv)
      by_key=true
    fi
  fi
fi
PYTHONPATH=$tools bounded "oft plan (content keys)" "$RUNNER_TEMP/plan.json" \
  timeout -k 10 600 python -m oft --root head plan "${args[@]}"
if [ "$route" = false ]; then
  if [ "$(jq '.units | length' "$RUNNER_TEMP/plan.json")" = 0 ]; then echo '[]'
  elif [ "$brings" = true ]; then echo '[{"half":"head","tools":"head","route":"service"}]'
  else echo '[{"half":"base","tools":"'"${tools%%/*}"'","route":"runner"}]'; fi > "$RUNNER_TEMP/halves.json"
fi
halves=$(jq -c . "$RUNNER_TEMP/halves.json")
service=$(jq -c 'map(select(.route == "service"))' <<< "$halves")
runner=$(jq -c 'map(select(.route == "runner"))' <<< "$halves")
{ echo "halves=$halves"; echo "service_halves=$service"; echo "runner_halves=$runner"; } >> "$GITHUB_OUTPUT"
{ echo "### parts checked, and why"
  jq -r '.parts[] | select(.check) | "- \(.unit) \(.part): \(.why)"' "$RUNNER_TEMP/plan.json"
  echo "### parts not checked: $(jq '[.parts[] | select(.check | not)] | length' "$RUNNER_TEMP/plan.json")"
  jq -r '[.parts[] | select(.check | not) | .why] | group_by(.) | .[] | "- \(.[0]): \(length)"' \
    "$RUNNER_TEMP/plan.json"
} >> "$GITHUB_STEP_SUMMARY"
# the plan output is written by the drafts step, with each group's draft binaries in its entry
echo "units=$(jq '.units | length' "$RUNNER_TEMP/plan.json")" >> "$GITHUB_OUTPUT"
if [ "$by_key" = true ]; then
  # the note the required job prints
  n=$(jq '[.parts[] | select(.why | startswith("deferred: "))] | length' "$RUNNER_TEMP/plan.json")
  echo "build parts deferred by key to the base's corpus check table: $n"
  if [ "$n" -gt 0 ]; then
    runs=$(jq -r '[.parts[].why | select(startswith("deferred: ")) | sub("^.* in run\\(s\\) "; "")
                   | split(" ")[]] | unique | join(" ")' "$RUNNER_TEMP/plan.json")
    note="the base's dev/stream/data/corpus-checks.tsv: $n build part(s) left out of the plan, each with"
    note="$note a pass row at its key here, of the run(s) $runs (the migration pin's check of record:"
    note="$note $pin_record)"
    echo "deferred_note=$note" >> "$GITHUB_OUTPUT"
    echo "### $note" >> "$GITHUB_STEP_SUMMARY"
  fi
fi
if [ "$deferred" = true ]; then
  # The parts are planned and counted (units, above), and the plan file stays for the elsewhere step, which
  # empties it when it defers (it says when), so that no check job and no fetch-drafts leg has a group.
  echo "check_of_record=$pin_record" >> "$GITHUB_OUTPUT"
fi
{ echo "### harnesses to check"; jq -r '.units[]' "$RUNNER_TEMP/plan.json"; } >> "$GITHUB_STEP_SUMMARY"
