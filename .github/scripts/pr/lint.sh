set -euo pipefail
# the interface this script needs of the base's guard, named here: a guard that implements another, or answers
# anything but true, stops the step
guard=base/tools/publish/checkout_inputs.py
if [ -e "$guard" ] && [ "$(git -C head config --bool core.sparseCheckout || true)" != true ]; then
  narrow=$(python3 "$guard" --narrowing checkout-inputs/1)
  [ "$narrow" = true ] || { echo "::error::$guard --narrowing checkout-inputs/1 answered '$narrow', not true"; exit 1; }
  python3 "$guard" --repo head --commit "$(git -C head rev-parse HEAD)" --mode whole
fi
args=(--changed "$RUNNER_TEMP/changed.txt" --pr-kind "$KIND")
# those of args that `oft lint-inputs` takes too, for a project part (lint_by, below): each but the ledger's --base
# and --skeleton, which are the cross-project mode's alone
input_args=("${args[@]}")
# the findings ledger is compared with the base's when the base has one, in either layout; tools older than
# findings/ take no --base
ledger_base=false
if [ -d base/findings ] || compgen -G 'base/projects/*/unpatched.yaml' > /dev/null \
    || compgen -G 'base/projects/*/*/findings' > /dev/null; then
  ledger_base=true
  args+=(--base "$GITHUB_WORKSPACE/base")
fi
# before the first release is exported there are no facts, and the text rules still run
[ -e head/release.yaml ] || args+=(--skeleton)
# The licence-pending entries a pull request may keep are those of the base commit: lint reads them through
# git from this checkout of the base, so a pull request that changes proof files adds none
# (tools/oft/lint.py, apply_pending).  Tools older than --pending-base take none.  The change's own tools,
# when the plan names them (below), read the tree's own entries, as the whole_tree_lint job's lint does.
if grep -q -- '"--pending-base"' base/tools/oft/__main__.py; then
  args+=(--pending-base "$GITHUB_WORKSPACE/base")
  input_args+=(--pending-base "$GITHUB_WORKSPACE/base")
fi
# A routed change (the base step: a pull request into main or into any other branch, a merge queue group, a
# push to main): the per-file text rules (private data, links, proofs, licence) read only the files that differ from
# the base (--changed-only), or every file when one of them is a fact (but CHANGELOG.md), a finding's
# finding.yaml, a build record, a project's NOTICE, a .gitattributes, tools/oft/lint-exceptions.yaml,
# tools/oft/third-party-proofs.yaml or a licence text lint pins (LICENSES/anthropic-proofs-LICENSE,
# -LICENSE-MIT and -NOTICE, and LICENSES/coq-community-huffman-LICENSE): a margin over the four files a
# verdict reads, a build record and a NOTICE, which decide their own files' licence verdicts, and the table
# and the licence texts that decide a third-party file's (tools/oft/lint.py, read_by_every_verdict).  So an
# unchanged file gets the verdict it has at the base: the same rules (the base's; the change's own tools lint
# the whole tree in the whole_tree_lint job, in each run that starts every slow job) over the
# same blobs and attributes, and the same facts.  Into main, each commit of main was judged so on its own
# change, from main as its push runs linted it whole before this routing on.  Into another branch (a stacked
# one, a lane's branch) the base's files may never have been linted whole, and that is accepted: such a
# branch reaches main only through a pull request into main, whose own lint reads every file that differs
# from main, so the gate into main is unchanged.  Before 2026-11-03 a pull request into another branch
# linted every file: 152 of 158 such lint jobs in 14:00-22:00Z 2026-11-02 were whole-tree 16-core lints,
# US$95.66 of the job's US$115.69 (Dispatch INFRA-991).  Every path keeps its name checks (paths: every path, what
# this kind of change may touch, the findings ledger); under --changed-only lint reads the bytes of the per-file
# rules' scope only (Dispatch issue OSSV-1032), and an unchanged file's bytes keep the verdict they had at the base.
# The whole_tree_lint job reads every byte in every merge queue group, which decision 3 of Dispatch issue OSSV-1029
# rests on; a pull request or a merge queue group whose lint reads every file lints here in four parts (THE PARTS).
# A push with no base to compare with lints every file, and so do tools older than --changed-only.  One cost: a
# per-file finding on main, which only a commit whose run failed could leave there, fails no later change that leaves
# that file as it is; the run that let it in stays failed.
# The plan job's lint_gate step answers the same question before this job starts, to choose its
# runner: its clauses are these and two more (the plan's `tools` answer, and whether a changed path
# is one read_by_every_verdict, which has lint read every file anyway), so its answer is `true` only
# where this step takes --changed-only.  The verdict is this step's alone: it reads ROUTED and the
# base's tools from this job's own checkout, as lint_records' ledger step does from its own.
if [ "$ROUTED" = true ] \
    && grep -q -- '"--changed-only"' base/tools/oft/__main__.py; then
  args+=(--changed-only "$BASE")
  input_args+=(--changed-only "$BASE")
fi
# THE PARTS (Dispatch issue OSSV-1029; tools/oft/README.md, "lint: each check's own result", THE PARTS).  LINT_PART is
# this leg's `part` of the job's matrix, which the plan job's lint_gate step writes (plan-lint-gate.sh, lint_parts): a
# pull request or a merge queue group whose lint reads every file lints in four legs, `cross`, `0/3`, `1/3` and `2/3`,
# the parts the whole_tree_lint job lints the whole tree in, and every other run, a push to main among them, in one,
# `all`.  Unset, as in a job with no matrix (the public repository's), or empty, as in a rehearsal (pr-steps.sh), it is
# `all`.
#   all    the whole lint, in one run of `oft lint`, as before the parts.
#   cross  lint's cross-project mode: the same command with --cross-project, so with every flag of the whole lint.
#   K/N    its per-project mode over group K (from 0) of N of the projects of head/, as the base's
#          tools/oft/tests/lint_part.py deals them using the run's oft (each project once, by its count of files, to
#          the lightest group): `oft lint-inputs` writes each
#          project's input file from the whole tree, with the flags of the whole lint that it takes (input_args:
#          --changed, --pr-kind, --pending-base and, where the whole lint takes it, --changed-only), into a new
#          folder of the runner's temp, and `oft lint --project P ... --inputs DIR` lints the group from them.  The
#          per-project mode takes none of those flags itself, nor the ledger's --base and --skeleton, which change
#          only what the cross-project mode finds.  A group with no project has nothing to lint, and passes.
# cross and 0/N to N-1/N find together what the whole lint finds with the same flags, each finding once, and one of
# them fails where it fails (tools/oft/tests/test_lint.py, LintJobParts, runs this script over a fixture).
# Any other LINT_PART is refused by lint_part.py (exit 2), and the step fails.
part=${LINT_PART:-all}
# lint_by TOOLS WHOLE INPUTS: this leg's part of the lint of head/ by the tools at TOOLS (base/tools or head/tools),
# with the flags of the array named WHOLE for the whole lint and its cross-project mode, and of the array named INPUTS
# for `oft lint-inputs`; its exit status is the lint's, or that of the first command that failed before it.  Each
# command's failure is returned by hand: bash does not stop a function at a failed command (-e) when the call is
# before a `||`, as the base's is.
lint_by() (
  local tools=$1 dir p
  local -n whole=$2 given=$3
  local -a projects=() named=()
  case "$part" in
    all)
      PYTHONPATH=$tools python -m oft --root head lint "${whole[@]}"
      return ;;
    cross)
      echo "lint part cross, by $tools: the cross-project mode (0 selected projects)"
      PYTHONPATH=$tools python -m oft --root head lint "${whole[@]}" --cross-project
      return ;;
  esac
  dir=$(mktemp -d "$RUNNER_TEMP/lint-part.XXXXXX") || return
  trap 'rm -rf -- "$dir"' EXIT
  PYTHONPATH=$tools python base/tools/oft/tests/lint_part.py head "$part" > "$dir/projects" || return
  mapfile -d '' -t projects < "$dir/projects" || return
  if [ "${#projects[@]}" -eq 0 ]; then
    echo "lint part $part, by $tools: no project in this group, so nothing to lint"
    return 0
  fi
  echo "lint part $part, by $tools: the per-project mode over ${#projects[@]} project(s)"
  for p in "${projects[@]}"; do
    named+=("--project=$p")
  done
  PYTHONPATH=$tools python -m oft --root head lint-inputs --out "$dir/inputs" "${named[@]}" "${given[@]}" || return
  PYTHONPATH=$tools python -m oft --root head lint "${named[@]}" --inputs "$dir/inputs"
)
# the plan job's answer: `head` only for the change the base pins, whose facts the base's tools read as nothing and
# whose own tools read some (that step says which, and why)
by_head=false
[ "$PLANNED_TOOLS" != head ] || by_head=true
base_rc=0
lint_by base/tools args input_args || base_rc=$?
if [ "$by_head" != true ]; then
  exit "$base_rc"
fi
# which part of the lint both runs are, where the job lints in parts
of_part=""
[ "$part" = all ] || of_part=", part $part"
echo "::notice::the base pins this change's tools: the base's rules gave $base_rc$of_part, and the change's own"\
  "tools give the verdict; both runs are in this log"
{ echo "### lint by the base's rules$of_part: exit $base_rc"
  echo "The plan job recorded that the base's tools read no proof of this tree, so what they say of its"
  echo "facts is about facts they cannot read; their other rules (private data, links, proofs, paths)"
  echo "read it as any other tree. That run is above, and stands. The pin names this change's tools for"
  echo "the verdict, which is below: every file of the same tree, by those tools."
} >> "$GITHUB_STEP_SUMMARY"
# the change's own rules, over every file: no --changed-only, since the base's whole-tree lint ran under
# other rules than these; by the same part, using the base's grouping helper with the change's oft (a group computed
# with the base's oft could name a project that is none to these tools, or leave one out)
head_args=(--changed "$RUNNER_TEMP/changed.txt" --pr-kind "$KIND")
head_input_args=("${head_args[@]}")
[ "$ledger_base" != true ] || head_args+=(--base "$GITHUB_WORKSPACE/base")
[ -e head/release.yaml ] || head_args+=(--skeleton)
lint_by head/tools head_args head_input_args
