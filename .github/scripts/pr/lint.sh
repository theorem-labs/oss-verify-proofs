set -euo pipefail
args=(--changed "$RUNNER_TEMP/changed.txt" --pr-kind "$KIND")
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
# when the plan names them (below), read the tree's own entries, as the tests job's whole-tree lint does.
if grep -q -- '"--pending-base"' base/tools/oft/__main__.py; then
  args+=(--pending-base "$GITHUB_WORKSPACE/base")
fi
# A routed change (the base step: a pull request into main or into any other branch, a merge queue group, a
# push to main): the per-file text rules (private data, links, proofs, licence) read only the files that differ from
# the base (--changed-only), or every file when one of them is a fact (but CHANGELOG.md), a finding's
# finding.yaml, a build record, a project's NOTICE, a .gitattributes, tools/oft/lint-exceptions.yaml,
# tools/oft/third-party-proofs.yaml or a licence text lint pins (LICENSES/anthropic-proofs-LICENSE,
# -LICENSE-MIT and -NOTICE, and LICENSES/coq-community-huffman-LICENSE): a margin over the four files a
# verdict reads, a build record and a NOTICE, which decide their own files' licence verdicts, and the table
# and the licence texts that decide a third-party file's (tools/oft/lint.py, read_by_every_verdict).  So an
# unchanged file gets the verdict it has at the base: the
# same rules (the base's; a change to tools/ gets the tests job's whole-tree lint with its own tools) over the
# same blobs and attributes, and the same facts.  Into main, each commit of main was judged so on its own
# change, from main as its push runs linted it whole before this routing on.  Into another branch (a stacked
# one, a lane's branch) the base's files may never have been linted whole, and that is accepted: such a
# branch reaches main only through a pull request into main, whose own lint reads every file that differs
# from main, so the gate into main is unchanged.  Before 2026-11-03 a pull request into another branch
# linted every file: 152 of 158 such lint jobs in 14:00-22:00Z 2026-11-02 were whole-tree 16-core lints,
# US$95.66 of the job's US$115.69 (Dispatch INFRA-991).  Every other rule still runs over the whole tree:
# paths (every path, what this kind of change may
# touch, the findings ledger), schema and the rules between facts, free text, withheld, and whether each lint
# exception is used.  A push with no base to compare with lints every file, and so do tools older than
# --changed-only.  One cost: a per-file finding on main, which only a commit whose run failed could leave
# there, fails no later change that leaves that file as it is; the run that let it in stays failed.
# A push to a pull request whose last passing lint's record holds (the lint_since step above): the
# per-file text rules read only the files that differ from the tree that lint read, or every file when
# one of them is one read_by_every_verdict names, as above.  The record names the base's tools/ tree, so
# the rules are the ones that lint ran, and the files every verdict reads are the same or read whole.  It
# comes before the rule for main, and holds for a pull request into any branch: a file of the tree that
# no push since that lint changed was judged then, by the same rules, over the same bytes.
# The plan job's lint_gate step answers the same question before this job starts, to choose its
# runner: its clauses are these and two more (the plan's `tools` answer, and whether a changed path
# is one read_by_every_verdict, which has lint read every file anyway).  Its answer is `true` only where
# this step takes --changed-only, unless this job's reading of the record the plan read
# does not hold (the step "the record the plan read still holds here" warns of it): this step then takes
# the rule without a record, which can be a whole-tree lint on the small runner, slower, with the same
# verdict.  The verdict is this step's alone: it reads ROUTED, the record and the base's tools from this
# job's own checkout, as the ledger step above does.
if [ -n "$SINCE" ] && [ "$PLANNED_TOOLS" != head ] \
    && grep -q -- '"--changed-only"' base/tools/oft/__main__.py; then
  args+=(--changed-only "$SINCE")
elif [ "$ROUTED" = true ] \
    && grep -q -- '"--changed-only"' base/tools/oft/__main__.py; then
  args+=(--changed-only "$BASE")
fi
# the plan job's answer: `head` only for the change the base pins, whose facts the base's tools read as
# nothing and whose own tools read some (that step says which, and why)
by_head=false
[ "$PLANNED_TOOLS" != head ] || by_head=true
base_rc=0
PYTHONPATH=base/tools python -m oft --root head lint "${args[@]}" || base_rc=$?
if [ "$by_head" != true ]; then
  exit "$base_rc"
fi
echo "::notice::the base pins this change's tools: the base's rules gave $base_rc, and the change's own"\
  "tools give the verdict; both runs are in this log"
{ echo "### lint by the base's rules: exit $base_rc"
  echo "The plan job recorded that the base's tools read no proof of this tree, so what they say of its"
  echo "facts is about facts they cannot read; their other rules (private data, links, proofs, paths)"
  echo "read it as any other tree. That run is above, and stands. The pin names this change's tools for"
  echo "the verdict, which is below: every file of the same tree, by those tools."
} >> "$GITHUB_STEP_SUMMARY"
# the change's own rules, over every file: no --changed-only, since the base's whole-tree lint ran under
# other rules than these
head_args=(--changed "$RUNNER_TEMP/changed.txt" --pr-kind "$KIND")
[ "$ledger_base" != true ] || head_args+=(--base "$GITHUB_WORKSPACE/base")
[ -e head/release.yaml ] || head_args+=(--skeleton)
PYTHONPATH=head/tools python -m oft --root head lint "${head_args[@]}"
