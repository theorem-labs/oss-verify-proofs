#!/bin/bash
# tools/oft/ci/pr-steps.sh: a pull request's pr.yml run, rehearsed on a full clone of this repository: the steps of
# its plan, lint, lint_records, rekey and required jobs, each taken from the workflow of the commit the run checks out
# and run as GitHub runs it, and each job started or skipped as its `if:` says.  It runs no slow job and no
# test-suite job (the tools' tests, the whole-tree lint and every other suite are CI's work): each one GitHub starts
# is recorded as not run, and the rehearsal then has no verdict of required.  With --plan-only, the plan job's steps
# alone, and which jobs after it GitHub would start.  With --workflow release-check, release-check.yml's plan step
# for a push to main or a dispatch instead.
#
#   REPO=<full clone> WORK=<dir> pr-steps.sh [--event pull_request|merge_group|push] [--diag] HEAD BASE KIND OUT
#   REPO=<full clone> WORK=<dir> pr-steps.sh --plan-only [--event ...] [--diag] HEAD BASE KIND OUT
#   REPO=<full clone> WORK=<dir> pr-steps.sh --workflow release-check --event push|workflow_dispatch HEAD BASE KIND OUT
#   REPO=<full clone> pr-steps.sh --merge-ref-only [--event ...] HEAD BASE
#
# HEAD and BASE are commits of REPO, or names of them (origin/main).  KIND is pr.yml's: release, maintainer or
# contributor; pr.yml makes a push and a merge queue group release, so those events take no other.  release-check.yml
# reads no KIND, and with workflow_dispatch no BASE either; both must still be given.
#
# The commit checked out is the one GitHub checks out.  For a pull request (the default event) and for a merge queue
# group, the merge of HEAD into BASE: `git merge-tree --write-tree BASE HEAD`, then `git commit-tree -p BASE -p HEAD`,
# a merge even when HEAD already has BASE, as refs/pull/<n>/merge is (and as a queue that merges by merge commits makes
# a group; a queue that squashes makes a commit with one parent, which this does not rehearse); a pull request's
# EVENT_BASE is empty (its base step reads the merge's first parent) and a group's is BASE.  For a push, and for
# release-check, HEAD itself, with BASE as the push's `before` (EVENT_BASE).  --merge-ref-only prints that commit and
# exits 0 (1 when HEAD and BASE conflict, as GitHub then builds no merge commit); it needs REPO, HEAD and BASE only, no
# KIND, OUT or WORK.  The merge commit is written into REPO's objects, as GitHub writes refs/pull/<n>/merge into the
# repository; no ref names it.
#
# Each step's script is the one that commit's own .github/workflows/pr.yml (release-check.yml) has, as GitHub reads a
# pull request's or a push's workflows, found by its job and its step id or name (STEPS, below), and run as `shell:
# bash` runs it, `bash --noprofile --norc -eo pipefail`, in the job's own workspace: WORK/run/<job>/, whose head/ is the
# checked-out commit (release-check's plan job runs in the checkout itself).  A row of STEPS whose job or step that
# workflow does not have stops the run before its first step (a step renamed there would leave the row running
# nothing); every row is of a job and a step that main's pr.yml before Dispatch issue OSSV-737 (at main's merge of
# #2644) has too, so that layout is rehearsed as well, but for lint_records: in a workflow without that job (before
# Dispatch issue OSSV-1029 split lint in two) its rows but its base step are read from the lint job, which then runs
# them as before; and but for keys and the plan job's tools step: in a workflow without the keys job (before OSSV-1029
# moved oft plan into it) keys' rows but its base step are read from the plan job, which runs them as before, and the
# tools step's row is not read.  The checkout is a `git clone --shared` of REPO, so the base worktrees and
# sparse-checkout settings the steps make land in that clone, never in REPO, and go when the run ends.  It
# differs from a runner's in three ways: pr.yml's jobs share one head/ (a file one job writes there, a later job sees),
# and it has every file, each proof library (proofs/<p>/<h>/lib/, projects/<p>/<h>/proofs/lib/) too (but not with
# --plan-only, below), and the whole history.  Two changes to the steps and their tools: a `git -C head fetch ...`
# command is replaced by `true` (REPO already holds every commit, and the run needs no GitHub credentials), and `gh` is
# a stand-in that answers only the plan base step's compare of the merge's first parent with the base branch, always
# as GitHub answers it for a merge commit built on that branch's tip (`identical`), so that step reads neither the
# branch's tip (its reference, git/ref/heads/<branch>) nor its list of moves, which it reads only for a branch past
# that commit.  For a merge queue group into main, the checkout's FETCH_HEAD names BASE, so a step that reads main
# after its fetch (plan.sh's read of main) reads main at BASE, the same assumption as the stand-in's answer: a group
# built on main's tip.  For a group into another base branch the checkout has no FETCH_HEAD, so that read fails and
# plan.sh defers no part by key.  A step's script may hold no `${{ }}`, which GitHub would fill in before bash reads
# it: the run stops before its first step otherwise.
#
# A step's environment is built from nothing (no variable of the caller's reaches it but PATH, so no ANTHROPIC_* or
# CLAUDE* variable, which CI's runner does not have either): HOME (an empty directory, as a runner's has no git
# identity), PATH (the stand-in, the venv, then the caller's), LANG=C.UTF-8, CI, GITHUB_ACTIONS, GITHUB_WORKSPACE,
# RUNNER_TEMP (one per job, as on a runner), GITHUB_OUTPUT and GITHUB_STEP_SUMMARY (one each per step),
# GITHUB_EVENT_NAME, GITHUB_REPOSITORY, GITHUB_REPOSITORY_ID (GitHub's id of that repository: 1425069221 for the
# internal repository, 1430054678 for theorem-labs/oss-verify-proofs, empty for any other, whose id
# this script does not know; release-check.yml's plan step takes the build cluster's units out of plan.json on the
# internal one's id alone), GITHUB_REF, GITHUB_SHA; then each `env:` of the workflow, the job and the step: a literal
# value as written, and a `${{ }}` value as GitHub evaluates it for this run (vars_for, below), from the event, the
# outputs of the steps before it in its job, and the earlier jobs' results and outputs.  A step whose `env:` names a
# variable vars_for does not give stops the run before its first step.
#
# What a job gives the jobs after it is what GitHub gives: `needs.<job>.result` (success when each of its steps ran and
# passed or was skipped by its own `if:`, failure when one failed, skipped when the job's `if:` was false), and
# `needs.<job>.outputs.<name>` read through the job's `outputs:` block, each of whose values must be exactly
# `${{ steps.<id>.outputs.<name> }}` (the run stops before its first step otherwise): the value step <id> last wrote,
# '' when it wrote none or did not run, and for a step this script does not run, its stand-in: the plan job's hold step
# gives hold=none (a pull request that is no draft and carries the label `check`), the keys job's drafts step
# draft_legs='[]' and plan='[]' (no planned binary is a draft; with units above 0 summary.txt says that this is not
# rehearsed), its legs
# step, which splits the drafted plan into plan (the legs of check) and route (the entries of check_route, in the
# internal repository), plan and route '[]' when the plan step answered units=0, as the step writes them then, '' when
# it answered none, and else one stand-in leg each, '["not rehearsed"]': which legs a plan holds the drafted plan
# alone tells, so GitHub may start either job, and this run reports each as not run; and its
# archive step archive_judge='' (no tools judge a binary archive, so archive_head does not start) and archive_names='[]'
# (no project, so archive_facts does not start); archive_join's join step archive_projects='[]', archive_legs='[]',
# archive_kept='[]', archive_every='', archive_judge='' and archive_base='false' (no binary archive is checked and no
# shared path is named; summary.txt says that this is not rehearsed).  A job that GitHub starts and this script does
# not run is recorded as `not-run`, never as passed: no `if:` reads that as success or as skipped, and required/collect
# is then not run (below), unless release_window and unread_tables are the only such jobs.  fetch-drafts, draft_ids,
# archive_head, archive_facts and archive-drafts are recorded as passed after their FAIL(-) lines, since the `if:`s of
# the jobs that need them read their results, and gateway_scripts and gateway_model, whose results no step here reads
# (below);
# unread_tables is recorded as not-run, and required/collect is judged as if it had passed, an assumption summary.txt
# names (below).
#
# Whether GitHub starts a job is its `if:`, read from the checked-out workflow and evaluated, in needs order, with
# what the run knows: the results and outputs above, cancelled() false, success() and failure() over every job the job
# needs, directly or not (as GitHub reads them), and of github.*, only event_name, repository, repository_id, ref,
# base_ref and, for a pull request, event.pull_request.base.ref (BASE_BRANCH) and
# event.pull_request.head.repo.full_name (the repository: a branch of it).  A listed step's own `if:` is evaluated the
# same way, a step with none as `success()`, and one that calls no status function as `success() && (...)`, as GitHub
# reads them: success() and failure() over the listed steps before it in its job, as this run ran them (a step this
# script does not run counts as passed: the checkouts, the installs, the left-out step), cancelled() false and
# always() true.  So after a failed step, only a step whose `if:` runs it then (`!cancelled() && ...`, failure(),
# always()) runs, as on GitHub: the steps of lint and lint_records that judge the change on their own (Dispatch issue
# OSSV-737, R7) run after a failed one of their job, and none of them after a failed base step, since each also reads
# that step's outcome.  It may read no `needs.<job>.result`; it may read `steps.<id>.outcome` of a step before it in
# its job: the outcome this run gave a listed step (success, failure, or skipped by its own `if:`), and null for a
# step this script does not run, as GitHub reads a step that has not run (the left-out steps of lint and lint_records,
# which this run's checkout of every file does not need, and whose outcome the steps after them read only as
# `!= 'failure'`).  An `if:` that reads anything
# else stops the run before its first step.  The evaluator is `evaluate` of tools/oft/tests/test_facts_review_gate.py
# in this script's own tree, not the checked-out commit's: the repository's tests already judge pr.yml's job
# conditions with it (tools/oft/tests/test_lint.py imports it), it refuses a token it cannot read instead of guessing,
# and taken from this tree it is the one tested with this script, and a pull request cannot change how its own
# conditions are read (as pr.yml never lets a pull request's tools judge it).  So the run, for pr.yml:
#   queue_run      never run; GitHub starts it for a push only, where it is recorded as not-run and its outputs are ''
#                  (a push the merge queue did not check)
#   plan           its base, tools and reach steps (the base step given EVENT_TIME, the event's time: on a pull request
#                  the time the rehearsal started, which run.txt gives, and '' on a push or a merge queue group, as
#                  GitHub gives it; the reach step given FAST_FILTER as pr.yml computes it: true on a pull request of
#                  any repository but theorem-labs/oss-verify-proofs, which then starts each slow job by its path rule)
#   keys           its base, plan, elsewhere and units steps (in a pr.yml with no keys job, the plan job's, between its
#                  base and reach steps)
#   lint           its base, strip and lint steps, each as its own `if:` says (above), in one leg: the whole lint,
#                  LINT_PART given empty (lint.sh reads it as `all`), and strategy.job-index null in the strip check's
#                  `if:` (null equals 0 there), as in a job with no matrix; a merge queue group whose lint reads every
#                  file runs it in four parts on GitHub (tools/oft/README.md, "lint: each check's own result", THE
#                  PARTS), which this run does not split
#   lint_records   its base, ledger, scan and generate steps, the same way
#   rekey          its base, rekey and own steps, with the base's venv: the rekey step is rule D11's verdict
#                  (keys.checker of the base and of the head, by the base's tools), and reads the window,
#                  .github/rekey-window, from the base's tree in the shared head/ clone, as on GitHub, and no variable
#                  of the caller's reaches it; the own step, the head's id by the change's own tools, runs only when the
#                  verdict passed (it has no `if:`), given the verdict's outputs, as on GitHub; the job's step that
#                  makes a venv of the runner image's python3, and fails unless that is 3.12, is not run: the base's
#                  venv, of python3.12, stands in for it
#   tests          never run, a test-suite job: when its `if:` is true, `FAIL(-) tests/not-run (GitHub starts it:
#                  hold=none, tests=true)`, which names each answer of the plan that its `if:` reads, and the job is
#                  recorded as not-run
#   whole_tree_lint, enroll_publish_tests, controls, stream_check, stream_tools, stream_outside_tests,
#   search_rows_rocq, cluster_tests,
#   made_from      never run, as tests: the slow jobs (Dispatch issue OSSV-737, R6), each a whole suite, or a job
#                  that needs what a rehearsal does not make (the checker image, a database service, checkouts of other
#                  commits and repositories)
#   stream_whole_tree_tests, outside_inputs, lps_pin, fetch-drafts, draft_ids, check, corpus_rows,
#   public_rows    never run, as tests, or jobs that need the pinned models and images, a
#                  release on GitHub or the runs bucket.  fetch-drafts and draft_ids (which GitHub starts whenever
#                  fetch-drafts ran) are then recorded as passed, after their FAIL(-) lines, so that draft_ids' and
#                  check's `if:` read them as GitHub would, had they passed; the rehearsal still has no verdict
#   archive_head   never run, as tests: its stand-in archive_judge is '', so its `if:` is false here; when it is
#                  true, it is recorded as not-run and then as passed, a result for archive_join's need
#   archive_facts  never run, as archive_head: its stand-in archive_names is '[]', so its `if:` is false here; when it
#                  is true, it is recorded as not-run and then as passed, a result for archive-drafts' need
#   archive_join   never run, and taken as passed with its stand-in's outputs, which list no binary archive
#   check_route    never run, as check (the internal repository's route jobs, which check each leg's build parts as
#                  Jobs of the build cluster; the public repository's pr.yml has no such job): when its `if:` is true,
#                  `FAIL(-) check_route/not-run (GitHub starts it: units=<N>)`
#   check_route_restarts  never run, and no `FAIL(-)` of its own: it is no leg, and required/collect reads only
#                  whether it ended cancelled, which it never does here; recorded success when its `if:` is true
#                  (only after check_route ran, whose `FAIL(-)` says so), and skipped otherwise
#   private_ids    never run, as tests, but its FAIL(-) line names the change that starts it (`GitHub starts it: a
#                  merge queue group that touches a file of the private-commit rule, or the job or its route`), not
#                  the plan's answer: GitHub starts it in a merge queue group alone (the plan's reach step answers false
#                  on a pull request and a push, and the job's `if:` reads the event too), so a rehearsal of those two
#                  events skips it as GitHub does
#   archive-drafts, archive_check
#                  never run, as tests: archive_join's stand-in lists no binary archive, so no such `if:` is
#                  true here (summary.txt notes it); archive-drafts, when started, is then recorded as passed,
#                  so that archive_check's `if:` reads it as GitHub would, had it passed
#   gateway_scripts  never run, as tests, but its FAIL(-) line names the changes that start it (`GitHub starts it: a
#                  path that pr.yml's reach step lists for it, ...`), not the plan's answer; it is then recorded as
#                  passed, since no step here reads it: the step of required that reads its result is not rehearsed
#                  (required/collect alone is)
#   release_window never run, and recorded as not-run: its verdict rests on whether the tag ossv/release-window
#                  exists on GitHub now, which a run cannot tell (its clones hold REPO's tags as REPO last fetched
#                  them, a tag deleted since among them); while the tag exists, it also fails a head whose
#                  .github/rekey-window reads open, and a change to what the base's platform_drift reports.
#                  required/collect reads nothing of it, so it alone does not take the rehearsal's verdict away;
#                  summary.txt says so when its `if:` is true
#   unread_tables  never run, and recorded as not-run when its `if:` is true, with no FAIL(-) line, as release_window
#                  (a FAIL line in a run that exits 0 would read as a failure), and skipped otherwise (a push, the
#                  public repository).  Its `if:` holds on every pull request and merge queue group of the internal
#                  repository, so taking the verdict away for it would leave required/collect with no rehearsal in
#                  every run: required/collect is given UNREAD_TABLES_RESULT=success, as if the job had passed, and
#                  INTERNAL, as pr.yml computes it, and summary.txt and the run's output name that assumption on a line
#                  of their own: `not rehearsed: unread_tables; required/collect is judged as if it passed`
#   gateway_model  never run, as cluster_tests: GitHub starts it in a merge queue group alone (its `if:` reads the
#                  event), so a rehearsal of a pull request or a push skips it as GitHub does; when its `if:` is true,
#                  `FAIL(-) gateway_model/not-run (GitHub starts it: ...)`; required/collect is given GATEWAY_MODEL, the
#                  result the event wants (success in a merge queue group, else skipped), as pr.yml computes it, and
#                  the job's result
#   required       its step "every job green, and something checked when the plan named anything", with what those
#                  jobs gave (the results above, the plan's outputs, HOSTED, ROUTE, QUEUED and INTERNAL as pr.yml
#                  computes them; for the queue check's evidence comment GH_TOKEN, an empty PR and HEAD_SHA,
#                  which the step never reads here, since the hold stand-in is none); when GitHub would start a job
#                  this script does not run (above, but release_window and unread_tables), there is no verdict to
#                  rehearse, and the step is skipped
#   cache_in_main  never run, since it judges nothing and required does not wait for it, and its `if:` is read only
#                  with --plan-only, whose line for it says whether GitHub would start it: on each push to main, after
#                  lint passed or the plan was skipped; never on a pull request or in a merge queue group
#   main-gate, and required's other steps: not run
# With --diag, also the plan and lint steps with the change's own tools in place of the base's (base/tools read as
# head/tools; lint's with the change's venv), which pr.yml runs only for the change the base pins; their results
# count for nothing.  For release-check: its plan job's plan step alone (the queue step is not run, so its outputs
# are '': a push the merge queue did not check; nor the drafts step, nor the jobs after the plan, of which
# summary.txt says when GitHub would start them), on a checkout of every file but the proof libraries
# (proofs/<p>/<h>/lib/ and projects/<p>/<h>/proofs/lib/), as release-check.yml takes it.  No job's timeout-minutes or
# runner is rehearsed.
#
# With --plan-only, pr.yml's plan and keys jobs alone: queue_run and the two jobs as above (with --diag the plan step
# with the change's own tools too), and no step of a later job; only the rows of those two jobs of STEPS are read, so a
# pr.yml of any layout that has them is rehearsed.  The checkout is the plan job's: the
# sparse patterns of that job's one actions/checkout step in the checked-out commit's own pr.yml, which in this
# repository's holds every file but the proof libraries, the set the base's guard requires of the job
# (tools/oft/README.md, "plan: the runner and the checkout"; a plan job
# with no such step, or one in cone mode, stops the run before its first step), with the whole history.  OUT gets
# the two jobs' files as below (<job>-<step>.log and .output, keys-plan.json, run.txt, setup.log), and summary.txt
# their steps' lines and the `plan:` line, then one line for each later job of the checked-out pr.yml (every job but
# queue_run, plan and keys), in needs order: `job <job>: started` or `job <job>: not started`, as the job's `if:` reads
# (every job's `if:` must be one this script can read) over the plan's outputs, with each job before it that GitHub
# would start taken as passed, for these lines alone (no job after the two runs, and no step of required judges
# anything): lint is, so check, which waits for it, reads as started where it is routed.  Exit 0 when the two jobs'
# steps passed, 1 otherwise (or when the setup failed, or a job output could not be read), 2 for a usage error.
#
# OUT/<job>-<step>.log is each step's output; OUT/<job>-<step>.output and .md its GITHUB_OUTPUT and job summary, when
# it wrote them; OUT/keys-plan.json the plan (OUT/plan-plan.json in a pr.yml with no keys job); OUT/run.txt what the
# run checked out and when; OUT/setup.log the clone, the checkout, the venvs and the parse of the workflow.  A run
# first removes those files of an earlier run from OUT.
# OUT/summary.txt has one line per step, `PASS <job>/<step> (<s> s)` or `FAIL(<rc>) ...`, or `SKIP <job>/<step>
# (<why>)`; `FAIL(-) <job>/not-run (...)` for a job GitHub starts and this script does not run; `diag: ...` for --diag's
# steps; `note: ...` for what the verdict does not cover (the drafts step, with units above 0, and release_window);
# `not rehearsed: unread_tables; ...` for the result required/collect is judged with although the job did not run
# (above); `job <job>: ...` with --plan-only (above); and the plan's answers:
#   pr.yml          plan: tools=<base|head> checked_elsewhere=<true|false> units=<N>
#   release-check   plan: deferred=<true|false> units=<N> full=<true|false>
# checked_elsewhere=false when the plan job gives no such output; `-` for an answer it does not give.
# Exit 0 when every step run passed and no job GitHub starts was left unrun but release_window and unread_tables
# (above), 1 otherwise (or when the setup failed), 2 for a usage error (--plan-only: above).
#
# Optional environment: BASE_BRANCH, the branch BASE is the tip of, which the pull request goes into (default main;
# BASE_REF, INTO, GITHUB_REF and QUEUED follow from it); VENVS, where the venvs are (default WORK/venvs): one per
# requirements file's content, python3.12 with `pip install --require-hashes`, built once and shared, under flock, by
# the runs that name the same VENVS; GITHUB_REPOSITORY, owner/name (default: REPO's origin on GitHub; the steps'
# GITHUB_REPOSITORY_ID follows from it).  WORK holds the venvs and run/, the run's workspaces, which the run removes
# when it ends and before it starts (an interrupted run's); it refuses a WORK/run it did not make (no
# WORK/run/.pr-steps), and an OUT inside WORK/run.  One run at a time per WORK.  This script changes nothing else in
# REPO: no ref, worktree or config.  Run it from a checkout of this repository (it reads the evaluator beside it); it
# needs git 2.38 or later (merge-tree --write-tree), python3.12 with its venv module (and network to PyPI for the
# venvs), jq and flock.
#
# REPO may be a jj workspace with no .git, as a Legion virtual workspace is.  Each git command here that reads REPO
# reads or writes its objects and refs alone, never its files, so in a jj workspace it runs on the git directory that
# holds the workspace's commits (`jj git root`), the checkout is a clone of that directory, and a HEAD or BASE that
# starts with HEAD starts at the workspace's own HEAD, the first parent of its working-copy commit (git's HEAD in that
# directory is no workspace's).  That needs jj on PATH.  A git checkout is read as before.
set -uo pipefail

# The steps run, one row each, tab-separated: workflow<TAB>job<TAB>short name<TAB>step id or name.  The short name
# names the step in OUT (<job>-<short>.log) and in the summary (<job>/<short>).
# tools/oft/tests/test_workflow_verdicts.PrStepsTest holds every row to one step of this repository's workflow.
STEPS=$(cat <<'STEPS'
pr.yml	plan	base	base
pr.yml	plan	tools	plan
pr.yml	plan	reach	reach
pr.yml	keys	base	the base worktree and the changed paths, as the plan job's base step makes them
pr.yml	keys	plan	plan
pr.yml	keys	elsewhere	the parts a check of record outside this run checked
pr.yml	keys	units	the units left to the check jobs
pr.yml	lint	base	base
pr.yml	lint	strip	a proof file of a unit with a licence record keeps Anthropic's copyright line (the strip check)
pr.yml	lint	lint	lint, by the base's rules
pr.yml	lint_records	base	base
pr.yml	lint_records	ledger	the findings ledger over the change's history, by the base's rules
pr.yml	lint_records	scan	the files of the release tree this change adds or changes name nothing internal (the base's ossv-binscan)
pr.yml	lint_records	generate	generated files equal their rendering
pr.yml	rekey	base	base
pr.yml	rekey	rekey	rekey
pr.yml	rekey	own	own
pr.yml	required	collect	every job green, and something checked when the plan named anything
release-check.yml	plan	plan	plan
STEPS
)
# the jobs whose `if:` decides what this script runs or reports, per workflow (with --plan-only, every job of pr.yml's)
JUDGED_PR="queue_run plan keys lint lint_records tests whole_tree_lint rekey fetch-drafts draft_ids check check_route"
JUDGED_PR+=" check_route_restarts controls lps_pin stream_check stream_tools"
JUDGED_PR+=" stream_outside_tests stream_whole_tree_tests cluster_tests made_from corpus_rows"
JUDGED_PR+=" search_rows_rocq"
JUDGED_PR+=" public_rows private_ids archive_head archive_facts archive_join archive-drafts archive_check"
JUDGED_PR+=" outside_inputs"
JUDGED_PR+=" gateway_scripts release_window unread_tables gateway_model enroll_publish_tests required"
JUDGED_RC="plan fetch-drafts check"

usage() {
  [ $# -eq 0 ] || echo "pr-steps.sh: $*" >&2
  cat >&2 <<'USAGE'
usage: REPO=<full clone> WORK=<dir> pr-steps.sh [--event pull_request|merge_group|push] [--diag] HEAD BASE KIND OUT
       REPO=<full clone> WORK=<dir> pr-steps.sh --plan-only [--event ...] [--diag] HEAD BASE KIND OUT
       REPO=<full clone> WORK=<dir> pr-steps.sh --workflow release-check --event push|workflow_dispatch HEAD BASE KIND OUT
       REPO=<full clone> pr-steps.sh --merge-ref-only [--event ...] HEAD BASE
USAGE
  exit 2
}

# this script's own tools/, whose evaluator judges the `if:`s (the header says why)
TOOLS=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd) || usage "cannot find the tools/ this script is in"

workflow=pr event='' diag='' only='' plan_only=''
while [ $# -gt 0 ]; do
  case $1 in
    --event) [ $# -ge 2 ] || usage "--event takes a value"; event=$2; shift 2 ;;
    --workflow) [ $# -ge 2 ] || usage "--workflow takes a value"; workflow=$2; shift 2 ;;
    --diag) diag=1; shift ;;
    --plan-only) plan_only=1; shift ;;
    --merge-ref-only) only=1; shift ;;
    --) shift; break ;;
    -*) usage "unknown option $1" ;;
    *) break ;;
  esac
done
case $workflow in
  pr)
    event=${event:-pull_request}
    case $event in pull_request|merge_group|push) ;; *) usage "pr.yml's --event: pull_request, merge_group or push" ;; esac ;;
  release-check)
    case $event in push|workflow_dispatch) ;; *) usage "--workflow release-check takes --event push or workflow_dispatch" ;; esac
    [ -z "$diag" ] || usage "--diag is for pr.yml's steps"
    [ -z "$plan_only" ] || usage "--plan-only is for pr.yml's run" ;;
  *) usage "--workflow: pr or release-check" ;;
esac
if [ -n "$only" ]; then
  [ $# -eq 2 ] || usage "--merge-ref-only takes HEAD BASE"
else
  [ $# -eq 4 ] || usage
  KIND=$3
  OUT=$4
  case $KIND in release|maintainer|contributor) ;; *) usage "KIND: release, maintainer or contributor" ;; esac
  if [ "$workflow" = pr ] && [ "$event" != pull_request ] && [ "$KIND" != release ]; then
    usage "pr.yml's KIND for a $event is release"
  fi
  [ -n "${WORK:-}" ] || usage "WORK: a directory for the run"
fi
[ -n "${REPO:-}" ] || usage "REPO: a full clone of the repository"
# repo_git: the repository each git command on REPO runs in, and repo_head: a jj workspace's HEAD (the header says why)
unset GIT_DIR GIT_WORK_TREE GIT_COMMON_DIR GIT_INDEX_FILE GIT_NAMESPACE GIT_CEILING_DIRECTORIES GIT_DISCOVERY_ACROSS_FILESYSTEM
repo_git=$REPO repo_head=
repo_boundary=$(cd -- "$REPO" && pwd -P) || usage "REPO: cannot read $REPO"
while [ ! -e "$repo_boundary/.git" ] && [ ! -L "$repo_boundary/.git" ] &&
      [ ! -e "$repo_boundary/.jj" ] && [ ! -L "$repo_boundary/.jj" ] && [ "$repo_boundary" != / ]; do
  repo_boundary=${repo_boundary%/*}; repo_boundary=${repo_boundary:-/}
done
if { [ -e "$repo_boundary/.jj" ] || [ -L "$repo_boundary/.jj" ]; } &&
   [ ! -e "$repo_boundary/.git" ] && [ ! -L "$repo_boundary/.git" ]; then
  (cd "$REPO" && jj --ignore-working-copy root) > /dev/null || usage "REPO: cannot read jj workspace $REPO"
  { repo_git=$(cd "$REPO" && jj --ignore-working-copy git root) &&
      repo_head=$(cd "$REPO" && jj --ignore-working-copy log --no-graph -r 'first_parent(@)' -T 'self.commit_id()'); } ||
    usage "REPO: jj names no git directory or no HEAD of the workspace $REPO"
fi
# named NAME: NAME as git reads it in repo_git, a leading HEAD being the jj workspace's
named() {
  case $1 in HEAD | HEAD[~^]*) [ -z "$repo_head" ] || { printf '%s\n' "$repo_head${1#HEAD}"; return; } ;; esac
  printf '%s\n' "$1"
}
prhead=$(git -C "$repo_git" rev-parse --verify --quiet "$(named "$1")^{commit}") ||
  usage "HEAD: $1 is no commit of $REPO"
base=$(git -C "$repo_git" rev-parse --verify --quiet "$(named "$2")^{commit}") ||
  usage "BASE: $2 is no commit of $REPO"

# checked_out: the commit the run checks out (the header says which), on stdout.  The merge commit's dates are HEAD's,
# so that the same HEAD and BASE give the same commit.
checked_out() {
  local mt date
  case $event in push|workflow_dispatch) echo "$prhead"; return 0 ;; esac
  mt=$(git -C "$repo_git" merge-tree --write-tree --no-messages "$base" "$prhead") || {
    echo "pr-steps.sh: HEAD ${prhead:0:10} conflicts with BASE ${base:0:10}: GitHub builds no merge commit" >&2
    return 1
  }
  date=$(git -C "$repo_git" log -1 --format=%cI "$prhead") || return 1
  GIT_AUTHOR_DATE=$date GIT_COMMITTER_DATE=$date \
    git -C "$repo_git" -c user.name=pr-steps.sh -c user.email=pr-steps.sh@invalid commit-tree "${mt%%$'\n'*}" \
    -p "$base" -p "$prhead" -m "Merge ${prhead:0:10} into ${base:0:10} (a pull request's merge commit, made by pr-steps.sh)"
}
if [ -n "$only" ]; then
  checked_out || exit 1
  exit 0
fi

BASE_BRANCH=${BASE_BRANCH:-main}
repository=${GITHUB_REPOSITORY:-}
if [ -z "$repository" ]; then
  url=$(git -C "$repo_git" remote get-url origin 2>/dev/null) || url=
  # https://, ssh:// or scp-like: what follows the host is owner/name
  case $url in *github.com[:/]*/*) repository=${url#*github.com[:/]}; repository=${repository%.git} ;; esac
fi
[[ "$repository" =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]] ||
  usage "REPO's origin names no GitHub repository: set GITHUB_REPOSITORY=<owner>/<name>"
# GitHub's id of the repository, which a step reads as GITHUB_REPOSITORY_ID (the header says which ids are known).  The
# internal repository's name is written in two parts, as tools/oft/schema.py writes it: this file ships, and the
# release cut's disclosure search refuses a shipped file that names that repository.
case $repository in
  theorem-labs/oss-verify-proofs"-internal") repository_id=1425069221 ;;
  theorem-labs/oss-verify-proofs) repository_id=1430054678 ;;
  *) repository_id= ;;
esac
if ! { WORK=$(realpath -m -- "$WORK") && OUT=$(realpath -m -- "$OUT") && REPO=$(cd "$REPO" && pwd) &&
       repo_git=$(cd "$repo_git" && pwd); }; then
  usage "WORK, OUT or REPO cannot be read"
fi
VENVS=${VENVS:-$WORK/venvs}
W=$WORK/run
case "$OUT/" in "$W/"*) usage "OUT is inside WORK/run, which every run removes" ;; esac
mkdir -p "$WORK" "$OUT" || usage "WORK or OUT cannot be made"
exec {worklock}> "$WORK/run.lock"
flock -n "$worklock" || usage "another run uses WORK $WORK"
[ ! -e "$W" ] || [ -e "$W/.pr-steps" ] || usage "$W has no .pr-steps: pr-steps.sh did not make it, and leaves it; give another WORK"
rm -rf "$W"
trap 'rm -rf "$W"' EXIT
trap 'exit 130' INT TERM
mkdir -p "$W/steps" "$W/files" "$W/home" "$W/bin"
: > "$W/.pr-steps"
: > "$W/results"
# an earlier run's files in OUT
while IFS=$'\t' read -r _wf job short _key; do
  rm -f "$OUT/$job-$short".{log,output,md,json}
done <<< "$STEPS"
rm -f "$OUT"/{plan-plan-head-tools,keys-plan-head-tools,lint-lint-head-tools}.{log,output,md,json}
: > "$OUT/summary.txt"
: > "$OUT/run.txt"
: > "$OUT/setup.log"
say() { echo "$*" | tee -a "$OUT/summary.txt"; }
note() { echo "$*" | tee -a "$OUT/run.txt"; }
setup_fail() { say "FAIL setup: $*"; exit 1; }

# The event, as the workflow's ${{ }} expressions read it (the header says what each is).  Its time is the time the
# rehearsal started, in the form GitHub gives a pull request's updated_at.
event_time=$(date -u +%Y-%m-%dT%H:%M:%SZ)
case $workflow/$event in
  pr/pull_request) event_base='' base_ref=$BASE_BRANCH ref=refs/pull/0/merge ;;
  pr/merge_group) event_base=$base base_ref='' ref=refs/heads/gh-readonly-queue/$BASE_BRANCH/pr-0-$base ;;
  */push) event_base=$base base_ref='' ref=refs/heads/$BASE_BRANCH ;;
  release-check/workflow_dispatch) event_base='' base_ref='' ref=refs/heads/$BASE_BRANCH ;;
esac
# pr.yml's two values of the event: required's QUEUED (a pull request into main, which its merge queue checks again)
# and the reach step's FAST_FILTER (a pull request of the internal repository, which starts each slow job by its path
# rule)
queued=false fast_filter=false
if [ "$event" = pull_request ] && [ "$repository" != theorem-labs/oss-verify-proofs ]; then
  fast_filter=true
  [ "$BASE_BRANCH" != main ] || queued=true
fi

commit=$(checked_out 2>> "$OUT/setup.log") || setup_fail "the merge of HEAD ${prhead:0:10} into BASE ${base:0:10} (OUT/setup.log)"
note "$workflow.yml, $event, kind $KIND: HEAD $prhead, BASE $base; checked out $commit (tree $(git -C "$repo_git" rev-parse "$commit^{tree}")); $event_time"
[ -f "$TOOLS/oft/tests/test_facts_review_gate.py" ] ||
  setup_fail "$TOOLS/oft/tests/test_facts_review_gate.py is not there: run this script from a checkout of the repository"

# venv_for REQUIREMENTS: a venv with them installed, hash-pinned, on stdout; runs that share VENVS build each once, and
# the others wait for it
venv_for() {
  local req=$1 v lock
  mkdir -p "$VENVS" || return 1
  v=$VENVS/py3.12-$(sha256sum "$req" | cut -c1-16)
  exec {lock}> "$v.lock"
  flock "$lock"
  if [ ! -e "$v/.complete" ]; then
    rm -rf "$v"
    if ! { python3.12 -m venv "$v" >&2 && "$v/bin/pip" install --quiet --require-hashes -r "$req" >&2 &&
           touch "$v/.complete"; }; then
      rm -rf "$v"
      exec {lock}>&-
      return 1
    fi
  fi
  exec {lock}>&-
  echo "$v"
}

# The checkout, as actions/checkout gives it: pr.yml's jobs share head/ (lint reads every file), and release-check's
# plan job takes every file but the proof libraries, in its workspace itself.  With --plan-only, head/ is the plan
# job's own checkout, by the sparse patterns of that job's checkout step in the checked-out commit's pr.yml: the
# parse of the workflow below reads them, and the checkout is made after it.
if [ "$workflow" = pr ]; then
  checkout=$W/head wf=pr.yml judged=$JUDGED_PR
else
  checkout=$W/plan wf=release-check.yml judged=$JUDGED_RC
fi
{ git clone -q --shared --no-checkout "$repo_git" "$checkout" &&
  if [ "$workflow" = release-check ]; then
    git -C "$checkout" config core.sparseCheckout true &&
      printf '/*\n!/proofs/*/*/lib/\n!/projects/*/*/proofs/lib/\n' > "$checkout/.git/info/sparse-checkout"
  elif [ -z "$plan_only" ]; then
    # Trusted plan steps add sparse inputs; full-mode lint still needs every file.
    git -C "$checkout" sparse-checkout set --no-cone '/*'
  fi &&
  { [ -n "$plan_only" ] || git -C "$checkout" checkout -q --detach "$commit"; }
} >> "$OUT/setup.log" 2>&1 || setup_fail "the checkout of $commit (OUT/setup.log)"
# FETCH_HEAD for a merge queue group into main (the header says why)
if [ "$workflow/$event" = pr/merge_group ] && [ "$BASE_BRANCH" = main ]; then
  { printf '%s\t\tbranch '\''%s'\'' of origin\n' "$base" "$BASE_BRANCH" > "$checkout/.git/FETCH_HEAD"; } \
    2>> "$OUT/setup.log" || setup_fail "the write of BASE to the checkout's FETCH_HEAD (OUT/setup.log)"
fi

if ! { git -C "$repo_git" show "$commit:tools/oft/requirements.txt" > "$W/head-requirements.txt" 2>> "$OUT/setup.log" &&
       hv=$(venv_for "$W/head-requirements.txt" 2>> "$OUT/setup.log"); }; then
  setup_fail "pip install of $commit's tools/oft/requirements.txt (OUT/setup.log)"
fi
bv=$hv
if [ "$workflow" = pr ] &&
   ! { git -C "$repo_git" show "$base:tools/oft/requirements.txt" > "$W/base-requirements.txt" 2>> "$OUT/setup.log" &&
       bv=$(venv_for "$W/base-requirements.txt" 2>> "$OUT/setup.log"); }; then
  setup_fail "pip install of BASE's tools/oft/requirements.txt (OUT/setup.log)"
fi
PY=$hv/bin/python

# The steps, from the checked-out commit's own workflow: for each, <job>-<short>.sh (its script), .wd (its
# working-directory), .env (its literal env: values, NAME=VALUE), .keys (the names of its ${{ }} env: values), the
# workflow's, the job's and the step's env: together, as GitHub merges them, and .if (its own `if:`, when it has one);
# and jobs.json, each job's needs, `if:` and outputs (as step id and output name), and the step ids this run runs.
# With --plan-only, the plan job's rows alone are read, and plan-sparse, the sparse patterns of that job's one
# actions/checkout step, one a line (a plan job with no such step, or one in cone mode, stops the run).  A step whose
# whole `run:` is a call of a script of .github/scripts/pr/ (SCRIPT_CALL) runs that file of the base's checkout, which
# holds the step's text byte for byte (Dispatch issue OSSV-841; the base's, as pr.yml's header says why): its script
# here is that file's text, read from BASE, and the changes below are made to it as to any step's text.
git -C "$repo_git" show "$commit:.github/workflows/$wf" > "$W/workflow.yml" 2>> "$OUT/setup.log" ||
  setup_fail "$commit has no .github/workflows/$wf"
read_rows=$STEPS
[ -z "$plan_only" ] || read_rows=$(awk -F'\t' '$1 == "pr.yml" && ($2 == "plan" || $2 == "keys")' <<< "$STEPS")
STEPS=$read_rows PLAN_ONLY=$plan_only "$PY" - "$W/workflow.yml" "$wf" "$W" "$repo_git" "$base" <<'PY' 2>> "$OUT/setup.log" ||
import json, os, re, subprocess, sys, yaml
path, name, w, repo, base = sys.argv[1:]
out = os.path.join(w, "steps")
with open(path) as f:
    wf = yaml.safe_load(f)
rows = [line.split("\t") for line in os.environ["STEPS"].splitlines() if line.startswith(name + "\t")]
# a pr.yml from before Dispatch issue OSSV-1029 split lint in two has no lint_records job: its lint job holds the steps
# of lint_records' rows but the base step (the header says so)
if name == "pr.yml" and "lint_records" not in wf["jobs"]:
    rows = [[r[0], "lint"] + r[2:] if r[1] == "lint_records" else r for r in rows if r[1:3] != ["lint_records", "base"]]
# a pr.yml from before Dispatch issue OSSV-1029 moved oft plan to the keys job has no keys job and no tools step: its
# plan job holds the steps of keys' rows but the base step (the header says so)
if name == "pr.yml" and "keys" not in wf["jobs"]:
    rows = [[r[0], "plan"] + r[2:] if r[1] == "keys" else r for r in rows
            if r[1:3] not in (["keys", "base"], ["plan", "tools"])]
SCRIPT_CALL = re.compile(
    r'exec bash --noprofile --norc -eo pipefail "\$GITHUB_WORKSPACE/base/(\.github/scripts/pr/[a-z0-9-]+\.sh)"')
def run_text(s):
    m = SCRIPT_CALL.fullmatch(s["run"])
    if not m:
        return s["run"]
    r = subprocess.run(["git", "-C", repo, "show", "%s:%s" % (base, m.group(1))], capture_output=True, text=True)
    if r.returncode:
        raise OSError(r.stderr.strip() or "git show exited %d" % r.returncode)
    return r.stdout
def text(v):
    return "" if v is None else ("true" if v else "false") if isinstance(v, bool) else str(v)
def run_defaults(block, key):
    return (((block or {}).get("defaults") or {}).get("run") or {}).get(key)
problems = []
found = {}
jobs = {}
OUTPUT = re.compile(r"\$\{\{\s*steps\.([A-Za-z_][\w-]*)\.outputs\.([A-Za-z_][\w-]*)\s*\}\}")
for job, j in wf["jobs"].items():
    needs = j.get("needs") or []
    outputs = {}
    for k, v in (j.get("outputs") or {}).items():
        m = OUTPUT.fullmatch(text(v).strip())
        if not m:
            problems.append("job %s's output %s is %r, not ${{ steps.<id>.outputs.<name> }}" % (job, k, v))
            continue
        outputs[k] = [m.group(1), m.group(2)]
    jobs[job] = {"needs": [needs] if isinstance(needs, str) else list(needs),
                 "if": None if "if" not in j else text(j["if"]), "outputs": outputs, "steps": {}}
for _wf, job, short, key in rows:
    j = wf["jobs"].get(job)
    if j is None:
        problems.append("%s/%s: the workflow has no job %s" % (job, short, job))
        continue
    steps = [s for s in j.get("steps", []) if key in (s.get("id"), s.get("name"))]
    if len(steps) != 1 or "run" not in steps[0]:
        problems.append("%s/%s: %d step(s) with id or name %r and a script" % (job, short, len(steps), key))
        continue
    s = steps[0]
    run_shell = s.get("shell") or run_defaults(j, "shell") or run_defaults(wf, "shell") or "bash"
    if run_shell != "bash":
        problems.append("%s/%s: shell %r, not bash" % (job, short, run_shell))
        continue
    if "${{" in s["run"]:
        problems.append("%s/%s: its script holds ${{ }}, which GitHub fills in and this script does not" % (job, short))
        continue
    try:
        run = run_text(s)
    except OSError as e:
        problems.append("%s/%s: its script %s cannot be read: %s" % (job, short, s["run"], e))
        continue
    if "${{" in run:
        problems.append("%s/%s: its script file holds ${{ }}, which no one fills in" % (job, short))
        continue
    env = {}
    for block in (wf.get("env"), j.get("env"), s.get("env")):
        env.update({k: text(v) for k, v in (block or {}).items()})
    wd = s.get("working-directory") or run_defaults(j, "working-directory") or run_defaults(wf, "working-directory") or "."
    # the full clone already holds every commit, so a `git -C head fetch` is made a no-op success: the command and its
    # arguments only (a quoted argument may hold spaces), never past `||`, `&&`, `;`, `}`, `)` or a `\` that ends the
    # line, so that `if … && ! git -C head fetch …; then` and `git -C head fetch … || { …; exit 1; }` stay as they are
    script = re.sub(r'git -C head fetch(?:[ \t]+(?:"[^"]*"|(?:\\.|[^\s;|&)}"\\])+))*', "true", run)
    found[job + "-" + short] = (script, wd, env, None if "if" not in s else text(s["if"]))
    if s.get("id"):
        jobs[job]["steps"][s["id"]] = job + "-" + short
if os.environ.get("PLAN_ONLY"):
    given = [s.get("with") or {} for s in (wf["jobs"].get("plan") or {}).get("steps", [])
             if text(s.get("uses")).startswith("actions/checkout@")]
    if (len(given) != 1 or not text(given[0].get("sparse-checkout")).strip()
            or given[0].get("sparse-checkout-cone-mode") is not False):
        problems.append("plan: not one actions/checkout step with sparse-checkout patterns and "
                        "sparse-checkout-cone-mode: false, so --plan-only has no checkout of that job to make")
    else:
        with open(os.path.join(w, "plan-sparse"), "w") as f:
            f.write("".join(p + "\n" for p in text(given[0]["sparse-checkout"]).split()))
if problems:
    sys.exit("%s: %s" % (name, "; ".join(problems)))
if name == "pr.yml":
    # --diag: the plan and lint steps with the change's own tools in place of the base's (--plan-only reads no lint
    # row, and a layout without a lint job has none; the plan step is keys' or, in a pr.yml with no keys job, plan's)
    for step in ("keys-plan", "plan-plan", "lint-lint"):
        if step in found:
            script, wd, env, cond = found[step]
            found[step + "-head-tools"] = (script.replace("base/tools", "head/tools"), wd, env, cond)
for step, (script, wd, env, cond) in found.items():
    with open(os.path.join(out, step + ".sh"), "w") as f:
        f.write(script if script.endswith("\n") else script + "\n")
    with open(os.path.join(out, step + ".wd"), "w") as f:
        f.write(wd + "\n")
    literal = {k: v for k, v in env.items() if "${{" not in v}
    if any("\n" in v for v in literal.values()):
        sys.exit("%s %s: an env: value of more than one line" % (name, step))
    with open(os.path.join(out, step + ".env"), "w") as f:
        f.write("".join("%s=%s\n" % kv for kv in literal.items()))
    with open(os.path.join(out, step + ".keys"), "w") as f:
        f.write("".join(k + "\n" for k in env if k not in literal))
    if cond is not None:
        with open(os.path.join(out, step + ".if"), "w") as f:
            f.write(cond)
with open(os.path.join(w, "jobs.json"), "w") as f:
    json.dump(jobs, f)
PY
  setup_fail "the steps of $commit's .github/workflows/$wf (OUT/setup.log)"
for f in "$W"/steps/*.sh; do
  bash -n "$f" 2>> "$OUT/setup.log" || setup_fail "$(basename "$f" .sh) is no bash script once its fetch is dropped (OUT/setup.log)"
done
if [ -n "$plan_only" ]; then
  { git -C "$checkout" config core.sparseCheckout true &&
    cp "$W/plan-sparse" "$checkout/.git/info/sparse-checkout" &&
    git -C "$checkout" checkout -q --detach "$commit"
  } >> "$OUT/setup.log" 2>&1 || setup_fail "the plan job's checkout of $commit (OUT/setup.log)"
fi
# kj: the job that runs oft plan and the steps that read its plan, keys, or plan in a pr.yml with no keys job (the
# header says so)
kj=plan
[ ! -e "$W/steps/keys-plan.sh" ] || kj=keys

# judge.py serve: the `if:`s and the job outputs (the header says how they are read).  It reads one command a line of
# its stdin, the words split at spaces (each is a job, a step or an output name, and none holds a space), and
# answers each on its stdout with what the command printed, then a line \x1e<its exit status>; what a command writes to
# stderr is flushed before its answer.  The lines it reads:
#   check JOB...      every listed step's `if:` and the named jobs' (those the workflow has) can be read
#   if JOB            true or false, from the results so far (WORK/run/results); absent: no such job
#   step-if STEP      true or false: the listed step <job>-<short>'s own `if:` (success() when it has none)
#   output JOB NAME   needs.<JOB>.outputs.<NAME>
#   answers JOB       name=value of each job output JOB's `if:` reads, for its FAIL(-) line
#   jobs              every job, each after the jobs it needs and else in the workflow's order
# The run asks every question of one judge.py serve, the coprocess JUDGE (below): judge.py imports the evaluator, and
# with it tools/oft/tests/helpers and the tools that imports (oft.lint, oft.generate, oft.facts and more), 0.41 s a
# process in a 4-CPU pod against 0.045 s for json, os, re and sys alone, and a rehearsal asks 58 questions (24 job
# `if:`s, 32 job outputs, the check and a step's `if:`), so a process for each would cost a rehearsal about 24 s there.
cat > "$W/judge.py" <<'PY'
import json, os, re, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.environ["PR_STEPS_TOOLS"])
from oft.tests.test_facts_review_gate import evaluate
W = os.environ["PR_STEPS_W"]
with open(os.path.join(W, "jobs.json")) as f:
    JOBS = json.load(f)
# the outputs of the steps this script does not run (the header says why these); the drafts and legs steps are keys',
# or plan's in a pr.yml with no keys job
STAND_INS = {"plan": {"hold": {"hold": "none"}, "drafts": {"draft_legs": "[]", "plan": "[]"},
                      "archive": {"archive_judge": "", "archive_names": "[]"}},
             "keys": {"drafts": {"draft_legs": "[]", "plan": "[]"}},
             "archive_join": {"join": {"archive_projects": "[]", "archive_legs": "[]", "archive_kept": "[]",
                                       "archive_every": "", "archive_judge": "", "archive_base": "false"}}}
EVENT, BRANCH = os.environ["PR_STEPS_EVENT"], os.environ["PR_STEPS_BRANCH"]
REPOSITORY, REF = os.environ["PR_STEPS_REPOSITORY"], os.environ["PR_STEPS_REF"]
GITHUB = {"event_name": EVENT, "repository": REPOSITORY, "repository_id": os.environ["PR_STEPS_REPOSITORY_ID"],
          "ref": REF, "base_ref": BRANCH if EVENT == "pull_request" else "", "event": {}}
if EVENT == "pull_request":
    GITHUB["event"] = {"pull_request": {"base": {"ref": BRANCH}, "head": {"repo": {"full_name": REPOSITORY}}}}
KNOWN = {"github.event_name", "github.repository", "github.repository_id", "github.ref", "github.base_ref",
         "github.event.pull_request.base.ref", "github.event.pull_request.head.repo.full_name"}

def results():
    r = {}
    with open(os.path.join(W, "results")) as f:
        for line in f:
            job, result = line.split()
            r[job] = result
    return r

def step_output(step, name):
    v = ""
    try:
        with open(os.path.join(W, "files", step + ".output")) as f:
            for line in f:
                if line.startswith(name + "="):
                    v = line.rstrip("\n")[len(name) + 1:]
    except FileNotFoundError:
        pass
    return v

def output(job, name):
    if name not in JOBS[job]["outputs"]:
        return ""
    step, out = JOBS[job]["outputs"][name]
    if step in JOBS[job]["steps"]:
        return step_output(JOBS[job]["steps"][step], out)
    if job in ("plan", "keys") and step == "legs":
        return legs_stand_in(job, out)
    return STAND_INS.get(job, {}).get(step, {}).get(out, "")

def legs_stand_in(job, name):
    """The legs step's plan or route (the header says why these): [] when the plan step planned no unit, as the step
    writes them then, '' when it answered none, and else one stand-in leg."""
    units = output(job, "units")
    if units == "0":
        return "[]"
    return '["not rehearsed"]' if re.fullmatch(r"[0-9]+", units) else ""

def ancestors(job):
    seen, todo = [], list(JOBS[job]["needs"])
    while todo:
        a = todo.pop()
        if a not in seen:
            seen.append(a)
            todo += JOBS[a]["needs"]
    return seen

def readable(expr, what):
    unknown = sorted(set(re.findall(r"github(?:\.[\w-]+)+", expr)) - KNOWN)
    if unknown:
        raise ValueError("%s reads %s, which pr-steps.sh does not know" % (what, ", ".join(unknown)))

def step_expr(step):
    """The listed step's own `if:`, success() for a step with none (as GitHub reads it)."""
    path = os.path.join(W, "steps", step + ".if")
    if not os.path.exists(path):
        return "success()"
    with open(path) as f:
        expr = f.read()
    # the status functions, over the steps before it (judge_step), and no other call with no argument, and no job's
    # result (the header says why)
    if re.search(r"\w\(\)|\.result\b", re.sub(r"\b(?:success|failure|cancelled|always)\(\)", "", expr)):
        raise ValueError("step %s's if: calls a function with no argument but a status function, or reads a job's "
                         "result: %r" % (step, expr))
    return expr

def step_outcome(job, step_id):
    """steps.<id>.outcome as an expression: the outcome this run gave the listed step <id> of the job, null for a
    step this script does not run or has not run yet (the header says why)."""
    try:
        with open(os.path.join(W, "files", JOBS[job]["steps"][step_id] + ".outcome")) as f:
            return "'%s'" % f.read().strip()
    except (KeyError, FileNotFoundError):
        return "null"

# the name under which judge_step gives evaluate() the steps before a step, beside the job's needs: no job id holds
# a space, so no needs.<job> of an `if:` reads it
BEFORE = "the steps before it"

def judge_step(step, needs_of):
    """The step's own `if:` (success() when it has none), with success() and failure() over the listed steps before
    it in its job as this run ran them: failed when one of them failed (WORK/run/files/<job>.failed), as GitHub reads
    a step's status functions."""
    expr = step_expr(step)
    readable(expr, "step %s's if:" % step)
    job = step.split("-", 1)[0]
    expr = re.sub(r"\bsteps\.([A-Za-z_][\w-]*)\.outcome\b", lambda m: step_outcome(job, m.group(1)), expr)
    failed = os.path.exists(os.path.join(W, "files", job + ".failed"))
    needs = {a: {"result": "success", "outputs": needs_of(a)} for a in JOBS[job]["needs"]}
    needs[BEFORE] = {"result": "failure" if failed else "success"}
    return evaluate(expr, needs, False, GITHUB)

def judge_job(job, result_of, needs_of):
    expr = JOBS[job]["if"]
    expr = "success()" if expr is None else expr
    readable(expr, "job %s's if:" % job)
    return evaluate(expr, {a: {"result": result_of(a), "outputs": needs_of(a)} for a in ancestors(job)}, False, GITHUB)

def live_outputs(job):
    return {name: output(job, name) for name in JOBS[job]["outputs"]}

def run(command, args):
    if command == "check":
        for step in sorted(os.listdir(os.path.join(W, "steps"))):
            if step.endswith(".if"):
                judge_step(step[:-3], lambda a: {})
        for job in args:
            if job in JOBS:
                judge_job(job, lambda a: "success", lambda a: {})
    elif command == "if":
        job = args[0]
        if job not in JOBS:
            print("absent")
        else:
            r = results()
            def result_of(a):
                if a not in r:
                    raise ValueError("job %s needs %s, which has no result yet" % (job, a))
                return r[a]
            print("true" if judge_job(job, result_of, live_outputs) else "false")
    elif command == "step-if":
        print("true" if judge_step(args[0], live_outputs) else "false")
    elif command == "output":
        print(output(args[0], args[1]))
    elif command == "answers":
        # each job output the job's `if:` reads, in the order it first reads them, as name=value ('-' for '')
        names = re.findall(r"\bneeds\.([\w-]+)\.outputs\.([\w-]+)", JOBS[args[0]]["if"] or "")
        print(", ".join("%s=%s" % (name, output(job, name) or "-") for job, name in dict.fromkeys(names)))
    elif command == "jobs":
        order = []
        while len(order) < len(JOBS):
            ready = [job for job in JOBS if job not in order and all(a in order for a in JOBS[job]["needs"])]
            if not ready:
                sys.exit("judge.py: a job needs one the workflow does not have, or the needs make a cycle: %s"
                         % ", ".join(job for job in JOBS if job not in order))
            order.append(ready[0])
        print(" ".join(order))
    else:
        sys.exit("judge.py: no command %s" % command)

def serve():
    # each command ends as a Python process would: a SystemExit's message to stderr and status 1 (its number, when it
    # has one; 0, when it has none), any other exception's traceback to stderr and status 1.  Its answer is framed so
    # that the first line that starts with \x1e is the status line, which judge() reads up to: what the command
    # printed, which holds no \x1e and ends with a newline when it is not empty, then \x1e<status>.  An output that
    # holds \x1e (a value a step wrote to its GITHUB_OUTPUT may) is no answer: stderr names the command, and the answer
    # is status 1 with no output, which fails the run as any failed call does.
    import contextlib, io, traceback
    for line in sys.stdin:
        words, out = line.split(), io.StringIO()
        try:
            with contextlib.redirect_stdout(out):
                run(words[0], words[1:])
            status = 0
        except SystemExit as e:
            if e.code is None:
                status = 0
            elif isinstance(e.code, int):
                status = e.code
            else:
                print(e.code, file=sys.stderr)
                status = 1
        except Exception:
            traceback.print_exc()
            status = 1
        answer = out.getvalue()
        if "\x1e" in answer:
            print("judge.py: the answer to `%s` holds a \\x1e, which ends an answer: it is refused" % " ".join(words),
                  file=sys.stderr)
            answer, status = "", 1
        elif answer and not answer.endswith("\n"):
            answer += "\n"
        sys.stderr.flush()
        sys.stdout.write(answer + "\x1e%d\n" % status)
        sys.stdout.flush()

serve()
PY
# judge.py serve, for the whole run, started before the first judge call.  Its stderr goes to OUT/setup.log, where
# every judge call's stderr goes; it holds no copy of the lock on WORK, which would otherwise outlive the run until
# judge.py reads the end of its stdin.
coproc JUDGE {
  PR_STEPS_W=$W PR_STEPS_TOOLS=$TOOLS PR_STEPS_EVENT=$event PR_STEPS_REPOSITORY=$repository \
    PR_STEPS_REPOSITORY_ID=$repository_id PR_STEPS_BRANCH=$BASE_BRANCH PR_STEPS_REF=$ref \
    exec "$PY" -B "$W/judge.py" serve 2>> "$OUT/setup.log" {worklock}>&-
}
# judge COMMAND ARGS...: judge.py's answer, its output on stdout and its exit status; 1 when judge.py serve has ended.
# An answer is framed by serve(): the command's output, which holds no \x1e and ends with a newline when it is not
# empty, then the line \x1e<status>; so the first line read that starts with \x1e is this answer's status, and the
# next call reads its own answer, never the rest of this one.  An output that held a \x1e comes back as status 1 with
# no output (setup.log names the command), which fails the run as any failed call does (judge_failed, setup_fail).
# It writes and reads the coprocess's fds in this shell, or a $( ) or <( ) of it, never in a ( ) subshell or a pipeline
# stage, which have none.  SIGPIPE is ignored for the write, so that a judge.py that has ended fails the write instead
# of ending the shell, and the write's own error is dropped: setup.log then holds what judge.py wrote.
judge() {
  local line sent
  [ -n "${JUDGE[1]:-}" ] || return 1
  trap '' PIPE
  printf '%s\n' "$*" >&"${JUDGE[1]}" 2> /dev/null
  sent=$?
  trap - PIPE
  [ "$sent" = 0 ] || return 1
  while IFS= read -r line <&"${JUDGE[0]}"; do
    case $line in $'\x1e'*) return "${line#?}" ;; esac
    printf '%s\n' "$line"
  done
  return 1
}
# with --plan-only, every job of pr.yml's, each of which gets its line (the header says so)
if [ -n "$plan_only" ]; then
  judged=$(judge jobs 2>> "$OUT/setup.log") || setup_fail "the needs of $wf's jobs (OUT/setup.log)"
fi
# shellcheck disable=SC2086 # the judged jobs are words
judge check $judged 2>> "$OUT/setup.log" || setup_fail "an if: of $wf that pr-steps.sh cannot evaluate (OUT/setup.log)"

# The stand-in gh: the calls the steps make.  Two are in the plan job's base step: the pull request's base branch
# (base_ref, above), and the compare of the merge's first parent with it, answered as GitHub answers it for a merge
# commit built on the base branch's tip.  The third is the read of the tree of each touched fuzz target's proofs/ for
# the unread-tables legs, which the base step starts in the background and the reach step waits for (the reach step's
# own read, in a pr.yml from before Dispatch issue OSSV-1029 moved it): -1, no size, so each gets a leg of its own, and
# no job here runs those legs.
{ echo '#!/bin/bash'
  printf 'base_ref=%q\n' "$base_ref"
  cat <<'GH'
for a in "$@"; do case "$a" in
  */pulls/*) echo "$base_ref"; exit 0 ;;
  */compare/*...*) b=${a##*/compare/}; b=${b%%...*}; echo "identical $b"; exit 0 ;;
  */git/trees/*) echo -1; exit 0 ;;
esac; done
echo "gh stand-in (pr-steps.sh): unexpected call: gh $*" >&2; exit 1
GH
} > "$W/bin/gh"
chmod +x "$W/bin/gh"
# stand_in_token: the GH_TOKEN of each step that reads one (vars_for, below), a stand-in the stand-in gh never checks;
# its value says not-a-secret, the form the held-content detectors pass
stand_in_token=pr-steps-not-a-secret

declare -A rc_of=()
names_only=''
# output JOB SHORT NAME: the value the step last wrote to its GITHUB_OUTPUT for NAME, or nothing (a step of the same
# job: steps.<id>.outputs.<name>)
output() { sed -n "s/^$3=//p" "$W/files/$1-$2.output" 2>/dev/null | tail -n 1; }
# job_output JOB NAME: needs.<job>.outputs.<name>, through the job's outputs: block.  A judge.py call that fails gives
# a value no step reads as an answer, and fails the run at its end (judge_failed), whatever the steps did with it.
job_output() {
  [ -z "$names_only" ] || return 0
  judge output "$1" "$2" 2>> "$OUT/setup.log" && return 0
  : > "$W/judge-failed"
  echo "FAIL judge: needs.$1.outputs.$2 could not be read (OUT/setup.log)" >> "$OUT/summary.txt"
  echo "(judge.py failed: OUT/setup.log)"
}
judge_failed() { [ -e "$W/judge-failed" ]; }
answer() { local v; v=$(job_output "$@"); echo "${v:--}"; }
# record JOB RESULT, and job_result JOB: needs.<job>.result
record() { echo "$1 $2" >> "$W/results"; }
job_result() { sed -n "s/^$1 //p" "$W/results" | tail -n 1; }
# steps_result JOB SHORT...: success when each step ran and passed (or its own if: skipped it), failure otherwise
steps_result() {
  local job=$1 s
  shift
  for s in "$@"; do [ "${rc_of[$job/$s]:-x}" = 0 ] || { echo failure; return; }; done
  echo success
}
# decide JOB: $verdict is true, false or absent, from the job's if:
decide() {
  verdict=$(judge if "$1" 2>> "$OUT/setup.log") || setup_fail "job $1's if: (OUT/setup.log)"
}
# vars_for JOB SHORT: NAME=VALUE, one per line, for every env: name whose value is a ${{ }} expression that the step may
# name: each value as GitHub evaluates it for this run (the header says from what)
vars_for() {
  if [ "$workflow" = pr ]; then
    printf '%s\n' "KIND=$KIND" "EVENT_BASE=$event_base" "EVENT=$event"
    case $1/$2 in
      plan/base)
        printf '%s\n' "GH_TOKEN=$stand_in_token" "PR=0" "EVENT_TIME=$([ "$event" = pull_request ] && echo "$event_time")" ;;
      # the base the plan job's base step chose, for each step that reads it (keys' as its needs.plan.outputs)
      plan/tools|plan/plan|plan/plan-head-tools|keys/base|keys/plan|keys/plan-head-tools)
        printf '%s\n' "BASE=$(output plan base base)" "ROUTED=$(output plan base routed)" ;;
      plan/reach)
        # GH_TOKEN: the reach step of a pr.yml from before Dispatch issue OSSV-1029 names it, for its reads of the trees
        # API for the unread-tables legs, which the stand-in gh answers; since then the base step makes those reads with
        # its own GH_TOKEN, and run_step passes on only the names a step's env: lists
        printf '%s\n' "BASE=$(output plan base base)" "ROUTED=$(output plan base routed)" "FAST_FILTER=$fast_filter" \
          "GH_TOKEN=$stand_in_token" ;;
      plan/elsewhere|keys/elsewhere)
        # a rehearsal is no merge queue group and names no pull request (PR is empty), so this step answers false,
        # with the plan step's count of units, before it calls gh at all, unless the base pins this tree for a deferred
        # check, which the plan step answered
        printf '%s\n' "GH_TOKEN=$stand_in_token" "BASE=$(output plan base base)" \
          "ROUTED=$(output plan base routed)" "REF_NAME=$BASE_BRANCH" "GROUP_HEAD=$prhead" \
          "VM_EVIDENCE_BY=sjawhar-agent[bot]" "DEFERRED=$(output "$1" plan deferred)" \
          "CHECK_OF_RECORD=$(output "$1" plan check_of_record)" "PLANNED_TOOLS=$(output "$1" plan tools)" \
          "PLANNED_UNITS=$(output "$1" plan units)" "QUEUED=$queued" \
          "PR=" "PR_HEAD=$([ "$event" = pull_request ] && echo "$prhead")" "HOLD=none" ;;
      plan/units|keys/units)
        # the elsewhere step's count of units, or the plan step's where that step wrote none (a base script that
        # predates `units`)
        printf '%s\n' "LEFT=$(output "$1" elsewhere units)" "PLANNED=$(output "$1" plan units)" ;;
      lint/base|lint_records/base)
        printf '%s\n' "PLAN_BASE=$(job_output plan base)" "PLAN_ROUTED=$(job_output plan routed)" ;;
      lint/ledger|lint_records/ledger)
        printf '%s\n' "BASE=$(output "$1" base base)" "ROUTED=$(output "$1" base routed)" ;;
      lint/strip|lint/scan|lint_records/scan) printf '%s\n' "BASE=$(output "$1" base base)" ;;
      lint/lint|lint/lint-head-tools)
        printf '%s\n' "BASE=$(output lint base base)" "ROUTED=$(output lint base routed)" \
          "INTO=refs/heads/$BASE_BRANCH" "PLANNED_TOOLS=$(job_output plan tools)" "LINT_PART=" ;;
      rekey/base) printf '%s\n' "BASE=$(job_output plan base)" ;;
      rekey/rekey)
        printf '%s\n' "BASE=$(job_output plan base)" \
          "BASE_REF=$([ "$event" = pull_request ] && echo "$BASE_BRANCH")" ;;
      rekey/own)
        printf '%s\n' "BASE=$(job_output plan base)" "FROM=$(output rekey rekey from)" \
          "TO_BASE=$(output rekey rekey to_base)" "OUTSIDE=$(output rekey rekey outside)" \
          "MAY_MOVE=$(output rekey rekey may_move)" "WHY=$(output rekey rekey why)" \
          "STATE=$(output rekey rekey state)" ;;
      required/collect)
        # unread_tables recorded not-run is given as success, the assumption summary.txt names (the header says why);
        # the plan's units, legs and checks of record are the keys job's outputs ($kj)
        printf '%s\n' "PLAN_RESULT=$(job_result plan)" "KEYS_RESULT=$(job_result keys)" \
          "TESTS=$(job_output plan tests)" \
          "CONTROLS=$(job_output plan controls)" "REPOSITORY_LINT=$(job_output plan repository_lint)" \
          "UNITS=$(job_output "$kj" units)" "HOLD=$(job_output plan hold)" "QUEUED=$queued" \
          "PLANNED_TOOLS=$(job_output plan tools)" "LINT_RESULT=$(job_result lint)" \
          "LINT_RECORDS_RESULT=$(job_result lint_records)" \
          "TESTS_RESULT=$(job_result tests)" "CONTROLS_RESULT=$(job_result controls)" \
          "CHECK_RESULT=$(job_result check)" \
          "HOSTED=$([ "$(job_output "$kj" plan)" != '[]' ] && echo true || echo false)" \
          "ROUTE=$([ "$(job_output "$kj" route)" != '[]' ] && echo true || echo false)" \
          "ROUTE_RESULT=$(job_result check_route)" \
          "DRAFTS_LISTED=$([ "$(job_output "$kj" draft_legs)" != '[]' ] && echo true || echo false)" \
          "FETCH_DRAFTS_RESULT=$(job_result fetch-drafts)" \
          "CHECKED_ELSEWHERE=$(job_output "$kj" checked_elsewhere)" \
          "CHECKED_ELSEWHERE_NOTE=$(job_output "$kj" checked_elsewhere_note)" \
          "DEFERRED_NOTE=$(job_output "$kj" deferred_note)" \
          "PLANNED=$(job_output "$kj" planned)" "CLUSTER_SKIPPED=$(job_output "$kj" cluster_skipped)" \
          "STREAM_TOOLS=$(job_output plan stream_tools)" \
          "STREAM_TOOLS_RESULT=$(c=$(job_result stream_check) t=$(job_result stream_tools)
            [ "$c" = "$t" ] && echo "$t" || echo "stream_check $c, stream_tools $t")" \
          "SEARCH_ROWS_ROCQ_RESULT=$(job_result search_rows_rocq)" "CHECKER_REPIN=$(job_output plan checker_repin)" \
          "CLUSTER_TESTS=$(job_output plan cluster_tests)" "CLUSTER_TESTS_RESULT=$(job_result cluster_tests)" \
          "MADE_FROM=$(job_output plan made_from)" "MADE_FROM_PROOFS=$(job_output plan made_from_proofs)" \
          "MADE_FROM_RESULT=$(job_result made_from)" \
          "PUBLIC_ROWS=$(job_output plan public_rows)" "PUBLIC_ROWS_RESULT=$(job_result public_rows)" \
          "PRIVATE_IDS=$(job_output plan private_ids)" "PRIVATE_IDS_RESULT=$(job_result private_ids)" \
          "OUTSIDE_INPUTS=$(job_output plan outside_inputs)" "OUTSIDE_INPUTS_RESULT=$(job_result outside_inputs)" \
          "GATEWAY_MODEL=$([ "$event" = merge_group ] && echo success || echo skipped)" \
          "GATEWAY_MODEL_RESULT=$(job_result gateway_model)" \
          "LPS_PIN=$(job_output plan lps_pin)" "LPS_PIN_RESULT=$(job_result lps_pin)" \
          "UNREAD_TABLES_RESULT=$(job_result unread_tables | sed 's/^not-run$/success/')" \
          "INTERNAL=$([ "$repository" != theorem-labs/oss-verify-proofs ] && echo true || echo false)" \
          "GH_TOKEN=$stand_in_token" "PR=" "HEAD_SHA=$([ "$event" = pull_request ] && echo "$prhead")" ;;
    esac
  else
    printf '%s\n' "EVENT_BASE=$event_base"
    # a dispatch names no units here, and the queue step did not run
    case $1/$2 in plan/plan) printf '%s\n' "UNITS=" "QUEUE_CHECKED=" "QUEUE_RUNS=" ;; esac
  fi
}

# Every env: name of every step this run may start has a value here, or the run stops before the first step.  vars_for
# runs in a pipeline stage here, which has no fds of the coprocess (judge): with names_only set, job_output returns
# before it asks judge, and only the names are read.
names_only=1
for f in "$W"/steps/*.keys; do
  step=$(basename "$f" .keys)
  given=$(vars_for "${step%%-*}" "${step#*-}" | sed 's/=.*//')
  while IFS= read -r key; do
    grep -qxF -- "$key" <<< "$given" ||
      setup_fail "$wf's step ${step%%-*}/${step#*-} names $key in its env:, which pr-steps.sh does not set"
  done < "$f"
done
names_only=''

# run_step JOB SHORT [diag]: runs the step in its job's workspace, as the header says, unless its own if: (success()
# when it has none) is false; its summary line, its exit status in rc_of (a diag's in no table: it decides nothing),
# and its outcome, which a later step's if: reads as steps.<id>.outcome.  A step that fails marks its job failed
# (WORK/run/files/<job>.failed), which success() and failure() in the `if:` of each later step of that job read.
run_step() {
  local job=$1 short=$2 kind=${3:-} name=$1-$2 ws=$W/$1 rc start kv key line cond outcome=failure
  cond=$(judge step-if "$name" 2>> "$OUT/setup.log") || setup_fail "step $job/$short's if: (OUT/setup.log)"
  if [ "$cond" != true ]; then
    if [ -e "$W/steps/$name.if" ]; then
      say "SKIP $job/$short (its if: is false)"
    else
      say "SKIP $job/$short (a step before it failed, and it has no if:, which reads as success())"
    fi
    [ "$kind" = diag ] || rc_of[$job/$short]=0
    echo skipped > "$W/files/$name.outcome"
    return 0
  fi
  local -a env=(HOME="$W/home" PATH="$W/bin:$VENV/bin:$PATH" LANG=C.UTF-8 CI=true GITHUB_ACTIONS=true
    GITHUB_WORKSPACE="$ws" RUNNER_TEMP="$W/$job.tmp" GITHUB_OUTPUT="$W/files/$name.output"
    GITHUB_STEP_SUMMARY="$W/files/$name.md" GITHUB_EVENT_NAME="$event" GITHUB_REPOSITORY="$repository"
    GITHUB_REPOSITORY_ID="$repository_id" GITHUB_REF="$ref" GITHUB_SHA="$commit")
  local -a given
  mapfile -t given < <(vars_for "$job" "$short")
  while IFS= read -r line; do env+=("$line"); done < "$W/steps/$name.env"
  while IFS= read -r key; do
    for kv in "${given[@]}"; do [ "${kv%%=*}" != "$key" ] || env+=("$kv"); done
  done < "$W/steps/$name.keys"
  mkdir -p "$ws" "$W/$job.tmp"
  [ "$workflow" != pr ] || [ -e "$ws/head" ] || ln -s "$W/head" "$ws/head"
  : > "$W/files/$name.output"
  : > "$W/files/$name.md"
  start=$(date +%s)
  ( cd "$ws/$(cat "$W/steps/$name.wd")" &&
    exec env -i "${env[@]}" bash --noprofile --norc -eo pipefail "$W/steps/$name.sh" ) > "$OUT/$name.log" 2>&1
  rc=$?
  [ "$rc" -ne 0 ] || outcome=success
  echo "$outcome" > "$W/files/$name.outcome"
  [ ! -s "$W/files/$name.output" ] || cp "$W/files/$name.output" "$OUT/$name.output"
  [ ! -s "$W/files/$name.md" ] || cp "$W/files/$name.md" "$OUT/$name.md"
  line="$([ "$rc" -eq 0 ] && echo PASS || echo "FAIL($rc)") $job/$short ($(( $(date +%s) - start )) s)"
  if [ "$kind" = diag ]; then
    say "diag: $line"
  else
    rc_of[$job/$short]=$rc
    [ "$rc" -eq 0 ] || : > "$W/files/$job.failed"
    say "$line"
  fi
  return "$rc"
}
# skip JOB/SHORT WHY: the step's summary line
skip() { say "SKIP $1 ($2)"; }
# not_run JOB [WHY]: a job GitHub starts and this script does not run: its FAIL(-) line, with WHY, or else each answer
# of the plan its `if:` reads, and its result not-run, which takes the rehearsal's verdict away (required/collect is not
# run)
not_run() {
  say "FAIL(-) $1/not-run (GitHub starts it: ${2:-$(judge answers "$1" 2>> "$OUT/setup.log")})"
  not_rehearsed=1
  record "$1" not-run
}
# keep_plan JOB NAME: the plan file that JOB's plan step wrote, as OUT/NAME.json
keep_plan() { [ ! -s "$W/$1.tmp/plan.json" ] || cp "$W/$1.tmp/plan.json" "$OUT/$2.json"; }
units_note() {
  local units
  units=$(job_output "$kj" units)
  case $units in ''|0|*[!0-9]*) ;; *)
    say "note: units=$units: the drafts and legs steps and fetch-drafts are not rehearsed (draft_legs is taken as '[]', and plan and route each as one leg)" ;;
  esac
}

if [ "$workflow" = release-check ]; then
  VENV=$hv
  decide plan
  if [ "$verdict" = true ]; then
    run_step plan plan
    keep_plan plan plan-plan
    record plan "$(steps_result plan plan)"
  else
    skip plan/plan "the plan job's if: is false"
    record plan skipped
  fi
  deferred=$(job_output plan deferred)
  say "plan: deferred=${deferred:-false} units=$(answer plan units) full=$(answer plan full)"
  units_note
  for job in fetch-drafts check; do
    decide "$job"
    if [ "$verdict" = true ]; then
      say "note: GitHub starts $job (units=$(answer plan units), draft_legs=$(answer plan draft_legs)), which is not rehearsed"
      record "$job" not-run
    else
      record "$job" skipped
    fi
  done
  ! judge_failed || exit 1
  [ "$(job_result plan)" = success ]
  exit $?
fi

not_rehearsed=''

# queue_run: never run here; GitHub starts it for a push (its if:), and it is recorded as not-run, with '' outputs: a
# push the merge queue did not check (no `if:` the run evaluates reads its result)
decide queue_run
record queue_run "$([ "$verdict" = true ] && echo not-run || echo skipped)"

# run_job JOB STEP...: the job's steps, each as its own `if:` says (none of them has one: each runs only when no step
# before it failed), the plan file kept as soon as the plan step wrote it (the elsewhere step may empty it), with
# --diag the plan step again with the change's own tools; ran, the job's result, which its caller records
run_job() {
  local job=$1 s
  shift
  decide "$job"
  if [ "$verdict" != true ]; then
    for s in "$@"; do skip "$job/$s" "the $job job's if: is false"; done
    ran=skipped
    return 0
  fi
  for s in "$@"; do
    run_step "$job" "$s"
    [ "$s" != plan ] || keep_plan "$job" "$job-plan"
  done
  if [ -n "$diag" ] && [ -e "$W/steps/$job-plan-head-tools.sh" ]; then
    run_step "$job" plan-head-tools diag
    keep_plan "$job" "$job-plan-head-tools"
  fi
  ran=$(steps_result "$job" "$@")
}
# the plan job, then the keys job, with the base's tools and venv; in a pr.yml with no keys job, the plan job's steps
# as before (the header says so)
VENV=$bv
if [ "$kj" = keys ]; then
  run_job plan base tools reach
  record plan "$ran"
  run_job keys base plan elsewhere units
  record keys "$ran"
else
  run_job plan base plan elsewhere units reach
  record plan "$ran"
fi
elsewhere=$(job_output "$kj" checked_elsewhere)
say "plan: tools=$(answer plan tools) checked_elsewhere=${elsewhere:-false} units=$(answer "$kj" units)"
note "reach: repository_lint=$(answer plan repository_lint) tests=$(answer plan tests) controls=$(answer plan controls)"

# --plan-only: no later job runs; each one gets its line, whether GitHub would start it, in needs order, and each one
# started is taken as passed for the `if:`s of the jobs after it, for these lines alone (the header says so)
if [ -n "$plan_only" ]; then
  units_note
  say "note: --plan-only: no job after the plan and keys jobs is run; each one GitHub would start is taken as passed for the if: of each job after it, and for nothing else"
  for job in $judged; do
    [ -z "$(job_result "$job")" ] || continue   # queue_run, plan and keys, above
    decide "$job"
    if [ "$verdict" = true ]; then
      say "job $job: started"
      record "$job" success
    else
      say "job $job: not started"
      record "$job" skipped
    fi
  done
  ! judge_failed || exit 1
  [ "$(job_result plan)" = success ] && [ "$(job_result "$kj")" = success ]
  exit $?
fi

# lint and lint_records: each step as its own `if:` says (the header says how it is read): after a failed step, those
# that judge the change on their own (R7) still run, when their job's base step passed, and generate does not.  A
# pr.yml without lint_records has its rows in lint (the header says so).
lint_steps=(base strip lint)
records_steps=(base ledger scan generate)
if [ ! -e "$W/steps/lint_records-base.sh" ]; then
  lint_steps=(base ledger strip lint scan generate)
  records_steps=()
fi
decide lint
if [ "$verdict" != true ]; then
  for s in "${lint_steps[@]}"; do skip "lint/$s" "the lint job's if: is false"; done
  record lint skipped
else
  for s in "${lint_steps[@]}"; do run_step lint "$s"; done
  if [ -n "$diag" ]; then
    VENV=$hv
    run_step lint lint-head-tools diag
    VENV=$bv
  fi
  record lint "$(steps_result lint "${lint_steps[@]}")"
fi
if [ "${#records_steps[@]}" -gt 0 ]; then
  decide lint_records
  if [ "$verdict" != true ]; then
    for s in "${records_steps[@]}"; do skip "lint_records/$s" "the lint_records job's if: is false"; done
    record lint_records skipped
  else
    for s in "${records_steps[@]}"; do run_step lint_records "$s"; done
    record lint_records "$(steps_result lint_records "${records_steps[@]}")"
  fi
fi

# rekey job (rule D11), with the base's venv; each step as its own `if:` says (none of them has one)
decide rekey
if [ "$verdict" != true ]; then
  for s in base rekey own; do skip "rekey/$s" "the rekey job's if: is false"; done
  record rekey skipped
else
  VENV=$bv
  for s in base rekey own; do run_step rekey "$s"; done
  record rekey "$(steps_result rekey base rekey own)"
fi

# the jobs this script never runs, the slow jobs and the test-suite jobs among them (the header says why): each one
# GitHub starts is recorded as not-run, and this rehearsal has no verdict (not_run); release_window and unread_tables
# (below) alone do not take the verdict away (the header says why).  fetch-drafts, draft_ids, check_route,
# archive_head, archive_facts and archive-drafts, each started, are then recorded as passed, so that the `if:` of each
# job that needs one reads it as GitHub would, had it passed; archive_join is taken as passed with its stand-in's
# outputs (the header says why).  gateway_scripts, started, has its own FAIL(-) line, and is then recorded as passed,
# since no step here reads it (the header says why).  gateway_model (below), which GitHub starts in a merge queue
# group alone, takes the verdict away too, with its own FAIL(-) line, and is then recorded as passed, as
# gateway_scripts is
units_note
for job in tests whole_tree_lint enroll_publish_tests fetch-drafts draft_ids check check_route check_route_restarts \
           controls lps_pin stream_check stream_tools stream_outside_tests stream_whole_tree_tests \
           search_rows_rocq cluster_tests made_from corpus_rows public_rows private_ids archive_head archive_facts \
           archive_join archive-drafts archive_check outside_inputs gateway_scripts; do
  decide "$job"
  if [ "$job" = archive_join ]; then
    record "$job" "$([ "$verdict" = true ] && echo success || echo skipped)"
    continue
  fi
  # the job that reads the route jobs' logs after them, which is no leg: recorded as GitHub would end it, for required's
  # if:, with no line of its own (the header says why)
  if [ "$job" = check_route_restarts ]; then
    record "$job" "$([ "$verdict" = true ] && echo success || echo skipped)"
    continue
  fi
  if [ "$verdict" = true ]; then
    case $job in
      # the internal repository's route jobs (absent from the public repository's pr.yml, and so skipped there)
      check_route) not_run "$job" "units=$(answer "$kj" units)" ;;
      private_ids)
        not_run "$job" "a merge queue group that touches a file of the private-commit rule, or the job or its route" ;;
      gateway_scripts) not_run "$job" "a path that pr.yml's reach step lists for it, a .gitattributes, or the job, changed" ;;
      *) not_run "$job" ;;
    esac
    case $job in
      fetch-drafts|draft_ids|check_route|archive_head|archive_facts|archive-drafts|gateway_scripts) record "$job" success ;;
    esac
  else
    record "$job" skipped
  fi
  if [ "$job" = archive-drafts ] && [ "$verdict" != absent ]; then
    say "note: the archive route is not rehearsed: archive_join's archive_projects and archive_legs are taken as" \
      "'[]', so archive-drafts and archive_check are skipped here; GitHub runs them when the" \
      "change touches an input of the check of a binary archive (archive_check.py route)"
  fi
done
decide release_window
if [ "$verdict" = true ]; then
  record release_window not-run
  say "note: GitHub starts release_window, whose verdict rests on whether the tag ossv/release-window (the release window) exists on GitHub now; while it exists, the job fails a head whose .github/rekey-window reads open, and a change in which the base and the head differ in a path the base's platform_drift reports. This run cannot tell whether the tag exists on GitHub now (its clones hold REPO's tags as REPO last fetched them), so the job is not run, and is recorded as not run. required/collect reads nothing of it; GitHub's required also needs it"
else
  record release_window skipped
fi
# unread_tables: never run here; recorded as not-run where GitHub starts it, with no FAIL(-) line, as release_window,
# and required/collect is judged as if it had passed (vars_for), an assumption said on a line of its own (the header
# says why)
decide unread_tables
if [ "$verdict" = true ]; then
  record unread_tables not-run
  say "not rehearsed: unread_tables; required/collect is judged as if it passed"
else
  record unread_tables skipped
fi
# the gateway model's job, as cluster_tests: GitHub starts it in a merge queue group alone
gateway_why="a merge queue group: the call of gateway-model-group.yml, whose route job decides whether the model is built and checked"
decide gateway_model
if [ "$verdict" = true ]; then
  say "FAIL(-) gateway_model/not-run (GitHub starts it: $gateway_why)"
  not_rehearsed=1
  record gateway_model success
else
  record gateway_model skipped
fi

decide required
if [ "$verdict" != true ]; then
  skip required/collect "the required job's if: is false"
elif [ -n "$not_rehearsed" ]; then
  skip required/collect "GitHub starts a job this script does not run (above): no verdict to rehearse"
else
  run_step required collect
fi

[ -z "$not_rehearsed" ] || exit 1
! judge_failed || exit 1
for step in "${!rc_of[@]}"; do
  [ "${rc_of[$step]}" = 0 ] || exit 1
done
exit 0
