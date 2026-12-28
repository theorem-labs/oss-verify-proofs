"""pr.yml's jobs held to R1's budget (Dispatch issue OSSV-1029, R1 and R2): a pull request's run, and its merge queue
group's, ends within 5 minutes, the proof checks left out.  The issue's plan divides a run so: plan ends by 75 s;
every other job that is no proof check starts when plan ends, waits for no other job but the links of its chain, and
ends within 225 s of its start, about 180 s of it work; required and main-gate end 18 to 19 s after the last of them.
NonProofJobsWaitForPlanAlone, DraftsSkipWithoutLint, NoWholeTreeCheckout and LegsFitTheirBudget hold that division: what
each job waits for, the `if:` by which each skips a draft, each checkout, and each leg's work (UnitAndLegBounds runs the
bounds LegsFitTheirBudget holds each unit and leg to on planted times).  JobsAreClassified holds that each job has one
class, so that a new job is judged too, and WholeTreeLintInEveryGroup that a merge queue group's lint may take the
sparse arm (below).

pr.yml is read through yamlio, each step that calls a script of .github/scripts/pr/ given its text
(test_workflow_verdicts.load, helpers.with_scripts), as the other tests of its layout read it.  A job that calls a
workflow (`uses: ./.github/workflows/<file>`) is followed into that file: each of its jobs, `<caller> / <job>` on
GitHub, takes its caller's class, and its `needs` name the jobs of its own file.  The issue's run reader (its W0,
ci-budget.py) is checked against the lists of job names below.

DraftsSkipWithoutLint evaluates each job's `if:` as GitHub does (test_facts_review_gate.evaluate), each job it needs
passed, over each value of each output and github property it reads, out of the literals it compares them with and
null: wherever plan's hold none starts a job, hold draft must not, but for a job that runs on drafts, which it must.  A
job that hold none starts nowhere cannot be judged, and fails too.

LegsFitTheirBudget reads one row a unit, a test class or a pytest case: `<unit><TAB><seconds alone><TAB><seconds
pooled>[<TAB>whole|<TAB>hosted]`, read by parallel.read_weights, the reader of parallel.py's legs.  The seconds alone
are the unit's run alone in one process, which each child issue brings to 60 s or less (a unit of OWN_BOUNDS to its
own bound), or `-` where no such run has measured them, which fails here until the issue's W12
measures them; the seconds pooled are the recorded runs at the runner sizes and process counts their tables name,
by which the legs are dealt (OSSV-1029's architect chose the two columns, choice A, on 2026-11-30).
Each leg's modeled end by them, on a runner SLOW_RUNNER times slower, must be within LEG_BOUND, but
enroll_publish_tests' hosted leg's within HOSTED_LEG_BOUND; the model does not scale a weight measured at another
size.  A leg K/N of a job of LEG_FACTOR ends at its modeled end times its factor, and the model reads no leg of the
tests job below its measured test step (TESTS_MEASURED).  Each suite of the tools is
discovered as its pool discovers it (parallel.discovered, a process for each folder), then split, grouped and dealt by
parallel.py's own functions, the classes of the hosted rows in the matrix's hosted leg alone and every other class in
its legs K/N (parallel.of_leg), at the cap the job's step passes (its --cap, read as parallel.py reads it, else
parallel.CAP, parallel.py's default; the hosted leg at parallel.HOSTED_CAP whatever --cap says: parallel.leg_cap).
In a tree with dev/stream/ (the internal repository's), the stream tools' pytest legs, the cluster legs and the outside
legs' split rows deal dev/stream/tests/case-times.tsv's cases by dev/stream/ci/leg_share.py's legs_of, the plugin's own
dealing (the stream tools' legs by those cases' seconds, as their step's LEG_WEIGHTS has the plugin deal them, the
others by index), so that file lists them in the order pytest collects them, each named as pytest names it from
dev/stream, a case of an xdist_group as `--dist loadgroup` names it (`<id>@<group>`, leg_share.group_of_id); the
outside legs deal outside_tests.tsv's other rows by dev/stream/tests/run_outside_tests.py's deal, as its --leg does,
but the hosted rows, which its hosted leg runs.  A job's runner is the hosted one its runs-on falls back to
(hosted_runner), which the pool's set of the same size takes in this repository (Dispatch issue OSSV-1029, R7,
decision D); a hosted leg's runner is its own, by its matrix value: enroll_publish_tests' hosted leg runs on
ubuntu-24.04-4core, 4 CPUs.

WholeTreeLintInEveryGroup is the tie of the plan's decision 3: a merge queue group's lint by the base's rules takes the
sparse arm, as a pull request's does, only while whole_tree_lint reads every file in every group and required judges
it.  Its rehearsal is tools/oft/ci/pr-steps.sh's cheapest, --plan-only, of a merge queue group of the internal
repository whose change edits docs/ alone, on a fixture repository of four files: this pr.yml, with the plan job's
tools step and the keys job's plan and elsewhere steps as one-line stand-ins (they need the base's tools and GitHub; a
step that pr-steps.sh comes to run and that needs them takes one too), a requirements file, the plan-drafts action the
base step asks for, and the docs file.  The base, units and reach steps run as written, and no step of a later job.
It costs one rehearsal, about 15 s in a 4-CPU pod, nearly all of it pr-steps.sh's setup (the clone, the parse of
pr.yml, every job's if:)."""
import argparse
import collections
import heapq
import importlib.util
import io
import itertools
import os
import re
import shutil
import tempfile
import unittest

from oft import yamlio
from oft.tests import helpers, parallel
from oft.tests.helpers import HAVE_WORKFLOWS, INTERNAL, NO_WORKFLOWS, REPO, WORKFLOWS
from oft.tests.test_facts_review_gate import evaluate
from oft.tests.test_workflow_verdicts import FIXTURE_REQUIREMENTS, PR_STEPS, fixture_venv, load, reach_block, run

# The four classes of a job.  A job of a called workflow takes its caller's class.
# the proof checks, and the jobs that exist only to feed check: c1 turns these off with check (OSSV-1029's
# Verification v2), and #4146 added the route jobs
PROOF = ("check", "fetch-drafts", "draft_ids", "check_route", "check_route_restarts")
# the verdicts, which wait for every other job
GATE = ("required", "main-gate")
# the jobs of a push to main alone: each `if:` holds github.event_name == 'push', so no run R1 times starts them
PUSH_ONLY = ("queue_run", "cache_in_main")
# every other job: R1's, each by 280 s of the run's start (archive_facts is the plan's P3, beside archive_head,
# lint_records its W5, beside lint, and keys the plan's oft plan and the steps that read it, beside them all: Dispatch
# issue OSSV-1029, A4)
NON_PROOF = ("plan", "keys", "lint", "lint_records", "tests", "whole_tree_lint", "enroll_publish_tests", "archive_head",
             "archive_facts", "archive_join", "archive-drafts", "archive_check", "controls", "lps_pin", "stream_check",
             "stream_tools",
             "stream_outside_tests", "stream_whole_tree_tests", "search_rows_rocq",
             "cluster_tests", "made_from", "corpus_rows", "public_rows", "private_ids", "outside_inputs",
             "gateway_model", "gateway_scripts", "rekey", "release_window", "unread_tables")
CLASSES = (("PROOF", PROOF), ("GATE", GATE), ("PUSH_ONLY", PUSH_ONLY), ("NON_PROOF", NON_PROOF))
# the job every other non-proof job waits for, and which waits for none (but queue_run, push-only)
ROOT = "plan"
# the non-proof jobs that wait for more than plan, each with its whole needs: the links of a chain whose later jobs
# read the earlier ones' outputs (the plan's W9 and P3; archive_join reads keys' fork)
CHAINS = {"archive_join": ("plan", "keys", "archive_head"),
          "archive-drafts": ("plan", "archive_join", "archive_facts"),
          "archive_check": ("plan", "archive_join", "archive-drafts")}
# the non-proof jobs that waited for lint at #2869's head, gateway_model since #2585 among them: each
# now skips a draft by its own `if:` (archive_check_base, the base's tools' archive verdicts, is a step of
# archive_check since the plan's W9)
WAITED_FOR_LINT = ("tests", "whole_tree_lint", "enroll_publish_tests", "controls", "stream_tools",
                   "stream_outside_tests", "stream_whole_tree_tests", "cluster_tests",
                   "made_from", "public_rows", "outside_inputs", "gateway_scripts", "rekey", "unread_tables",
                   "archive-drafts", "archive_check", "gateway_model")
# the non-proof jobs that run on a draft (tools/oft/README.md, "Drafts, the label check and do-not-merge")
RUN_ON_DRAFTS = ("keys", "lps_pin", "corpus_rows", "release_window", "archive_head", "archive_facts", "archive_join")
HOLD = "needs.plan.outputs.hold"
HOLD_TERM = HOLD + " != 'draft'"
# the non-proof jobs that check out the whole tree: whole_tree_lint, and lint, whose every-file arm (16 cores, where
# the plan answers neither lint_files_left_out nor lint_changed_only) reads every file by the base's rules; the issue's
# probe P-tree chose its plan's W6's first branch, each of them one job on 16 cores; and private_ids, #3579's job
# (Dispatch issue OSSV-636), which runs in a merge queue group alone and reads every file of the release cut
# (tools/publish/README.md, "The private_ids job")
WHOLE_TREE = ("whole_tree_lint", "lint", "private_ids")

# A unit's seconds alone, at most: each child issue's R1 (OSSV-1033 to OSSV-1035), every unit of its suite within 60 s
ALONE_BOUND = 60.0
# The units held to a bound of their own in ALONE_BOUND's place, in four groups
OWN_BOUNDS = {
    # The spec's three larger units (OSSV-1029's spec v33: "No unit of a suite ... takes more than 60 s, a third of the
    # step ... Three units are larger").
    # "The whole-tree lint is one test that lints every file, and it gets a job of its own (#2869's
    # `whole_tree_lint`) with 150 s of work on 16 cores": that test, test_this_repository_is_clean, runs there alone,
    # and the tests job's legs run the class with it skipped (OFT_SKIP_REPOSITORY_LINT=1), by its seconds pooled there
    "oft.tests.test_lint.Clean": 150.0,
    # "And `test_every_check_of_this_repository_says_how_much_it_read` runs the stream tools' check over the whole
    # tree, so it takes that check's bound": OSSV-1035's, 90 s on ubuntu-24.04-4core
    "tests/test_repo_checks_whole_tree.py::test_every_check_of_this_repository_says_how_much_it_read": 90.0,
    # "The third larger unit is `test_gate_job_publicci_mounts.ChainsInRealContainers` of `tools/publish/tests`"
    # (spec v33): its two tests start real containers with sudo docker, their waits cut to the measured slack (T's
    # limit 5 s, lint 15 s: scratch run 48168779925), and it runs in a hosted leg of its own once the parallel jobs
    # move to the pool (R7); its bound is its seconds alone, job 147840760655's on ubuntu-24.04
    "test_gate_job_publicci_mounts.ChainsInRealContainers": 85.6,
    # main's own entries at this tree's merge base with main: none.
    # Every other unit whose seconds alone in the weights files are over 60 s, at those seconds: main's rows of the
    # publishing tools' classes (main's #5199 and #3289 measured them, and OSSV-1029's spec v48, "Budget data from main",
    # takes them), a debt of R1 and R2 that OSSV-276 granted as unmet parts of both
    "test_candidate_answers.Offline": 91.7,
    "test_candidate_forms.CutRouting": 67.7,
    "test_candidate_forms.ScanPlantCases": 196.5,
    "test_candidate_forms.ScanPlants": 217.4,
    "test_candidate_forms.VerifyCandidate": 63.5,
    "test_ci_minutes.CiMinutes": 73.4,
    "test_gate_job_images.ImageRocqchk": 74.2,
    "test_gate_job_publicci.LintInputsPopulation": 123.5,
    "test_gate_job_publicci.LintTestLeftOut": 348.2,
    "test_gate_job_publicci.OutcomeParity": 89.0,
    "test_gate_job_publicci_mounts.SharedMountsReadOnly": 231.1,
    "test_leak_job.LeakJobStates": 70.4,
    "test_leak_job.LeakRange": 245.5,
    "test_leak_job.LeakRangeControls": 127.2,
    "test_leak_job.LeakRead": 111.1,
    "test_platform_release.PublicWrites4": 65.5,
    "test_platform_release_runs.Approval": 65.8,
    "test_platform_release_runs.LeakCheck": 123.1,
    "test_platform_release_runs.NewRun": 62.2,
    "test_platform_release_runs.Order": 82.2,
    "test_platform_release_runs.Order3": 71.1,
    "test_platform_release_runs.Rerun": 74.5,
    "test_pr_sparse_checkout.PrSparseReaders": 68.1,
    "test_verify.HeldProofsFromSource5": 80.8,
    "test_verify.Platform26": 79.0,
    "test_verify.Project12": 64.3,
    "test_verify.YamlSame": 263.6,
    "test_workflows.PrNameScan": 61.5,
    # OSSV-1110's units over 60 s alone, at their seconds in dev/stream/tests/case-times.tsv (OSSV-276's decision on
    # OSSV-1110, item 5): K1, whose fixture pulls the overlap harness's pinned toolchain image and runs its K1 in it
    # under docker, on stream_tools' hosted leg 0 (OSSV-1110's c7 job 155311720926)
    ("tests/test_ossv_img_overlap.py::test_a_known_answer_still_comes_out_as_recorded[#badb7283]"
     "@img_overlap_inputs"): 83.26,
}
# A leg's work, at most: of the 225 s from a job's start, the plan's budget leaves about 15 s for a runner and 30 s for
# checkout and setup
LEG_BOUND = 180.0
# enroll_publish_tests' hosted leg runs each of its classes whole (parallel.HOSTED_CAP says why), so it cannot end
# before SharedMountsReadOnly, which weighs more than LEG_BOUND allows: its bound is its modeled end on a runner
# SLOW_RUNNER times slower, 231.1 s times 1.41, an unmet part of R1 (Dispatch issue OSSV-1029).
HOSTED_LEG_BOUND = 325.9
# The slow-runner margin: a leg's runner may be this many times slower than the runners its times were measured on, and
# the leg's work must still end within LEG_BOUND.
# OSSV-1029's architect sizes the legs "with the pooled slowdown and the 1.41 slow-runner margin"
# (Dispatch issue OSSV-1029), and a time measured at normal speed must still fit its bound on a runner 1.41 times
# slower (Dispatch issue OSSV-1034).
# ALONE_BOUND and OWN_BOUNDS take no margin here: the spec's bounds of a unit are its own time, and the child issues'
# checks hold their margins.
SLOW_RUNNER = 1.41
# Each leg K/N of these jobs' pools ends at its pool's modeled end times the job's factor, and TESTS_MEASURED holds the
# tests job's legs' test steps, in seconds, leg K at K, of the reading the factor comes from: in scratch run
# 52199865478, on the pool's 16-CPU set, they ended up to 1.12 times their modeled ends, as each leg runs nearly all
# its units at once and ends with its longest one, after the pool's start.  A leg holds what the deal gives it, so a
# change of the rows or of parallel.CAP needs a new reading of the job's 7 legs for both values.
LEG_FACTOR = {"tests": 1.12}
TESTS_MEASURED = (110, 101, 105, 101, 104, 108, 102)
# The CPUs of each runner a leg may take, where its command names no number of processes: the larger runners by their
# names, ubuntu-24.04 a private repository's standard runner, ubuntu-slim a one-CPU container.  A job on the pool's
# set of the same size here is read by its hosted runner (hosted_runner)
RUNNER_CORES = {"ubuntu-24.04": 2, "ubuntu-24.04-4core": 4, "ubuntu-24.04-16core": 16, "ubuntu-slim": 1}
# The tools' suites dealt by weights: the job, the folders of parallel.py its pool runs, and the weights file
TOOLS_TIMES = (("tests", ("oft/tests",), os.path.join(parallel.HERE, "class-times.tsv")),
               ("enroll_publish_tests", ("enroll/tests", "publish/tests"),
                os.path.join(parallel.PUBLISH_TESTS, "class-times.tsv")))
# dev/stream, which the internal repository alone has, and its cases' times, which W12 writes
STREAM = os.path.join(REPO, "dev", "stream")
CASE_TIMES = os.path.join(STREAM, "tests", "case-times.tsv")
OUTSIDE_TESTS = os.path.join(STREAM, "tests", "outside_tests.tsv")
CLUSTER_LEG = os.path.join(STREAM, "ci", "cluster-leg.sh")
TIMES_ROW = "<unit><TAB><seconds alone><TAB><seconds pooled>[<TAB>whole|<TAB>hosted]"


def stream_module(name, *path):
    """The module at dev/stream/<path>, which the internal repository alone holds, loaded from its file."""
    spec = importlib.util.spec_from_file_location(name, os.path.join(STREAM, *path))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# A job as the cases judge it: its name as GitHub names it, its body, the name of pr.yml's job it is or that calls it,
# and the names of the jobs of its own workflow file
Job = collections.namedtuple("Job", "name body caller own")


def layout():
    """pr.yml, loaded; its jobs, then each job of each workflow one calls, depth first, as Jobs; and (the calling job,
    its `uses:`) of each call whose file is not in this tree."""
    doc, out, missing = load("pr.yml"), [], []

    def walk(jobs, prefix, caller):
        for name, body in jobs.items():
            out.append(Job(prefix + name, body, caller or name, frozenset(jobs)))
            uses = body.get("uses")
            if isinstance(uses, str) and uses.startswith("./.github/workflows/"):
                path = os.path.join(REPO, uses[2:])
                if os.path.isfile(path):
                    walk(load(uses[len("./.github/workflows/"):])["jobs"], prefix + name + " / ", caller or name)
                else:
                    missing.append((prefix + name, uses))
    walk(doc["jobs"], "", None)
    return doc, out, missing


def needs(body):
    got = body.get("needs") or []
    return [got] if isinstance(got, str) else list(got)


def class_of(name):
    return [what for what, names in CLASSES if name in names]


def non_proof(test):
    """The Jobs of pr.yml's layout whose caller is in NON_PROOF."""
    return [j for j in test.jobs if j.caller in NON_PROOF]


def listed(what, faults):
    """The message of a case that found faults: the line what, then one line for each of faults."""
    return "%s:\n  %s" % (what, "\n  ".join(faults))


def gathered(by_fault):
    """One line for each fault of by_fault ({fault: the jobs it names}, in order): the fault, then its jobs."""
    return ["%s: %s" % (fault, ", ".join(jobs)) for fault, jobs in by_fault.items()]


def _inputs(expression):
    """The outputs of needed jobs and the github properties expression reads, plan's hold left out, sorted."""
    return sorted(set(re.findall(r"\b(?:needs\.[\w-]+\.outputs\.\w+|github(?:\.\w+)+)", expression)) - {HOLD})


def _starts(job, expression, inputs, values, hold):
    """Whether GitHub starts job (a Job) by expression, its `if:`, when each job it needs passed, plan's hold is hold,
    and each of inputs reads the value of values at its index (any other output and property: null)."""
    scope = {n: {"result": "success", "outputs": {}} for n in needs(job.body)}
    if ROOT in scope:
        scope[ROOT]["outputs"]["hold"] = hold
    github = {}
    for name, value in zip(inputs, values):
        kind, *path = name.split(".")
        if kind == "needs":
            if path[0] in scope:
                scope[path[0]]["outputs"][path[2]] = value
            continue
        place = github
        for part in path[:-1]:
            place = place.setdefault(part, {})
        place[path[-1]] = value
    return evaluate(expression, scope, github=github)


def _shown(inputs, values):
    return ", ".join("%s=%r" % kv for kv in zip(inputs, values)) or "no other input"


def pool_end(seconds, processes):
    """When a pool of processes ends the units of seconds, in the order it starts them: each on the process that is
    free first, as concurrent.futures' pool and pytest-xdist's load scheduling hand them out."""
    free = [0.0] * max(1, processes)
    for s in seconds:
        heapq.heapreplace(free, free[0] + s)
    return max(free)


def hosted_runner(body, leg=None):
    """The hosted fallback of a job's runs-on, whose CPU count the model uses. The public cut drops the reach block
    that writes pool labels, so its outputs are empty. The timing tables name the sizes and process counts they were
    measured at. With leg, evaluate that matrix value, including a capability leg kept hosted."""
    return helpers.gh_value(body.get("runs-on"), {"needs": {"plan": {"outputs": {}}}, "matrix": {"leg": leg}})


def read_times(path):
    """The rows of the times file at path, as parallel.read_weights reads them (this module's docstring says their
    form), as ({unit: (seconds alone, None where not measured, seconds pooled)} in the file's order, the Weights
    read_weights gives, whose whole and hosted name the units whose rows say so); or a line that names the file and
    says why not."""
    shown = os.path.relpath(path, REPO)
    try:
        rows = parallel.read_weights(path)
    except (OSError, ValueError) as e:
        return str(e)
    if rows is None:
        return "%s: no such file (each row: %s)" % (shown, TIMES_ROW)
    if not rows.seconds:
        return "%s: no row (each row: %s)" % (shown, TIMES_ROW)
    return {name: (rows.alone[name], pooled) for name, pooled in rows.seconds.items()}, rows


def over_alone(path, times):
    """A line for each unit of times whose seconds alone are not measured or are over its bound: its own in
    OWN_BOUNDS, else ALONE_BOUND."""
    shown = os.path.relpath(path, REPO)
    faults = []
    for name, (alone, _) in times.items():
        bound = OWN_BOUNDS.get(name, ALONE_BOUND)
        if alone is None:
            faults.append("%s: %s: seconds alone not measured (`-`): measure its run alone, in one process"
                          % (shown, name))
        elif alone > bound:
            faults.append("%s: %s takes %.1f s alone, over %g s: its child issue brings it under, never another leg "
                          "(R2)" % (shown, name, alone, bound))
    return faults


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
class Layout(unittest.TestCase):
    """pr.yml (self.workflow), its jobs and those of the workflows they call (layout())."""

    def setUp(self):
        self.workflow, self.jobs, self.missing = layout()
        self.top = self.workflow["jobs"]


class JobsAreClassified(Layout):
    """Each job of pr.yml is in exactly one of PROOF, GATE, PUSH_ONLY and NON_PROOF, the other lists here name non-proof
    jobs alone, and each workflow a job calls is in the tree, so that its jobs take a class too: a new job fails here
    until it is classed."""

    def test_each_job_is_in_exactly_one_class(self):
        for (a, one), (b, other) in itertools.combinations(CLASSES, 2):
            self.assertEqual(sorted(set(one) & set(other)), [], "in both %s and %s" % (a, b))
        for name, names in (("CHAINS", CHAINS), ("WAITED_FOR_LINT", WAITED_FOR_LINT), ("RUN_ON_DRAFTS", RUN_ON_DRAFTS),
                            ("WHOLE_TREE", WHOLE_TREE)):
            self.assertEqual([n for n in names if n not in NON_PROOF], [], "%s names jobs outside NON_PROOF" % name)
        self.assertEqual(sorted(set(WAITED_FOR_LINT) & set(RUN_ON_DRAFTS)), [])
        unclassed = ["%s: in %s" % (name, " and ".join(class_of(name)) or "no class")
                     for name in self.top if len(class_of(name)) != 1]
        if unclassed:
            self.fail(listed("jobs of pr.yml not in exactly one class", unclassed))

    def test_each_called_workflow_is_in_the_tree(self):
        if self.missing:
            self.fail(listed("calls of no workflow", ["%s calls %s, which is not in this tree" % m
                                                      for m in self.missing]))


class NonProofJobsWaitForPlanAlone(Layout):
    """Each non-proof job needs plan alone, or the links its chain names (CHAINS), and none needs lint; plan needs no
    job but queue_run, and a job of a called workflow needs only jobs of its own file.  A need of a push-only job costs
    nothing in a run R1 times, which never starts one, and is left out."""

    def test_each_non_proof_job_waits_for_plan_alone(self):
        faults = {}
        for job in non_proof(self):
            got = needs(job.body)
            if job.name != job.caller:
                for n in got:
                    if n not in job.own:
                        faults.setdefault("needs a job its workflow does not have", []).append(
                            "%s (%s)" % (job.name, n))
                continue
            want = () if job.name == ROOT else CHAINS.get(job.name, (ROOT,))
            waits = [n for n in got if n not in PUSH_ONLY]
            if sorted(waits) != sorted(want):
                fault = "needs [%s], not [%s]%s" % (", ".join(waits), ", ".join(want),
                                                    ", lint among them" if "lint" in waits else "")
                faults.setdefault(fault, []).append(job.name)
        if faults:
            self.fail(listed("non-proof jobs that wait for more than plan or their chain", gathered(faults)))


class DraftsSkipWithoutLint(Layout):
    """Each non-proof job skips a draft by its own `if:` (`needs.plan.outputs.hold != 'draft'`), now that it waits for
    no lint, whose `if:` held that term for all of them, but the jobs RUN_ON_DRAFTS names, which run on one; a job that
    calls a workflow is judged by its own `if:` alone, since the called jobs read no plan."""

    def test_a_draft_starts_no_job_but_those_that_run_on_drafts(self):
        faults = {}
        for job in non_proof(self):
            if job.name != job.caller or job.name == ROOT:
                continue
            expression = job.body.get("if", "success()")
            text = " ".join(str(expression).split())
            inputs = _inputs(text)
            values = sorted(set(re.findall(r"'((?:[^']|'')*)'", text)) | {""})
            try:
                started = [v for v in itertools.product(values, repeat=len(inputs))
                           if _starts(job, expression, inputs, v, "none")]
                on_drafts = [v for v in started if _starts(job, expression, inputs, v, "draft")]
            except ValueError as e:
                faults.setdefault("its if: cannot be read", []).append("%s (%s)" % (job.name, e))
                continue
            if not started:
                faults.setdefault("its if: starts it nowhere with plan's hold none, so no draft can be judged",
                                  []).append(job.name)
            elif job.name in RUN_ON_DRAFTS:
                skipped = [v for v in started if v not in on_drafts]
                if skipped:
                    faults.setdefault("runs on drafts, but a draft skips it where every other input passes",
                                      []).append("%s (%s)" % (job.name, _shown(inputs, skipped[0])))
            else:
                why = [] if HOLD_TERM in text else ["its if: has no %s" % HOLD_TERM]
                if on_drafts:
                    why.append("a draft starts it where every other input passes, as named")
                if why:
                    if job.name in WAITED_FOR_LINT:
                        why.insert(0, "waited for lint at #2869's head")
                    faults.setdefault("; ".join(why), []).append(
                        "%s (%s)" % (job.name, _shown(inputs, on_drafts[0])) if on_drafts else job.name)
        if faults:
            self.fail(listed("non-proof jobs whose own if: does not skip a draft as it should", gathered(faults)))


class NoWholeTreeCheckout(Layout):
    """Each actions/checkout step of a non-proof job, and of each job of a workflow one calls, sets sparse-checkout,
    but in the jobs of WHOLE_TREE, which read every file."""

    def test_each_non_proof_checkout_is_sparse(self):
        faults = []
        for job in non_proof(self):
            if job.caller in WHOLE_TREE:
                continue
            for i, s in enumerate(job.body.get("steps") or []):
                if str(s.get("uses", "")).startswith("actions/checkout@"):
                    wanted = s.get("with") or {}
                    if not str(wanted.get("sparse-checkout") or "").strip():
                        faults.append("%s: its checkout of %s (step %d) sets no sparse-checkout"
                                      % (job.name, wanted.get("path", "the workspace"), i + 1))
        if faults:
            self.fail(listed("non-proof jobs that check out the whole tree, outside WHOLE_TREE", faults))


class LegsFitTheirBudget(Layout):
    """Each suite dealt to legs by its units' times, dealt to the legs pr.yml's matrix holds as those legs deal it, has
    no unit over its bound alone: ALONE_BOUND, but for each unit of OWN_BOUNDS, held to its own there (the spec's three
    larger units: the whole-tree lint's class test_lint.Clean to 150 s, test_repo_checks_whole_tree.py's case that
    reads every check's counts to 90 s, and test_gate_job_publicci_mounts.ChainsInRealContainers, whose two tests start
    real containers, to 85.6 s; and every other unit over 60 s at its seconds alone, a debt of R1 and R2 that OSSV-276
    granted).  A leg K/N of a job of LEG_FACTOR ends at its modeled end times its factor, and the model reads no leg
    of the tests job below its measured test step (TESTS_MEASURED).  And each leg's work, its units' pooled seconds
    over its processes as its pool starts them,
    ends within LEG_BOUND on a runner SLOW_RUNNER times slower: the leg's end times 1.41 is 180 s or less, but
    enroll_publish_tests' hosted leg's HOSTED_LEG_BOUND or less.
    gateway-model-group.yml's legs are OSSV-1037's, and not read here."""

    def test_the_model_reads_no_leg_k_n_of_tests_below_its_measured_test_step(self):
        job = "tests"
        _, folders, path = next(t for t in TOOLS_TIMES if t[0] == job)
        present = [f for f in folders if os.path.isdir(parallel.SUITES[f].start)]
        if job not in self.top or not present:
            self.skipTest("no %s job, or none of %s" % (job, ", ".join(folders)))
        faults, models = self.tools_model(job, present, path)
        self.assertTrue(models, faults)
        _, ends, processes, _ = models[0]
        self.assertEqual(len(ends), len(TESTS_MEASURED), "the matrix's legs K/N against TESTS_MEASURED's")
        below = ["leg %d/%d ends its work at %.1f s over %d process(es), before its measured %g s"
                 % (k, len(ends), end, processes, took)
                 for k, (end, took) in enumerate(zip(ends, TESTS_MEASURED)) if end < took]
        if below:
            self.fail(listed("legs K/N of %s that the model reads below TESTS_MEASURED" % job, below))

    def test_no_unit_over_its_bound_alone_and_each_leg_within_180_s_on_a_slow_runner(self):
        faults = []
        for job, folders, path in TOOLS_TIMES:
            present = [f for f in folders if os.path.isdir(parallel.SUITES[f].start)]
            if job in self.top and present:
                faults += self.tools_legs(job, present, path)
        if os.path.isdir(STREAM):
            faults += self.stream_legs()
        if faults:
            self.fail(listed("suites whose units or legs miss their bounds, or whose times cannot be read", faults))

    def shape(self, job, command, flag, leg=None):
        """(the number of legs of job's matrix, 1 with none; the processes of each leg: the number flag, a pattern of
        one group, names in the first step whose `run:` matches command, else its runner's CPUs, the hosted runner's
        of its runs-on, hosted_runner, of the leg whose matrix value is leg where it is given); or a line that says why
        not."""
        body = self.top.get(job)
        if body is None:
            return "pr.yml has no %s job" % job
        legs = ((body.get("strategy") or {}).get("matrix") or {}).get("leg", [0])
        if not isinstance(legs, list):
            return "%s: its matrix's legs, %r, are no list" % (job, legs)
        runs = [str(s["run"]) for s in body.get("steps") or [] if re.search(command, str(s.get("run", "")))]
        if not runs:
            return "%s: no step runs %s" % (job, command)
        named = re.search(flag, runs[0])
        if named and named.group(1).isdigit():
            return len(legs), int(named.group(1))
        runner = hosted_runner(body, leg)
        if runner not in RUNNER_CORES:
            return "%s: its runner %r is none of %s" % (job, body.get("runs-on"), ", ".join(RUNNER_CORES))
        return len(legs), RUNNER_CORES[runner]

    @staticmethod
    def over(what, ends, processes, bound=LEG_BOUND):
        """A line for each leg of ends (the end of each leg's work, at the speed its times were measured at) whose end
        on a runner SLOW_RUNNER times slower is over bound (seconds)."""
        return ["%s: leg %d of %d ends its work at %.1f s over %d process(es), %.1f s on a runner %g times slower, "
                "over %g s" % (what, k, len(ends), end, processes, end * SLOW_RUNNER, SLOW_RUNNER, bound)
                for k, end in enumerate(ends) if end * SLOW_RUNNER > bound]

    def cap(self, job, command):
        """The cap of job's legs K/N, as parallel.py's command line reads it (parallel._cap): the seconds --cap names in
        the first step whose `run:` matches command, else parallel.CAP, parallel.py's default; or a line that says why
        not."""
        run = next(str(s["run"]) for s in self.top[job].get("steps") or [] if re.search(command, str(s.get("run", ""))))
        named = parallel.named_cap(run)
        if named is None:
            return parallel.CAP
        try:
            return parallel._cap(named)
        except argparse.ArgumentTypeError as e:
            return "%s: its step's --cap %s: %s" % (job, named, e)

    def tools_legs(self, job, folders, path):
        """tools_model's lines for job's pool, and a line for each of its legs whose end misses its bound (over)."""
        faults, models = self.tools_model(job, folders, path)
        return faults + [line for model in models for line in self.over(*model)]

    def tools_model(self, job, folders, path):
        """job's pool over folders and the weights file at path, as parallel.py's legs split, group and deal it by the
        seconds pooled, at the cap of the job's step (cap, parallel.leg_cap), each leg's units started as parallel.run
        starts them: each of the matrix's legs K/N its share of every class but those of the hosted rows, over its
        runner's processes, its end times the job's factor of LEG_FACTOR, and its hosted leg (the value `hosted`, --leg
        hosted) those, over that leg's runner's processes: (the lines that say why its legs cannot be modeled, and
        over's arguments for each group of legs that can be, (what, each leg's end, its processes, its bound), the legs
        K/N's first).  A hosted row of a job whose matrix has no hosted leg, which no leg would run, and a hosted leg
        that holds no class, which fails, are faults too."""
        rows = read_times(path)
        if isinstance(rows, str):
            return ["%s, by which the %s job deals its pool" % (rows, job)], []
        times, weights = rows
        faults = over_alone(path, times)
        command, flag = r"(?m)^python -m oft\.tests\.parallel ", r"--jobs[ =]([0-9]+)"
        shape = self.shape(job, command, flag)
        if isinstance(shape, str):
            return faults + [shape], []
        legs, processes = shape
        cap = self.cap(job, command)
        if isinstance(cap, str):
            return faults + [cap], []
        hosted_legs = ((self.top[job].get("strategy") or {}).get("matrix") or {}).get("leg", [0]).count(parallel.HOSTED)
        legs -= hosted_legs
        out = io.StringIO()
        units, _ = parallel.discovered([parallel.SUITES[f] for f in folders], out)
        if units is None:
            return faults + ["%s: its tests could not be discovered: %s" % (job, out.getvalue().strip())], []
        shown = os.path.relpath(path, REPO)
        try:
            dealt = parallel.of_leg(units, (0, legs), weights.hosted)
            hosted = parallel.of_leg(units, parallel.HOSTED, weights.hosted)
        except ValueError as e:
            return faults + ["%s: %s: %s" % (job, shown, e)], []
        pooled = {name: p for name, (_, p) in times.items()}
        dealt_cap, hosted_cap = parallel.leg_cap((0, legs), cap), parallel.leg_cap(parallel.HOSTED, cap)
        factor = LEG_FACTOR.get(job, 1)
        what = "the %s job, dealt at a cap of %g s" % (job, dealt_cap)
        if factor != 1:
            what += ", each leg's end times %g" % factor
        ends = self.pool_ends(dealt, legs, pooled, weights.whole, processes, dealt_cap)
        models = [(what, [end * factor for end in ends], processes, LEG_BOUND)]
        if not hosted_legs:
            if hosted:
                faults.append("%s: its matrix has no %s leg, and the hosted rows of %s leave %s to it: no leg runs them"
                              % (job, parallel.HOSTED, shown, ", ".join(u.name for u in hosted)))
            return faults, models
        if not hosted:
            return faults + ["%s: its %s leg holds no class: no row of %s says %s" % (job, parallel.HOSTED, shown,
                                                                                     parallel.HOSTED)], models
        shape = self.shape(job, command, flag, parallel.HOSTED)
        if isinstance(shape, str):
            return faults + [shape], models
        return faults, models + [("the %s job's %s leg, dealt at a cap of %g s" % (job, parallel.HOSTED, hosted_cap),
                                  self.pool_ends(hosted, 1, pooled, weights.whole, shape[1], hosted_cap), shape[1],
                                  HOSTED_LEG_BOUND)]

    @staticmethod
    def pool_ends(units, legs, pooled, whole, processes, cap):
        """The end of each of `legs` legs' work over units, split, grouped and dealt by pooled ({unit: seconds
        pooled}) and whole (the units whose rows say whole) at cap (seconds) as parallel.py's legs split, group and
        deal them, each leg's units started as parallel.run starts them, over processes."""
        units, _, _ = parallel.split(units, pooled, whole, cap)
        units, _ = parallel.grouped(units, pooled, whole, cap)
        shares, _ = parallel.deal(units, legs, pooled)
        ends = []
        for share in shares:
            weight = parallel.weighed(share, pooled)
            ends.append(pool_end([weight[i] for i in parallel.start_order(share, weight)], processes))
        return ends

    def stream_legs(self):
        """The stream tools' pytest legs, the cluster legs and the outside legs over case-times.tsv."""
        rows = read_times(CASE_TIMES)
        if isinstance(rows, str):
            return ["%s, by which the stream_tools job's pytest legs, the cluster_tests legs and the "
                    "stream_outside_tests legs are dealt" % rows]
        times = rows[0]
        return (over_alone(CASE_TIMES, times) + self.stream_tools_legs(times) + self.cluster_legs(times)
                + self.outside_legs(times))

    @staticmethod
    def case_legs(cases, legs, processes, pinned=None, weighted=False, serial=None):
        """Each leg's parallel pool end plus its serial tail. Deal the complete cases by pooled seconds or index
        before splitting the assigned share, exactly as leg_share does. serial maps case IDs to their measured
        seconds alone; each is added in full after the pool, never divided by processes. Grouped parallel cases
        stay one unit. Neither a different tail cost nor isolation changes the case's assigned leg."""
        share = stream_module("leg_share", "ci", "leg_share.py")
        groups = [share.group_of_id(case) for case, _ in cases]
        weights = [seconds for _, seconds in cases] if weighted else None
        units, tails = [{} for _ in range(legs)], [0.0] * legs
        serial = serial or {}
        for (case, seconds), group, k in zip(cases, groups, share.legs_of(groups, legs, pinned, weights), strict=True):
            if case in serial:
                tails[k] += serial[case]
            else:
                units[k][group or (case,)] = units[k].get(group or (case,), 0.0) + seconds
        return [pool_end(list(unit.values()), processes) + tail for unit, tail in zip(units, tails, strict=True)]

    def stream_tools_legs(self, times):
        """stream_tools' legs: one collection of dev/stream/tests but the whole-tree tests, dealt by leg_share, each
        group its tests step's LEG_GROUPS names in that leg alone, every other case over the other legs, by the cases'
        seconds where the step's LEG_WEIGHTS names case-times.tsv (from its working directory, the checkout's root),
        else by index, followed by the serial cases named in the workflow's STREAM_SERIAL_CASES. Their alone
        seconds, or pooled where none were measured, are added after the parallel pool. The cases with no row,
        which the legs weigh at the median row, are not here; a serial case with no row is a fault."""
        command = r"-p leg_share\b"
        shape = self.shape("stream_tools", command, r" -n ([0-9a-z]+)")
        if isinstance(shape, str):
            return [shape]
        legs, processes = shape
        step = next(s for s in self.top["stream_tools"]["steps"] if re.search(command, str(s.get("run", ""))))
        try:
            pinned = stream_module("leg_share", "ci", "leg_share.py").pinned_of(
                str((step.get("env") or {}).get("LEG_GROUPS", "")))
        except ValueError as e:
            return ["stream_tools: %s" % e]
        weights = (step.get("env") or {}).get("LEG_WEIGHTS")
        if weights is not None and os.path.normpath(os.path.join(REPO, str(weights))) != CASE_TIMES:
            return ["stream_tools: its tests step's LEG_WEIGHTS, %r, is not %s, by whose seconds this test deals its "
                    "legs" % (weights, os.path.relpath(CASE_TIMES, REPO))]
        whole_tree = set(str((self.workflow.get("env") or {}).get("STREAM_WHOLE_TREE_TESTS", "")).split())
        cases = [(case, p) for case, (_, p) in times.items()
                 if case.startswith("tests/") and "dev/stream/" + case.split("::")[0] not in whole_tree]
        if not cases:
            return ["%s: no case of tests/, which the stream_tools job's legs run" % os.path.relpath(CASE_TIMES, REPO)]
        serial_ids = [
            case.removeprefix("dev/stream/")
            for case in str((self.workflow.get("env") or {}).get("STREAM_SERIAL_CASES", "")).split()
        ]
        selected = {case for case, _ in cases}
        if not serial_ids or any(case not in selected for case in serial_ids):
            return ["stream_tools: STREAM_SERIAL_CASES is empty or names a case with no selected timing row"]
        serial = {case: times[case][1] if times[case][0] is None else times[case][0] for case in serial_ids}
        try:
            ends = self.case_legs(cases, legs, processes, pinned, weights is not None, serial)
        except ValueError as e:
            return ["stream_tools: %s" % e]
        return self.over("the stream_tools job", ends, processes)

    def cluster_legs(self, times):
        """cluster_tests' legs: each file of the reach step's cluster table in its count of legs, dealt by leg_share
        over the step's PROCESSES, then the cases cluster-leg.sh names to run alone, one at a time, dealt the same."""
        steps = (self.top.get("cluster_tests") or {}).get("steps") or []
        processes = next((s["env"]["PROCESSES"] for s in steps if "PROCESSES" in (s.get("env") or {})), None)
        if not str(processes).isdigit():
            return ["cluster_tests: no step names its PROCESSES as a number"]
        with open(CLUSTER_LEG, encoding="utf-8") as f:
            block = re.search(r"(?ms)^alone=\((.*?)^\)", f.read())
        if block is None:
            return ["%s: no alone=( ... ) list" % os.path.relpath(CLUSTER_LEG, REPO)]
        # the array's entries, each one quoted id alone on its line (its comments hold apostrophes too), in its order:
        # the order the leg's plain pytest process collects them in, and so deals them
        alone = re.findall(r"(?m)^\s*'([^'\n]+)'\s*$", block.group(1))
        reach = next(s for s in self.top[ROOT]["steps"] if s.get("id") == "reach")
        suites = re.findall(r"'(test_[a-z0-9_]+\.py) ([0-9]+) [^']+'", reach_block("cluster suites", reach["run"]))
        if not suites:
            return ["the plan's reach step: its cluster suites table names no 'test_<name>.py <legs> <paths>' entry"]
        faults = []
        for file, count in suites:
            mine = {case: (a, p) for case, (a, p) in times.items() if case.startswith("bin/%s::" % file)}
            if not mine:
                faults.append("%s: no case of bin/%s, which cluster_tests runs in %s legs"
                              % (os.path.relpath(CASE_TIMES, REPO), file, count))
                continue
            main = [(case, p) for case, (_, p) in mine.items() if case not in alone]
            # a case cluster-leg.sh runs alone weighs its seconds alone, or its seconds pooled where those are not
            # measured (over_alone names each such case)
            last = [(case, mine[case][1] if mine[case][0] is None else mine[case][0]) for case in alone if case in mine]
            n, count = int(processes), int(count)
            faults += self.over("the cluster_tests legs of bin/%s" % file,
                                [end + after for end, after in zip(self.case_legs(main, count, n),
                                                                   self.case_legs(last, count, 1), strict=True)], n)
        return faults

    def outside_legs(self, times):
        """stream_outside_tests' legs: the rows of outside_tests.tsv it runs but its split and hosted rows, dealt by
        run_outside_tests.py's deal over the matrix's K/N legs (each row its cases' seconds summed, a row with none the
        median row), and in every K/N leg its share of each split row's cases, dealt by leg_share's legs_of over the
        file's cases of times (case_legs), a `split-xdist` row's share over the processes run_outside_tests.py's
        xdist_processes gives it on the job's runner; each leg's rows started in the list's order; and the matrix's
        hosted leg (`--leg hosted`), whose rows are the hosted ones, weighed as a K/N leg's rows are."""
        shape = self.shape("stream_outside_tests", r"run_outside_tests\.py", r"--jobs[ =]([0-9]+)")
        if isinstance(shape, str):
            return [shape]
        legs, processes = shape
        runner = stream_module("run_outside_tests", "tests", "run_outside_tests.py")
        hosted_legs = self.top["stream_outside_tests"]["strategy"]["matrix"]["leg"].count(runner.HOSTED)
        legs -= hosted_legs
        rows = [(rel, how) for rel, how, _ in runner.read_list(OUTSIDE_TESTS) if how in runner.RUN_HOWS]
        shares, timed = runner.deal([rel for rel, how in rows if how not in runner.SPLIT and how != runner.HOSTED],
                                    legs, CASE_TIMES)
        if not timed:
            return ["%s: no case of a row of %s" % (os.path.relpath(CASE_TIMES, REPO),
                                                    os.path.relpath(OUTSIDE_TESTS, REPO))]
        faults, split = [], {}
        for rel, how in rows:
            if how not in runner.SPLIT:
                continue
            cases = [(case, p) for case, (_, p) in times.items() if case.split("::", 1)[0] == rel]
            cores = RUNNER_CORES.get(hosted_runner(self.top["stream_outside_tests"]))
            if not cases:
                faults.append("%s: no case of %s, which every leg of stream_outside_tests splits"
                              % (os.path.relpath(CASE_TIMES, REPO), rel))
            elif how in runner.XDIST_HOWS and cores is None:
                faults.append("stream_outside_tests: its runner %r is none of %s, so the processes of %s are not known"
                              % (self.top["stream_outside_tests"].get("runs-on"), ", ".join(RUNNER_CORES), rel))
            else:
                split[rel] = self.case_legs(cases, legs, runner.xdist_processes(cores)
                                            if how in runner.XDIST_HOWS else 1)
        ends = []
        for k, share in enumerate(shares):
            weight = dict(zip(share, parallel.weighed([parallel.Unit(0, rel, 1, None, ()) for rel in share], timed)))
            ends.append(pool_end([weight[rel] if rel in weight else split[rel][k] for rel, _ in rows
                                  if rel in weight or rel in split], processes))
        if hosted_legs:
            [on_hosted], hosted_timed = runner.deal([rel for rel, how in rows if how == runner.HOSTED], 1, CASE_TIMES)
            ends.append(pool_end(parallel.weighed([parallel.Unit(0, rel, 1, None, ()) for rel in on_hosted],
                                                  hosted_timed), processes))
        return faults + self.over("the stream_outside_tests job", ends, processes)


class UnitAndLegBounds(unittest.TestCase):
    """The bounds LegsFitTheirBudget holds each unit and each leg to, on planted times.  A unit's seconds alone come
    from a weights file of a temporary folder, read by read_times as the real files are: the spec's three larger units
    pass over 60 s and within their own bounds, 150 s, 90 s and 85.6 s, and fail over them, while a unit that
    OWN_BOUNDS does not name fails over 60 s.  A leg's end is pool_end's over its units: 127 s passes (179.1 s on a
    runner 1.41 times slower) and 130 s
    fails (183.3 s, over 180 s)."""
    CLEAN = "oft.tests.test_lint.Clean"
    EVERY_CHECK = "tests/test_repo_checks_whole_tree.py::test_every_check_of_this_repository_says_how_much_it_read"
    CHAINS = "test_gate_job_publicci_mounts.ChainsInRealContainers"

    def faults(self, alone):
        """over_alone's lines for a weights file whose rows are alone ({unit: seconds alone}), each pooled 1 s."""
        with tempfile.TemporaryDirectory(prefix="oft-ci-budget-") as d:
            path = os.path.join(d, "class-times.tsv")
            with open(path, "w", encoding="utf-8") as f:
                f.writelines("%s\t%.1f\t1.0\n" % row for row in alone.items())
            times, _ = read_times(path)
            return [line.split(": ", 1)[1] for line in over_alone(path, times)]

    def test_a_larger_unit_of_the_spec_passes_within_its_own_bound_and_fails_over_it(self):
        self.assertEqual(self.faults({self.CLEAN: 149.0, self.EVERY_CHECK: 89.0, self.CHAINS: 84.6}), [])
        self.assertEqual(self.faults({self.CLEAN: 151.0, self.EVERY_CHECK: 91.0, self.CHAINS: 86.6}), [
            "%s takes 151.0 s alone, over 150 s: its child issue brings it under, never another leg (R2)" % self.CLEAN,
            "%s takes 91.0 s alone, over 90 s: its child issue brings it under, never another leg (R2)"
            % self.EVERY_CHECK,
            "%s takes 86.6 s alone, over 85.6 s: its child issue brings it under, never another leg (R2)"
            % self.CHAINS])

    def test_every_other_unit_fails_over_60_s(self):
        others = {"oft.tests.test_lint.Paths": 61.0,
                  "tests/test_repo_checks_whole_tree.py::test_the_repository_root_skips_the_fixture_tree": 89.0,
                  "test_gate_job_publicci_mounts.PoolKeepsOutcomes": 85.0}
        self.assertEqual(self.faults(dict.fromkeys(others, 60.0)), [])
        self.assertEqual(self.faults(others), [
            "%s takes %.1f s alone, over 60 s: its child issue brings it under, never another leg (R2)" % unit
            for unit in others.items()])

    def test_a_leg_fails_where_a_runner_1_41_times_slower_ends_it_after_180_s(self):
        ends = [pool_end([62.0, 65.0], 1), pool_end([65.0, 65.0], 1)]
        self.assertEqual(ends, [127.0, 130.0])
        self.assertEqual(LegsFitTheirBudget.over("the tests job", ends, 1), [
            "the tests job: leg 1 of 2 ends its work at 130.0 s over 1 process(es), 183.3 s on a runner 1.41 times "
            "slower, over 180 s"])

    @unittest.skipUnless(os.path.isdir(STREAM), "no dev/stream")
    def test_a_serial_tail_is_added_after_parallel_work_without_changing_the_deal(self):
        serial = "tests/test_a.py::test_serial"
        grouped = [(f"tests/test_g.py::test_{i}@g", 33.0) for i in range(3)]
        cases = [(serial, 60.0), *grouped]
        parallel_only = LegsFitTheirBudget.case_legs(cases, 1, 4)
        with_tail = LegsFitTheirBudget.case_legs(cases, 1, 4, serial={serial: 60.0})
        self.assertEqual(parallel_only, [99.0])
        self.assertEqual(with_tail, [159.0])
        self.assertEqual(LegsFitTheirBudget.over("stream", parallel_only, 4), [])
        self.assertTrue(LegsFitTheirBudget.over("stream", with_tail, 4))
        self.assertEqual(
            LegsFitTheirBudget.case_legs([(serial, 60.0), ("tests/test_b.py::test_b", 10.0)], 2, 4, weighted=True,
                                         serial={serial: 51.0}),
            [51.0, 10.0],
        )


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(shutil.which("git") and shutil.which("flock") and shutil.which("jq"),
                     "git, flock or jq is not installed")
class WholeTreeLintInEveryGroup(Layout):
    """whole_tree_lint stays in every merge queue group and required judges it: required needs it, each step of
    required that reads its result reads the plan's answers its `if:` reads (repository_lint, true in every group), and
    a group whose change touches no file of tools/ starts it."""

    JOB = "whole_tree_lint"

    def test_required_needs_it_and_judges_it_by_its_answer(self):
        self.assertIn(self.JOB, self.top, "pr.yml has no %s job" % self.JOB)
        required = self.top["required"]
        self.assertIn(self.JOB, needs(required), "required does not need %s" % self.JOB)
        result = "${{ needs.%s.result }}" % self.JOB
        answers = ["${{ %s }}" % a for a in _inputs(" ".join(self.top[self.JOB]["if"].split()))
                   if a.startswith("needs.%s.outputs." % ROOT)]
        judging = []
        for s in required["steps"]:
            env = {" ".join(str(v).split()): k for k, v in (s.get("env") or {}).items()}
            if result in env:
                judging.append(s.get("name"))
                for value in [result] + answers:
                    self.assertIn(value, env, "required's step %r reads %s and not %s" % (s.get("name"), result,
                                                                                         value))
                    self.assertRegex(s["run"], r"\$\{?%s\b" % env[value], s.get("name"))
        self.assertTrue(judging, "no step of required reads %s" % result)

    def test_a_merge_group_that_touches_no_tool_starts_it(self):
        """One pr-steps.sh --plan-only rehearsal, about 15 s in a 4-CPU pod (this module's docstring says how)."""
        doc = yamlio.load_file(os.path.join(WORKFLOWS, "pr.yml"))
        stand_ins = {(ROOT, "plan"): 'echo tools=base >> "$GITHUB_OUTPUT"',
                     ("keys", "plan"): '{ echo units=0; echo tools=base; } >> "$GITHUB_OUTPUT"',
                     ("keys", "elsewhere"): 'echo checked_elsewhere=false >> "$GITHUB_OUTPUT"'}
        for (job, step), run_text in stand_ins.items():
            [s] = [s for s in doc["jobs"][job]["steps"] if s.get("id") == step]
            s["run"] = run_text
            s.pop("env", None)
        with tempfile.TemporaryDirectory(prefix="oft-ci-budget-") as d:
            repo = os.path.join(d, "repo")
            self.write(repo, {".github/workflows/pr.yml": yamlio.dump(doc),
                              "tools/oft/requirements.txt": FIXTURE_REQUIREMENTS,
                              ".github/actions/plan-drafts/action.yml": "name: a stand-in\n",
                              "docs/a.md": "the base\n"})
            base = helpers.git_repo(repo)
            self.write(repo, {"docs/a.md": "the base\na change to docs/ alone\n"})
            head = helpers.git_commit(repo, "a change that touches no file of tools/")
            fixture_venv(d)
            out = os.path.join(d, "out")
            r = run(["bash", PR_STEPS, "--plan-only", "--event", "merge_group", head, base, "release", out],
                    REPO=repo, WORK=os.path.join(d, "work"), VENVS=os.path.join(d, "venvs"), GITHUB_REPOSITORY=INTERNAL)
            summary = ""
            if os.path.isfile(os.path.join(out, "summary.txt")):
                with open(os.path.join(out, "summary.txt"), encoding="utf-8") as f:
                    summary = f.read()
        self.assertEqual(r.returncode, 0, summary + r.stdout + r.stderr)
        if "job %s: started" % self.JOB not in summary.splitlines():
            self.fail("pr-steps.sh's rehearsal of a merge queue group whose change touches no file of tools/ does not "
                      "start %s:\n%s" % (self.JOB, summary))

    @staticmethod
    def write(root, files):
        for rel, text in files.items():
            os.makedirs(os.path.dirname(os.path.join(root, rel)), exist_ok=True)
            with open(os.path.join(root, rel), "w", encoding="utf-8") as f:
                f.write(text)


if __name__ == "__main__":
    unittest.main()
