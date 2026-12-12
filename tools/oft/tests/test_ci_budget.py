"""pr.yml's non-proof jobs wait for plan alone (Dispatch issue OSSV-1118, R1, and R2's P1).  The design is W3 and W4 of
Dispatch issue OSSV-1029's plan: W3 wrote these two cases, beside others of that plan, and W4 moved the jobs.  At
#2869's merge both fail, naming each job that WAITED_FOR_LINT lists.

NonProofJobsWaitForPlanAlone holds R1 over the jobs NON_PROOF lists, not every job (no proof check, verdict or job of a
push to main alone): each needs plan, or plan and the links of its chain (CHAINS), and none needs lint.
DraftsSkipWithoutLint holds P1 over the same jobs: lint's `if:` skipped a draft for each job that waited for it, so each
such job, with no lint to wait for, skips a draft by its own `if:`, but for the jobs that run on drafts.

pr.yml is read through yamlio, each step that calls a script of .github/scripts/pr/ given its text
(helpers.with_scripts), as the other tests of its layout read it.  A job that calls a workflow (`uses:
./.github/workflows/<file>`) is followed into that file: each of its jobs, `<caller> / <job>` on GitHub, is judged
when NON_PROOF lists its caller, and its `needs` name the jobs of its own file.  The lists of job names below are the
only place they are written.

DraftsSkipWithoutLint evaluates each job's `if:` as GitHub does (test_facts_review_gate.evaluate), each job it needs
passed, over each value of each output and github property it reads, out of the literals it compares them with and
null: wherever plan's hold none starts a job, hold draft must not, but for a job that runs on drafts, which it must.  A
job that hold none starts nowhere cannot be judged, and fails too."""
import collections
import itertools
import os
import re
import unittest

from oft import yamlio
from oft.tests import helpers
from oft.tests.helpers import HAVE_WORKFLOWS, NO_WORKFLOWS, REPO, WORKFLOWS
from oft.tests.test_facts_review_gate import evaluate

# the jobs of a push to main alone: each `if:` holds github.event_name == 'push', so no run R1 times starts them
PUSH_ONLY = ("queue_run", "cache_in_main")
# the jobs the cases judge: every job but the proof checks and the jobs that feed check, the verdicts and PUSH_ONLY
# (archive_facts is the plan's P3, beside archive_head)
NON_PROOF = ("plan", "lint", "tests", "whole_tree_lint", "enroll_publish_tests", "archive_head", "archive_facts",
             "archive_join", "archive-drafts", "archive_check", "archive_check_base", "controls", "lps_pin",
             "stream_tools", "stream_outside_tests", "stream_alone_tests", "stream_whole_tree_tests",
             "search_rows_rocq", "cluster_tests", "made_from", "corpus_rows", "public_rows", "private_ids",
             "outside_inputs", "gateway_model", "gateway_scripts", "rekey", "release_window", "unread_tables")
# the job every other non-proof job waits for, and which waits for none (but queue_run, push-only)
ROOT = "plan"
# the non-proof jobs that wait for more than plan, each with its whole needs: the links of a chain whose later jobs
# read the earlier ones' outputs (the archive jobs, and the plan's P3); archive_check_base, the base's tools' archive
# verdicts, is a job of its own beside archive_check
CHAINS = {"archive_join": ("plan", "archive_head"),
          "archive-drafts": ("plan", "archive_join", "archive_facts"),
          "archive_check": ("plan", "archive_join", "archive-drafts"),
          "archive_check_base": ("plan", "archive_join", "archive-drafts")}
# the non-proof jobs that waited for lint at #2869's head, gateway_model since #2585 among them: each
# now skips a draft by its own `if:`
WAITED_FOR_LINT = ("tests", "whole_tree_lint", "enroll_publish_tests", "controls", "stream_tools",
                   "stream_outside_tests", "stream_alone_tests", "stream_whole_tree_tests", "cluster_tests",
                   "made_from", "public_rows", "outside_inputs", "gateway_scripts", "rekey", "unread_tables",
                   "archive-drafts", "archive_check", "archive_check_base", "gateway_model")
# the non-proof jobs that run on a draft (tools/oft/README.md, "Drafts, the label check and do-not-merge")
RUN_ON_DRAFTS = ("lps_pin", "corpus_rows", "release_window", "archive_head", "archive_facts", "archive_join")
HOLD = "needs.plan.outputs.hold"
HOLD_TERM = HOLD + " != 'draft'"

# A job as the cases judge it: its name as GitHub names it, its body, the name of pr.yml's job it is or that calls it,
# and the names of the jobs of its own workflow file
Job = collections.namedtuple("Job", "name body caller own")


def load(path):
    """The workflow file at path, each step that calls a script of .github/scripts/pr/ given its text."""
    return helpers.with_scripts(yamlio.load_file(path))


def layout():
    """pr.yml's jobs, then each job of each workflow one calls, depth first, as Jobs."""
    out = []

    def walk(jobs, prefix, caller):
        for name, body in jobs.items():
            out.append(Job(prefix + name, body, caller or name, frozenset(jobs)))
            uses = body.get("uses")
            if isinstance(uses, str) and uses.startswith("./.github/workflows/"):
                path = os.path.join(REPO, uses[2:])
                if os.path.isfile(path):
                    walk(load(path)["jobs"], prefix + name + " / ", caller or name)
    walk(load(os.path.join(WORKFLOWS, "pr.yml"))["jobs"], "", None)
    return out


def needs(body):
    got = body.get("needs") or []
    return [got] if isinstance(got, str) else list(got)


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


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
class Layout(unittest.TestCase):
    """pr.yml's jobs and those of the workflows they call (layout())."""

    def setUp(self):
        self.jobs = layout()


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


if __name__ == "__main__":
    unittest.main()
