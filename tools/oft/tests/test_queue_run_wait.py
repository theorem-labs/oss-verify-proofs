"""pr.yml's queue_run and release-check.yml's queue step, one text (the queue chain), when a merge queue run is still
running.  The match stays the one main has (Dispatch issue OSSV-909, R2): for each commit the push brings, a merge queue
run of pr.yml whose head is that commit, made on that commit's parent, that ended with success and whose main-gate job
passed; no tree is read.  When no run of a commit counts and one of them has not completed, the step lists that
commit's runs again every QUEUE_EVERY seconds, at most QUEUE_WAIT_READS times in the step, for all the commits of the
push together (each step's env sets both); a run still running at that bound counts as no match, and the push is
checked by its own change.  A read that fails while the step waits gives no answer, and the wait goes on.

Each step runs as GitHub runs it, with test_lint's stand-in gh (FAKE_GH_API), which answers the n-th list call with the
n-th of the case's answers, and a stand-in sleep that logs the seconds it is asked for and takes none.  Each chain row
runs over both workflows.  The subtests on GitHub's answers as captured (dev/stream/tests/data/ossv909/queue/, whose
README.md gives each command and its time) skip where dev/stream/ is not beside tools/.  Each test reads the workflows
from WORKFLOWS when it runs, so that a control can point it at edited copies."""
import collections
import importlib.machinery
import importlib.util
import json
import os
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import unittest

import oft.tests.test_lint as lint_tests
from oft import yamlio
from oft.tests.helpers import REPO

WORKFLOWS = os.path.join(REPO, ".github", "workflows")
NO_WORKFLOWS = "no .github/workflows beside tools/oft"
NO_JQ = "jq is not installed: the stand-in gh applies the step's own --jq with it"
# GitHub's answers as captured; internal, as its README.md says
DATA = os.path.join(REPO, "dev", "stream", "tests", "data", "ossv909", "queue")
NO_DATA = ("no dev/stream/ beside tools/: GitHub's answers as captured name the private repository, so they are kept "
           "internal (dev/stream/tests/data/ossv909/queue/)")
# the check-of-record tool, its name in two parts (the release scan flags it written whole)
STREAM_BIN = os.path.join(REPO, "dev", "stream", "bin")
CHECK_OF_RECORD = os.path.join(STREAM_BIN, "ossv" + "-check-of-record")
NO_STREAM = "no dev/stream/bin beside tools/: the internal repository alone has the check-of-record tool"
REPOSITORY = "example/repository"
# every status of a run that has not completed, but in_progress, which test_a_run_in_progress_... takes
SHORT_OF_COMPLETED = ("queued", "waiting", "requested", "pending")
# what the step gave: its exit status, its output, the outputs it wrote, the seconds of each sleep in turn, the number
# of list calls, and its env's QUEUE_EVERY and QUEUE_WAIT_READS
Ran = collections.namedtuple("Ran", "rc output outputs sleeps lists every bound")
_LOADED = {}


def load(test, workflow):
    """WORKFLOWS/WORKFLOW as written, loaded once for each version of the file."""
    path = os.path.join(WORKFLOWS, workflow)
    if not os.path.exists(path):
        test.skipTest(NO_WORKFLOWS)
    st = os.stat(path)
    key = (path, st.st_mtime_ns, st.st_size)
    if key not in _LOADED:
        _LOADED[key] = yamlio.load_file(path)
    return _LOADED[key]


def check_of_record():
    """The check-of-record tool as a module, with sys.path as its bundle's run mode gives it: its own bin/ first, which
    holds the bootstrap and the neighbours it imports, then src/ (the bootstrap's IMPORT_ROOTS).  sys.path is as it was
    again after."""
    path = list(sys.path)
    loader = importlib.machinery.SourceFileLoader("check_of_record", CHECK_OF_RECORD)
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader("check_of_record", loader))
    try:
        sys.path[:0] = [STREAM_BIN, os.path.join(os.path.dirname(STREAM_BIN), "src")]
        loader.exec_module(module)
    finally:
        sys.path[:] = path
    return module


class QueueRunWait(unittest.TestCase):
    """The queue step of each workflow, run with a merge queue run that has not completed."""
    SHA = lint_tests.QueueCheckedPush.SHA
    BEFORE = lint_tests.QueueCheckedPush.BEFORE
    MID = lint_tests.QueueCheckedPush.MID
    OTHER = lint_tests.QueueCheckedPush.OTHER
    QUEUE_STEP = lint_tests.QueueCheckedPush.QUEUE_STEP
    RELEASE_CHECK_QUEUE_STEP = lint_tests.QueueCheckedPush.RELEASE_CHECK_QUEUE_STEP
    results = lint_tests.QueueCheckedPush.results
    run_of = lint_tests.QueueCheckedPush.run_of
    gate = staticmethod(lint_tests.QueueCheckedPush.gate)
    github = staticmethod(lint_tests.QueueCheckedPush.github)
    READS_THE_EVENT = lint_tests.QueueCheckedPush.READS_THE_EVENT
    CHANGE_ONLY = lint_tests.QueueCheckedPush.CHANGE_ONLY
    # the job and the step of each workflow that run the chain
    STEPS = {"pr.yml": ("queue_run", QUEUE_STEP), "release-check.yml": ("plan", RELEASE_CHECK_QUEUE_STEP)}
    TIMEOUT = 30   # seconds a run of the step may take here: a step that has not ended by then fails its test
    # The jobs of a push whose every commit a merge queue run passed: queue_run, required and main-gate, and
    # cache_in_main, which judges nothing and starts on each push to main after lint or a skipped plan, as the push of
    # QueueCheckedPush.github is (test_lint.QueueCheckedPush, the test of a push the queue checked).
    CHECKED_PUSH_JOBS = {"queue_run", "required", "main-gate", "cache_in_main"}

    def step(self, workflow):
        job, name = self.STEPS[workflow]
        found = [s for s in load(self, workflow)["jobs"][job].get("steps") or [] if s.get("name") == name]
        self.assertEqual(len(found), 1, "steps named %r in the %s job of %s" % (name, job, workflow))
        return found[0]

    def run_step(self, workflow, data):
        """The workflow's queue step run as GitHub runs it (bash --noprofile --norc -eo pipefail, the step's env as
        written, GitHub's values for a push of SHA onto BEFORE), with a stand-in gh that answers from DATA (as
        FAKE_GH_API says) and a stand-in sleep, in a process group of its own; the test fails when the step has not
        ended in TIMEOUT seconds."""
        if not shutil.which("jq"):
            self.skipTest(NO_JQ)
        step = self.step(workflow)
        written = {k: str(v) for k, v in (step.get("env") or {}).items() if "${{" not in str(v)}
        with tempfile.TemporaryDirectory(prefix="oft-queue-run-wait-") as d:
            gh_json, sleeps, out = (os.path.join(d, n) for n in ("gh.json", "sleeps", "output"))
            with open(gh_json, "w") as f:
                json.dump(data, f)
            with open(os.path.join(d, "gh.py"), "w") as f:
                f.write(lint_tests.FAKE_GH_API % repr(gh_json))
            os.mkdir(os.path.join(d, "bin"))
            for name, text in (("gh", '#!/bin/sh\nexec %s %s "$@"\n' % (shlex.quote(sys.executable),
                                                                       shlex.quote(os.path.join(d, "gh.py")))),
                               ("sleep", '#!/bin/sh\necho "$1" >> %s\n' % shlex.quote(sleeps))):
                with open(os.path.join(d, "bin", name), "w") as f:
                    f.write(text)
                os.chmod(os.path.join(d, "bin", name), 0o755)
            env = dict(os.environ)
            env.update(written)
            env.update(PATH=os.path.join(d, "bin") + os.pathsep + os.environ["PATH"], GITHUB_OUTPUT=out,
                       GITHUB_STEP_SUMMARY=os.path.join(d, "summary"), GITHUB_REPOSITORY=REPOSITORY,
                       GITHUB_SHA=self.SHA, RUNNER_TEMP=d, BEFORE=self.BEFORE)
            p = subprocess.Popen(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", step["run"]], cwd=d,
                                 env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True, start_new_session=True)
            try:
                output, _ = p.communicate(timeout=self.TIMEOUT)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                output, _ = p.communicate()
                self.fail("%s's queue step did not end in %d s; the end of its output:\n%s"
                          % (workflow, self.TIMEOUT, "\n".join(output.splitlines()[-6:])))
            got = {}
            if os.path.exists(out):
                with open(out) as f:
                    got = dict(line.rstrip("\n").split("=", 1) for line in f if "=" in line)
            logged = []
            if os.path.exists(sleeps):
                with open(sleeps) as f:
                    logged = f.read().split()
            lists = 0
            if os.path.exists(gh_json + ".lists"):
                with open(gh_json + ".lists") as f:
                    lists = int(f.read())
            return Ran(p.returncode, output, got, logged, lists, written.get("QUEUE_EVERY"),
                       written.get("QUEUE_WAIT_READS"))

    def data(self, *answers, jobs=None, parents=None):
        """The stand-in gh's data: the answer of each list call in turn (the last again once they run out), the jobs of
        each run (main-gate passed in runs 11 and 12 unless JOBS), and each commit's parents (SHA made on BEFORE
        unless PARENTS)."""
        return {"answers": list(answers),
                "jobs": jobs if jobs is not None else {"11": self.gate("success"), "12": self.gate("success")},
                "parents": parents or {self.SHA: [self.BEFORE]}}

    def group_run(self, run_id=11, status="completed", conclusion="success", sha=None, base=None):
        """A merge queue run of SHA made on BEFORE (or of SHA on BASE)."""
        return self.run_of(run_id, "merge_group", sha, conclusion=conclusion, base=base, status=status)

    def assertRan(self, ran, checked, runs, sleeps, lists):
        """The step ended with 0, wrote CHECKED and RUNS, slept QUEUE_EVERY seconds SLEEPS times and listed runs LISTS
        times."""
        self.assertEqual((ran.rc, ran.outputs.get("checked"), ran.outputs.get("runs")), (0, checked, runs), ran.output)
        self.assertEqual(ran.sleeps, [ran.every] * sleeps, ran.output)
        self.assertEqual(ran.lists, lists, ran.output)

    def assertWaitedFor(self, ran, run_id, status, commit=None):
        """A line of the step's output names the run it waits for, its commit and its status."""
        commit = commit or self.SHA
        said = [line for line in ran.output.splitlines()
                if str(run_id) in line.split() and commit in line and status in line]
        self.assertTrue(said, ran.output)

    def push_jobs(self, checked):
        """The jobs of pr.yml's run of the push that do not end skipped, with queue_run's output CHECKED."""
        self.jobs = load(self, "pr.yml")["jobs"]
        return {n for n, r in self.results("push", checked=checked).items() if r != "skipped"}

    def every_push_job(self):
        """Every job of pr.yml but the ones a push never runs: CHANGE_ONLY, the jobs that run on a pull request and a
        merge queue group alone (rekey, release_window, corpus_rows, and unread_tables of the internal repository); and
        the gateway model's job (test_lint.GATEWAY_MODEL_JOB) and private_ids (tools/publish/README.md, "The
        private_ids job"), which run in a merge queue group alone."""
        return {n for n in load(self, "pr.yml")["jobs"]
                if n not in self.CHANGE_ONLY and n not in (lint_tests.GATEWAY_MODEL_JOB, "private_ids")}

    def captured(self, name):
        """GitHub's answer as captured (DATA/NAME); the subtest skips where dev/stream/ is not beside tools/."""
        if not os.path.isdir(DATA):
            self.skipTest(NO_DATA)
        with open(os.path.join(DATA, name), encoding="utf-8") as f:
            return json.load(f)

    def captured_run(self, name):
        """The one run of the captured list NAME, made the merge queue run of SHA on BEFORE: its head_sha, and the base
        at the end of its head_branch."""
        runs = self.captured(name)["workflow_runs"]
        self.assertEqual(len(runs), 1, name)
        run = runs[0]
        run.update(head_sha=self.SHA, head_branch=run["head_branch"][:run["head_branch"].rindex("-") + 1] + self.BEFORE)
        return run

    def test_a_push_whose_group_run_passed_is_matched_and_runs_nothing_again(self):
        """Row (1): the first list holds the run, completed with success, main-gate passed, made on the parent: matched,
        with no sleep, and the push runs no job but queue_run, required and main-gate (and cache_in_main:
        CHECKED_PUSH_JOBS)."""
        for workflow in self.STEPS:
            with self.subTest(workflow=workflow):
                ran = self.run_step(workflow, self.data([self.group_run()]))
                self.assertRan(ran, "true", "11", sleeps=0, lists=1)
                self.assertEqual(self.push_jobs(ran.outputs["checked"]), self.CHECKED_PUSH_JOBS)
            with self.subTest(workflow=workflow, answers="GitHub's, as captured"):
                run = self.captured_run("runs-completed.json")
                self.assertEqual((run["status"], run["conclusion"]), ("completed", "success"))
                jobs = {str(run["id"]): self.captured("run-45063856269-jobs.json")["jobs"]}
                ran = self.run_step(workflow, self.data([run], jobs=jobs))
                self.assertRan(ran, "true", str(run["id"]), sleeps=0, lists=1)

    def test_another_commit_with_the_same_tree_is_not_matched(self):
        """Row (2): the run's head is OTHER, another commit with the tree of SHA, made on SHA's parent, and passed.  The
        list asks by head_sha, and no tree is read: no match, and the push runs every job."""
        tree = "a" * 40
        other = dict(self.group_run(sha=self.OTHER), head_commit={"id": self.OTHER, "tree_id": tree})
        for workflow in self.STEPS:
            with self.subTest(workflow=workflow):
                data = dict(self.data([other]), trees={self.SHA: tree, self.OTHER: tree})
                ran = self.run_step(workflow, data)
                self.assertRan(ran, "false", "", sleeps=0, lists=1)
                self.assertEqual(self.push_jobs(ran.outputs["checked"]), self.every_push_job())

    def test_a_run_whose_main_gate_failed_or_was_cancelled_is_not_matched(self):
        """Row (3): a completed run that did not end with success (main-gate passed), or that did with main-gate failed,
        cancelled or skipped, is not matched, and nothing is waited for."""
        cases = [("the run ended %s" % c, [self.group_run(conclusion=c)], self.gate("success"))
                 for c in ("failure", "cancelled")]
        cases += [("its main-gate %s" % g, [self.group_run()], self.gate(g))
                  for g in ("failure", "cancelled", "skipped")]
        for workflow in self.STEPS:
            for name, runs, jobs in cases:
                with self.subTest(workflow=workflow, case=name):
                    ran = self.run_step(workflow, self.data(runs, jobs={"11": jobs}))
                    self.assertRan(ran, "false", "", sleeps=0, lists=1)

    def test_a_run_in_progress_is_waited_for_and_then_counts(self):
        """Row (4): the run is in_progress on the first two lists and completed with success on the third: the step
        sleeps QUEUE_EVERY seconds twice, says which run it waits for, and matches it; the push runs nothing again
        (CHECKED_PUSH_JOBS)."""
        for workflow in self.STEPS:
            with self.subTest(workflow=workflow):
                running = self.group_run(status="in_progress")
                ran = self.run_step(workflow, self.data([running], [running], [self.group_run()]))
                self.assertRan(ran, "true", "11", sleeps=2, lists=3)
                self.assertEqual(ran.every, "30")
                self.assertWaitedFor(ran, 11, "in_progress")
                self.assertEqual(self.push_jobs(ran.outputs["checked"]), self.CHECKED_PUSH_JOBS)
            with self.subTest(workflow=workflow, answers="GitHub's, as captured"):
                running = self.captured_run("runs-in-progress.json")
                self.assertEqual((running["status"], running["conclusion"]), ("in_progress", None))
                passed = dict(running, status="completed", conclusion="success")
                jobs = {str(running["id"]): self.captured("run-45063856269-jobs.json")["jobs"]}
                ran = self.run_step(workflow, self.data([running], [running], [passed], jobs=jobs))
                self.assertRan(ran, "true", str(running["id"]), sleeps=2, lists=3)
                self.assertWaitedFor(ran, running["id"], "in_progress")

    def test_every_status_short_of_completed_is_waited_for(self):
        """A run queued, waiting, requested or pending is waited for as one in_progress is."""
        for workflow in self.STEPS:
            for status in SHORT_OF_COMPLETED:
                with self.subTest(workflow=workflow, status=status):
                    still = self.group_run(status=status)
                    ran = self.run_step(workflow, self.data([still], [still], [self.group_run()]))
                    self.assertRan(ran, "true", "11", sleeps=2, lists=3)
                    self.assertWaitedFor(ran, 11, status)

    def test_a_run_still_running_at_the_bound_is_no_match(self):
        """Row (5): the run is in_progress on every list: after QUEUE_WAIT_READS lists again the step says which run
        was still running, and how, and the push is checked by its own change (every job runs)."""
        for workflow in self.STEPS:
            with self.subTest(workflow=workflow):
                ran = self.run_step(workflow, self.data([self.group_run(status="in_progress")]))
                bound = int(ran.bound)
                self.assertRan(ran, "false", "", sleeps=bound, lists=bound + 1)
                self.assertIn("merge queue run 11 of %s was still in_progress after %d reads: this push is checked by "
                              "its own change" % (self.SHA, bound + 1), ran.output.splitlines())
                self.assertEqual(self.push_jobs(ran.outputs["checked"]), self.every_push_job())

    def test_a_run_that_ends_failed_after_the_wait_is_not_matched(self):
        """A run in_progress that then ends with failure, or with success but main-gate failed: no match, and no more
        waiting."""
        for workflow in self.STEPS:
            for name, ended, jobs in (("the run failed", self.group_run(conclusion="failure"), self.gate("success")),
                                      ("its main-gate failed", self.group_run(), self.gate("failure"))):
                with self.subTest(workflow=workflow, case=name):
                    ran = self.run_step(workflow, self.data([self.group_run(status="in_progress")], [ended],
                                                            jobs={"11": jobs}))
                    self.assertRan(ran, "false", "", sleeps=1, lists=2)

    def test_a_failed_run_beside_a_running_one_is_waited_for(self):
        """Both kept: one completed and failed, one running.  The step waits for the running one, newer or older than
        the failed one, and matches it once it has passed."""
        for workflow in self.STEPS:
            for failed in ("the run", "its main-gate"):
                for newer in ("running", "failed"):
                    with self.subTest(workflow=workflow, failed=failed, newer=newer):
                        bad, good = (11, 12) if newer == "running" else (12, 11)
                        done = self.group_run(bad, conclusion="failure" if failed == "the run" else "success")
                        jobs = {str(bad): self.gate("failure" if failed == "its main-gate" else "success"),
                                str(good): self.gate("success")}
                        lists = [[self.group_run(good, status="in_progress"), done], [self.group_run(good), done]]
                        if newer == "failed":
                            lists = [list(reversed(answer)) for answer in lists]
                        ran = self.run_step(workflow, self.data(*lists, jobs=jobs))
                        self.assertRan(ran, "true", str(good), sleeps=1, lists=2)
                        self.assertWaitedFor(ran, good, "in_progress")

    def test_a_passed_run_beside_a_running_one_matches_at_once(self):
        """Both kept: one passed, one running, either newer: matched by the passed one on the first list, no sleep."""
        for workflow in self.STEPS:
            for newer in ("running", "passed"):
                with self.subTest(workflow=workflow, newer=newer):
                    answer = [self.group_run(12, status="in_progress"), self.group_run(11)]
                    ran = self.run_step(workflow, self.data(answer if newer == "running" else answer[::-1]))
                    self.assertRan(ran, "true", "11", sleeps=0, lists=1)

    def test_a_failed_read_while_waiting_is_no_answer(self):
        """While the step waits, a list call that fails, or a read of the jobs of a run that has completed that fails,
        is no answer for that read: the step waits on, and the read counts as one of QUEUE_WAIT_READS.  A list that
        fails before the step waits for anything is no answer either, as before the wait: no match."""
        running, passed = self.group_run(status="in_progress"), self.group_run()
        for workflow in self.STEPS:
            with self.subTest(workflow=workflow, failed="a list"):
                ran = self.run_step(workflow, self.data([running], None, [passed]))
                self.assertRan(ran, "true", "11", sleeps=2, lists=3)
            with self.subTest(workflow=workflow, failed="a read of the jobs"):
                ran = self.run_step(workflow, self.data([running], {"runs": [passed], "jobs": {}},
                                                        {"runs": [passed], "jobs": {"11": self.gate("success")}}))
                self.assertRan(ran, "true", "11", sleeps=2, lists=3)
            with self.subTest(workflow=workflow, failed="every list after the first"):
                ran = self.run_step(workflow, self.data([running], None))
                bound = int(ran.bound)
                self.assertRan(ran, "false", "", sleeps=bound, lists=bound + 1)
                self.assertIn("merge queue run 11 of %s was still in_progress after %d reads: this push is checked by "
                              "its own change" % (self.SHA, bound + 1), ran.output.splitlines())
            with self.subTest(workflow=workflow, failed="the first list"):
                ran = self.run_step(workflow, self.data(None, [running], [passed]))
                self.assertRan(ran, "false", "", sleeps=0, lists=1)

    def test_the_commits_of_a_push_share_one_count_of_lists(self):
        """A push of two commits, MID made on BEFORE and SHA on MID, whose merge queue runs are 11 and 12.  MID's run is
        in_progress on four lists and passed on the fifth, so SHA's run has the two lists again that are left of
        QUEUE_WAIT_READS: passed at once, or on the third list of it, it is matched; still running then, it is not."""
        parents = {self.SHA: [self.MID], self.MID: [self.BEFORE]}

        def mid(status="completed"):
            return self.group_run(11, status=status, sha=self.MID, base=self.BEFORE)

        def sha(status="completed"):
            return self.group_run(12, status=status, sha=self.SHA, base=self.MID)
        waiting = [[mid("in_progress"), sha("in_progress")]] * 4
        cases = [("SHA's run passed at once", waiting + [[mid(), sha()]], ("true", "11 12"), 4, 6),
                 ("SHA's run passed on its third list", waiting + [[mid(), sha("in_progress")]] * 3 + [[mid(), sha()]],
                  ("true", "11 12"), 6, 8),
                 ("SHA's run still running on its third list", waiting + [[mid(), sha("in_progress")]],
                  ("false", ""), 6, 8)]
        for workflow in self.STEPS:
            for name, answers, (checked, runs), sleeps, lists in cases:
                with self.subTest(workflow=workflow, case=name):
                    ran = self.run_step(workflow, self.data(*answers, parents=parents))
                    self.assertEqual(int(ran.bound), 6, "the cases count six lists again")
                    self.assertRan(ran, checked, runs, sleeps=sleeps, lists=lists)
                    self.assertWaitedFor(ran, 11, "in_progress", commit=self.MID)
                    if checked == "false":
                        self.assertIn("merge queue run 12 of %s was still in_progress after 3 reads: this push is "
                                      "checked by its own change" % self.SHA, ran.output.splitlines())

    def test_the_bound_fits_within_the_job_s_time_limit(self):
        """Row (6): QUEUE_WAIT_READS lists again, QUEUE_EVERY seconds apart, and the job's other time fit within the
        job's timeout-minutes.  The other time is 60 s for pr.yml's queue_run, whose 58 attempts in the last 60 push
        runs took at most 13 s, median 6 s, and 900 s for release-check.yml's plan job, whose 61 attempts took at most
        233 s on a pass, median 63 s, while attempt 1 of run 45052386162 ran 1,054 s and was cancelled at ubuntu-slim's
        15 minutes with no wait at all (both read 2026-11-22 over every attempt, /actions/runs/<id>/jobs?filter=all).
        So that plan job is not on ubuntu-slim, which GitHub ends at 15 minutes whatever timeout-minutes says."""
        other = {"pr.yml": 60, "release-check.yml": 900}
        for workflow, (job_name, _) in self.STEPS.items():
            with self.subTest(workflow=workflow):
                job = load(self, workflow)["jobs"][job_name]
                env = self.step(workflow).get("env") or {}
                for name in ("QUEUE_WAIT_READS", "QUEUE_EVERY"):
                    self.assertRegex(str(env.get(name, "")), r"^[0-9]+$", name)
                waited = int(env["QUEUE_WAIT_READS"]) * int(env["QUEUE_EVERY"])
                self.assertLessEqual(waited + other[workflow], int(job["timeout-minutes"]) * 60,
                                     "%s's %s job: %d s of waiting and %d s besides, in %s minutes"
                                     % (workflow, job_name, waited, other[workflow], job["timeout-minutes"]))
        self.assertNotEqual(load(self, "release-check.yml")["jobs"]["plan"].get("runs-on"), "ubuntu-slim",
                            "release-check.yml's plan job runs on ubuntu-slim, which GitHub ends at 15 minutes")

    def test_parse_plan_reads_the_queue_line_of_a_matched_push(self):
        """Row (7): the line release-check.yml's plan step prints when the queue step matched every commit (the one
        before the line that writes the output queue_runs), with QUEUE_RUNS '41422509857 41422509858' and a time before
        it as a job log holds it, gives parse_plan of the check-of-record tool those two runs (its QUEUE_LINE)."""
        if not os.path.isdir(STREAM_BIN):
            self.skipTest(NO_STREAM)
        steps = [s for s in load(self, "release-check.yml")["jobs"]["plan"]["steps"] if s.get("id") == "plan"]
        self.assertEqual(len(steps), 1, "steps of release-check.yml's plan job with the id plan")
        lines = steps[0]["run"].splitlines()
        writes = [i for i, line in enumerate(lines) if 'echo "queue_runs=$QUEUE_RUNS"' in line]
        self.assertEqual(len(writes), 1, "lines of the plan step that write the output queue_runs")
        line = lines[writes[0] - 1].strip()
        self.assertTrue(line.startswith("echo "), line)
        r = subprocess.run(["bash", "--noprofile", "--norc", "-euc", line], capture_output=True, text=True,
                           env=dict(os.environ, QUEUE_RUNS="41422509857 41422509858"), timeout=self.TIMEOUT)
        self.assertEqual((r.returncode, r.stderr), (0, ""), line)
        log = "".join("2026-11-22T20:58:41.%07dZ %s\n" % (i, printed)
                      for i, printed in enumerate(r.stdout.splitlines()))
        self.assertEqual(check_of_record().parse_plan(log)["queue_runs"], [41422509857, 41422509858], log)


if __name__ == "__main__":
    unittest.main()
