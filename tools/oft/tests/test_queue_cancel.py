"""The merge queue's cancels of the pr.yml runs of the groups the queue dropped (Dispatch issue INFRA-5358), the two
jobs of .github/workflows/dequeued.yml, run as GitHub runs them: cancel-started, on the workflow_run that GitHub
requests for a new merge queue group's pr.yml run, which force-cancels the runs of the older groups of its pull
request, and cancel, on a pull request's `dequeued`, which force-cancels the runs of the groups of a pull request that
left the queue for any reason but its merge.  pr.yml's concurrency comment and dequeued.yml's header say why.

Each step's script is read from its workflow and run as GitHub runs a step (bash --noprofile --norc -eo pipefail), with
the values GitHub gives it: the runner's GITHUB_* variables, and the step's own env:, each ${{ }} of which must be one
this file knows.  A stand-in gh plays GitHub for the calls the steps make, and logs every call:

- every call needs GH_TOKEN, the run's token;
- GET repos/<repo>/actions/workflows/pr.yml/runs?... answers the runs of RUNS (the repository's runs, newest first)
  that match its event and status filters, in pages of its per_page (GitHub's default 30), every page with --paginate
  and as one JSON array of pages with --slurp, the first page alone without --paginate;
- graphql answers the timeline answers a test gives (GitHub's shapes, as read on 2026-11-23 for pull request 3585:
  failed_checks, merge_conflict with no beforeCommit, merged), and only for QUERY over this repository and pull request;
- POST repos/<repo>/actions/runs/<id>/force-cancel succeeds unless the test refuses it;
- a test can refuse the first N reads of a kind (502); any other call is refused (exit 64).
A stand-in sleep takes no time.

Each test reads the workflows from PR_YML and DEQUEUED_YML when it starts, so that a control can point it at an edited
copy.  dequeued.yml is internal (no release carries it), so its tests skip where it is not beside tools/."""
import json
import os
import subprocess
import sys
import tempfile
import unittest

from oft import yamlio
from oft.tests.helpers import REPO
from oft.tests.test_facts_review_gate import evaluate

PR_YML = os.path.join(REPO, ".github", "workflows", "pr.yml")
DEQUEUED_YML = os.path.join(REPO, ".github", "workflows", "dequeued.yml")
JOB = "cancel-started"
REPOSITORY = "acme/proofs"
TOKEN = "t0ken"
RUN_ID = 45000000300
PR = 2700
TIP = "04cec161128c5a1cdada47ba40626f02b1fdbe38"
OLDER_TIP = "7f3b9c2d5e8a1b4c6d9e0f2a3b5c7d8e9f0a1b2c"
UNFINISHED = ("queued", "in_progress", "waiting", "requested", "pending")
# what GitHub fills in for each ${{ }} of a step's env: that these steps may name (a test may give its own value)
FILLED = {"${{ github.token }}": TOKEN, "${{ github.event.pull_request.number }}": str(PR),
          "${{ github.event.workflow_run.id }}": str(RUN_ID), "${{ github.event.workflow_run.run_attempt }}": "1",
          "${{ github.event.workflow_run.head_branch }}": "gh-readonly-queue/main/pr-%d-%s" % (PR, TIP),
          "${{ github.event.workflow_run.created_at }}": "2026-11-23T14:05:00.5Z"}
# The timeline query whose answer the stand-in gives, compared with its white space collapsed: the answer's shape is
# this query's, so any other query is refused.
QUERY = """query($owner: String!, $name: String!, $number: Int!) {
  repository(owner: $owner, name: $name) {
    pullRequest(number: $number) {
      timelineItems(last: 20, itemTypes: [ADDED_TO_MERGE_QUEUE_EVENT, REMOVED_FROM_MERGE_QUEUE_EVENT]) {
        nodes { __typename ... on RemovedFromMergeQueueEvent { createdAt reason beforeCommit { oid } } }
      }
    }
  }
}"""

FAKE_GH = r'''#!%s
import json, os, sys, urllib.parse
fake = os.environ["FAKE"]
repo, pr = os.environ["STAND_IN_REPOSITORY"], os.environ["STAND_IN_PR"]
args = sys.argv[1:]
with open(os.path.join(fake, "calls"), "a") as f:
    f.write(json.dumps(args) + "\n")
def stop(code, text):
    sys.stderr.write(text + "\n")
    sys.exit(code)
def load(name, default=None):
    path = os.path.join(fake, name)
    if not os.path.exists(path):
        return default
    with open(path) as f:
        return json.load(f)
def count(kind):
    path = os.path.join(fake, kind + ".n")
    n = int(open(path).read()) if os.path.exists(path) else 0
    with open(path, "w") as f:
        f.write(str(n + 1))
    return n
def refused(kind):
    if count(kind) < load("refuse-" + kind + ".json", 0):
        stop(1, "HTTP 502: Bad Gateway")
if os.environ.get("GH_TOKEN") != os.environ["STAND_IN_TOKEN"]:
    stop(4, "gh: To use GitHub CLI in a GitHub Actions workflow, set the GH_TOKEN environment variable.")
if args[:1] != ["api"]:
    stop(64, "the stand-in gh has no answer for %%r" %% (args,))
rest = args[1:]
if rest[:1] == ["graphql"]:
    fields, i = {}, 1
    while i < len(rest):
        if rest[i] in ("-F", "-f") and i + 1 < len(rest) and "=" in rest[i + 1]:
            k, v = rest[i + 1].split("=", 1)
            fields[k] = v
            i += 2
        else:
            stop(64, "the stand-in gh has no answer for %%r" %% (args,))
    owner, name = repo.split("/")
    if (" ".join(fields.pop("query", "").split()) != " ".join(os.environ["STAND_IN_QUERY"].split())
            or fields != {"owner": owner, "name": name, "number": pr}):
        stop(64, "the stand-in gh answers only the timeline query of %%s#%%s: %%r" %% (repo, pr, args))
    answers = load("timeline.json")
    given = answers[min(count("timeline"), len(answers) - 1)]
    if given is None:
        stop(1, "HTTP 502: Bad Gateway")
    print(json.dumps(given))
    sys.exit(0)
if rest[:3] == ["--silent", "--method", "POST"] and len(rest) == 4:
    parts = rest[3].split("/")
    if (len(parts) == 7 and parts[:3] == ["repos"] + repo.split("/") and parts[3:5] == ["actions", "runs"]
            and parts[5].isdigit() and parts[6] == "force-cancel"):
        if os.path.exists(os.path.join(fake, "refuse-cancel-" + parts[5])):
            stop(1, "HTTP 409: Cannot cancel a workflow run that is completed.")
        sys.exit(0)
    stop(64, "the stand-in gh has no answer for %%r" %% (args,))
paths = [a for a in rest if not a.startswith("-")]
flags = [a for a in rest if a.startswith("-")]
if len(paths) != 1 or not set(flags) <= {"--paginate", "--slurp"} or ("--slurp" in flags and "--paginate" not in flags):
    stop(64, "the stand-in gh has no answer for %%r" %% (args,))
url = urllib.parse.urlsplit(paths[0])
parts = url.path.split("/")
runs = load("runs.json", [])
if parts[:3] != ["repos"] + repo.split("/"):
    stop(64, "the stand-in gh has no answer for %%r" %% (args,))
if parts[3:] == ["actions", "workflows", "pr.yml", "runs"]:
    refused("list")
    query = urllib.parse.parse_qs(url.query)
    chosen = [r for r in runs
              if ("event" not in query or query["event"] == ["merge_group"])
              and ("status" not in query or query["status"] == [r["status"]])]
    size = min(int(query.get("per_page", ["30"])[0]), 100)
    pages = [{"total_count": len(chosen), "workflow_runs": chosen[i:i + size]}
             for i in range(0, max(len(chosen), 1), size)]
    print(json.dumps(pages if "--slurp" in flags else pages[0] if "--paginate" not in flags else pages[0]))
    sys.exit(0)
stop(64, "the stand-in gh has no answer for %%r" %% (args,))
''' % sys.executable
FAKE_SLEEP = '#!/usr/bin/env bash\necho "[\\"sleep\\", \\"$1\\"]" >> "$FAKE/calls"\n'


def branch(pr, tip=TIP):
    return "gh-readonly-queue/main/pr-%d-%s" % (pr, tip)


def run(run_id, pr, status, created, tip=TIP, head_branch=None, pad=0):
    """One run as GitHub's REST API gives it: the fields the steps read, and with PAD the repository objects every run
    of the list API carries, PAD bytes of them (a real run of this repository's list is about 14 KB of compact JSON:
    its repository, head_repository, actor, triggering_actor and head_commit)."""
    r = {"id": run_id, "head_branch": head_branch or branch(pr, tip), "head_sha": "%040x" % run_id,
         "status": status, "created_at": created, "event": "merge_group"}
    if pad:
        r["repository"] = r["head_repository"] = {"full_name": REPOSITORY, "description": "x" * (pad // 2)}
    return r


# Linux refuses a program an argument over 128 KiB (MAX_ARG_STRLEN)
ARG_MAX_ONE = 128 * 1024


def big_lists(newest, pr_run):
    """Two lists of one status (in_progress) past what one program argument can hold, each with an older run of PR
    last: one page over 128 KiB (12 runs of about 14 KB, one page of the steps' 100), and three pages each under
    128 KiB, over it together (230 runs of about 1.2 KB).  NEWEST is the newest runs' creation time, minute and
    second given by the run's index."""
    one_page = [run(45000001000 + i, 2701, "in_progress", newest % (i % 60), pad=14000) for i in range(12)]
    pages = [run(45000001000 + i, 2701, "in_progress", newest % (i % 60), pad=800) for i in range(230)]
    return (("one page over 128 KiB", one_page + [pr_run]),
            ("pages each under 128 KiB, over it together", pages + [pr_run]))


SELF = run(RUN_ID, PR, "in_progress", "2026-11-23T14:05:00.5Z")
# branches near this pull request's, which are no group of it
NEAR = ("x" + branch(PR), branch(PR) + "-old", branch(PR) + "/x", "refs/heads/" + branch(PR),
        "gh-readonly-queue/main/pr-%d" % PR, "pr-%d-%s" % (PR, TIP))


def timeline(*events):
    """The answer to QUERY: each event ("added",) or ("removed", createdAt, reason, beforeCommit oid or None), oldest
    first, as GitHub gives them."""
    nodes = []
    for e in events:
        if e[0] == "added":
            nodes.append({"__typename": "AddedToMergeQueueEvent"})
        else:
            nodes.append({"__typename": "RemovedFromMergeQueueEvent", "createdAt": e[1], "reason": e[2],
                          "beforeCommit": {"oid": e[3]} if e[3] else None})
    return {"data": {"repository": {"pullRequest": {"timelineItems": {"nodes": nodes}}}}}


class StandIns(unittest.TestCase):
    """A scratch directory per test, with the stand-ins first on PATH."""

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-queue-cancel-")
        self.dir = self._tmp.name
        self.fake = os.path.join(self.dir, "fake")
        self.bin = os.path.join(self.dir, "bin")
        self.runner_temp = os.path.join(self.dir, "runner-temp")   # RUNNER_TEMP, which GitHub gives every step
        for d in (self.fake, self.bin, self.runner_temp):
            os.mkdir(d)
        for name, text in (("gh", FAKE_GH), ("sleep", FAKE_SLEEP)):
            path = os.path.join(self.bin, name)
            with open(path, "w") as f:
                f.write(text)
            os.chmod(path, 0o755)

    def tearDown(self):
        self._tmp.cleanup()

    def put(self, name, value):
        with open(os.path.join(self.fake, name), "w") as f:
            json.dump(value, f)

    def runs(self, *runs):
        """GitHub's runs of the repository, newest first, as its lists give them."""
        self.put("runs.json", sorted(runs, key=lambda r: r["created_at"], reverse=True))

    def timeline_answers(self, *given):
        self.put("timeline.json", list(given))

    def refuse(self, kind, times):
        self.put("refuse-%s.json" % kind, times)

    def refuse_cancel(self, run_id):
        open(os.path.join(self.fake, "refuse-cancel-%d" % run_id), "w").close()

    def run_step(self, step, **fill):
        """Runs the step as GitHub does, with the runner's variables and the step's env: filled in, FILLED's value or
        FILL's (by the env name): (exit status, stdout and stderr)."""
        script = os.path.join(self.dir, "step.sh")
        with open(script, "w") as f:
            f.write(step["run"])
        env = {k: v for k, v in os.environ.items() if not k.startswith(("GITHUB_", "GH_", "RUNNER_"))}
        env.update(PATH=self.bin + os.pathsep + os.environ["PATH"], FAKE=self.fake, GITHUB_REPOSITORY=REPOSITORY,
                   STAND_IN_REPOSITORY=REPOSITORY, STAND_IN_PR=str(PR), STAND_IN_TOKEN=TOKEN, STAND_IN_QUERY=QUERY,
                   RUNNER_TEMP=self.runner_temp)
        for name, value in (step.get("env") or {}).items():
            self.assertIn(value, FILLED, "%s: %s is no value this test fills in" % (name, value))
            env[name] = fill.pop(name, FILLED[value])
        self.assertEqual(fill, {}, "the step's env: names none of these")
        r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", script], env=env, cwd=self.dir,
                           capture_output=True, text=True, timeout=120)
        return r.returncode, r.stdout + r.stderr

    def calls(self):
        path = os.path.join(self.fake, "calls")
        if not os.path.exists(path):
            return []
        with open(path) as f:
            return [json.loads(line) for line in f]

    def cancelled(self):
        """The run ids force-cancelled, in the order the step asked."""
        return [int(c[4].split("/")[5]) for c in self.calls() if c[:4] == ["api", "--silent", "--method", "POST"]]

    def reads(self, kind):
        """The reads of the timeline (graphql) or of the run lists made so far."""
        def is_kind(c):
            if c[:2] == ["api", "graphql"]:
                return kind == "timeline"
            return kind == "list" and c[:1] == ["api"] and "/actions/workflows/pr.yml/runs" in " ".join(c)
        return len([c for c in self.calls() if is_kind(c)])

    def sleeps(self):
        return [c[1] for c in self.calls() if c[0] == "sleep"]


def pr_jobs(test):
    if not os.path.exists(PR_YML):
        test.skipTest("no .github/workflows/pr.yml beside tools/oft")
    return yamlio.load_file(PR_YML)["jobs"]


def dequeued(test):
    if not os.path.exists(DEQUEUED_YML):
        test.skipTest("no .github/workflows/dequeued.yml beside tools/oft (it is internal: no release carries it)")
    return yamlio.load_file(DEQUEUED_YML)


def workflow_run_event(event="merge_group", path=".github/workflows/pr.yml"):
    """The github context of a workflow_run that GitHub requests for a run of PATH for EVENT."""
    return {"event_name": "workflow_run", "event": {"workflow_run": {"event": event, "path": path}}}


class NoPrJobMayCancel(unittest.TestCase):
    def test_no_job_of_pr_yml_may_cancel_a_run(self):
        """lint, check and made_from run the change's code, and every job of pr.yml runs the change's workflow text:
        none of them holds actions: write (Dispatch issue OSSV-909's R1), since the merge queue's cancels are
        dequeued.yml's, which GitHub runs from the default branch.  A job with no permissions of its own holds the
        workflow's, and a workflow with none the repository's default token, which no file shows; write-all holds
        actions: write too."""
        jobs = pr_jobs(self)
        workflow = yamlio.load_file(PR_YML).get("permissions")

        def writes_actions(permissions):
            if permissions is None:
                return True
            if isinstance(permissions, str):
                return permissions.strip() == "write-all"
            return permissions.get("actions") == "write"
        self.assertEqual([name for name, job in jobs.items()
                          if writes_actions(job["permissions"] if "permissions" in job else workflow)], [])


class CancelStartedShape(unittest.TestCase):
    """What dequeued.yml's cancel-started job holds and when GitHub starts it."""

    def setUp(self):
        self.wf = dequeued(self)
        self.job = self.wf["jobs"][JOB]

    def test_it_runs_on_the_workflow_run_of_pr_yml_s_runs(self):
        """workflow_run names the workflows it follows by their name: pr.yml's own, so a new name of pr.yml would
        leave this job never started.  `requested`: GitHub requests it when the run is made, not when it ends."""
        self.assertEqual(self.wf["on"]["workflow_run"],
                         {"workflows": [yamlio.load_file(PR_YML)["name"]], "types": ["requested"]})

    def test_it_runs_for_a_merge_queue_group_s_run_of_pr_yml_alone(self):
        """Not for a pull request's run or a push's, not for another workflow's run, and not on the other event."""
        for github, runs in ((workflow_run_event(), True), (workflow_run_event("pull_request"), False),
                             (workflow_run_event("push"), False),
                             (workflow_run_event(path=".github/workflows/other.yml"), False),
                             ({"event_name": "pull_request_target", "event": {}}, False)):
            with self.subTest(github=github):
                self.assertEqual(evaluate(self.job["if"], {}, github=github), runs)

    def test_it_checks_out_nothing_and_may_only_cancel(self):
        """It runs no action and no file of a checkout: its one step is its own text.  Its token reads and cancels
        runs, and nothing else (a job's permissions replace the workflow's)."""
        self.assertEqual(self.job["permissions"], {"actions": "write"})
        self.assertEqual([sorted(s) for s in self.job["steps"]], [["env", "name", "run"]])


class CancelStartedRun(StandIns):
    """cancel-started's step, run against a stand-in gh: which runs it force-cancels.  The event names the new run:
    RUN_ID, SELF's branch and SELF's creation time."""

    def setUp(self):
        super().setUp()
        steps = dequeued(self)["jobs"][JOB]["steps"]
        self.assertEqual(len(steps), 1)
        self.step = steps[0]

    def start(self, **fill):
        return self.run_step(self.step, **fill)

    def test_the_unfinished_older_groups_of_its_pull_request_are_force_cancelled(self):
        """Each run of a group of the same pull request created before the new run, in every status a run waits or
        runs in, oldest first by creation whatever the run ids say: creation is the order the queue built the groups
        in."""
        self.runs(SELF, *[run(45000000100 + i, PR, status, "2026-11-23T14:0%d:00Z" % (4 - i), OLDER_TIP)
                          for i, status in enumerate(UNFINISHED)])
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, [45000000104, 45000000103, 45000000102, 45000000101, 45000000100]),
                         out)
        self.assertIn("run 45000000100 (%s) is a group of pull request #%d created at 2026-11-23T14:04:00Z, before run "
                      "%d's 2026-11-23T14:05:00.5Z, and is queued" % (branch(PR, OLDER_TIP), PR, RUN_ID), out)

    def test_the_new_run_need_not_be_listed_yet(self):
        """The event names the new run and its creation time, so a list that does not hold it yet still shows which
        groups are older."""
        self.runs(run(45000000100, PR, "in_progress", "2026-11-23T14:00:00Z"))
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, [45000000100]), out)

    def test_a_newer_group_of_its_pull_request_is_never_cancelled(self):
        """A run created after the new one, in a later second or later in the same second, or at the same time, is not
        shown to be older: it may be the group that lands."""
        self.runs(SELF, run(45000000400, PR, "queued", "2026-11-23T14:06:00Z"),
                  run(45000000350, PR, "in_progress", "2026-11-23T14:05:00.8Z"),
                  run(45000000340, PR, "in_progress", "2026-11-23T14:05:00.5Z"))
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, []), out)
        self.assertIn("no merge queue run of pull request #%d created before run %d (2026-11-23T14:05:00.5Z) is still "
                      "going" % (PR, RUN_ID), out)

    def test_a_run_created_earlier_in_the_same_second_is_cancelled(self):
        """Times are compared with their fraction of a second."""
        self.runs(SELF, run(45000000200, PR, "in_progress", "2026-11-23T14:05:00.2Z"))
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, [45000000200]), out)

    def test_the_new_run_itself_is_never_cancelled(self):
        self.runs(SELF)
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, []), out)

    def test_a_completed_run_is_not_cancelled(self):
        self.runs(SELF, run(45000000100, PR, "completed", "2026-11-23T14:00:00Z"))
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, []), out)

    def test_the_groups_of_another_pull_request_are_never_cancelled(self):
        """Another pull request's groups, among them numbers that share digits with this one's, and branches near this
        pull request's that are no group of it."""
        self.runs(SELF, *[run(45000000100 + i, other, "in_progress", "2026-11-23T14:00:00Z")
                          for i, other in enumerate((2701, 27000, 270, 12700))],
                  *[run(45000000200 + i, PR, "in_progress", "2026-11-23T14:00:00Z", head_branch=near)
                    for i, near in enumerate(NEAR)])
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, []), out)

    def test_every_page_of_every_list_is_read(self):
        """An old run still going can sit behind many newer runs: each list is read whole."""
        self.runs(SELF, *[run(45000001000 + i, 2701, "in_progress", "2026-11-23T14:04:%02dZ" % (i % 60))
                          for i in range(230)], run(45000000100, PR, "in_progress", "2026-11-23T13:00:00Z"))
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, [45000000100]), out)

    def test_a_list_larger_than_one_program_argument_is_read(self):
        """A busy queue's list of one status is far past 128 KiB: on one page or over several, the older run of this
        pull request is still found and cancelled."""
        older = run(45000000100, PR, "in_progress", "2026-11-23T13:00:00Z")
        for name, runs in big_lists("2026-11-23T14:04:%02dZ", older):
            with self.subTest(name):
                self.tearDown()
                self.setUp()
                self.runs(SELF, *runs)
                self.assertGreater(len(json.dumps(runs)), ARG_MAX_ONE)
                rc, out = self.start()
                self.assertEqual((rc, self.cancelled()), (0, [45000000100]), out)

    def test_a_refused_read_is_tried_again_and_a_third_refusal_fails_the_run(self):
        """A refused read says nothing and is tried again; after three, the run fails by name and cancels nothing."""
        older = run(45000000100, PR, "in_progress", "2026-11-23T14:00:00Z")
        self.runs(SELF, older)
        self.refuse("list", 2)
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, [45000000100]), out)
        self.assertIn("::warning::GitHub refused try 2 of 3 to read repos/%s/actions/workflows/pr.yml/runs"
                      % REPOSITORY, out)
        self.tearDown()
        self.setUp()
        self.runs(SELF, older)
        self.refuse("list", 3)
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (1, []), out)
        self.assertIn("::error::GitHub refused all 3 tries to read", out)

    def test_a_later_attempt_cancels_nothing(self):
        """GitHub requests no workflow_run for a re-run; should one come, it reads and cancels nothing."""
        self.runs(SELF, run(45000000100, PR, "in_progress", "2026-11-23T14:00:00Z"))
        rc, out = self.start(RUN_ATTEMPT="2")
        self.assertEqual((rc, self.calls()), (0, []), out)

    def test_a_failed_force_cancel_warns_and_the_others_go_on(self):
        """The run may have completed between the list and the call: a warning, not a failed job."""
        self.runs(SELF, run(45000000100, PR, "in_progress", "2026-11-23T14:00:00Z"),
                  run(45000000150, PR, "queued", "2026-11-23T14:02:00Z"))
        self.refuse_cancel(45000000100)
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, [45000000100, 45000000150]), out)
        self.assertIn("::warning::the force-cancel of run 45000000100 failed", out)

    def test_a_branch_that_is_no_queue_branch_fails_and_cancels_nothing(self):
        self.runs(SELF, run(45000000100, PR, "in_progress", "2026-11-23T14:00:00Z"))
        rc, out = self.start(HEAD_BRANCH="main")
        self.assertEqual((rc, self.calls()), (1, []), out)
        self.assertIn("::error::run %d's branch 'main' is no merge queue branch" % RUN_ID, out)

    def test_a_creation_time_or_a_list_of_another_shape_fails_and_cancels_nothing(self):
        """The new run's creation time, from the event, and each listed run are read for their shape."""
        older = run(45000000100, PR, "in_progress", "2026-11-23T14:00:00Z")
        for name, runs, fill, said in (
                ("its creation time", [SELF, older], {"CREATED": "2026-11-23 14:05:00"},
                 "::error::run %d's created_at is '2026-11-23 14:05:00', no RFC 3339 UTC time" % RUN_ID),
                ("a listed run's time", [SELF, dict(older, created_at="yesterday")], {},
                 "::error::GitHub's list of pr.yml's in_progress merge queue runs is no list of runs"),
                ("a listed run's branch", [SELF, {k: v for k, v in older.items() if k != "head_branch"}], {},
                 "::error::GitHub's list of pr.yml's in_progress merge queue runs is no list of runs")):
            with self.subTest(name):
                self.tearDown()
                self.setUp()
                self.runs(*runs)
                rc, out = self.start(**fill)
                self.assertEqual((rc, self.cancelled()), (1, []), out)
                self.assertIn(said, out)


class DequeuedShape(unittest.TestCase):
    def test_main_s_copy_runs_on_two_events_and_holds_only_what_it_reads_and_cancels(self):
        """Both events run the default branch's copy of this file with its token: no job checks out or runs anything
        of a change.  The cancel job runs on `dequeued` alone, and holds the run lists and the cancel (actions: write)
        and the GraphQL read of the timeline in this private repository (contents: read and pull-requests: read, the
        pair index.yml's render-main reads the merge queue with), and nothing else; the workflow's own token holds
        nothing.  No concurrency group: a newer removal must not end an older one's cancels."""
        wf = dequeued(self)
        self.assertEqual(sorted(wf["on"]), ["pull_request_target", "workflow_run"])
        self.assertEqual(wf["on"]["pull_request_target"], {"types": ["dequeued"]})
        self.assertEqual(wf["permissions"], {})
        self.assertEqual(sorted(wf["jobs"]), ["cancel", JOB])
        job = wf["jobs"]["cancel"]
        for github, runs in (({"event_name": "pull_request_target", "event": {}}, True), (workflow_run_event(), False)):
            with self.subTest(event=github["event_name"]):
                self.assertEqual(evaluate(job["if"], {}, github=github), runs)
        self.assertEqual(job["permissions"], {"actions": "write", "contents": "read", "pull-requests": "read"})
        self.assertEqual([sorted(s) for s in job["steps"]], [["env", "name", "run"]])
        self.assertNotIn("concurrency", wf)
        for name, each in wf["jobs"].items():
            self.assertNotIn("concurrency", each, name)


class DequeuedRun(StandIns):
    """dequeued.yml's step, run against a stand-in gh: which runs it force-cancels."""

    REMOVED = "2026-11-23T13:28:24.5Z"

    def setUp(self):
        super().setUp()
        self.step = dequeued(self)["jobs"]["cancel"]["steps"][0]

    def start(self, **fill):
        return self.run_step(self.step, **fill)

    def removal(self, reason="failed_checks", before=OLDER_TIP, at=None):
        return timeline(("added",), ("removed", at or self.REMOVED, reason, before))

    def test_a_pull_request_number_that_is_no_number_fails_by_name(self):
        """The number goes into a GraphQL variable and a branch pattern: anything but digits stops the run first."""
        self.timeline_answers(self.removal())
        self.runs(run(45000000100, PR, "in_progress", "2026-11-23T13:00:00Z"))
        for number in ("", "27x", "2700 ", "-1"):
            with self.subTest(number=number):
                rc, out = self.start(PR_NUMBER=number)
                self.assertEqual((rc, self.calls()), (1, []), out)
                self.assertIn("::error::the event names no pull request number: '%s'" % number, out)

    def test_a_removal_time_that_is_no_rfc3339_time_fails_by_name(self):
        """Without the removal's own time no run can be shown to be made before it: nothing is listed or cancelled."""
        for at in ("2026-11-23 13:28:24", "yesterday"):
            with self.subTest(at=at):
                self.tearDown()
                self.setUp()
                self.timeline_answers(self.removal(at=at))
                self.runs(run(45000000100, PR, "in_progress", "2026-11-23T13:00:00Z"))
                rc, out = self.start()
                self.assertEqual((rc, self.cancelled(), self.reads("list")), (1, [], 0), out)
                self.assertIn("::error::the removal's createdAt is '%s', no RFC 3339 UTC time" % at, out)

    def test_a_listed_run_of_another_shape_fails_by_name(self):
        """Each listed run must give an id, a head_branch, a head_sha, a status and an RFC 3339 created_at."""
        older = run(45000000100, PR, "in_progress", "2026-11-23T13:00:00Z")
        for name, bad in (("no head_sha", {k: v for k, v in older.items() if k != "head_sha"}),
                          ("a created_at of another form", dict(older, created_at="2026-11-23 13:00:00")),
                          ("an id that is a string", dict(older, id="45000000100"))):
            with self.subTest(name):
                self.tearDown()
                self.setUp()
                self.timeline_answers(self.removal())
                self.runs(bad)
                rc, out = self.start()
                self.assertEqual((rc, self.cancelled()), (1, []), out)
                self.assertIn("::error::GitHub's list of pr.yml's in_progress merge queue runs is no list of runs", out)

    def test_a_removal_for_any_reason_but_the_merge_cancels_the_runs_of_the_groups_it_left(self):
        """The removed group's run (the removal's beforeCommit) and the older groups' runs of the same pull request
        that are still going, in every status a run waits or runs in, oldest first."""
        self.timeline_answers(self.removal())
        self.runs(*[run(45000000100 + i, PR, status, "2026-11-23T13:2%d:00Z" % (4 - i), OLDER_TIP)
                    for i, status in enumerate(UNFINISHED)])
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, [45000000104, 45000000103, 45000000102, 45000000101, 45000000100]),
                         out)
        self.assertIn("pull request #%d left the queue at %s for reason 'failed_checks', out of the group whose head "
                      "is %s" % (PR, self.REMOVED, OLDER_TIP), out)

    def test_a_merge_cancels_nothing(self):
        """The merged group's run tested the tree that landed, and a push's queue_run reads it."""
        self.timeline_answers(self.removal(reason="merged"))
        self.runs(run(45000000200, PR, "in_progress", "2026-11-23T13:10:00Z", OLDER_TIP))
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled(), self.reads("list")), (0, [], 0), out)
        self.assertIn("that removal is the merge itself", out)

    def test_a_run_made_after_the_removal_is_never_cancelled(self):
        """A run created after the removal, in a later second, later in its second or at its time, is a newer group:
        the pull request was added again.  One created earlier in the same second is cancelled."""
        self.timeline_answers(self.removal())
        self.runs(run(45000000400, PR, "queued", "2026-11-23T13:30:00Z"),
                  run(45000000300, PR, "queued", "2026-11-23T13:28:24.9Z"),
                  run(45000000250, PR, "queued", self.REMOVED),
                  run(45000000200, PR, "in_progress", "2026-11-23T13:28:24.1Z"))
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, [45000000200]), out)

    def test_completed_runs_and_other_pull_requests_runs_are_not_cancelled(self):
        self.timeline_answers(self.removal())
        self.runs(run(45000000200, PR, "completed", "2026-11-23T13:10:00Z", OLDER_TIP),
                  *[run(45000000100 + i, other, "in_progress", "2026-11-23T13:00:00Z")
                    for i, other in enumerate((2701, 27000, 270, 12700))],
                  *[run(45000000300 + i, PR, "in_progress", "2026-11-23T13:00:00Z", head_branch=near)
                    for i, near in enumerate(NEAR)])
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, []), out)

    def test_a_merge_conflict_that_names_no_group_still_cancels_the_older_group(self):
        """When the queue rebuilds a pull request's group and the rebuild conflicts, the removal names no beforeCommit,
        and the older group's run is still going: it is cancelled all the same."""
        self.timeline_answers(self.removal(reason="merge_conflict", before=None))
        self.runs(run(45000000100, PR, "in_progress", "2026-11-23T13:00:00Z"))
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, [45000000100]), out)
        self.assertIn("out of the group whose head is not named", out)

    def test_the_newest_of_several_removals_decides(self):
        """A pull request taken out, added again and taken out again: the newest removal names the cutoff and the
        reason, so a group built between the two removals is cancelled, and a newest removal that is the merge cancels
        nothing.  Two removals with no entry between them: the newer decides as well."""
        first = ("removed", "2026-11-23T12:03:34Z", "failed_checks", OLDER_TIP)
        between = run(45000000200, PR, "in_progress", "2026-11-23T12:40:00Z")
        newest = ("removed", self.REMOVED, "merge_conflict", None)
        for events in ((("added",), first, ("added",), newest), (("added",), first, newest)):
            with self.subTest(events=len(events)):
                self.tearDown()
                self.setUp()
                self.timeline_answers(timeline(*events))
                self.runs(between, run(45000000100, PR, "in_progress", "2026-11-23T12:00:00Z", OLDER_TIP))
                rc, out = self.start()
                self.assertEqual((rc, self.cancelled()), (0, [45000000100, 45000000200]), out)
                self.assertIn("for reason 'merge_conflict'", out)
        for events in ((("added",), first, ("added",), ("removed", self.REMOVED, "merged", TIP)),
                       (("added",), first, ("removed", self.REMOVED, "merged", TIP))):
            with self.subTest(events=len(events), newest="merged"):
                self.tearDown()
                self.setUp()
                self.timeline_answers(timeline(*events))
                self.runs(between)
                rc, out = self.start()
                self.assertEqual((rc, self.cancelled()), (0, []), out)

    def test_a_pull_request_added_again_after_its_removal_cancels_nothing(self):
        """A removal before the newest entry belongs to an earlier turn in the queue: the seven reads find no removal
        after it, so nothing is cancelled, and the run says so."""
        self.timeline_answers(timeline(("added",), ("removed", self.REMOVED, "failed_checks", OLDER_TIP),
                                       ("added",)))
        self.runs(run(45000000100, PR, "in_progress", "2026-11-23T13:00:00Z"))
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled(), self.reads("timeline"), self.reads("list"), self.sleeps()),
                         (0, [], 7, 0, ["10"] * 6), out)
        self.assertIn("::notice::no removal of pull request #%d after its newest queue entry" % PR, out)

    def test_the_timeline_is_read_again_until_it_holds_the_removal(self):
        self.timeline_answers(timeline(("added",)), timeline(("added",)), self.removal())
        self.runs(run(45000000100, PR, "in_progress", "2026-11-23T13:00:00Z"))
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled(), self.reads("timeline"), self.sleeps()),
                         (0, [45000000100], 3, ["10", "10"]), out)

    def test_a_refused_read_is_one_of_the_seven_and_seven_fail_the_run(self):
        """A refused read says nothing about the timeline and is read again; a run whose seven reads were all refused
        read no timeline at all, and fails by name."""
        self.timeline_answers(None, self.removal())
        self.runs(run(45000000100, PR, "in_progress", "2026-11-23T13:00:00Z"))
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled(), self.reads("timeline")), (0, [45000000100], 2), out)
        self.assertIn("::warning::GitHub refused read 1 of 7", out)
        self.tearDown()
        self.setUp()
        self.timeline_answers(None)
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled(), self.reads("timeline"), self.reads("list")), (1, [], 7, 0), out)
        self.assertIn("::error::GitHub refused all 7 reads of pull request #%d's timeline" % PR, out)

    def test_a_refused_list_is_tried_again_and_a_third_refusal_fails_the_run(self):
        older = run(45000000100, PR, "in_progress", "2026-11-23T13:00:00Z")
        self.timeline_answers(self.removal())
        self.runs(older)
        self.refuse("list", 2)
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, [45000000100]), out)
        self.tearDown()
        self.setUp()
        self.timeline_answers(self.removal())
        self.runs(older)
        self.refuse("list", 3)
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (1, []), out)
        self.assertIn("::error::GitHub refused all 3 tries to read", out)

    def test_every_page_of_every_list_is_read(self):
        self.timeline_answers(self.removal())
        self.runs(*[run(45000001000 + i, 2701, "in_progress", "2026-11-23T13:27:%02dZ" % (i % 60)) for i in range(230)],
                  run(45000000100, PR, "in_progress", "2026-11-23T12:00:00Z"))
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, [45000000100]), out)

    def test_a_list_larger_than_one_program_argument_is_read(self):
        """A busy queue's list of one status is far past 128 KiB: on one page or over several, the run of the group
        the pull request left is still found and cancelled."""
        left = run(45000000100, PR, "in_progress", "2026-11-23T12:00:00Z")
        for name, runs in big_lists("2026-11-23T13:27:%02dZ", left):
            with self.subTest(name):
                self.tearDown()
                self.setUp()
                self.timeline_answers(self.removal())
                self.runs(*runs)
                self.assertGreater(len(json.dumps(runs)), ARG_MAX_ONE)
                rc, out = self.start()
                self.assertEqual((rc, self.cancelled()), (0, [45000000100]), out)

    def test_a_failed_force_cancel_warns_and_the_others_go_on(self):
        self.timeline_answers(self.removal())
        self.runs(run(45000000100, PR, "in_progress", "2026-11-23T13:00:00Z"),
                  run(45000000200, PR, "queued", "2026-11-23T13:10:00Z"))
        self.refuse_cancel(45000000100)
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, [45000000100, 45000000200]), out)
        self.assertIn("::warning::the force-cancel of run 45000000100 failed", out)


if __name__ == "__main__":
    unittest.main()
