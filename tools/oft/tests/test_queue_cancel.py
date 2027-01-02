"""dequeued.yml's two steps, run as GitHub runs them (bash --noprofile --norc -eo pipefail) against a stand-in gh.

The stand-in answers the repository's run list, a queue branch's ref, the timeline query and force-cancel, and logs
every call; any other call fails the test.  Each test reads the workflow when it starts, so that a control can point
DEQUEUED_YML at an edited copy.  No release carries dequeued.yml, so its tests skip where it is missing."""
import json
import os
import subprocess
import sys
import tempfile
import unittest

from oft import yamlio
from oft.tests.helpers import REPO

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_NAMED = (
    "/.github",
    ".",
    "data",
)
CUT_SKIP_REASONS = (
    "no .github/workflows/dequeued.yml beside tools/oft (it is internal: no release carries it)",
)

PR_PATH, CI_PATH = ".github/workflows/pr.yml", ".github/workflows/ci.yml"
DEQUEUED_YML = os.path.join(REPO, ".github", "workflows", "dequeued.yml")
JOB = "cancel-started"
REPOSITORY = "acme/proofs"
TOKEN = "t0ken"
RUN_ID = 45000000300
PR = 2700
TIP = "04cec161128c5a1cdada47ba40626f02b1fdbe38"
OLDER_TIP = "7f3b9c2d5e8a1b4c6d9e0f2a3b5c7d8e9f0a1b2c"
# what GitHub fills in for each ${{ }} of a step's env: that these steps may name (a test may give its own value)
FILLED = {"${{ github.token }}": TOKEN, "${{ github.event.pull_request.number }}": str(PR),
          # the `dequeued` payload's reason: CI_FAILURE, a removal whose checks failed, unless a test gives another
          "${{ github.event.reason }}": "CI_FAILURE",
          "${{ github.event.workflow_run.id }}": str(RUN_ID),
          "${{ github.event.workflow_run.head_branch }}": "gh-readonly-queue/main/pr-%d-%s" % (PR, TIP),
          "${{ github.event.workflow_run.head_sha }}": "%040x" % RUN_ID,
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
def unknown():
    stop(64, "the stand-in gh has no answer for %%r" %% (args,))
def load(name, default=None):
    path = os.path.join(fake, name)
    if not os.path.exists(path):
        return default
    with open(path) as f:
        return json.load(f)
if os.environ.get("GH_TOKEN") != os.environ["STAND_IN_TOKEN"] or args[:1] != ["api"]:
    unknown()
rest = args[1:]
if rest[:1] == ["graphql"]:
    fields, i = {}, 1
    while i < len(rest):
        if rest[i] in ("-F", "-f") and i + 1 < len(rest) and "=" in rest[i + 1]:
            k, v = rest[i + 1].split("=", 1)
            fields[k] = v
            i += 2
        else:
            unknown()
    owner, name = repo.split("/")
    if (" ".join(fields.pop("query", "").split()) != " ".join(os.environ["STAND_IN_QUERY"].split())
            or fields != {"owner": owner, "name": name, "number": pr}):
        unknown()
    answers = load("timeline.json")
    with open(os.path.join(fake, "calls")) as f:
        asked = sum(json.loads(line)[:2] == ["api", "graphql"] for line in f)
    given = answers[min(asked, len(answers)) - 1]
    if given is None:
        stop(1, "HTTP 502: Bad Gateway")
    print(json.dumps(given))
    sys.exit(0)
if rest[:3] == ["--silent", "--method", "POST"] and len(rest) == 4:
    parts = rest[3].split("/")
    if (len(parts) == 7 and parts[:3] == ["repos"] + repo.split("/") and parts[3:5] == ["actions", "runs"]
            and parts[5].isdigit() and parts[6] == "force-cancel"):
        if int(parts[5]) in load("completed.json", []):
            stop(1, "HTTP 409: Cannot cancel a workflow run that is completed.")
        sys.exit(0)
    unknown()
paths = [a for a in rest if not a.startswith("-")]
flags = sorted(a for a in rest if a.startswith("-"))
if len(paths) != 1:
    unknown()
url = urllib.parse.urlsplit(paths[0])
parts = url.path.split("/")
if parts[:3] != ["repos"] + repo.split("/"):
    unknown()
if parts[3:6] == ["git", "ref", "heads"]:
    at = load("branches.json", {}).get("/".join(parts[6:]), 404)
    if at is None:
        stop(1, "error connecting to api.github.com")
    if isinstance(at, int):
        print(json.dumps({"message": "refused", "status": str(at)}))
        stop(1, "gh: refused (HTTP %%d)" %% at)
    print(json.dumps({"ref": "/".join(parts[4:]), "object": {"type": "commit", "sha": at}}))
    sys.exit(0)
if parts[3:] != ["actions", "runs"] or flags != ["--paginate", "--slurp"]:
    unknown()
query = dict(urllib.parse.parse_qsl(url.query))
if query.get("status") in load("refused-lists.json", []):
    stop(1, "HTTP 502: Bad Gateway")
chosen = [r for r in load("runs.json", []) if all(r[k] == query.get(k, r[k]) for k in ("event", "status"))]
# one more than the list holds, as GitHub's total_count can be
print(json.dumps([{"total_count": len(chosen) + 1, "workflow_runs": chosen}]))
''' % sys.executable
FAKE_SLEEP = '#!/usr/bin/env bash\necho "[\\"sleep\\", \\"$1\\"]" >> "$FAKE/calls"\n'


def branch(pr, tip=TIP):
    return "gh-readonly-queue/main/pr-%d-%s" % (pr, tip)


def run(run_id, pr, status, created, tip=TIP, head_branch=None, path=PR_PATH, head_sha=None):
    """One run as GitHub's REST API gives it: the fields the steps read."""
    return {"id": run_id, "path": path, "head_branch": head_branch or branch(pr, tip),
            "head_sha": head_sha or "%040x" % run_id, "status": status, "created_at": created, "event": "merge_group"}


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
        for d in (self.fake, self.bin):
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

    def branches(self, at):
        """Where GitHub's queue branches stand: AT gives a branch's commit, the HTTP status that refuses its read, or
        None for no answer.  GitHub answers 404 for any other branch: it deletes a group's when the group ends."""
        self.put("branches.json", at)

    def timeline_answers(self, *given):
        """GitHub's answers to the reads of the timeline in turn, None for a refusal; the last one answers each later
        read too."""
        self.put("timeline.json", list(given))

    def run_step(self, step, **fill):
        """Runs the step as GitHub does, with its env: filled in, FILLED's value or FILL's (by the env name): (exit
        status, stdout and stderr)."""
        script = os.path.join(self.dir, "step.sh")
        with open(script, "w") as f:
            f.write(step["run"])
        env = {k: v for k, v in os.environ.items() if not k.startswith(("GITHUB_", "GH_", "RUNNER_"))}
        env.update(PATH=self.bin + os.pathsep + os.environ["PATH"], FAKE=self.fake, GITHUB_REPOSITORY=REPOSITORY,
                   STAND_IN_REPOSITORY=REPOSITORY, STAND_IN_PR=str(PR), STAND_IN_TOKEN=TOKEN, STAND_IN_QUERY=QUERY)
        for name, value in (step.get("env") or {}).items():
            self.assertIn(value, FILLED, "%s: %s is no value this test fills in" % (name, value))
            env[name] = fill.pop(name, FILLED[value])
        self.assertEqual(fill, {}, "the step's env: names none of these")
        r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", script], env=env, cwd=self.dir,
                           capture_output=True, text=True, timeout=120)
        out = r.stdout + r.stderr
        self.assertNotIn("the stand-in gh has no answer for", out)   # the step takes it for a refusal and ends green
        return r.returncode, out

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
        """The reads of the timeline or of the run lists (list) made so far."""
        part = {"timeline": "graphql", "list": "/runs?"}[kind]
        return len([c for c in self.calls() if c[0] == "api" and part in " ".join(c)])

    def sleeps(self):
        return [c[1] for c in self.calls() if c[0] == "sleep"]

    def check_each_answer(self, prepare=lambda: None):
        """Two groups made before the event of START: the older one is dropped and its run has completed since the
        list, and the newer one has a run of each workflow.  The newer one loses its runs only where its branch is
        gone or has moved.  Where GitHub does not say, no run of either is cancelled; a list that GitHub refuses leaves
        its own runs alone.  Each miss is a warning and the job is green."""
        newer = branch(PR, OLDER_TIP)
        unsaid = "::warning::GitHub does not say where the branch %s stands" % newer
        every = [45000000090, 45000000100, 45000000101]
        for name, at, refused, want, warning in (
                ("dropped, its branch gone", 404, [], every, ""),
                ("dropped, its branch at another commit", TIP, [], every, ""),
                ("standing, its branch at its head", OLDER_TIP, [], [45000000090], ""),
                ("a 500", 500, [], [], unsaid),
                ("no answer", None, [], [], unsaid),
                ("dropped, the list of its ci.yml run refused", 404, ["queued"], [45000000090, 45000000100],
                 "::warning::GitHub did not give the list of queued merge queue runs")):
            with self.subTest(name):
                self.tearDown()
                self.setUp()
                prepare()
                self.branches({newer: at})
                self.put("refused-lists.json", refused)
                self.put("completed.json", [45000000090])
                self.runs(run(45000000090, PR, "in_progress", "2026-11-23T12:50:00Z", "9" * 40),
                          run(45000000100, PR, "in_progress", "2026-11-23T13:00:00Z", OLDER_TIP, head_sha=OLDER_TIP),
                          run(45000000101, PR, "queued", "2026-11-23T13:00:01Z", OLDER_TIP, path=CI_PATH,
                              head_sha=OLDER_TIP))
                rc, out = self.start()
                self.assertEqual((rc, self.cancelled()), (0, want), out)
                self.assertIn(warning, out)


def dequeued(test):
    if not os.path.exists(DEQUEUED_YML):
        test.skipTest("no .github/workflows/dequeued.yml beside tools/oft (it is internal: no release carries it)")
    return yamlio.load_file(DEQUEUED_YML)


class CancelStartedRun(StandIns):
    """cancel-started's step, run against a stand-in gh: which runs it force-cancels.  The event names the new run:
    RUN_ID, and SELF's branch, head commit and creation time.  SELF's branch is gone, as after its group's merge."""

    def setUp(self):
        super().setUp()
        steps = dequeued(self)["jobs"][JOB]["steps"]
        self.assertEqual(len(steps), 1)
        self.step = steps[0]

    def start(self):
        return self.run_step(self.step)

    def test_a_group_loses_its_runs_only_where_its_branch_is_gone_or_moved(self):
        self.check_each_answer()

    def test_the_run_of_its_own_group_that_started_first_is_never_cancelled(self):
        """A group has a run of each workflow, created in either order: the ci.yml run's event leaves the group's older
        pr.yml run, wherever the group's branch stands, and cancels the run of the group that it replaced."""
        self.runs(dict(SELF, path=CI_PATH),
                  run(45000000299, PR, "in_progress", "2026-11-23T14:05:00Z", head_sha=SELF["head_sha"]),
                  run(45000000100, PR, "in_progress", "2026-11-23T14:00:00Z", OLDER_TIP, head_sha=OLDER_TIP))
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, [45000000100]), out)

    def test_another_workflow_s_runs_are_not_cancelled_and_stop_no_cancel(self):
        """The older group's run of a third workflow goes on, and a run of one that has no branch fails nothing."""
        third = run(45000000102, PR, "in_progress", "2026-11-23T14:00:00Z", OLDER_TIP, path=".github/workflows/x.yml")
        self.runs(SELF, third, dict(third, id=45000000103, head_branch=None),
                  run(45000000100, PR, "in_progress", "2026-11-23T14:00:00Z", OLDER_TIP))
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
        self.assertIn("no run of another group of pull request #%d created before run %d (2026-11-23T14:05:00.5Z)"
                      % (PR, RUN_ID), out)

    def test_the_groups_of_another_pull_request_are_never_cancelled(self):
        """Another pull request's groups, among them numbers that share digits with this one's, and branches near this
        pull request's that are no group of it."""
        self.runs(SELF, *[run(45000000100 + i, other, "in_progress", "2026-11-23T14:00:00Z")
                          for i, other in enumerate((2701, 27000, 270, 12700))],
                  *[run(45000000200 + i, PR, "in_progress", "2026-11-23T14:00:00Z", head_branch=near)
                    for i, near in enumerate(NEAR)])
        rc, out = self.start()
        self.assertEqual((rc, self.cancelled()), (0, []), out)


class DequeuedRun(StandIns):
    """dequeued.yml's step, run against a stand-in gh: which runs it force-cancels."""

    REMOVED = "2026-11-23T13:28:24.5Z"

    def setUp(self):
        super().setUp()
        self.step = dequeued(self)["jobs"]["cancel"]["steps"][0]

    def start(self, **fill):
        return self.run_step(self.step, **fill)

    def removal(self, reason="failed_checks"):
        return timeline(("added",), ("removed", self.REMOVED, reason, OLDER_TIP))

    def test_a_group_loses_its_runs_only_where_its_branch_is_gone_or_moved(self):
        """The first read of the timeline is refused, and the second gives the removal."""
        self.check_each_answer(lambda: self.timeline_answers(None, self.removal()))

    def test_a_merge_cancels_nothing(self):
        """The merged group's run tested the tree that landed, and a push's queue_run reads it.  A payload whose reason
        is not MERGE, or that has none, still learns the merge from the timeline."""
        for reason in ("CI_FAILURE", ""):
            with self.subTest(reason=reason):
                self.tearDown()
                self.setUp()
                self.timeline_answers(self.removal(reason="merged"))
                self.runs(run(45000000200, PR, "in_progress", "2026-11-23T13:10:00Z", OLDER_TIP))
                rc, out = self.start(EVENT_REASON=reason)
                self.assertEqual((rc, self.cancelled(), self.reads("list"), self.reads("timeline")), (0, [], 0, 1),
                                 out)
                self.assertIn("that removal is the merge itself", out)

    def test_a_merge_payload_ends_with_no_read(self):
        """GitHub sends the reason MERGE for the merge itself: the step ends green with no call, whatever the timeline
        and the runs would say (here a removal for failed checks, and a run of a group it left)."""
        for timeline_reads in ((self.removal(),), (timeline(("added",)),), (None,)):
            with self.subTest(timeline=timeline_reads):
                self.tearDown()
                self.setUp()
                self.timeline_answers(*timeline_reads)
                self.runs(run(45000000100, PR, "in_progress", "2026-11-23T13:00:00Z"))
                rc, out = self.start(EVENT_REASON="MERGE")
                self.assertEqual((rc, self.calls()), (0, []), out)
                self.assertIn("pull request #%d left the queue for reason MERGE, the event says" % PR, out)

    def test_every_other_reason_reads_the_timeline(self):
        """Each reason GitHub sends but MERGE, ALREADY_MERGED and CI_TIMEOUT among them, a reason GitHub does not list
        (one it may add), a reason of another case and none: the timeline is read, and its removal decides."""
        for reason in ("CI_FAILURE", "MANUAL", "MERGE_CONFLICT", "CI_TIMEOUT", "ALREADY_MERGED", "QUEUE_CLEARED",
                       "ROLL_BACK", "BRANCH_PROTECTIONS", "GIT_TREE_INVALID", "INVALID_MERGE_COMMIT",
                       "UNKNOWN_REMOVAL_REASON", "MERGE_SUPERSEDED", "merge", "merged", ""):
            with self.subTest(reason=reason):
                self.tearDown()
                self.setUp()
                self.timeline_answers(self.removal())
                self.runs(run(45000000100, PR, "in_progress", "2026-11-23T13:00:00Z"))
                rc, out = self.start(EVENT_REASON=reason)
                self.assertEqual((rc, self.cancelled(), self.reads("timeline")), (0, [45000000100], 1), out)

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

    def test_a_pull_request_added_again_after_its_removal_cancels_nothing(self):
        """A removal before the newest entry belongs to an earlier turn in the queue: the seven reads find no removal
        after it.  Seven refused reads find none either.  Nothing is cancelled, and the run says so."""
        again = timeline(("added",), ("removed", self.REMOVED, "failed_checks", OLDER_TIP), ("added",))
        for name, answer in (("added again", again), ("every read refused", None)):
            with self.subTest(name):
                self.tearDown()
                self.setUp()
                self.timeline_answers(answer)
                self.runs(run(45000000100, PR, "in_progress", "2026-11-23T13:00:00Z"))
                rc, out = self.start()
                self.assertEqual((rc, self.cancelled(), self.reads("timeline"), self.reads("list"), self.sleeps()),
                                 (0, [], 7, 0, ["10"] * 6), out)
                self.assertIn("::warning::GitHub gave no removal of pull request #%d after its newest queue entry" % PR,
                              out)


if __name__ == "__main__":
    unittest.main()
