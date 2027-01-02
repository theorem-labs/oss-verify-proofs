"""workflow_steps/release_base.py, which says what a change to the public repository is judged against: the program,
over shallow git checkouts and GitHub's recorded answers, and the steps of pr.yml, public-ci.yml and release-check.yml
that run it."""
import contextlib
import http.server
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock
from urllib.parse import parse_qs, unquote, urlencode, urlsplit

import yaml

from oft import facts, layout
from oft.tests.helpers import REPO, add_findings, gh_evaluate, gh_render, gh_text, gh_value, git_repo, tree
from oft.tests.test_keys import (CX_UNIT, GIT, GIT_ENV, TOOLS, UNIT, PlanCase, commit, deferred_pin, git, runs,
                                 tree_digest)

RULE_FILE = "workflow_steps/release_base.py"
PIN_FILE = "tools/oft/migration-pin.yaml"
PROGRAM = Path(REPO, RULE_FILE)
FIXTURES = Path(__file__).parent / "fixtures"
PUBLIC = "theorem-labs/oss-verify-proofs"
INTERNAL = PUBLIC + "-internal"
TOKEN = "fixture-job-token"
TEST_DATA = (
    "/.github/workflows/public-ci.yml",
    "/.github/workflows/release-check.yml",
    "/workflow_steps/release_base.py",
    "stale_base.py",
)
TEST_FOLDERS = (
    "/.github/scripts/pr",
    "/workflow_steps/lps-pin",
    "fixtures/findings",
    "fixtures/release-base",
    "fixtures/tree",
)
TEST_SCANS = {"/tools/oft": {"except": {"/tools/oft/tests": "tests, which no step of the two workflows runs"}}}
TEST_NAMED = (".", "/", "/tools", "fixtures")
CUT_SKIP_REASONS = ("no .github/workflows/pr.yml beside tools/oft",)
NO_ACTION_SKIP_REASONS = ("jq is not installed",)
SPEC = importlib.util.spec_from_file_location("release_base", PROGRAM)
RULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(RULE)


def fixture(name):
    return json.loads((FIXTURES / "release-base" / (name + ".json")).read_text())


def recorded(first, pushed, number=74):
    """GitHub's answers for pull request NUMBER, with FIRST as its base and PUSHED as its head, and the three rules that
    limit a release's branch, which no recorded branch had."""
    data = fixture("pull-%d" % number)
    text = json.dumps(data).replace(data["pull"]["head"]["sha"], pushed).replace(data["pull"]["base"]["sha"], first)
    return dict(json.loads(text), pushed=pushed, rules=[{"type": name} for name in ("creation", "update", "deletion")])


class GitHub:
    """A loopback API that answers each question from DATA, or from the question's list in `sequences`, one answer a
    call and the last one from then on.  It refuses any other question, one about a review among them, and the test
    that asked it fails."""

    def __init__(self, data):
        self.data = data
        self.asked = []
        self.sequences = {}
        self.rejected = []

    def answer(self, question):
        self.asked.append(question)
        answers = self.sequences.get(question) or [(200, {}, self.data[question])]
        return answers[min(self.asked.count(question), len(answers)) - 1]

    def __enter__(self):
        api = self

        class Handler(http.server.BaseHTTPRequestHandler):
            def log_message(self, *_args):
                pass

            def reject(self):
                api.rejected.append((self.command, self.path))
                self.send_error(400, "question outside the fixture")

            def authorized(self):
                return self.headers.get("Authorization") == "Bearer " + TOKEN

            def do_GET(self):
                path = urlsplit(self.path)
                query = parse_qs(path.query)
                root = "/repos/" + PUBLIC + "/"
                branch = api.data["pull"]["head"]["ref"]
                if not self.authorized():
                    self.reject()
                elif path.path == root + "commits/" + api.data["pushed"] + "/pulls" \
                        and query == {"per_page": ["100"]}:
                    self.reply("associated_pulls")
                elif path.path == root + "activity" and query in (
                        {"ref": ["refs/heads/" + branch], "per_page": ["100"]},
                        {"ref": ["refs/heads/" + branch], "per_page": ["100"], "after": ["next"]}):
                    self.reply("activity_next" if "after" in query else "activity")
                elif unquote(path.path) == root + "rules/branches/" + branch and query == {"per_page": ["100"]}:
                    self.reply("rules")
                else:
                    self.reject()

            def do_POST(self):
                self.reject()

            def reply(self, question):
                code, headers, body = api.answer(question)
                payload = json.dumps(body).encode()
                self.send_response(code)
                for key, value in headers.items():
                    self.send_header(key, value.replace("API_URL", api.url))
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(payload)))
                self.end_headers()
                self.wfile.write(payload)

        self.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.url = "http://127.0.0.1:%d" % self.server.server_port
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)
        self.thread.start()
        return self

    def __exit__(self, *_args):
        self.server.shutdown()
        self.server.server_close()
        self.thread.join()
        if self.rejected:
            raise AssertionError("unexpected GitHub questions: %r" % self.rejected)

    @property
    def env(self):
        # a runner's own GITHUB_GRAPHQL_URL is GitHub's: with this one, a query meets the refusal of do_POST
        return {"GITHUB_API_URL": self.url, "GITHUB_GRAPHQL_URL": self.url + "/graphql", "GH_TOKEN": TOKEN,
                "NO_PROXY": "127.0.0.1", "no_proxy": "127.0.0.1"}


class History:
    """A repository of one file: main (`first`), a release's commits on it, the last of them `pushed` and the one below
    that `base`, and GitHub's merge of `pushed` into main, which is checked out."""

    def __init__(self, root):
        self.root = str(root)
        os.mkdir(self.root)
        self.git("init", "-q", "-b", "main")
        self.first = self.commit("H")

    def git(self, *args):
        return subprocess.run(GIT + ["-C", self.root, *args], env=GIT_ENV, text=True, capture_output=True,
                              check=True).stdout.strip()

    def commit(self, text):
        Path(self.root, "file").write_text(text)
        self.git("add", "-A")
        self.git("commit", "-qm", text)
        return self.git("rev-parse", "HEAD")

    def release(self, below=2, start=None):
        """The release's commits, BELOW of them under `pushed`, on START (main unless given)."""
        self.git("reset", "-q", "--hard", start or self.first)
        for i in range(below):
            self.commit("below-%d" % i)
        self.base = self.git("rev-parse", "HEAD")
        self.pushed = self.commit("P")
        self.git("reset", "-q", "--hard",
                 self.git("commit-tree", "HEAD^{tree}", "-p", self.first, "-p", self.pushed, "-m", "M"))
        return self

    def clone(self, root):
        """A clone one commit deep, as actions/checkout leaves one."""
        dest = str(Path(root, "head"))
        subprocess.run(GIT + ["clone", "-q", "--depth=1", "file://" + self.root, dest], env=GIT_ENV, check=True,
                       capture_output=True)
        return dest


class LostReads:
    """Programs for the front of a PATH, in `bin`.  The git there loses the first tries of three reads of GitHub, as
    many of each as the test names, as a dropped connection does: `H`, the fetch of the base H; `rule`, the program's
    text; and `P`, the fetch of the release's commit P.  No pause takes time, a step's own or the program's."""

    # one try for each status of a lost read: git's own, and those of `timeout` when SIGTERM and SIGKILL ended git
    EACH_WAY = 3
    FOR_GOOD = 99
    # the least seconds of one try before its SIGTERM: a fetch from GitHub that is slow and not lost must end within
    # them
    TRY = 20
    # python3 for the program: its arguments are the log, the program and the program's own
    NO_WAIT = ("import runpy, sys, time\n"
               "log = open(sys.argv[1], 'a', buffering=1)\n"
               "time.sleep = lambda seconds: log.write('pause %s\\n' % seconds)\n"
               "del sys.argv[:2]\n"
               "runpy.run_path(sys.argv[0], run_name='__main__')\n")
    # a lost read has written a part of its answer, which is no Python: a later try must not add to it
    GIT = """case " $* " in
*" fetch "*" %(h)s "*) what=H ;;
*" show "*":%(rule)s "*) what=rule ;;
*" fetch "*" %(p)s "*) what=P ;;
*) exec %(git)s "$@" ;;
esac
left=$(cat %(root)s/$what)
if [ "$left" -gt 0 ]; then
  echo $((left - 1)) > %(root)s/$what
  echo "lost $what ${LOST_READS_LIMIT:-none}" >> %(log)s
  echo "a part of ("
  echo "fatal: the connection was lost" >&2
  case $((left %% 3)) in 0) exit 128 ;; 2) exit 124 ;; *) exit 137 ;; esac
fi
echo "read $what ${LOST_READS_LIMIT:-none}" >> %(log)s
exec %(git)s "$@"
"""

    def __init__(self, case, h, p, **lost):
        tmp = tempfile.TemporaryDirectory(prefix="lost-reads-")
        case.addCleanup(tmp.cleanup)
        self.case, self.bin, self.log = case, os.path.join(tmp.name, "bin"), Path(tmp.name, "calls")
        os.mkdir(self.bin)
        self.log.touch()
        for what in ("H", "rule", "P"):
            Path(tmp.name, what).write_text("%d\n" % lost.get(what, 0))
        given = {name: shlex.quote(shutil.which(name)) for name in ("git", "python3", "timeout")}
        given.update(h=h, p=p, rule=RULE_FILE, root=shlex.quote(tmp.name), log=shlex.quote(str(self.log)),
                     no_wait=shlex.quote(self.NO_WAIT))
        for name, text in (
                ("git", self.GIT),
                ("timeout", '[ "$1" != -k ] || export LOST_READS_LIMIT="$2+$3"\nexec %(timeout)s "$@"\n'),
                ("sleep", 'echo "pause $1" >> %(log)s\n'),
                ("python3", 'case "${2-}" in */release_base.py) shift; '
                            'exec %(python3)s -I -c %(no_wait)s %(log)s "$@" ;; esac\nexec %(python3)s "$@"\n')):
            path = Path(self.bin, name)
            path.write_text("#!/bin/sh\n" + text % given)
            path.chmod(0o755)

    def path(self, rest):
        return self.bin + os.pathsep + rest

    def pause(self, seconds):
        with self.log.open("a") as f:
            f.write("pause %s\n" % seconds)

    def calls(self):
        """In order, ("lost" or "read", what, the seconds before SIGKILL as "<after SIGTERM>+<before it>", or "none")
        and ("pause", its seconds)."""
        return [tuple(line.split()) for line in self.log.read_text().splitlines()]

    def seconds(self, calls):
        """The most seconds that CALLS take: each try has a limit, of TRY seconds at least, and each pause is one."""
        self.case.assertNotIn("none", [call[-1] for call in calls])
        tries = [float(call[-1].partition("+")[2]) for call in calls if call[0] != "pause"]
        self.case.assertGreaterEqual(min(tries), self.TRY)
        return sum(float(s) for call in calls for s in call[-1].split("+"))

    def assert_tried_again(self, *reads):
        """Each of READS, in this order, was lost in each way, with a pause after each, and then came."""
        want = [call for what in reads for call in [("lost", what), ("pause",)] * self.EACH_WAY + [("read", what)]]
        calls = self.calls()[:len(want)]
        self.case.assertEqual([call[:-1] for call in calls], want)
        self.seconds(calls)

    def assert_given_up(self, what):
        """WHAT had 5 tries with a pause between two, which take 3 minutes at most, and no other read was lost."""
        calls = [call for call in self.calls() if call[0] != "read"]
        self.case.assertEqual([call[:-1] for call in calls], [("lost", what), ("pause",)] * 4 + [("lost", what)])
        self.case.assertLessEqual(self.seconds(calls), 180)


class ReleaseBase(unittest.TestCase):
    """The program: its four points, its answers, and what it asks GitHub."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="release-base-")
        self.addCleanup(tmp.cleanup)
        self.history = History(Path(tmp.name, "origin")).release()

    def run_rule(self, api, event="pull_request", history=None, first=None, lost=None):
        """(the program's exit, stdout, stderr) in a fresh clone of the merge, with no wait between two tries, and with
        LOST, a LostReads, in front of git."""
        history = history or self.history
        out, err = io.StringIO(), io.StringIO()
        env = dict(GIT_ENV, **api.env)
        if lost:
            env["PATH"] = lost.path(env["PATH"])
        with tempfile.TemporaryDirectory() as d:
            payload = Path(d, "event.json")
            payload.write_text(json.dumps({"pull_request": api.data["pull"]} if event == "pull_request" else {}))
            args = ["--repo", PUBLIC, "--git", history.clone(d), "--first", first or history.first, "--event", event,
                    "--payload", str(payload)]
            with mock.patch.dict(os.environ, env), \
                    mock.patch.object(RULE.time, "sleep", side_effect=lost and lost.pause), \
                    contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                code = RULE.main(args)
        return code, out.getvalue(), err.getvalue()

    def recorded(self, **more):
        return dict(recorded(self.history.first, self.history.pushed), **more)

    def assert_release(self, result):
        self.assertEqual(result, (0, "base=%s\npin=true\n" % self.history.base, ""))

    def assert_no_release(self, result):
        self.assertEqual(result, (0, "base=%s\npin=false\n" % self.history.first, ""))

    def assert_points(self, result, *points):
        """The program refused, with one error line for each of POINTS and no other output."""
        code, out, err = result
        self.assertEqual((code, out), (1, ""), err)
        self.assertEqual(re.findall(r"^::error::point (\d): ", err, re.M), [str(n) for n in points], err)
        self.assertEqual(len(err.splitlines()), len(points), err)

    def test_release_pull_request(self):
        with GitHub(self.recorded()) as api:
            self.assert_release(self.run_rule(api))
            self.assertEqual(api.asked, ["activity", "rules"])

    def test_release_push(self):
        """A merged release is judged against the commit below it, and no question is about its approval."""
        with GitHub(self.recorded()) as api:
            self.assert_release(self.run_rule(api, "push"))
            self.assertEqual(api.asked, ["associated_pulls", "activity", "rules"])

    def test_no_tools_change(self):
        """A release that changes no tools holds the pin commit alone below its own."""
        self.history.release(below=1)
        with GitHub(self.recorded()) as api:
            self.assert_release(self.run_rule(api))

    def test_the_lower_pull_request_of_a_release_in_two_merges(self):
        """It holds the pin's commit below its own, the tools', and it needs no approval either."""
        self.history.release(below=1)
        for event in ("pull_request", "push"):
            with self.subTest(event=event), \
                    GitHub(recorded(self.history.first, self.history.pushed, 78)) as api:
                self.assert_release(self.run_rule(api, event))

    def test_point_1_on_real_pull_requests(self):
        """The publisher's release branches, the tools branch of a release in two merges among them, and no other: an
        open fork's, a merged fork's, and a person's from a branch with a release's name."""
        pulls = {number: fixture("pull-%d" % number)["pull"] for number in (40, 50, 74, 77, 78)}
        pulls["event 79"] = fixture("event-79")["pull_request"]
        self.assertEqual({name: RULE.is_release(pull, pull["head"]["sha"]) for name, pull in pulls.items()},
                         {40: False, 50: False, 74: True, 77: False, 78: True, "event 79": True})

    def test_not_a_release(self):
        """Each condition of point 1 alone, over the shape of a release that passes with all of them.  A pull request
        asks GitHub nothing, and a push asks for the pull requests alone."""
        release = self.recorded()["pull"]
        head = release["head"]
        cases = {"a person's branch with a release's name": recorded(self.history.first, self.history.pushed, 50),
                 "a fork's": recorded(self.history.first, self.history.pushed, 40)}
        for name, change in (("another account with the App's login",
                              {"user": {"id": 1, "login": "theorem-publisher[bot]"}}),
                             ("another branch name", {"head": dict(head, ref="some-branch")}),
                             ("a release/ branch that names no version", {"head": dict(head, ref="release/x")}),
                             ("another repository", {"head": dict(head, repo={"full_name": "other/copy"})}),
                             ("another base", {"base": dict(release["base"], ref="other")}),
                             ("another head", {"head": dict(head, sha="d" * 40)}),
                             ("a deleted fork", {"head": dict(head, repo=None)})):
            pull = dict(release, **change)
            cases[name] = self.recorded(pull=pull, associated_pulls=[pull])
        for name, data in cases.items():
            for event, asked in (("pull_request", []), ("push", ["associated_pulls"])):
                with self.subTest(case=name, event=event), GitHub(data) as api:
                    self.assert_no_release(self.run_rule(api, event))
                    self.assertEqual(api.asked, asked)

    def test_an_open_fork_pull_request_asks_nothing(self):
        """GitHub lists no pull request for the head of an open fork's, so a question about it would have no answer."""
        with GitHub(recorded(self.history.first, self.history.pushed, 77)) as api:
            self.assertEqual(api.data["associated_pulls"], [])
            self.assert_no_release(self.run_rule(api))
            self.assertEqual(api.asked, [])

    def test_no_second_parent(self):
        """A push of a commit that is no merge."""
        self.history.git("reset", "-q", "--hard", self.history.pushed)
        with GitHub(self.recorded()) as api:
            self.assert_no_release(self.run_rule(api, "push"))
            self.assertEqual(api.asked, [])

    def test_the_newer_pull_request_for_the_same_commit_is_taken(self):
        """The API refuses a question about the older one's branch."""
        data = self.recorded()
        older = dict(data["pull"], number=73, head=dict(data["pull"]["head"], ref="release/v0"))
        for pulls in ([older, data["pull"]], [data["pull"], older]):
            with self.subTest(order=[pull["number"] for pull in pulls]), \
                    GitHub(dict(data, associated_pulls=pulls)) as api:
                self.assert_release(self.run_rule(api, "push"))

    def test_one_point_fails(self):
        """Each case fails its own point and no other."""
        for case, point in (("another account pushed", 2), ("no rule", 3), ("no rule for creation", 3),
                            ("no rule for update", 3), ("no rule for deletion", 3),
                            ("another base before the push", 4), ("directly on main", 4), ("three commits below", 4),
                            ("not on main", 4), ("a merge below P", 4)):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as d:
                h = History(Path(d, "origin"))
                start = h.commit("another main") if case == "not on main" else None
                h.release(below={"directly on main": 0, "a merge below P": 1, "three commits below": 3}.get(case, 2),
                          start=start)
                if case == "a merge below P":
                    merged = h.git("commit-tree", h.base + "^{tree}", "-p", h.base, "-p", h.first, "-m", "below P")
                    h.git("reset", "-q", "--hard", merged)
                    h.base, h.pushed = merged, h.commit("P")
                    h.git("reset", "-q", "--hard",
                          h.git("commit-tree", "HEAD^{tree}", "-p", h.first, "-p", h.pushed, "-m", "M"))
                data = recorded(h.first, h.pushed)
                if case == "another account pushed":
                    data["activity"].append({"activity_type": "push", "actor": {"id": 42}, "after": h.base})
                if case == "no rule":
                    data["rules"] = fixture("pull-79")["rules"]
                if case.startswith("no rule for "):
                    data["rules"] = [rule for rule in data["rules"] if rule["type"] != case.rsplit(" ", 1)[1]]
                moved = case == "another base before the push"
                with GitHub(data) as api:
                    self.assert_points(self.run_rule(api, "push" if moved else "pull_request", h,
                                                     first=h.base if moved else None), point)

    def test_every_failed_point_is_reported(self):
        data = self.recorded(rules=[])
        data["activity"][-1]["actor"]["id"] = 42
        with GitHub(data) as api:
            self.assert_points(self.run_rule(api, "push", first=self.history.base), 2, 3, 4)

    def test_no_answer(self):
        with GitHub(self.recorded()) as api:
            api.sequences["rules"] = [(503, {}, {"message": "unavailable"})]
            result = self.run_rule(api)
            self.assert_points(result, 3)
            self.assertIn("rules/branches", result[2])
            self.assertEqual(api.asked.count("rules"), 6)

    def test_a_lost_fetch_of_the_release_is_tried_again(self):
        lost = LostReads(self, self.history.first, self.history.pushed, P=LostReads.EACH_WAY)
        with GitHub(self.recorded()) as api:
            self.assert_release(self.run_rule(api, lost=lost))
        lost.assert_tried_again("P")

    def test_a_fetch_of_the_release_with_no_answer_fails_point_4(self):
        lost = LostReads(self, self.history.first, self.history.pushed, P=LostReads.FOR_GOOD)
        with GitHub(self.recorded()) as api:
            self.assert_points(self.run_rule(api, lost=lost), 4)
        lost.assert_given_up("P")

    def test_a_release_whose_commits_fail_point_4_is_fetched_once(self):
        self.history.release(below=0)
        lost = LostReads(self, self.history.first, self.history.pushed)
        with GitHub(self.recorded()) as api:
            self.assert_points(self.run_rule(api, lost=lost), 4)
        self.assertEqual([call[:-1] for call in lost.calls()], [("read", "P")])

    def test_late_answer(self):
        for question, event in (("associated_pulls", "push"), ("activity", "pull_request")):
            with self.subTest(question=question), GitHub(self.recorded()) as api:
                api.sequences[question] = [(200, {}, []), (200, {}, []), (200, {}, api.data[question])]
                self.assert_release(self.run_rule(api, event))
                self.assertEqual(api.asked.count(question), 3)

    def test_a_push_whose_pull_request_never_comes_fails(self):
        with GitHub(self.recorded(associated_pulls=[])) as api:
            self.assert_points(self.run_rule(api, "push"), 1)
            self.assertEqual(api.asked.count("associated_pulls"), 6)

    def test_who_deleted_the_branch_does_not_count(self):
        """A person or GitHub can delete the branch once the release merged."""
        data = self.recorded()
        data["activity"].insert(0, {"activity_type": "branch_deletion", "actor": {"id": 42}, "after": "0" * 40})
        with GitHub(data) as api:
            self.assert_release(self.run_rule(api, "push"))

    def test_activity_still_behind_fails(self):
        data = self.recorded(activity=[{"activity_type": "branch_creation", "actor": {"id": RULE.PUBLISHER},
                                        "after": self.history.base}])
        with GitHub(data) as api:
            result = self.run_rule(api)
            self.assert_points(result, 2)
            self.assertIn("activity", result[2])
            self.assertEqual(api.asked.count("activity"), 6)

    def test_all_pages_are_read(self):
        data = self.recorded(activity_next=[{"activity_type": "push", "actor": {"id": 42},
                                             "after": self.history.base}])
        with GitHub(data) as api:
            query = urlencode({"ref": "refs/heads/" + data["pull"]["head"]["ref"], "per_page": 100, "after": "next"})
            link = '<API_URL/repos/%s/activity?%s>; rel="next"' % (PUBLIC, query)
            api.sequences["activity"] = [(200, {"Link": link}, data["activity"])]
            self.assert_points(self.run_rule(api), 2)
            self.assertEqual(api.asked.count("activity_next"), 1)

    def test_refusal_and_rate_limit(self):
        """A refusal is an answer, so it is asked once; a rate limit is none, so it is asked again."""
        for status, headers, body, tries in ((404, {}, {}, 1), (403, {}, {"message": "Forbidden"}, 1),
                                             (429, {}, {}, 6), (403, {"X-RateLimit-Remaining": "0"}, {}, 6),
                                             (403, {"Retry-After": "60"}, {}, 6),
                                             (403, {}, {"message": "secondary rate limit"}, 6)):
            with self.subTest(status=status, headers=headers, body=body), GitHub(self.recorded()) as api:
                api.sequences["rules"] = [(status, headers, body)]
                self.assert_points(self.run_rule(api), 3)
                self.assertEqual(api.asked.count("rules"), tries)

    def test_a_refused_list_of_pull_requests_is_no_answer_that_the_push_is_no_release(self):
        for status in (403, 404):
            with self.subTest(status=status), GitHub(self.recorded()) as api:
                api.sequences["associated_pulls"] = [(status, {}, {"message": "refused"})]
                self.assert_points(self.run_rule(api, "push"), 1)


def bash(script, cwd, env):
    """SCRIPT as a runner runs a step's: (its exit, all it printed)."""
    r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", script], cwd=cwd, env=env,
                       capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


@runs()
@unittest.skipUnless(shutil.which("jq"), "jq is not installed")
class ReleaseBaseSteps(PlanCase, unittest.TestCase):
    """The steps of pr.yml, public-ci.yml and release-check.yml that run the program, and those that read its answers,
    each with the values its own `env` names."""

    CALL = 'if [ "$GITHUB_REPOSITORY" = %s ]; then eval "$RELEASE_BASE"; fi\n' % PUBLIC
    RECORD = "a VM run of every part at the merge commit"

    def merged(self, t, release=True, main_rule=True, own_rule=None):
        """Over t, a released tree: public main, a change on it and GitHub's merge of the two, which is checked out.  A
        release holds, below its own commit, a pin of the merge's tree and a change of the tools.  Any other change
        finds that pin on main.  MAIN_RULE says whether main holds the program, and OWN_RULE is the change's copy of it
        (this checkout's unless given): (main, the commit directly below the change's last, that last commit)."""
        rule = PROGRAM.read_text()
        if main_rule:
            t.write(RULE_FILE, rule)
        main = commit(t)

        def tools():
            t.write("tools/oft/check.py", "check, with a fix\n")

        def content():
            t.write("proofs/%s/plain_halts/Proof.v" % CX_UNIT, "(* another stand-in *)\n")
            t.write(RULE_FILE, own_rule or rule)

        tools()
        content()
        pinned = tree_digest(t, commit(t))
        git(t, "reset", "-q", "--hard", main)
        t.write(PIN_FILE, deferred_pin(pinned))
        below = commit(t)
        if release:
            tools()
            below = commit(t)
        else:
            main = below
            tools()
        content()
        last = commit(t)
        self.assertEqual(tree_digest(t, last), pinned)
        git(t, "reset", "-q", "--hard", git(t, "commit-tree", "HEAD^{tree}", "-p", main, "-p", last, "-m", "merge"))
        return main, below, last

    def workspace(self, t, d, job, main, below, api, event, repository, lost=None):
        """The workspace of JOB, a workflow's job, in d, with a clone of t one commit deep as `head`, under the
        filter of the job's first checkout: the environment of its steps.  The stand-in gh gives the answers that
        the compare loop reads for main and for the commit below a release, and the stand-in python answers `oft plan`
        alone, with a plan of one unit, and logs its arguments.  LOST, a LostReads, is in front of git."""
        git(t, "config", "uploadpack.allowFilter", "true")   # as GitHub does
        checkout = next(s for s in job["steps"] if s.get("uses", "").startswith("actions/checkout@")).get("with") or {}
        without = ["--filter=" + checkout["filter"]] if "filter" in checkout else []
        subprocess.run(GIT + ["clone", "-q", "--depth=1", *without, "file://" + t.root, os.path.join(d, "head")],
                       env=GIT_ENV, check=True, capture_output=True)
        plan = json.dumps({"all": False, "units": [CX_UNIT], "check_units": [], "parts": [], "jobs": []})
        repo = "repos/%s/" % repository
        for name, text in (
                ("python", 'case "$*" in "-m oft --root head plan "*) echo "$*" >&2; echo %s; exit 0 ;; esac\n'
                           'exec %s "$@"\n'
                 % (shlex.quote(plan), shlex.quote(sys.executable))),
                ("gh", 'case "$2" in\n%spulls/*) echo main ;;\n%scompare/%s...main) echo "identical %s" ;;\n'
                       '%scompare/%s...main) echo "behind %s" ;;\n%scommits/%s) echo %s ;;\n'
                       '*) echo "gh: no answer in this test to $*" >&2; exit 1 ;;\nesac\n'
                 % (repo, repo, main, main, repo, below, main, repo, below, git(t, "rev-parse", below + "^")))):
            path = Path(d, "bin", name)
            path.parent.mkdir(exist_ok=True)
            path.write_text("#!/bin/sh\n" + text)
            path.chmod(0o755)
        payload, tmp = Path(d, "event.json"), Path(d, "runner-temp")
        payload.write_text(json.dumps({"pull_request": api.data["pull"]} if event == "pull_request" else
                                      {"before": main}))
        tmp.mkdir()
        path = os.path.join(d, "bin") + os.pathsep + os.environ["PATH"]
        return self.child_env(PATH=lost.path(path) if lost else path, RUNNER_TEMP=str(tmp),
                              GITHUB_STEP_SUMMARY=str(tmp / "summary"), GITHUB_WORKSPACE=d, GITHUB_EVENT_NAME=event,
                              GITHUB_EVENT_PATH=str(payload), GITHUB_REPOSITORY=repository, KIND="release",
                              EVENT_BASE=main if event == "push" else "", **api.env)

    def step(self, doc, job, name, cwd, env, scope, edit=None, **more):
        """The step of DOC's JOB with the id or the name NAME, its text through EDIT, with the values of its `env` over
        SCOPE and MORE over them: (its exit, all it printed, its outputs)."""
        step = next(s for s in doc["jobs"][job]["steps"] if name in (s.get("id"), s.get("name")))
        given = {k: gh_text(gh_value(v, scope)) for k, v in (step.get("env") or {}).items()}
        output = Path(env["RUNNER_TEMP"], "output-%s-%s" % (job, name))
        env = {**env, "RELEASE_BASE": doc["env"]["RELEASE_BASE"], "GITHUB_OUTPUT": str(output), **given, **more}
        code, said = bash(edit(step["run"]) if edit else step["run"], cwd, env)
        text = output.read_text() if output.exists() else ""
        return code, said, dict(line.split("=", 1) for line in text.splitlines() if "=" in line)

    def pr_yml(self, t, commits, data, event="pull_request", repository=PUBLIC, edit=None, lost=None, **keys_env):
        """pr.yml's run of the merge t has checked out: its base step, then the step that reads the pin in the job plan
        and in the job keys.  (The base step's exit, all that was printed, the job plan's base and pin, the two steps'
        outputs, the questions asked)."""
        main, below, _last = commits
        doc = self.workflow_doc("pr.yml")
        with GitHub(data) as api, tempfile.TemporaryDirectory() as d:
            env = self.workspace(t, d, doc["jobs"]["plan"], main, below, api, event, repository, lost)
            github = {"token": TOKEN, "event": {"pull_request": dict(data["pull"], updated_at="2026-12-24T16:00:00Z")}}
            code, said, base = self.step(doc, "plan", "base", d, env, {"github": github}, edit)
            if code:
                return code, said, base, {}, {}, api.asked
            planned = {k: gh_text(gh_value(doc["jobs"]["plan"]["outputs"][k], {"steps": {"base": {"outputs": base}}}))
                       for k in ("base", "routed", "pin")}
            answers = []
            for job, scope, more in (("plan", {"steps": {"base": {"outputs": base}}}, {}),
                                     ("keys", {"github": github, "needs": {"plan": {"outputs": planned}}}, keys_env)):
                rc, printed, outputs = self.step(doc, job, "plan", d, env, scope, **more)
                said += printed
                self.assertEqual(rc, 0, said)
                answers.append(outputs)
            return code, said, planned, *answers, api.asked

    def public_ci_yml(self, t, commits, data, event="pull_request", lost=None, before=None):
        """The base step of public-ci.yml's run of the merge t has checked out, for an EVENT whose payload names BEFORE
        as the commit before it, main for a push: (its exit, all it printed, its outputs, the change's files that it
        gives lint, and those of them whose copy in the base the clone then holds)."""
        main, below, _last = commits
        doc = self.workflow_doc("public-ci.yml")
        with GitHub(data) as api, tempfile.TemporaryDirectory() as d:
            env = self.workspace(t, d, doc["jobs"]["lint"], main, below, api, event, PUBLIC, lost)
            fetches, path = Path(d, "fetches"), Path(d, "bin", "git")
            path.write_text('#!/bin/sh\ncase " $* " in *" fetch "*)\n  echo fetch\n'
                            '  for p in %s/head/.git/objects/pack/*.pack; do\n'
                            '    [ -e "${p%%.pack}.promisor" ] || echo "fetch with unmarked ${p##*/}"\n'
                            '  done ;;\nesac >> %s\nexec %s "$@"\n'
                            % tuple(map(shlex.quote, (d, str(fetches), shutil.which("git")))))
            path.chmod(0o755)
            github = {"token": TOKEN, "event_name": event, "event": {"before": main if event == "push" else before}}
            code, said, base = self.step(doc, "lint", "base", d, env, {"github": github})
            changed = held = None
            if code == 0:
                changed = Path(env["RUNNER_TEMP"], "changed.txt").read_text().splitlines()
                held = [rel for rel in changed if subprocess.run(
                    GIT + ["-C", os.path.join(d, "head"), "cat-file", "-e", "%s:%s" % (base["base"], rel)],
                    env=dict(GIT_ENV, GIT_NO_LAZY_FETCH="1"), capture_output=True).returncode == 0]
                checked_out = subprocess.run(GIT + ["-C", os.path.join(d, "base"), "rev-parse", "HEAD"], env=GIT_ENV,
                                             check=True, capture_output=True, text=True).stdout.strip()
                self.assertEqual(checked_out, base["base"])
                if not lost:
                    # git writes the files of an unmarked pack again after each such fetch
                    self.assertEqual(set(fetches.read_text().splitlines()), {"fetch"})
            return code, said, base, changed, held

    def public_ci_lint(self, t, commits, data):
        """The job lint of public-ci.yml's run of the merge t has checked out, each step in order up to the first that
        fails, with this oft as the base's: (the last step's exit, all they printed, the last one's outputs). The
        install of the wheels is left out, and GitHub says that the pull request has the label check."""
        main, below, _last = commits
        doc = self.workflow_doc("public-ci.yml")
        job = doc["jobs"]["lint"]
        with GitHub(data) as api, tempfile.TemporaryDirectory() as d:
            env = self.workspace(t, d, job, main, below, api, "pull_request", PUBLIC)
            wheels = os.path.dirname(os.path.dirname(yaml.__file__))
            Path(d, "bin", "python").write_text('#!/bin/sh\nPYTHONPATH="$PYTHONPATH:"%s exec %s "$@"\n' % (
                shlex.quote(wheels), shlex.quote(sys.executable)))
            Path(d, "bin", "gh").write_text("#!/bin/sh\necho true\n")
            pull = dict(data["pull"], author_association="NONE")
            scope = {"steps": {}, "github": {
                "token": TOKEN, "event_name": "pull_request", "repository": PUBLIC, "workspace": d,
                "head_ref": pull["head"]["ref"], "event": {"pull_request": pull}}}
            env |= {"KIND": gh_evaluate(doc["env"]["KIND"], scope),
                    **{k: gh_text(gh_render(v, scope)) for k, v in job["env"].items()}}
            printed = ""
            for name in (s.get("id") or s["name"] for s in job["steps"] if "run" in s and " pip " not in s["run"]):
                code, said, outputs = self.step(doc, "lint", name, d, env, scope)
                printed += "== %s\n%s" % (name, said)
                if code:
                    break
                scope["steps"][name] = {"outputs": outputs}
                if name == "base":
                    shutil.rmtree(os.path.join(d, "base", "tools"))
                    self.tools_at(os.path.join(d, "base", "tools"))
            return code, printed, outputs

    def release_check_yml(self, t, commits, data, lost=None):
        """release-check.yml's run of the push of the merge t has checked out: its base step, then its plan step.  (The
        base step's exit, all it printed, its outputs, the plan or None, the plan step's output, the questions
        asked)."""
        main, below, _last = commits
        doc = self.workflow_doc("release-check.yml")
        with GitHub(data) as api, tempfile.TemporaryDirectory() as d, tempfile.TemporaryDirectory() as plan_d:
            env = self.workspace(t, d, doc["jobs"]["plan"], main, below, api, "push", PUBLIC, lost)
            code, said, base = self.step(doc, "plan", "base", os.path.join(d, "head"), env,
                                         {"github": {"token": TOKEN}})
            if code:
                return code, said, base, None, "", api.asked
            step = next(s for s in doc["jobs"]["plan"]["steps"] if s.get("id") == "plan")
            given = {k: gh_text(gh_value(step["env"][k], {"steps": {"base": {"outputs": base}}}))
                     for k in ("EVENT_BASE", "RELEASE_PIN")}
            plan, output = self.release_check(t, plan_d, GITHUB_REPOSITORY=PUBLIC, **given)
            return code, said, base, plan, output, api.asked

    def assert_deferred(self, answers):
        self.assertEqual((answers.get("deferred"), answers.get("check_of_record")), ("true", self.RECORD), answers)

    def test_the_workflows_hold_one_text(self):
        text = self.workflow_doc("release-check.yml")["env"]["RELEASE_BASE"]
        self.assertIn(RULE_FILE, text)
        for name in ("public-ci.yml", "pr.yml"):
            with self.subTest(workflow=name):
                self.assertEqual(self.workflow_doc(name)["env"]["RELEASE_BASE"], text)

    def test_public_ci_takes_the_commit_below_a_release_as_its_base_and_else_main(self):
        """The base's tools judge the merge as a pull request and as a push, and lint hears of the files that differ
        from that base alone: the release's own, without the tools that the commit below it changed.  Of those, the
        step fetches the base's copy of the tools alone: that of each file of a release takes minutes.  A second push to
        a pull request names the pull request's own head before it, which is no base."""
        content = ["proofs/%s/plain_halts/Proof.v" % CX_UNIT]
        for release, number in ((True, 74), (False, 40)):
            with self.released_copy() as (t, _first):
                commits = main, below, last = self.merged(t, release=release)
                for event, before in (("pull_request", None), ("pull_request", last), ("push", None)):
                    with self.subTest(release=release, event=event, before=before):
                        code, said, base, changed, held = self.public_ci_yml(
                            t, commits, recorded(main, last, number), event, before=before)
                        self.assertEqual((code, base), (0, {"base": below if release else main}), said)
                        self.assertEqual(changed, content if release else content + ["tools/oft/check.py"], said)
                        self.assertEqual(held, [] if release else ["tools/oft/check.py"], said)

    def test_the_lint_job_of_public_ci_passes_a_release_and_a_contributor_s_proof_with_the_real_tools(self):
        """Nothing else runs the job before a release is public, so a word of it that oft no longer takes fails here."""
        proof = UNIT + "/plain_halts"
        for release, number in ((True, 74), (False, 40)):
            with self.subTest(release=release), tree() as t:
                [statement] = [s for h in facts.load(t.root).harnesses() for s in h.statements.values() if s.id == proof]
                t.write("proofs/%s/Proof.v" % proof, "(* stand-in *)\n")
                t.put_yaml("proofs/%s/proof.yaml" % proof, {
                    "schema": "oss-fuzz-theorems/proof/1", "proves": proof, "fingerprint": statement.fingerprint})
                t.write("tools/oft/check.py", "check\n")
                t.write(RULE_FILE, PROGRAM.read_text())
                self.assertEqual(t.generate(), 0, t.last_output)
                git_repo(t.root)
                main = below = commit(t)
                if release:
                    t.write("tools/oft/check.py", "check, with a fix\n")
                    below = commit(t)
                t.write("proofs/%s/Proof.v" % proof, "(* another stand-in *)\n")
                last = commit(t)
                git(t, "reset", "-q", "--hard",
                    git(t, "commit-tree", "HEAD^{tree}", "-p", main, "-p", last, "-m", "merge"))
                code, said, outputs = self.public_ci_lint(t, (main, below, last), recorded(main, last, number))
                self.assertEqual(code, 0, said)
                [leg] = json.loads(outputs["legs"])
                self.assertEqual(leg.get("units"), None if release else UNIT, said)
                if not release:
                    check = str(self.workflow_doc("public-ci.yml")["jobs"]["check"])
                    # check-units.sh works out the checker of each unit itself
                    self.assertEqual(set(re.findall(r"matrix\.job\.(\w+)", check)) ^ set(leg), {"checkers"})

    def test_the_lint_job_of_public_ci_refuses_a_change_to_a_finding_s_input_and_pin_in_each_layout(self):
        """What lint compares them with is the base's folder, which holds a part of the base alone."""
        old = "findings/zlib/checksum_fuzzer/stand-in-abort/input.bin", "findings/zlib/unpatched.yaml"
        for per_project, (found, pins) in ((False, old), (True, tuple(map(layout.moved, old)))):
            with self.subTest(per_project=per_project), tree() as t:
                add_findings(t)
                if per_project:
                    for rel in [rel for rel in t.files() if rel.startswith("findings/")]:
                        os.renames(t.path(rel), t.path(layout.moved(rel)))
                t.write("tools/oft/check.py", "check\n")
                t.write(RULE_FILE, PROGRAM.read_text())
                git_repo(t.root)
                main = commit(t)
                t.write(found, "another input\n")
                held = t.yaml(pins)
                held["harnesses"]["checksum_fuzzer"]["asan"]["sha256"] = "8" * 64
                t.put_yaml(pins, held)
                last = commit(t)
                git(t, "reset", "-q", "--hard",
                    git(t, "commit-tree", "HEAD^{tree}", "-p", main, "-p", last, "-m", "merge"))
                code, said, _outputs = self.public_ci_lint(t, (main, main, last), recorded(main, last, 40))
                self.assertEqual(code, 1, said)
                self.assertIn("paths %s: a finding's input.bin is never changed" % found, said)
                self.assertIn("paths %s: a finding's unpatched pins are never changed" % pins, said)

    def test_a_release_is_judged_against_the_commit_below_it_and_its_pin(self):
        """The merge as a pull request defers its proofs in the job keys, and as a push in release-check.yml, where
        pr.yml plans no part of a public push.  A push asks nothing about a review, and GitHub has none to give."""
        with self.released_copy() as (t, _first):
            commits = main, below, last = self.merged(t)
            data = recorded(main, last)
            asked_on_push = ["associated_pulls", "activity", "rules"]
            with self.subTest(workflow="pr.yml"):
                code, said, base, plan, keys, _asked = self.pr_yml(t, commits, data)
                self.assertEqual((code, base), (0, {"base": below, "routed": "true", "pin": "true"}), said)
                self.assertEqual(plan.get("deferred"), "true", said)
                self.assert_deferred(keys)
                self.assertIn(" --base %s\n" % below, said)
                code, said, base, plan, keys, asked = self.pr_yml(t, commits, data, "push")
                self.assertEqual((code, base, asked),
                                 (0, {"base": below, "routed": "true", "pin": "true"}, asked_on_push), said)
                self.assertEqual((keys["units"], keys["deferred"]), ("0", "false"), said)
            code, said, base, plan, output, asked = self.release_check_yml(t, commits, data)
            self.assertEqual((code, base, asked), (0, {"base": below, "pin": "true"}, asked_on_push), said)
            self.assertIsNone(plan, output)
            self.assertIn("deferred=true\n", output)
            self.assertIn("check_of_record=%s\n" % self.RECORD, output)

    def test_a_pin_on_public_main_counts_for_no_other_change(self):
        """A contributor's change whose very tree main's pin names: the pin is a past release's, and the change is
        checked."""
        with self.released_copy() as (t, _first):
            commits = main, _below, last = self.merged(t, release=False)
            data = recorded(main, last, 40)
            with self.subTest(workflow="pr.yml"):
                code, said, base, plan, keys, asked = self.pr_yml(t, commits, data)
                self.assertEqual((code, base, asked), (0, {"base": main, "routed": "true", "pin": "false"}, []), said)
                self.assertEqual((plan["deferred"], keys["deferred"], keys["units"]), ("false", "false", "1"), said)
            code, said, base, plan, output, asked = self.release_check_yml(t, commits, data)
            self.assertEqual((code, base, asked), (0, {"base": main, "pin": "false"}, ["associated_pulls"]), said)
            self.assertEqual((plan or {}).get("units"), [CX_UNIT], output)

    def test_the_internal_repository_is_judged_as_before(self):
        """There main's pin counts for the tree it names, and a merge with a release's shape is judged against main.
        Neither asks GitHub anything."""
        with self.released_copy() as (t, _first):
            commits = main, _below, last = self.merged(t, release=False)
            code, said, base, _plan, keys, asked = self.pr_yml(t, commits, recorded(main, last), repository=INTERNAL)
            self.assertEqual((code, base["base"], asked), (0, main, []), said)
            self.assert_deferred(keys)
        with self.released_copy() as (t, _first):
            commits = main, _below, last = self.merged(t)
            code, said, base, _plan, keys, asked = self.pr_yml(t, commits, recorded(main, last), repository=INTERNAL)
            self.assertEqual((code, base["base"], keys["deferred"], asked), (0, main, "false", []), said)

    def test_the_rule_comes_from_h(self):
        """A change that names its own author as the publisher.  Main's copy decides where main holds one, and the run's
        own copy where it holds none, as in the release that brings the program."""
        own = PROGRAM.read_text().replace("PUBLISHER = %d\n" % RULE.PUBLISHER, "PUBLISHER = 1\n")
        self.assertIn("PUBLISHER = 1\n", own)
        for main_rule in (True, False):
            with self.released_copy() as (t, _first):
                commits = main, below, last = self.merged(t, main_rule=main_rule, own_rule=own)
                data = json.loads(json.dumps(recorded(main, last)).replace(str(RULE.PUBLISHER), "1"))
                for name, run in (("pr.yml", self.pr_yml), ("release-check.yml", self.release_check_yml)):
                    with self.subTest(workflow=name, main_holds_the_program=main_rule):
                        code, said, base, *_rest = run(t, commits, data)
                        self.assertEqual((code, base["base"], base["pin"]), (0, main, "false") if main_rule else
                                         (0, below, "true"), said)

    def test_a_release_that_fails_a_point_stops_the_step(self):
        with self.released_copy() as (t, _first):
            commits = main, _below, last = self.merged(t)
            data = dict(recorded(main, last), rules=[])
            for name, run in (("pr.yml", self.pr_yml), ("public-ci.yml", self.public_ci_yml),
                              ("release-check.yml", self.release_check_yml)):
                with self.subTest(workflow=name):
                    code, said, base, *_rest = run(t, commits, data)
                    self.assertEqual((code, base.get("base")), (1, None), said)
                    self.assertIn("::error::point 3: ", said)

    def test_a_lost_read_is_tried_again(self):
        """Each read that git makes of GitHub, lost in each way: a release is still judged against the commit below it
        and its pin, and any other change against main and no pin."""
        for release, number, reads in ((True, 74, ("H", "rule", "P")), (False, 40, ("H", "rule"))):
            with self.released_copy() as (t, _first):
                commits = main, below, last = self.merged(t, release=release)
                data = recorded(main, last, number)
                for name, run, options in (("pr.yml", self.pr_yml, {}),
                                           ("pr.yml push", self.pr_yml, {"event": "push"}),
                                           ("release-check.yml", self.release_check_yml, {})):
                    with self.subTest(workflow=name, release=release):
                        lost = LostReads(self, main, last, **dict.fromkeys(reads, LostReads.EACH_WAY))
                        code, said, base, *_rest = run(t, commits, data, lost=lost, **options)
                        self.assertEqual((code, base.get("base"), base.get("pin")),
                                         (0, below, "true") if release else (0, main, "false"), said)
                        lost.assert_tried_again(*reads)

    def test_a_read_with_no_answer_stops_the_step(self):
        with self.released_copy() as (t, _first):
            commits = main, _below, last = self.merged(t)
            for what, why in (("H", "::error::the release rule: the base %s cannot be fetched" % main),
                              ("rule", "::error::the release rule: %s cannot be read at %s" % (RULE_FILE, main)),
                              ("P", "::error::point 4: ")):
                for name, run in (("pr.yml", self.pr_yml), ("release-check.yml", self.release_check_yml)):
                    with self.subTest(workflow=name, read=what):
                        lost = LostReads(self, main, last, **{what: LostReads.FOR_GOOD})
                        code, said, base, *_rest = run(t, commits, recorded(main, last), lost=lost)
                        self.assertEqual((code, base.get("base")), (1, None), said)
                        self.assertIn(why, said)
                        lost.assert_given_up(what)

    def test_a_program_that_neither_tree_holds_is_refused_at_once(self):
        with tempfile.TemporaryDirectory() as d:
            history = History(Path(d, "origin")).release()
            lost = LostReads(self, history.first, history.pushed)
            code, said = bash(self.workflow_doc("release-check.yml")["env"]["RELEASE_BASE"], history.clone(d), dict(
                GIT_ENV, PATH=lost.path(GIT_ENV["PATH"]), RUNNER_TEMP=d, TREE=".", base=history.first))
        self.assertEqual(code, 1, said)
        self.assertIn("::error::the release rule: %s cannot be read at HEAD" % RULE_FILE, said)
        self.assertNotIn("pause", [call[0] for call in lost.calls()])

    def test_control_without_the_rule_a_release_is_judged_against_main(self):
        with self.released_copy() as (t, _first):
            commits = main, _below, last = self.merged(t)

            def without(text):
                self.assertEqual(text.count(self.CALL), 1)
                return text.replace(self.CALL, "")
            code, said, base, _plan, keys, _asked = self.pr_yml(t, commits, recorded(main, last), edit=without)
            self.assertEqual((code, base["base"], keys["deferred"]), (0, main, "false"), said)

    def test_control_without_release_pin_the_keys_job_plans_the_proofs(self):
        with self.released_copy() as (t, _first):
            commits = main, _below, last = self.merged(t)
            code, said, _base, plan, keys, _asked = self.pr_yml(t, commits, recorded(main, last), RELEASE_PIN="")
            self.assertEqual((code, plan["deferred"], keys["deferred"], keys["units"]), (0, "true", "false", "1"), said)

    def test_control_the_compare_loop_refuses_the_commit_below_a_release(self):
        """That commit is not on main, so the rule runs after the loop."""
        loop = 'commit="$base" ref="$BASE_REF"\n'
        with self.released_copy() as (t, _first):
            commits = main, _below, last = self.merged(t)

            def before_the_loop(text):
                self.assertEqual((text.count(self.CALL), text.count(loop)), (1, 1))
                return text.replace(self.CALL, "").replace(loop, self.CALL + loop)
            code, said, *_rest = self.pr_yml(t, commits, recorded(main, last), edit=before_the_loop)
            self.assertEqual(code, 1, said)
            self.assertIn("is not the merge commit of the pull request below", said)

    def test_control_stale_base_refuses_the_commit_below_a_release(self):
        """stale_base.py reads main from the merge commit itself, and cannot tell with the commit below in its place."""
        with self.released_copy() as (t, _first), tempfile.TemporaryDirectory() as d:
            main, below, last = self.merged(t)
            gh = Path(d, "gh")
            gh.write_text("#!/bin/sh\ncase \"$2\" in\nrepos/%s/git/ref/heads/main) echo '%s' ;;\n"
                          "repos/%s/compare/%s...%s*) echo '%s' ;;\n*) exit 1 ;;\nesac\n"
                          % (PUBLIC, json.dumps({"object": {"sha": main}}), PUBLIC, below, main,
                             json.dumps({"status": "behind"})))
            gh.chmod(0o755)
            env = self.child_env(PATH=d + os.pathsep + os.environ["PATH"], PYTHONPATH=TOOLS,
                                 GITHUB_STEP_SUMMARY=os.path.join(d, "summary"))
            for parent, code in ((main, 0), (below, 2)):
                with self.subTest(first_parent="main" if parent == main else "the commit below"):
                    git(t, "reset", "-q", "--hard",
                        git(t, "commit-tree", last + "^{tree}", "-p", parent, "-p", last, "-m", "merge"))
                    r = subprocess.run([sys.executable, "-m", "oft.tests.stale_base", "--repo", PUBLIC, "--base-ref",
                                        "main", "--root", t.root], env=env, capture_output=True, text=True)
                    self.assertEqual(r.returncode, code, r.stdout + r.stderr)


if __name__ == "__main__":
    unittest.main()
