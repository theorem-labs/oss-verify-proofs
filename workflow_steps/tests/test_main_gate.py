"""main_gate.py over each end of a job and each text of an output that it reads, and its reads of the label and of the
base against a server of the test, which stands for GitHub's API.  The base's stale_base.py is this tree's own, over a
real git repository, with a gh that asks that server."""
import contextlib
import functools
import http.server
import importlib.util
import io
import json
import os
import subprocess
import sys
import tempfile
import threading
import unittest
import unittest.mock

TEST_DATA = ("../main_gate.py", "/tools/oft/__init__.py", "/tools/oft/layout.py", "/tools/oft/tests/__init__.py",
             "/tools/oft/tests/stale_base.py", "/tools/oft/tests/tmpdir.py")

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
MODULE = os.path.join(os.path.dirname(HERE), "main_gate.py")
REPOSITORY = "acme/proofs"
PULL = "/repos/acme/proofs/pulls/7"
JOBS = "/repos/acme/proofs/actions/runs/42/attempts/2/jobs"
TIP = "/repos/acme/proofs/git/ref/heads/main"
GH = """#!%s -I
import os, sys, urllib.request
sys.stdout.buffer.write(urllib.request.urlopen(os.environ["GITHUB_API_URL"] + "/" + sys.argv[2]).read())
""" % sys.executable

# Each event: the jobs that it runs, each with its outputs that count and the texts of each that pass, and the jobs that
# it does not run.
BOTH, HEAD = '["head","second"]', '["head"]'
TREES = {"head": ("true",), "second": ("true", "not-due")}
EACH = {"container-cases": {"side": ("true",), "alone": ("true",)}, "build-files": {}}
RATCHET = ("ratchet", "ratchet-group")
EVENTS = {
    "merge_group": ({"merge-group": {"tested": ("true",), "passed": ("true",)}, **EACH},
                    ("build", "build-main", "second", "reads", *RATCHET)),
    "pull_request": ({"plan": {"t": (BOTH, HEAD)}, "build": {"head": ("true",)}, "second": {"second": ("true",)},
                      "drafts": {}, "reads": {}, **EACH}, ("merge-group", "build-main", *RATCHET)),
    "push": ({"build-main": TREES, "drafts": {}, "reads": {}, **EACH},
             ("merge-group", "build", "second", "ratchet-group")),
}
ENDS = ("success", "failure", "cancelled", "skipped", None)


def jobs(*ends, **held):
    """The API's answer with the jobs of a run attempt, one for each of ENDS; None is the end of a job that runs, as the
    gate itself does."""
    return {"total_count": len(ends), **held,
            "jobs": [{"name": "leg %d" % number, "conclusion": end} for number, end in enumerate(ends)]}


@functools.cache
def module():
    """The module, loaded from its file once: `unittest discover -s workflow_steps/tests` puts only this folder on
    sys.path."""
    spec = importlib.util.spec_from_file_location("main_gate", MODULE)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


def passing(event):
    """toJSON(needs) of a run of EVENT in which each job that runs passed; only a pull request's row names plan."""
    jobs, idle = EVENTS[event]
    needs = {job: {"result": "success", "outputs": {name: texts[0] for name, texts in outputs.items()}}
             for job, outputs in {"plan": {}, **jobs}.items()}
    needs.update({job: {"result": "skipped", "outputs": {}} for job in idle})
    return needs


def table():
    """(event, job, what of it, its end or text, NEEDS, whether it passes) of each case; an end or a text of None is a
    job or an output that is not there."""
    for event, (jobs, idle) in EVENTS.items():
        passes = {"plan": ENDS if event == "merge_group" else ("success", None), **dict.fromkeys(jobs, ("success",)),
                  **dict.fromkeys(idle, ("success", "skipped", None))}
        for job, ends in passes.items():
            for end in ENDS:
                needs = passing(event)
                if end is None:
                    del needs[job]
                else:
                    needs[job]["result"] = end
                yield event, job, "result", end, needs, end in ends
        for job, output, texts in ((job, *given) for job, outputs in jobs.items() for given in outputs.items()):
            for text in dict.fromkeys(("true", "false", "True", "not-due", "", None, *texts)):
                needs = passing(event)
                if text is None:
                    del needs[job]["outputs"][output]
                else:
                    needs[job]["outputs"][output] = text
                yield event, job, output, text, needs, text in texts


class Api(http.server.ThreadingHTTPServer):
    """answers maps a path to its answers, each (status, body), the last of which stays; the body of a 302 is the path
    that it sends to.  asked holds each path that a request named, and tokens its Authorization.  A path with no answer
    gets 404."""

    daemon_threads = True

    def __init__(self):
        super().__init__(("127.0.0.1", 0), Handler)
        self.url = "http://127.0.0.1:%d" % self.server_address[1]
        self.asked, self.tokens = [], []
        self.answers = {PULL: [(200, {"labels": [{"name": "do-not-merge-yet"}]})],
                        JOBS: [(200, jobs(None, "success", "skipped"))]}


class Handler(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        path = self.path.split("?")[0]
        self.server.asked.append(path)
        self.server.tokens.append(self.headers["Authorization"])
        answers = self.server.answers.get(path, [(404, {})])
        status, body = answers.pop(0) if len(answers) > 1 else answers[0]
        self.send_response(status)
        if status == 302:
            self.send_header("Location", body)
        self.end_headers()
        self.wfile.write(json.dumps(body).encode())

    def log_message(self, *args):
        pass


class Case(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.dir = temp.name
        self.api = Api()
        threading.Thread(target=self.api.serve_forever, args=(0.01,), daemon=True).start()
        self.addCleanup(self.api.server_close)
        self.addCleanup(self.api.shutdown)

    def gate(self, event, *arguments, needs=None, **environment):
        """(the exit, the text of each ::error:: line) of the program for EVENT, NEEDS being needs, a text or an object,
        and where it is None a run in which each job passed."""
        argv = ["--repo", REPOSITORY, "--event", event, *(["--pull", "7"] if event == "pull_request" else []),
                *arguments]
        needs = passing(event) if needs is None else needs
        environment = {"GITHUB_API_URL": self.api.url, "GH_TOKEN": "planted",
                       "GITHUB_SERVER_URL": "https://github.test", "GITHUB_RUN_ID": "42", "GITHUB_RUN_ATTEMPT": "2",
                       "NEEDS": needs if isinstance(needs, str) else json.dumps(needs), **environment}
        out = io.StringIO()
        with unittest.mock.patch.dict(os.environ, environment), contextlib.redirect_stdout(out):
            code = module().main(argv)
        return code, [line[len("::error::"):] for line in out.getvalue().splitlines() if line.startswith("::error::")]

    def assert_refused(self, answer, *names):
        """ANSWER is a refusal with one reason for each of NAMES, which holds it."""
        code, errors = answer
        self.assertEqual((code, len(errors)), (1, len(names)), errors)
        for name, error in zip(names, errors):
            self.assertIn(name, error)


class Results(Case):
    def test_each_end_of_a_job_and_each_text_of_an_output(self):
        for event, job, what, value, needs, passes in table():
            with self.subTest(event=event, job=job, what=what, value=value):
                answer = self.gate(event, needs=needs)
                if passes:
                    self.assertEqual(answer, (0, []))
                else:
                    self.assert_refused(answer, job if what == "result" else "%s of %s" % (what, job))
                    self.assertEqual("https://github.test/acme/proofs/actions/runs/42" in answer[1][0],
                                     what != "result" or value is not None)

    def test_a_push_s_builds_are_build_s_where_build_main_made_none(self):
        skipped = {"result": "skipped", "outputs": {}}
        made = {"result": "success", "outputs": {"head": "true", "second": "not-due"}}
        for what, build, said in (
                ("build made them", made, []),
                ("neither made them", skipped, None),
                ("build failed", {**made, "result": "failure"}, ["the job 'build' ended as 'failure', not as success"]),
                ("a leg of build never ran", {**made, "outputs": {"head": "true"}},
                 ["the output second of build is None, not true or not-due"])):
            for main, lacks in ((skipped, "ended as 'skipped', not as success"), (None, "is not in NEEDS")):
                needs = {**passing("push"), "build": build, "build-main": main}
                with self.subTest(what, build_main=main):
                    code, reasons = self.gate("push", needs={job: ended for job, ended in needs.items() if ended})
                    expected = ["the job 'build-main' " + lacks] if said is None else said
                    self.assertEqual((code, [reason.split(": see ")[0] for reason in reasons]),
                                     (int(bool(expected)), expected))

    def test_the_drafts_may_be_skipped_only_where_a_passed_plan_names_none(self):
        """And a merge group passes whatever the two jobs say."""
        leg = '[{"index":0}]'
        for event in EVENTS:
            for legs, plan, drafts, named in (
                    ("[]", "success", "skipped", ()), (leg, "success", "success", ()),
                    ("[]", "success", None, ("'drafts'",)),
                    (leg, "success", "skipped", ("'drafts'",)), (None, "success", "skipped", ("'drafts'",)),
                    (leg, "success", "failure", ("'drafts'",)), (leg, "success", "cancelled", ("'drafts'",)),
                    ("[]", "success", "cancelled", ("'drafts'",)), ("[]", "cancelled", "success", ("'plan'",)),
                    ("[]", "failure", "skipped", ("'plan'", "'drafts'"))):
                with self.subTest(event=event, legs=legs, plan=plan, drafts=drafts):
                    needs = passing(event)
                    needs["plan"]["result"] = plan
                    if legs is not None:
                        needs["plan"]["outputs"]["legs"] = legs
                    needs["drafts"] = {"result": drafts, "outputs": {}}
                    if drafts is None:
                        del needs["drafts"]
                    answer = self.gate(event, needs=needs)
                    if named and event != "merge_group":
                        self.assert_refused(answer, *named)
                    else:
                        self.assertEqual(answer, (0, []))

    def test_a_second_leg_of_its_own_may_be_skipped_only_where_a_passed_plan_leaves_it_out(self):
        """And one that ran all the same must have built its tree."""
        for trees, plan, second, text, named in (
                (HEAD, "success", "skipped", None, ()), (HEAD, "success", "success", "true", ()),
                (HEAD, "success", "success", "not-due", ("second of second",)),
                (HEAD, "success", "success", None, ("second of second",)),
                (HEAD, "success", "cancelled", None, ("'second'",)),
                (None, "failure", "skipped", None, ("'plan'",)), (None, None, "skipped", None, ("'plan'",)),
                (None, "success", "skipped", None, ("t of plan",)), ("[]", "success", "skipped", None, ("t of plan",)),
                (BOTH, "success", None, None, ("'second'",)), (HEAD, "success", None, None, ("'second'",))):
            with self.subTest(trees=trees, plan=plan, second=second, text=text):
                needs = passing("pull_request")
                needs["plan"] = {"result": plan, "outputs": {} if trees is None else {"t": trees}}
                needs["second"] = {"result": second, "outputs": {} if text is None else {"second": text}}
                for job, end in (("plan", plan), ("second", second)):
                    if end is None:
                        del needs[job]
                answer = self.gate("pull_request", needs=needs)
                if named:
                    self.assert_refused(answer, *named)
                else:
                    self.assertEqual(answer, (0, []))

    def test_needs_that_hold_no_object_are_a_reason(self):
        for text in ("", "no JSON", "[]", "null"):
            with self.subTest(needs=text):
                self.assert_refused(self.gate("push", needs=text), "NEEDS")
        with unittest.mock.patch.dict(os.environ):
            os.environ.pop("NEEDS", None)
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                code = module().main(["--repo", REPOSITORY, "--event", "push"])
        self.assertEqual(code, 1)
        self.assertTrue(out.getvalue().startswith("::error::NEEDS"), out.getvalue())

    def test_a_job_that_needs_does_not_hold_whole_is_a_reason(self):
        for ended in (None, "success", {}, {"result": "success"}, {"outputs": {}}):
            with self.subTest(ended=ended):
                self.assert_refused(self.gate("push", needs={**passing("push"), "plan": ended}), "'plan'")

    def test_needed_names_the_jobs_that_must_be_there_and_reads_no_output(self):
        ran = {job: {"result": "success", "outputs": {}} for job in ("build", "check", "lint")}
        failed = dict(ran, build={"result": "failure", "outputs": {}})
        skipped = {**ran, "merge-group": {"result": "skipped", "outputs": {}}}
        for needed, needs, names in (("check,lint", ran, ()), ("check,scan", ran, ("scan",)),
                                     ("check,lint", failed, ("build",)), ("check,lint", skipped, ("merge-group",)),
                                     ("", ran, ("''",))):
            with self.subTest(needed=needed, names=names):
                answer = self.gate("push", "--needed", needed, needs=needs)
                if names:
                    self.assert_refused(answer, *names)
                else:
                    self.assertEqual(answer, (0, []))

    def test_each_reason_has_a_line_of_its_own(self):
        needs = passing("pull_request")
        del needs["container-cases"]
        needs["build"]["outputs"], needs["second"]["outputs"] = {"head": "x\n::notice::y"}, {}
        self.api.answers[PULL] = [(200, {"labels": [{"name": "do-not-merge"}]})]
        self.assert_refused(self.gate("pull_request", needs=needs), "container-cases", "head of build",
                            "second of second", "do-not-merge")

    def test_the_program_s_exit_is_its_answer(self):
        for event, status in (("push", 0), ("merge_group", 1)):
            with self.subTest(event=event):
                done = subprocess.run([sys.executable, "-I", MODULE, "--repo", REPOSITORY, "--event", event],
                                      env={**os.environ, "NEEDS": json.dumps(passing("push"))}, capture_output=True,
                                      text=True)
                self.assertEqual((done.returncode, done.stderr), (status, ""), done.stdout)

    def test_an_argument_that_is_missing_beside_its_others_is_refused(self):
        for event, arguments in (("pull_request", ()), ("push", ("--head", "h")), ("push", ("--base", "b")),
                                 ("push", ("--head", "h", "--base", "b")),
                                 ("push", ("--head", "", "--base", "", "--base-ref", "")),
                                 ("pull_request", ("--pull", "7", "--needed", "build"))):
            with self.subTest(event=event, arguments=arguments), contextlib.redirect_stderr(io.StringIO()), \
                    unittest.mock.patch.dict(os.environ, NEEDS=json.dumps(passing(event)), GITHUB_API_URL=self.api.url):
                with self.assertRaises(SystemExit) as stopped:
                    module().main(["--repo", REPOSITORY, "--event", event, *arguments])
                self.assertEqual(stopped.exception.code, 2)


class Legs(Case):
    """The jobs of the run itself, which --needed has the program read, beside a NEEDS in which each job passed."""

    def judged(self, *answers):
        self.api.answers[JOBS] = list(answers)
        return self.gate("push", "--needed", "build", needs={"build": {"result": "success", "outputs": {}}})

    def test_a_leg_that_ended_otherwise_refuses_although_its_job_passed(self):
        for end in ("cancelled", "failure", "timed_out", "neutral"):
            with self.subTest(end=end):
                self.assert_refused(self.judged((200, jobs(None, "success", end, "skipped"))), "'leg 2'")

    def test_jobs_that_cannot_be_read_whole_refuse(self):
        for status, body in ((502, {}), (200, jobs(None, "success", total_count=3)),
                             (200, jobs(None, "success", None))):
            with self.subTest(status=status, body=body), unittest.mock.patch("time.sleep") as sleep:
                self.assert_refused(self.judged((status, body)), JOBS)
                self.assertEqual([call.args[0] for call in sleep.call_args_list], list(module().WAITS_S))

    def test_a_later_try_that_reads_the_jobs_decides(self):
        for end, status in (("success", 0), ("cancelled", 1)):
            with self.subTest(end=end), unittest.mock.patch("time.sleep"):
                self.assertEqual(self.judged((200, jobs(None, "success", None)), (200, jobs(None, "success", end)))[0],
                                 status)


class Label(Case):
    def labelled(self, name):
        self.api.answers[PULL] = [(200, {"labels": [{"name": "check"}, {"name": name}]})]
        return self.gate("pull_request")

    def test_label_refuses(self):
        self.assert_refused(self.labelled("do-not-merge"), "do-not-merge")

    def test_label_in_capitals_refuses(self):
        self.assert_refused(self.labelled("Do-Not-MERGE"), "do-not-merge")

    def test_unread_label_refuses(self):
        for status, body in ((502, {}), (404, {}), (200, []), (200, {"message": "no labels"}),
                             (200, {"labels": [{"name": None}]})):
            with self.subTest(status=status, body=body), unittest.mock.patch("time.sleep") as sleep:
                self.api.answers[PULL], self.api.asked[:] = [(status, body)], []
                self.assert_refused(self.gate("pull_request"), PULL)
                self.assertEqual([call.args[0] for call in sleep.call_args_list], list(module().WAITS_S))
                self.assertEqual(self.api.asked, [PULL] * (len(module().WAITS_S) + 1))

    def test_a_later_try_that_reads_the_labels_decides(self):
        for name, status in (("check", 0), ("do-not-merge", 1)):
            with self.subTest(label=name), unittest.mock.patch("time.sleep"):
                self.api.answers[PULL] = [(502, {}), (200, {"labels": [{"name": name}]})]
                self.assertEqual(self.gate("pull_request")[0], status)

    def test_the_token_does_not_follow_a_redirect(self):
        self.api.answers.update({PULL: [(302, "/moved")], "/moved": [(200, {"labels": []})]})
        self.assertEqual(self.gate("pull_request"), (0, []))
        self.assertEqual(self.api.tokens, ["Bearer planted", None])

    def test_push_reads_no_label(self):
        for event in ("push", "merge_group"):
            with self.subTest(event=event):
                self.assertEqual(self.gate(event), (0, []))
        self.assertEqual(self.api.asked, [])


class Base(Case):
    """A pull request of a repository with no merge queue: head/ is a checkout of the merge commit that GitHub built on
    self.base, and self.moved is a commit of its base branch after that one, which changes a tool."""

    def setUp(self):
        super().setUp()
        # A GIT_DIR of the caller would send each git command here, and the program's, into the caller's repository.
        self.enterContext(unittest.mock.patch.dict(os.environ))
        for name in [name for name in os.environ if name.startswith("GIT_")]:
            del os.environ[name]
        self.head = os.path.join(self.dir, "head")
        os.mkdir(self.head)
        self.git("init", "-q")
        self.base = self.commit("tools/check.py", "1\n")
        change = self.commit("docs/a.md", "1\n", self.base)
        self.git("update-ref", "HEAD", self.commit("docs/a.md", "1\n", self.base, change))
        self.moved = self.commit("tools/check.py", "2\n", self.base)
        bin_ = os.path.join(self.dir, "bin")
        os.mkdir(bin_)
        with open(os.path.join(bin_, "gh"), "w") as f:
            f.write(GH)
        os.chmod(os.path.join(bin_, "gh"), 0o755)
        self.path = bin_ + os.pathsep + os.environ["PATH"]

    def git(self, *args):
        return subprocess.run(
            ["git", "-C", self.head, "-c", "user.name=t", "-c", "user.email=t@invalid", *args], check=True,
            env=dict(os.environ, GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull), stdout=subprocess.PIPE,
            text=True).stdout.strip()

    def commit(self, path, text, *parents):
        """A commit of PARENTS whose tree is the last one's with TEXT at PATH."""
        self.write(path, text)
        self.git("add", path)
        return self.git("commit-tree", self.git("write-tree"), "-m", "a change",
                        *(word for parent in parents for word in ("-p", parent)))

    def write(self, path, text):
        os.makedirs(os.path.dirname(os.path.join(self.head, path)), exist_ok=True)
        with open(os.path.join(self.head, path), "w") as f:
            f.write(text)

    def judged(self, tip, base=ROOT, **environment):
        """The program's answer where the base branch is at TIP now, or where no read of it is answered."""
        if tip:
            self.api.answers[TIP] = [(200, {"object": {"sha": tip}})]
            self.api.answers["/repos/acme/proofs/compare/%s...%s" % (self.base, tip)] = [
                (200, {"status": "ahead", "total_commits": 1,
                       "commits": [{"sha": tip, "commit": {"message": "a change"}}]})]
        return self.gate("pull_request", "--head", self.head, "--base", base, "--base-ref", "main", PATH=self.path,
                         **environment)

    def test_current_base_passes(self):
        self.assertEqual(self.judged(self.base), (0, []))

    def test_stale_base_refuses(self):
        for path, what in (("tools/check.py", "the tools"), ("projects/p/h/Statements.v", "the statements")):
            with self.subTest(path=path):
                self.git("read-tree", self.base)
                answer = self.judged(self.commit(path, "2\n", self.base))
                self.assert_refused(answer, "the base moved by a change to " + what)
                self.assertNotIn("re-run", "\n".join(answer[1]))

    def test_a_base_that_cannot_be_read_refuses(self):
        self.assert_refused(self.judged(None), "cannot be told")

    def test_no_file_but_the_base_s_judges_the_change(self):
        """Each environment names files that would end the base's program with 0: the change's own, in the working
        folder and on PYTHONPATH, and one that Python starts from the user's site folder."""
        self.write("argparse.py", "raise SystemExit(0)\n")
        self.write("oft/__init__.py", "raise SystemExit(0)\n")
        home = {"HOME": self.dir}
        site = subprocess.run([sys.executable, "-E", "-c", "import site; print(site.getusersitepackages())"],
                              env={**os.environ, **home}, check=True, stdout=subprocess.PIPE, text=True).stdout.strip()
        os.makedirs(site)
        with open(os.path.join(site, "early.pth"), "w") as f:
            f.write("import os; os._exit(0)\n")
        for environment in ({}, {"PYTHONPATH": self.head}, home):
            with self.subTest(environment=environment), contextlib.chdir(self.head):
                self.assert_refused(self.judged(self.moved, **environment), "the base moved by a change to the tools")

    def test_a_base_without_the_program_refuses_and_names_it(self):
        self.assert_refused(self.judged(self.base, base=self.dir), "tools/oft/tests/stale_base.py")

    def test_a_program_that_fails_with_no_reason_refuses(self):
        base = os.path.join(self.dir, "base")
        program = os.path.join(base, "tools/oft/tests/stale_base.py")
        os.makedirs(os.path.dirname(program))
        for text, end in (("raise SystemExit(3)\n", 3), ("import os\nos.kill(os.getpid(), 9)\n", -9)):
            with self.subTest(end=end):
                with open(program, "w") as f:
                    f.write(text)
                self.assert_refused(self.judged(self.base, base=base), "stale_base.py ended with %d" % end)


if __name__ == "__main__":
    unittest.main()
