"""tools/oft/ci/facts-review-run and facts-review-gather, and the review job's failure path in facts-review.yml: a
review that does not finish says why, in the job's log and in the comment, and gather fetches only what it gathers.

On one pull request the review agent exited 1 twice and the log showed nothing of why, and gather's
`git archive` fetched the whole head commit (8.5 GB) until the fetch broke. The workflow is in the internal
repository only (`oft release-tree` removes it), so the tests that read it skip where it is not; the scripts and
these tests ship."""
import json
import os
import re
import shutil
import subprocess
import tempfile
import unittest

from oft import yamlio
from oft.tests.helpers import REPO, add_git_config, child_environment, gh_value
from oft.tests.test_facts_review_gate import API, FAKE_GH, GATHER, HAVE_WORKFLOW, NO_WORKFLOW, WORKFLOW

RUN = os.path.join(REPO, "tools", "oft", "ci", "facts-review-run")
COMMENT = os.path.join(REPO, "tools", "oft", "ci", "facts-review-comment")
# A stand-in for the review agent's tool, which facts-review-run runs in an environment of its own, through
# facts-review-served: on its call N it prints the file `result.N` beside it and exits with the status in `status.N`,
# if there is a `status.N`, and else prints `result`, if there is one, and exits with the status in `status`. It
# prints as `--output-format stream-json` does: a result that is a JSON object comes after a turn of the model it was
# asked for, as a `result` event whose modelUsage names Anthropic's API; any other text is printed as it is. It counts
# its calls in `calls`.
FAKE_CLAUDE = """#!/usr/bin/env bash
here=$(dirname "$0")
n=$(( $(cat "$here/calls" 2> /dev/null || echo 0) + 1 ))
echo "$n" > "$here/calls"
model=none prev=""
for a in "$@"; do [ "$prev" = --model ] && model=$a; prev=$a; done
result=$here/result status=$here/status
[ -f "$here/status.$n" ] && result=$here/result.$n status=$here/status.$n
if [ -f "$result" ] && jq -se 'length == 1 and (.[0] | type) == "object"' "$result" > /dev/null 2>&1; then
  printf '{"type": "assistant", "message": {"id": "msg_%s", "model": "%s", "content": []}}\\n' "$n" "$model"
  jq -c --arg m "$model" '{type: "result"} + . + (if has("modelUsage") then {} else
    {modelUsage: {($m): {provider: "firstParty", canonicalModel: $m}}} end)' "$result"
elif [ -f "$result" ]; then
  cat "$result"
fi
exit "$(cat "$status")"
"""
MAX_TURNS = {"type": "result", "subtype": "error_max_turns", "is_error": True, "num_turns": 201,
             "duration_ms": 845123}
# The result's kind is the agent's identifier, named as one: error_max_turns is no outcome of its own (OSSV-612 check
# a9, reader 6, R7).
MAX_TURNS_WHY = ("the review agent ended with exit status 1 after 201 turns and 845 seconds, with a result of the kind "
                 "error_max_turns, and wrote no review (an error result)")
# failure.txt after 3 tries with no review: it counts the tries, and tries.txt, which the comment and the summary show
# after it, says how each one ended.
ENDED = "the review agent ended 3 tries without a review"
# A record of what answered, as facts-review-served writes it, that its check passes, and the line the check prints.
SERVED_OK = ("asked anthropic/claude-opus-5-5\nendpoint api.anthropic.com\nusage firstParty/claude-opus-5-5\n"
             "firstParty/claude-opus-5-5 3\n")
ANSWERED_OK = "firstParty/claude-opus-5-5 (3 turns)"
# The line of failure.txt for a review that is not published: why alone, since the comment says first that there is no
# review. Active, and 23 words (OSSV-612 check a9, reader 6, R5).
NOT_PUBLISHED = ("the record of what answered the review does not show that only the provider and model that the "
                 "review asked for answered it")


def write(path, text, mode=None):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write(text)
    if mode:
        os.chmod(path, mode)


def failure_line(workflow_step):
    """The review step's pattern for the line of failure.txt it shows, from the workflow's own text."""
    m = re.search(r"grep -m1 -xE '([^']+)' \.review/failure\.txt", workflow_step)
    assert m, "the review step no longer reads .review/failure.txt with grep -m1 -xE"
    return re.compile(m.group(1))


@unittest.skipUnless(shutil.which("jq"), "jq is not installed")
class RunTest(unittest.TestCase):
    """facts-review-run against a stand-in claude: how each way the agent can end reaches the log and failure.txt."""

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-review-run-")
        self.dir = os.path.realpath(self._tmp.name)
        write(os.path.join(self.dir, "bin", "claude"), FAKE_CLAUDE, 0o755)
        write(os.path.join(self.dir, ".review", "changed.txt"), "M\tprojects/zlib/project.yaml\n")
        # The review step's own environment: the gateway's identity token, as the workflow gives it.
        self.env = child_environment(self.dir, PATH=os.path.join(self.dir, "bin") + os.pathsep + os.environ["PATH"],
                                     PR="7", ANTHROPIC_AUTH_TOKEN="id-token")

    def tearDown(self):
        self._tmp.cleanup()

    def run_review(self, result, status, *later):
        """facts-review-run, over a claude that ends with `result` and `status` on each call, or, given `later`
        (result, status) pairs, with the first pair on its first call and the pairs of `later` on the calls after."""
        bin_dir = os.path.join(self.dir, "bin")
        for name in os.listdir(bin_dir):
            if name != "claude":
                os.remove(os.path.join(bin_dir, name))
        calls = [(result, status), *later] if later else [(result, status)]
        for n, (r, s) in enumerate(calls, 1):
            suffix = f".{n}" if later else ""
            write(os.path.join(bin_dir, "status" + suffix), str(s))
            if r is not None:
                write(os.path.join(bin_dir, "result" + suffix), r if isinstance(r, str) else json.dumps(r))
        for name in ("failure.txt", "comment.md"):
            if os.path.exists(os.path.join(self.dir, ".review", name)):
                os.remove(os.path.join(self.dir, ".review", name))
        r = subprocess.run(["bash", RUN, ".review"], cwd=self.dir, env=self.env, capture_output=True, text=True)
        failure = os.path.join(self.dir, ".review", "failure.txt")
        why = None
        if os.path.exists(failure):
            with open(failure) as f:
                why = f.read()
        with open(os.path.join(bin_dir, "calls")) as f:
            self.calls = int(f.read())
        return r.returncode, r.stdout, r.stderr, why

    def test_a_turn_limit_says_so(self):
        rc, _, err, why = self.run_review(MAX_TURNS, 1)
        self.assertEqual(rc, 1, err)
        # failure.txt counts the tries, and the list of tries, which the comment and the summary show after it, says
        # how each one ended (OSSV-612 check a9, reader 5, item 7).
        self.assertEqual(why, "the review agent ended 3 tries without a review\n")
        for n in (1, 2, 3):
            self.assertIn("facts-review-run: " + MAX_TURNS_WHY + " (try %d)" % n, err)
        self.assertEqual(self.calls, 3)
        self.assertEqual(self.tries(), ["try %d of 3, %s" % (n, MAX_TURNS_WHY) for n in (1, 2, 3)])

    def tries(self):
        with open(os.path.join(self.dir, ".review", "tries.txt")) as f:
            return f.read().splitlines()

    def test_the_cap_is_three_tries(self):
        """The measured rate (8 of about 28 tries died with nothing written, whatever the input) sets 3 tries: a review
        that fails twice and passes on its third is posted, and there is no fourth."""
        review = {"type": "result", "subtype": "success", "is_error": False, "num_turns": 103, "duration_ms": 592000,
                  "result": "No findings."}
        rc, out, err, why = self.run_review(None, 1, (None, 1), (review, 0))
        self.assertEqual(rc, 0, err)
        self.assertIsNone(why)
        self.assertEqual(self.calls, 3)
        self.assertIn("success after 103 turns and 592 seconds (try 3)", out)
        died = r"try [12] of 3, the review agent ended with exit status 1 after \d+ seconds, and wrote no review"
        self.assertRegex(self.tries()[0], died)
        self.assertRegex(self.tries()[1], died)
        self.assertEqual(self.tries()[2], "try 3 of 3, wrote a review after 103 turns and 592 seconds")
        self.run_review(None, 1, (None, 1), (None, 1), (review, 0))
        self.assertEqual(self.calls, 3, "a fourth try")

    def test_a_review_that_fails_once_is_tried_again(self):
        """A head that failed on one run passed on the next: one more try gets the review."""
        failed = dict(MAX_TURNS, subtype="error_during_execution", errors=["the stream ended"])
        review = {"type": "result", "subtype": "success", "is_error": False, "num_turns": 56, "duration_ms": 276000,
                  "result": "No findings."}
        rc, out, err, why = self.run_review(failed, 1, (review, 0))
        self.assertEqual(rc, 0, err)
        self.assertIsNone(why)
        self.assertEqual(self.calls, 2)
        self.assertIn("after 201 turns and 845 seconds, with a result of the kind error_during_execution, and wrote no "
                      "review (an error result) (try 1): the stream ended", err)
        with open(os.path.join(self.dir, ".review", "comment.md")) as f:
            self.assertEqual(f.read(), "No findings.\n")
        self.assertIn("success after 56 turns and 276 seconds (try 2)", out)

    def test_a_review_at_the_time_limit_is_not_tried_again(self):
        rc, _, err, why = self.run_review(None, 124)
        self.assertEqual(rc, 1, err)
        self.assertEqual(self.calls, 1)
        self.assertEqual(why, "the review agent ended 1 try without a review\n")
        self.assertEqual(self.tries(), ["try 1 of 3, the review agent ended with exit status 124, stopped at its "
                                        "45-minute limit, and wrote no review (output that is not one JSON object)"])

    def test_a_failed_model_call_puts_its_message_in_the_log_only(self):
        api_error = dict(MAX_TURNS, subtype="success", result="API Error: 529 Overloaded\n::error::not a command")
        rc, _, err, why = self.run_review(api_error, 1)
        self.assertEqual(rc, 1, err)
        self.assertIn("API Error: 529 Overloaded ::error::not a command", err)
        self.assertEqual(why, "the review agent ended 3 tries without a review\n")
        self.assertEqual(self.tries()[-1], "try 3 of 3, the review agent ended with exit status 1 after 201 turns and "
                                           "845 seconds, with a result of the kind success, and wrote no review (an "
                                           "error result)")

    def test_an_agent_that_wrote_nothing_says_so(self):
        for result in (None, json.dumps({"subtype": "Bad Kind!", "num_turns": "x"})):
            with self.subTest(result=result):
                rc, _, err, why = self.run_review(result, 1)
                self.assertEqual(rc, 1, err)
                self.assertEqual(why, "the review agent ended 3 tries without a review\n")
                self.assertRegex(self.tries()[-1], r"^try 3 of 3, the review agent ended with exit status 1 after \d+ "
                                                   r"seconds, and wrote no review \((output that is not (one )?JSON( "
                                                   r"object)?|an error result)\)$")
                self.assertIn("bytes in .review/review.json", err)

    def test_a_stream_line_that_is_no_event_is_not_published_or_tried_again(self):
        """The tool writes only JSON objects, one a line: a line that is not one could hide a turn, so
        facts-review-served stops the agent there and the review is not published."""
        for result in ("not json", "[1, 2]"):
            with self.subTest(result=result):
                rc, _, err, why = self.run_review(result, 1)
                self.assertEqual(rc, 4, err)
                self.assertEqual(self.calls, 1)
                self.assertEqual(why, NOT_PUBLISHED + "\n")
                self.assertIn("facts-review-run: the review is not published: ", err)
                self.assertIn("of its stream is not", err)
                # The reason is failure.txt's (why, above), which the comment and the summary show before this line.
                self.assertEqual(self.tries()[-1], "try 1 of 3, not posted")

    def test_another_provider_for_a_try_that_also_failed_is_not_published_or_tried_again(self):
        """The agent failed by itself (exit 1), and its record names another provider: not published, not tried
        again, whatever the agent's own status."""
        bedrock = dict(MAX_TURNS, modelUsage={"claude-opus-5-5": {"provider": "bedrock",
                                                                   "canonicalModel": "claude-opus-5-5"}})
        rc, _, err, why = self.run_review(bedrock, 1)
        self.assertEqual(rc, 4, err)
        self.assertEqual(self.calls, 1)
        self.assertIn("but bedrock/claude-opus-5-5 (1 turn) answered", err)
        self.assertEqual(why, NOT_PUBLISHED + "\n")

    def test_an_error_result_fails_whatever_the_exit_status(self):
        rc, _, err, why = self.run_review(dict(MAX_TURNS, subtype="error_during_execution",
                                               errors=["the stream ended"]), 0)
        self.assertEqual(rc, 1, err)
        self.assertIn("the stream ended", err)
        self.assertEqual(why, "the review agent ended 3 tries without a review\n")
        self.assertIn("exit status 0 after 201 turns and 845 seconds, with a result of the kind error_during_execution",
                      self.tries()[-1])

    def test_a_try_that_exits_0_without_a_review_says_why(self):
        """A start that failed exits 0 with a success result (a turn_setup_failed shape), and a result can be
        blank: the line names the terminal reason and which check refused it, in this script's words. The result's
        kind and the terminal reason are named as what they are, so success is not read as the try's outcome
        (OSSV-612 check a9, reader 6, R7)."""
        setup = {"type": "result", "subtype": "success", "is_error": False, "terminal_reason": "turn_setup_failed",
                 "num_turns": 1, "duration_ms": 2000, "result": "API Error: no turn ::error::x"}
        rc, _, err, why = self.run_review(setup, 0)
        self.assertEqual(rc, 1, err)
        self.assertEqual(why, "the review agent ended 3 tries without a review\n")
        # One turn is counted in the singular (OSSV-612 check a9, reader 3).
        self.assertEqual(self.tries()[-1], "try 3 of 3, the review agent ended with exit status 0 after 1 turn and 2 "
                                           "seconds, with a result of the kind success and the terminal reason "
                                           "turn_setup_failed, and wrote no review (a run that did not reach its end)")
        blank = {"type": "result", "subtype": "success", "is_error": False, "num_turns": 9, "duration_ms": 9000,
                 "result": " 1 2 "}
        rc, _, err, why = self.run_review(blank, 0)
        self.assertEqual((rc, why), (1, "the review agent ended 3 tries without a review\n"), err)
        self.assertEqual(self.tries()[-1], "try 3 of 3, the review agent ended with exit status 0 after 9 turns and 9 "
                                           "seconds, with a result of the kind success, and wrote no review (a result "
                                           "with no words in it)")
        # A result that gives a terminal reason and no kind: the time this script measured, and the reason named.
        unnamed = {"type": "result", "is_error": True, "terminal_reason": "max_turns"}
        rc, _, err, why = self.run_review(unnamed, 1)
        self.assertEqual((rc, why), (1, "the review agent ended 3 tries without a review\n"), err)
        self.assertRegex(self.tries()[-1], r"^try 3 of 3, the review agent ended with exit status 1 after \d+ seconds, "
                                           r"with the terminal reason max_turns, and wrote no review \(an error "
                                           r"result\)$")

    def test_a_review_writes_the_comment(self):
        rc, out, err, why = self.run_review({"type": "result", "subtype": "success", "is_error": False,
                                             "num_turns": 56, "duration_ms": 276000, "result": "No findings."}, 0)
        self.assertEqual(rc, 0, err)
        self.assertIsNone(why)
        with open(os.path.join(self.dir, ".review", "comment.md")) as f:
            self.assertEqual(f.read(), "No findings.\n")
        self.assertIn("success after 56 turns and 276 seconds", out)

    @unittest.skipUnless(HAVE_WORKFLOW, NO_WORKFLOW)
    def test_the_review_step_shows_each_line_this_script_writes(self):
        """Every failure.txt line above matches the pattern the review step lets through to the comment."""
        step = next(s for s in yamlio.load_file(WORKFLOW)["jobs"]["review"]["steps"] if s.get("id") == "review")
        pattern = failure_line(step["run"])
        long_kind = dict(MAX_TURNS, subtype="e" * 220, num_turns=10 ** 12, duration_ms=10 ** 15)
        for result, status in ((MAX_TURNS, 1), (None, 1), (dict(MAX_TURNS, subtype="success"), 0), (long_kind, 1)):
            with self.subTest(result=result):
                _, _, err, why = self.run_review(result, status)
                self.assertTrue(pattern.fullmatch(why.rstrip("\n")), why + err)


@unittest.skipUnless(HAVE_WORKFLOW, NO_WORKFLOW)
class FailureStepTest(unittest.TestCase):
    """The review job's review step and the comment job's step, run as GitHub runs them, when the review fails."""

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-review-step-")
        self.dir = self._tmp.name
        self.jobs = yamlio.load_file(WORKFLOW)["jobs"]
        self.output = os.path.join(self.dir, "output")

    def tearDown(self):
        self._tmp.cleanup()

    def run_step(self, job, step_id, env, name=None):
        steps = self.jobs[job]["steps"]
        step = next(s for s in steps if (s.get("id") == step_id if step_id else s.get("name") == name))
        # a script file of its own per run: a guard on a developer's machine holds a running script read-only until
        # some time after its run ends
        fd, script = tempfile.mkstemp(prefix="step-", suffix=".sh", dir=self.dir)
        os.close(fd)
        write(script, step["run"])
        if os.path.exists(self.output):
            os.remove(self.output)
        open(self.output, "w").close()
        env = child_environment(self.dir, GITHUB_OUTPUT=self.output, RUNNER_TEMP=self.dir, PR="7", **env)
        r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", script], cwd=self.dir, env=env,
                           capture_output=True, text=True)
        with open(self.output) as f:
            return r.returncode, r.stdout, f.read()

    def review_step(self, failure_text):
        """The review step, over a stand-in facts-review-run that exits 1 with failure_text in failure.txt."""
        write(os.path.join(self.dir, "tools", "oft", "ci", "facts-review-run"), "#!/usr/bin/env bash\nexit 1\n", 0o755)
        failure = os.path.join(self.dir, ".review", "failure.txt")
        if failure_text is None:
            if os.path.exists(failure):
                os.remove(failure)
        else:
            write(failure, failure_text + "\n")
        return self.run_step("review", "review", {})

    @unittest.skipUnless(shutil.which("openssl"), "openssl is not installed")
    def test_the_review_step_shows_the_cause_and_passes_it_on(self):
        rc, out, output = self.review_step(ENDED)
        self.assertEqual(rc, 1, out)
        self.assertIn("::error::the facts review did not finish: " + ENDED + "\n", out)
        self.assertEqual(output, "failure=" + ENDED + "\n")

    def session_step(self, script):
        """The review step over a stand-in facts-review-run `script`, with REVIEW_SESSION set."""
        session = os.path.join(self.dir, "review-session")
        shutil.rmtree(session, ignore_errors=True)
        write(os.path.join(self.dir, "tools", "oft", "ci", "facts-review-run"),
              f"#!/usr/bin/env bash\nmkdir -p {session} .review\n{script}\n", 0o755)
        return self.run_step("review", "review", {"REVIEW_SESSION": session})

    @unittest.skipUnless(shutil.which("openssl"), "openssl is not installed")
    def test_the_review_step_says_whether_the_conversation_is_kept(self):
        """A review that kept its conversation says `kept`, which is what lets the next push resume at all; a failed
        run that left the restored conversation in place says nothing, so nothing is saved."""
        session = os.path.join(self.dir, "review-session")
        rc, out, output = self.session_step(f"echo id=x > {session}/session\necho review > .review/comment.md")
        self.assertEqual(rc, 0, out)
        self.assertEqual(output, "session=kept\n")
        rc, out, output = self.session_step(f"echo id=x > {session}/session\nexit 2")
        self.assertEqual(rc, 2, out)
        self.assertEqual(output, "failure=the review step ended with exit status 2\n")

    def test_only_the_keep_job_writes_the_cache(self):
        """A pull_request_target run has read-only cache access unless a job declares a mode that writes. The job that
        reads the pull request must not: only a job with no permissions, no checkout and no script, whose steps are
        the artifact download and the cache save, writes, and only after a review that kept its conversation."""
        self.assertEqual(self.jobs["review"]["cache-mode"], "read")
        upload = next(s for s in self.jobs["review"]["steps"] if s.get("uses", "").startswith("actions/upload-")
                      and s["with"]["name"].startswith("review-session-"))
        self.assertEqual(upload["if"], "${{ !cancelled() && steps.review.outputs.session == 'kept' }}")
        self.assertEqual(self.jobs["review"]["outputs"]["session"], "${{ steps.review.outputs.session }}")
        keep = self.jobs["keep"]
        self.assertEqual((keep["needs"], keep["permissions"], keep["cache-mode"]), ("review", {}, "write-only"))
        self.assertEqual(keep["if"], "${{ !cancelled() && needs.review.outputs.session == 'kept' }}")
        self.assertEqual([s["uses"].split("@")[0] for s in keep["steps"]],
                         ["actions/download-artifact", "actions/cache/save"])
        self.assertTrue(all("run" not in s for s in keep["steps"]))
        # The name the review job's own attempt gave it, which a re-run of the keep job alone still reads.
        self.assertEqual(keep["steps"][0]["with"]["name"], "${{ needs.review.outputs.artifact }}")
        self.assertEqual(self.jobs["review"]["outputs"]["artifact"], upload["with"]["name"])
        # A failed upload does not fail the review.
        self.assertIs(upload["continue-on-error"], True)
        restore = next(s for s in self.jobs["review"]["steps"]
                       if s.get("uses", "").startswith("actions/cache/restore@"))
        self.assertEqual(keep["steps"][1]["with"]["path"], restore["with"]["path"])
        self.assertEqual(keep["steps"][1]["with"]["key"], restore["with"]["key"])
        # The next push finds what this run saved by the prefix, not by the key, which is this run's own.
        self.assertTrue(keep["steps"][1]["with"]["key"].startswith(restore["with"]["restore-keys"]))
        self.assertTrue(restore["with"]["restore-keys"].endswith("/"))
        # On a run by hand (a trusted trigger) a job that says nothing could write: the workflow says `none`.
        default = yamlio.load_file(WORKFLOW)["cache-mode"]
        self.assertEqual(default, "none")
        writers = [name for name, job in self.jobs.items() if job.get("cache-mode", default) not in ("read", "none")]
        self.assertEqual(writers, ["keep"])

    @unittest.skipUnless(shutil.which("openssl"), "openssl is not installed")
    def test_the_review_step_shows_no_other_text(self):
        """A failure.txt that is missing, or holds anything but plain words, is not shown: a workflow command or a
        second output line could come through it. Only its first line of plain words is."""
        for text, shown in ((None, None), ("::warning::x", None), ("x" * 301, None), ("a: b", None),
                            ("a\nfailure=b", "a"), ("failure=b\nplain words", "plain words")):
            with self.subTest(text=text):
                rc, out, output = self.review_step(text)
                self.assertEqual(rc, 1, out)
                self.assertEqual(output, "failure=" + (shown or "the review step ended with exit status 1") + "\n")

    def plain_words(self, line):
        """The review step's filter for a line it lets through to the comment, over a line another step writes: the
        comment shows all three the same way, so none of them may carry anything but plain words."""
        step = next(s for s in self.jobs["review"]["steps"] if s.get("id") == "review")
        self.assertTrue(failure_line(step["run"]).fullmatch(line), line)

    def test_a_step_that_writes_no_cause_still_leaves_one(self):
        """A failure in the checkout, the dependencies, the agent's tool or an identity token: no step before the
        trim writes a line, so the last step of the job writes one that says where it was. A review or trim step
        that failed with no line of its own was stopped from outside its script, such as at its time limit."""
        lines = []
        for outcomes in ({}, {"REVIEW_OUTCOME": "failure"}, {"REVIEW_OUTCOME": "success", "TRIM_OUTCOME": "failure"},
                         {"REVIEW_OUTCOME": "success"}, {"REVIEW_OUTCOME": "success", "TRIM_OUTCOME": "success"}):
            rc, out, output = self.run_step("review", "why", outcomes)
            self.assertEqual(rc, 0, out)
            line = output.split("=", 1)[1].rstrip("\n")
            self.assertEqual(output, "failure=" + line + "\n")
            self.plain_words(line)
            lines.append(line)
        before, review, trim, after, hand = lines
        self.assertIn("before the review ran", before)
        # The review ran when the trim step was stopped: no line says that it did not.
        self.assertIn("stopped the review step", review)
        for line in (trim, after, hand):
            self.assertNotIn("before the review ran", line)
        self.assertIn("15-minute limit", trim)
        self.assertIn("comment job", hand)
        self.assertIn("the sign-in for the step that shortens the review failed, so that step did not run", after)
        # A step before the review failed, so the review step did not run and the review agent was asked nothing: the
        # comment names nothing that answered. A review step that ran and left no record says that nothing recorded
        # which provider answered.
        body = self.comment_body(before, served="", review_step="skipped")
        self.assertIn(f"No review of commit aaaaaaaaaaaa against `main` is posted. {before[0].upper()}{before[1:]}. "
                      "The maintainers review the facts.", body)
        self.assertNotIn("answered", body)
        body = self.comment_body(review, served="", review_step="failure")
        self.assertIn(f"No review of commit aaaaaaaaaaaa against `main` is posted. {review[0].upper()}{review[1:]}. "
                      "Nothing recorded which provider answered the review: it is not attributable. The maintainers "
                      "review the facts.", body)
        self.assertNotIn("reported", body)

    def test_the_gather_step_says_it_failed(self):
        write(os.path.join(self.dir, "tools", "oft", "ci", "facts-review-gather"),
              "#!/usr/bin/env bash\nmkdir -p .review\necho M > .review/changed.txt\nexit 2\n", 0o755)
        rc, out, output = self.run_step("review", "gather", {})
        self.assertEqual(rc, 2, out)
        self.assertEqual(output, "has_facts=true\nfailure=the step that gathers what the review reads ended with exit "
                                 "status 2\n")
        self.plain_words(output.split("failure=", 1)[1].rstrip("\n"))

    def comment_body(self, failure, result="failure", tries="", review="", served=SERVED_OK, no_facts="",
                     review_step="success"):
        """The comment the comment job's step writes over the comment already there, through a stand-in gh, with the
        record of what answered that facts-review-served wrote (SERVED_OK: the provider and model asked for), and
        `review`, the trimmed review, where the job's download step puts the review job's file, and the review step's
        outcome."""
        for name in ("facts-review-comment", "facts-review-served"):
            script = os.path.join(self.dir, "tools", "oft", "ci", name)
            os.makedirs(os.path.dirname(script), exist_ok=True)
            shutil.copy(os.path.join(os.path.dirname(COMMENT), name), script)
        shortened = os.path.join(self.dir, "shortened", "trimmed.md")
        if review:
            write(shortened, review)
        elif os.path.exists(shortened):
            os.remove(shortened)
        bin_dir = os.path.join(self.dir, "bin")
        write(os.path.join(bin_dir, "gh"),
              '#!/usr/bin/env bash\ncase " $* " in *" --method PATCH "*) cat > "$FAKE_OUT" ;; *) echo 5 ;; esac\n',
              0o755)
        body = os.path.join(self.dir, "body.json")
        env = {"PATH": bin_dir + os.pathsep + os.environ["PATH"], "FAKE_OUT": body, "REPO": "acme/proofs",
               "REVIEW_RESULT": result, "NO_FACTS": no_facts, "HAS_FACTS": "true", "HEAD_SHA": "a" * 40,
               "BASE_REF": "main", "FAILURE": failure, "GH_TOKEN": "x", "TRIES": tries, "SERVED": served,
               "REVIEW_STEP": review_step}
        rc, out, _ = self.run_step("comment", None, env, name="post the comment, or update the one already there")
        self.assertEqual(rc, 0, out)
        with open(body) as f:
            return json.load(f)["body"]

    def test_the_comment_says_why_there_is_no_review(self):
        self.assertIn(f"against `main` is posted. {ENDED[0].upper()}{ENDED[1:]}. The review agent's "
                      f"tool reported that {ANSWERED_OK} answered the review. The maintainers review the facts.",
                      self.comment_body(ENDED))
        self.assertIn("against `main` is posted. The review job ended with the result failure.", self.comment_body(""))
        # A pull request that no longer changes a facts file: the maintainers have no facts to review, and no review
        # step ran, so nothing answered.
        body = self.comment_body("", result="success", served="", no_facts="true", review_step="skipped")
        self.assertIn("is posted. This pull request no longer changes a facts file.", body)
        self.assertNotIn("maintainers", body)
        self.assertNotIn("answered", body)
        # A review job that passed and handed over no review: the comment says so, not that the job failed.
        body = self.comment_body("", result="success")
        self.assertIn("is posted. The comment job could not download the shortened review.", body)

    def test_the_comment_says_how_each_try_ended(self):
        """A dead try says so on the pull request too, not only in the job summary: with no review, the comment lists
        each try's ending; with a review that came on a later try, a line before the review says how the earlier ones
        ended. A review on its first try adds nothing, and a line that is not plain words is not shown."""
        died = "the review agent ended with exit status 1 after 498 seconds, and wrote no review"
        tries = ["try %d of 3, %s" % (n, died) for n in (1, 2, 3)]
        body = self.comment_body(ENDED, tries="\n".join(tries + ["::error::not shown"]))
        self.assertTrue(body.endswith("The maintainers review the facts.\n\nHow each try of the review agent ended:\n\n"
                                      + "".join("- %s\n" % t for t in tries)), body)
        self.assertNotIn("::error::", body)
        posted = "try 2 of 3, wrote a review after 103 turns and 592 seconds"
        body = self.comment_body("", result="success", tries=tries[0] + "\n" + posted, review="No findings.")
        self.assertIn("<sub>How each try of the review agent ended:</sub>\n\n- %s\n- %s\n\nNo findings.\n" % (tries[0], posted),
                      body)
        body = self.comment_body("", result="success", tries="try 1 of 3, wrote a review after 56 turns and 276 "
                                 "seconds", review="No findings.")
        self.assertNotIn("How each try", body)
        # A review that resumed an earlier one says so, and from which commit, even when it came on its first try.
        resumed = ("try 1 of 3 (looked only at the changes since commit 0123456789ab), wrote a review after 9 turns "
                   "and 80 seconds")
        body = self.comment_body("", result="success", tries=resumed, review="No findings.")
        self.assertIn("<sub>How each try of the review agent ended:</sub>\n\n- %s\n\nNo findings.\n" % resumed, body)

    def summary(self, failure, status, tries):
        """The job summary the review job's last step writes, given the job's failure line, its status and tries.txt."""
        path = os.path.join(self.dir, "summary.md")
        if os.path.exists(path):
            os.remove(path)
        write(os.path.join(self.dir, ".review", "tries.txt"), tries)
        rc, out, output = self.run_step("review", "summary", {"FAILURE": failure, "JOB_STATUS": status,
                                                              "GITHUB_STEP_SUMMARY": path})
        self.assertEqual(rc, 0, out)
        self.last_output = output
        with open(path) as f:
            return f.read()

    def test_the_job_summary_says_how_the_review_ended(self):
        """A review's first attempt showed only a failed step whose log ended at its stop-commands line.
        The check's own page now says that no review was written, why, and how each try ended."""
        step = next(s for s in self.jobs["review"]["steps"] if s.get("id") == "summary")
        self.assertEqual(step["env"]["FAILURE"], self.jobs["review"]["outputs"]["failure"])
        self.assertIn("always()", step["if"])
        died = "the review agent ended with exit status 1 after 498 seconds, and wrote no review"
        tries = ["try %d of 3, %s" % (n, died) for n in (1, 2, 3)]
        text = self.summary(ENDED, "failure", "\n".join(tries + ["::error::not shown"]) + "\n")
        self.assertEqual(text, "### Facts review\nNo review: %s.\n\n" % ENDED + "".join("- %s\n" % t for t in tries))
        posted = "try 1 of 3, wrote a review after 103 turns and 592 seconds"
        self.assertEqual(self.summary("", "success", posted + "\n"),
                         "### Facts review\nThe review agent wrote a review. The comment job posts it on the pull "
                         "request, or says there why it does not.\n\n"
                         "- %s\n" % posted)
        self.assertEqual(self.summary("", "cancelled", ""),
                         "### Facts review\nNo review: the review job ended with the result cancelled.\n")

    def test_the_job_summary_step_passes_the_tries_on(self):
        """The same plain lines the summary shows go to the comment job, between a delimiter of the step's own."""
        posted = "try 2 of 3, wrote a review after 103 turns and 592 seconds"
        died = "try 1 of 3, the review agent ended with exit status 1 after 498 seconds, and wrote no review"
        self.summary("", "success", died + "\n::error::not shown\n" + posted + "\n")
        m = re.fullmatch(r"tries<<(tries-[0-9a-f]{32})\n(.*)\n\1\n", self.last_output, re.S)
        self.assertIsNotNone(m, self.last_output)
        self.assertEqual(m.group(2), died + "\n" + posted)
        self.summary("", "cancelled", "")
        self.assertEqual(self.last_output, "")


@unittest.skipUnless(shutil.which("jq") and shutil.which("git"), "jq or git is not installed")
class GatherFetchTest(unittest.TestCase):
    """facts-review-gather against a stand-in gh and a local git server: it fetches the files it gathers, and not
    the rest of the head commit."""

    def git(self, *args, cwd=None):
        return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", "-c", "init.defaultBranch=main",
                               *args], cwd=cwd, env=self.env, check=True, capture_output=True,
                              text=True).stdout.strip()

    def test_gather_fetches_only_what_it_gathers(self):
        with tempfile.TemporaryDirectory(prefix="oft-gather-") as tmp:
            self.env = child_environment(tmp)
            server = os.path.join(tmp, "server")
            files = {"docs/facts.md": "facts\n", "release.yaml": "release: 1\n",
                     ".claude/skills/a/SKILL.md": "outside: a skill\n", "other/big.txt": "outside: other\n",
                     "projects/zlib/project.yaml": "name: zlib\n",
                     "projects/zlib/checksum_fuzzer/harness.yaml": "checks: []\n",
                     "projects/zlib/checksum_fuzzer/Images.v": "images\n",
                     "projects/png/project.yaml": "name: png\n", "projects/png/t/harness.yaml": "outside: png\n",
                     # Attributes that would keep the facts from the review, if gather read any.
                     ".gitattributes": "projects/** export-ignore\n",
                     "projects/zlib/.gitattributes": "* export-ignore\n"}
            for path, text in files.items():
                write(os.path.join(server, path), text)
            self.git("init", "-q", server)
            self.git("add", "-A", cwd=server)
            self.git("commit", "-qm", "base", cwd=server)
            base = self.git("rev-parse", "HEAD", cwd=server)
            write(os.path.join(server, "projects/zlib/checksum_fuzzer/harness.yaml"), "checks: [one]\n")
            self.git("commit", "-qam", "head", cwd=server)
            head = self.git("rev-parse", "HEAD", cwd=server)
            self.git("config", "uploadpack.allowFilter", "true", cwd=server)
            self.git("config", "uploadpack.allowAnySHA1InWant", "true", cwd=server)
            outside = {self.git("rev-parse", f"{head}:{p}", cwd=server): p
                       for p in (".claude/skills/a/SKILL.md", "other/big.txt", "projects/png/t/harness.yaml")}

            bin_dir, api = os.path.join(tmp, "bin"), os.path.join(tmp, "api")
            write(os.path.join(bin_dir, "gh"), FAKE_GH, 0o755)
            write(os.path.join(api, API + "pulls_7.json"), json.dumps(
                {"number": 7, "title": "t", "body": "b", "draft": False, "base": {"sha": base, "ref": "main"},
                 "head": {"sha": head}}))
            write(os.path.join(api, API + f"compare_{base}...{head}.json"),
                  json.dumps({"merge_base_commit": {"sha": base}}))
            checkout = os.path.join(tmp, "checkout")
            write(os.path.join(checkout, "docs", "facts.md"), "facts\n")
            trace, runner = os.path.join(tmp, "packets"), os.path.join(tmp, "runner")
            os.mkdir(runner)
            # The script's https://github.com/acme/proofs is the local server; its git commands log what they ask for.
            env = child_environment(tmp, PATH=bin_dir + os.pathsep + os.environ["PATH"], FAKE_GH=api, PR="7",
                                    REPO="acme/proofs", RUNNER_TEMP=runner, GIT_TRACE_PACKET=trace)
            add_git_config(env, (f"url.file://{server}.insteadOf", "https://github.com/acme/proofs"))
            r = subprocess.run(["bash", GATHER, ".review"], cwd=checkout, env=env, capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

            got = os.path.join(checkout, ".review", "head")
            with open(os.path.join(got, "projects/zlib/checksum_fuzzer/harness.yaml")) as f:
                self.assertEqual(f.read(), "checks: [one]\n")
            self.assertTrue(os.path.exists(os.path.join(got, "docs/facts.md")))
            self.assertFalse(os.path.exists(os.path.join(got, "other")))
            with open(trace) as f:
                wanted = set(re.findall(r"\bwant ([0-9a-f]{40})", f.read()))
            self.assertIn(self.git("rev-parse", f"{head}:projects/zlib/checksum_fuzzer/harness.yaml", cwd=server),
                          wanted, "the trace shows the blobs gather fetched")
            self.assertEqual(sorted(p for oid, p in outside.items() if oid in wanted), [],
                             "gather fetched files of the head commit that it does not gather")


@unittest.skipUnless(HAVE_WORKFLOW, NO_WORKFLOW)
class OutputsReachTheCommentTest(unittest.TestCase):
    """What a step of the review job writes reaches the comment job's step through the job's outputs, each key
    evaluated as GitHub evaluates it (helpers.gh_value): the failure cause, whichever of the three steps that can
    write one wrote it, the number of tries the summary counted, and the record the review step served."""

    def setUp(self):
        self.jobs = yamlio.load_file(WORKFLOW)["jobs"]

    def comment_env(self, steps, keys=("FAILURE", "TRIES", "SERVED")):
        """{key: value} of KEYS in the env of the comment job's run steps, when the review job's steps wrote STEPS."""
        outputs = {k: gh_value(v, {"steps": steps}) for k, v in self.jobs["review"]["outputs"].items()}
        needs = {"review": {"result": "failure", "outputs": outputs}}
        env = {}
        for step in self.jobs["comment"]["steps"]:
            for k, v in (step.get("env") or {}).items():
                if k in keys:
                    env[k] = gh_value(v, {"needs": needs})
        return env

    def test_a_cause_any_of_the_three_steps_writes_reaches_the_comment(self):
        for sid in ("review", "gather", "why"):
            with self.subTest(step=sid):
                steps = {s: {"outputs": {}} for s in ("review", "gather", "why", "summary")}
                steps[sid]["outputs"]["failure"] = f"the cause {sid} wrote"
                self.assertEqual(self.comment_env(steps)["FAILURE"], f"the cause {sid} wrote")

    def test_the_tries_the_summary_counts_reach_the_comment(self):
        steps = {s: {"outputs": {}} for s in ("review", "gather", "why")}
        steps["summary"] = {"outputs": {"tries": "3"}}
        self.assertEqual(self.comment_env(steps)["TRIES"], "3")

    def test_the_record_the_review_step_serves_reaches_the_comment(self):
        steps = {s: {"outputs": {}} for s in ("gather", "why", "summary")}
        steps["review"] = {"outputs": {"served": "served-record"}}
        self.assertEqual(self.comment_env(steps)["SERVED"], "served-record")

    def test_the_why_step_runs_on_a_failure_no_other_step_named_and_reads_the_review_s_outcome(self):
        why = next(s for s in self.jobs["review"]["steps"] if s.get("id") == "why")
        cases = [(True, {}, True), (True, {"gather": "no facts file"}, False), (True, {"review": "timed out"}, False),
                 (False, {}, False)]
        for failed, causes, runs in cases:
            with self.subTest(failed=failed, causes=causes):
                steps = {s: {"outputs": {"failure": causes.get(s, "")}} for s in ("gather", "review")}
                self.assertEqual(bool(gh_value(why["if"], {"steps": steps}, {"failure": lambda: failed})), runs)
        steps = {"review": {"outcome": "failure", "outputs": {}}}
        self.assertEqual(gh_value(why["env"]["REVIEW_OUTCOME"], {"steps": steps}), "failure")


if __name__ == "__main__":
    unittest.main()
