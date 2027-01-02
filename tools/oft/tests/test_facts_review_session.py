"""tools/oft/ci/facts-review-run's conversation from one push to the next (REVIEW_SESSION), with a stand-in agent.

The stand-in keeps its conversation as the real agent does, in $HOME/.claude/projects/<folder>/<id>.jsonl, and refuses
to resume one that is not there, or any one when the file fail-resume exists (an exit 1 with no result),
fail-resume-json (a result of 1 turn) or fail-resume-setup (an exit 0 with a result of 1 turn whose start failed, the
turn_setup_failed shape). A resumed conversation keeps its id: the stand-in adds to <id>.jsonl, as the real agent does
without --fork-session. When the file fail-resume-late exists, it resumes and then fails after 40
turns; when timeout-resume exists, a resume ends as `timeout` ends it (124); when fail-fresh exists, every fresh review
fails after 5 turns. A stand-in `timeout` logs the limit each call is given, in seconds, then runs the real one."""
import os
import pathlib
import shutil
import subprocess
import tempfile
import unittest

from oft.tests.helpers import REPO, child_environment

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_FOLDERS = ("/tools/oft/ci",)
TEST_NAMED = (
    "/oft",
    "/tools",
)
NO_ACTION_SKIP_REASONS = ("jq is not installed",)
CUT_SKIP_REASONS = ("no .github/workflows/facts-review.yml: the internal repository alone has it",)

RUN = os.path.join(REPO, "tools", "oft", "ci", "facts-review-run")
# The comment's and the job summary's filter for a line of tries.txt.
PLAIN = r"\A[A-Za-z0-9 ,._()-]{1,400}\Z"
FOLDER = "-runner-work-proofs-proofs"
HEAD = "1" * 40
LAST = "2" * 40
OLD = "0f97bfe1-152c-4ec0-a947-fb9d1ba5c35b"
ASKED = "anthropic/claude-opus-5-5"   # the provider and model facts-review-run asks for by default
# The stand-in prints as `--output-format stream-json` does: each result after a turn of the model it was asked for,
# with a modelUsage that names Anthropic's API.
AGENT = r"""#!/usr/bin/env bash
{ printf '%s\0' "$@"; printf '\0'; } >> "$CALLS"
id="" resume="" model=none
while [ $# -gt 0 ]; do case $1 in --session-id) id=$2 ;; --resume) resume=$2 ;; --model) model=$2 ;; esac; shift; done
# A resumed conversation that another model answers, when the file other-model exists.
[ -z "$resume" ] || [ ! -e "$CALLS.other-model" ] || model=other-b-1
result() {
  printf '{"type": "assistant", "message": {"id": "msg_%s", "model": "%s", "content": []}}\n' "$RANDOM" "$model"
  printf '%s, "modelUsage": {"%s": {"provider": "firstParty", "canonicalModel": "%s"}}}\n' "${1%\}}" "$model" "$model"
}
if [ -n "$resume" ]; then
  if [ -e "$CALLS.fail-resume" ] || ! [ -f "$HOME/.claude/projects/FOLDER/$resume.jsonl" ]; then
    echo "No conversation found with session ID: $resume" >&2; exit 1
  fi
  if [ -e "$CALLS.fail-resume-json" ]; then
    result '{"type": "result", "subtype": "success", "is_error": true, "result": "No conversation", "num_turns": 1}'
    exit 1
  fi
  if [ -e "$CALLS.fail-resume-setup" ]; then
    result '{"type": "result", "subtype": "success", "is_error": false, "terminal_reason": "turn_setup_failed", "num_turns": 1}'
    exit 0
  fi
  if [ -e "$CALLS.fail-resume-late" ]; then
    result '{"type": "result", "subtype": "error_during_execution", "is_error": true, "num_turns": 40}'; exit 1
  fi
  [ ! -e "$CALLS.timeout-resume" ] || exit 124
  echo "{\"resumed\": \"$resume\"}" >> "$HOME/.claude/projects/FOLDER/$resume.jsonl"
elif [ -e "$CALLS.fail-fresh" ]; then
  result '{"type": "result", "subtype": "error_during_execution", "is_error": true, "num_turns": 5}'; exit 1
fi
if [ -n "$id" ]; then
  mkdir -p "$HOME/.claude/projects/FOLDER"
  echo "{\"resumed\": \"$resume\"}" > "$HOME/.claude/projects/FOLDER/$id.jsonl"
fi
result '{"type": "result", "subtype": "success", "is_error": false, "result": "No findings.", "num_turns": 3}'
""".replace("FOLDER", FOLDER)
TIMEOUT = r"""#!/usr/bin/env bash
for a in "$@"; do case $a in --*) ;; *s) echo "${a%s}" >> "$CALLS.timeouts"; break ;; esac; done
exec /usr/bin/timeout "$@"
"""

# facts-review-run reads the agent's output with jq: without it every review fails (the runner image has no jq).
@unittest.skipUnless(shutil.which("jq"), "jq is not installed")
class Session(unittest.TestCase):
    def setUp(self):
        self.tmp = pathlib.Path(tempfile.mkdtemp(prefix="oft-test-"))
        self.addCleanup(shutil.rmtree, self.tmp)
        self.checkout, self.home, self.session, bin = (self.tmp / d for d in ("checkout", "home", "session", "bin"))
        for d in (self.checkout / "review", self.home, self.session, bin):
            d.mkdir(parents=True)
        # The run passes the agent none of the test's variables, so the stand-in's log path is written into it.
        (bin / "claude").write_text(AGENT.replace('"$CALLS', f'"{self.tmp}/calls'))
        (bin / "timeout").write_text(TIMEOUT.replace('"$CALLS', f'"{self.tmp}/calls'))
        for tool in ("claude", "timeout"):
            (bin / tool).chmod(0o755)
        (self.checkout / "review" / "changed.txt").write_text("M\tprojects/zlib/project.yaml\n")
        (self.checkout / "review" / "reviewed.txt").write_text(f"head={HEAD}\nbase_ref=main\nmerge_base={LAST}\n")

    def run_review(self, **environment):
        env = child_environment(str(self.home), PATH=f"{self.tmp / 'bin'}:{os.environ['PATH']}", PR="7",
                                REVIEW_SESSION=str(self.session))
        env.update(environment)
        return subprocess.run([RUN, "review"], cwd=self.checkout, env=env, capture_output=True, text=True)

    def last_review(self):
        (self.session / "session").write_text(f"id={OLD}\nhead={LAST}\ndir={FOLDER}\nasked={ASKED}\nbase=main\n")
        (self.session / f"{OLD}.jsonl").write_text("I found two wrong sizes.\n")
        (self.checkout / "review" / "since-last-review.diff").write_text("diff --git a/x b/x\n")

    def calls(self):
        return [call.split("\0") for call in (self.tmp / "calls").read_text().split("\0\0")[:-1]]

    def kept(self):
        fields = dict(line.split("=", 1) for line in (self.session / "session").read_text().splitlines())
        return fields, (self.session / f"{fields['id']}.jsonl").read_text()

    def test_a_later_review_resumes_the_same_conversation_and_reviews_only_the_new_diff(self):
        self.last_review()
        r = self.run_review()
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn(f"resuming the conversation {OLD} (the review of {LAST}), reviewing only {LAST}..{HEAD}", r.stdout)
        [call] = self.calls()
        self.assertEqual(call[call.index("--resume") + 1], OLD)
        self.assertNotIn("--fork-session", call)
        self.assertNotIn("--session-id", call)
        prompt = call[call.index("-p") + 1]
        self.assertIn("This review looks only at the diff since the head you last reviewed: "
                      f"review/since-last-review.diff holds the changes from {LAST} to {HEAD}, ", prompt)
        self.assertIn("Do not review again what the diff does not change: a new finding comes only from the diff.",
                      prompt)
        self.assertIn("drop the finding when they show that it no longer holds, and keep it otherwise", prompt)
        self.assertIn("to the facts files and to each reviewed fuzz target's provenance/", prompt)
        self.assertIn("Review that diff against review.md (read it again: main can have changed it)", prompt)
        self.assertNotIn("It is empty", prompt)
        # The kept conversation is the same one, under the same id, with this review added to it.
        self.assertEqual(self.kept(), ({"id": OLD, "head": HEAD, "dir": FOLDER, "asked": ASKED, "base": "main"},
                                       f'I found two wrong sizes.\n{{"resumed": "{OLD}"}}\n'))
        self.assertEqual(sorted(p.name for p in self.session.iterdir()), sorted(["session", f"{OLD}.jsonl"]))
        self.assertEqual((self.checkout / "review" / "comment.md").read_text(), "No findings.\n")

    def test_a_resumed_review_another_model_answered_is_not_published_or_tried_fresh(self):
        """The resumed try runs under facts-review-served too: another model answers it, so the review is not
        published, there is no fresh try, and the last conversation is left as it was."""
        self.last_review()
        (self.tmp / "calls.other-model").touch()
        r = self.run_review()
        self.assertEqual(r.returncode, 4, r.stdout + r.stderr)
        self.assertEqual(len(self.calls()), 1, "a fresh try after a review another model answered")
        self.assertIn("turn 1 was answered by other-b-1", r.stderr)
        self.assertIn("the review is not published: ", r.stderr)
        self.assertEqual((self.checkout / "review" / "comment.md").read_text(), "")
        self.assertEqual(self.tries(), [f"try 1 of 3 (looked only at the changes since commit {LAST[:12]}), not posted"])
        self.assertEqual((self.session / "session").read_text(),
                         f"id={OLD}\nhead={LAST}\ndir={FOLDER}\nasked={ASKED}\nbase=main\n")

    def tries(self):
        """tries.txt, each line of which the comment and the job summary must show: plain words only."""
        lines = (self.checkout / "review" / "tries.txt").read_text().splitlines()
        for line in lines:
            self.assertRegex(line, PLAIN)
        return lines

    def test_a_conversation_that_cannot_be_resumed_gives_a_fresh_review_that_is_try_1(self):
        """No conversation to load is a sure failure, not the chance death that the 3 tries are sized for."""
        for refusal in ("fail-resume", "fail-resume-json"):
            with self.subTest(refusal):
                self.setUp()
                self.last_review()
                (self.tmp / f"calls.{refusal}").touch()
                r = self.run_review()
                self.assertEqual(r.returncode, 0, r.stderr)
                turns = "-" if refusal == "fail-resume" else "1"
                self.assertIn(f"the resume of the conversation {OLD} ended at once (exit 1, {turns} turns): a fresh "
                              "review instead, which is try 1", r.stdout)
                resumed, fresh = self.calls()
                self.assertIn("--resume", resumed)
                self.assertNotIn("--resume", fresh)
                self.assertEqual(self.kept()[0]["id"], fresh[fresh.index("--session-id") + 1])
                [refused, review] = self.tries()
                # The line says how the try ended, not why: a resume that loaded and then failed at its first turn
                # ends the same way (OSSV-612 check a9, reader 5, item 4).
                # Two sentences, the second one how the agent ended (OSSV-612 check a9, reader 6, R6).
                self.assertTrue(refused.startswith(f"a resume of the review of {LAST[:12]} ended at once (at most 1 "
                                                   "turn, or no result within a minute) and is not counted as a try. "
                                                   "The review agent ended with exit status 1"), refused)
                self.assertEqual(review, "try 1 of 3, wrote a review after 3 turns and 0 seconds")


if __name__ == "__main__":
    unittest.main()
