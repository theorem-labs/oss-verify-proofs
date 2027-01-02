"""tools/oft/ci/facts-review-run and facts-review-gather, and the review cache of facts-review.yml: a review that does
not finish says why, in the job's log and in the comment, and gather fetches only what it gathers.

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
from oft.tests.helpers import REPO, add_git_config, child_environment
from oft.tests.test_facts_review_gate import API, FAKE_GH, GATHER, HAVE_WORKFLOW, NO_WORKFLOW, WORKFLOW

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_FOLDERS = ("/tools/oft/ci",)
TEST_NAMED = (
    "/.gitattributes",
    "/docs",
    "/docs/facts.md",
    "/oft",
    "/release.yaml",
    "/tools",
    ".",
)
NO_ACTION_SKIP_REASONS = (
    "jq is not installed",
    "jq or git is not installed",
)
CUT_SKIP_REASONS = ("no .github/workflows/facts-review.yml: the internal repository alone has it",)

RUN = os.path.join(REPO, "tools", "oft", "ci", "facts-review-run")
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


def write(path, text, mode=None):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write(text)
    if mode:
        os.chmod(path, mode)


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

    def test_an_error_result_fails_whatever_the_exit_status(self):
        rc, _, err, why = self.run_review(dict(MAX_TURNS, subtype="error_during_execution",
                                               errors=["the stream ended"]), 0)
        self.assertEqual(rc, 1, err)
        self.assertIn("the stream ended", err)
        self.assertEqual(why, "the review agent ended 3 tries without a review\n")
        self.assertIn("exit status 0 after 201 turns and 845 seconds, with a result of the kind error_during_execution",
                      self.tries()[-1])

    def test_a_review_writes_the_comment(self):
        rc, out, err, why = self.run_review({"type": "result", "subtype": "success", "is_error": False,
                                             "num_turns": 56, "duration_ms": 276000, "result": "No findings."}, 0)
        self.assertEqual(rc, 0, err)
        self.assertIsNone(why)
        with open(os.path.join(self.dir, ".review", "comment.md")) as f:
            self.assertEqual(f.read(), "No findings.\n")
        self.assertIn("success after 56 turns and 276 seconds", out)


@unittest.skipUnless(HAVE_WORKFLOW, NO_WORKFLOW)
class FailureStepTest(unittest.TestCase):
    """The cache of facts-review.yml: the review job reads it, and the keep job alone writes it."""

    def setUp(self):
        self.jobs = yamlio.load_file(WORKFLOW)["jobs"]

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


if __name__ == "__main__":
    unittest.main()
