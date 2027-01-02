"""tools/oft/ci/facts-review-served, which records what answered the facts review and whether it is the provider the
review asked for, and its two callers: facts-review-run, which runs the review agent through it, and
facts-review-comment, which posts the review only when the record shows the provider asked for.

Each stand-in agent prints events in the shapes the review agent's tool prints them (`--output-format stream-json
--verbose`): a `system` event, an `assistant` event for each content block of a response, with the response's model and
message id, and a `result` event whose `modelUsage` names the tool's provider."""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

from oft.tests.helpers import NO_HOME, REPO, child_environment

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_FOLDERS = ("/tools/oft/ci",)
TEST_NAMED = (
    "/.cl" "aude",
    "/oft",
    "/tools",
)
NO_ACTION_SKIP_REASONS = ("jq is not installed",)

CI = os.path.join(REPO, "tools", "oft", "ci")
SERVED = os.path.join(CI, "facts-review-served")
RUN = os.path.join(CI, "facts-review-run")
COMMENT = os.path.join(CI, "facts-review-comment")
ASKED = "anthropic/model-a-1"
REVIEW = "The facts hold.\n"
TOOL = "claude"   # the review agent's command, as facts-review-run calls it
HOST = "api.anthropic.com"
HEAD = f"asked {ASKED}\nendpoint {HOST}\n"   # the record's first lines, when the tool sends its requests to the API
# A stand-in agent: prints the events of the JSON list in $HOME/events.json, each on a line of its own as it comes; an
# item {"sleep": seconds} waits, {"exit": status} ends there, {"raw": text} prints the text as it is, and {"child":
# seconds} starts a process of its own that sleeps that long, as a tool the agent runs would. It writes its arguments
# to $HOME/argv.json, the names of its environment's variables to $HOME/environ.json, and its own process id and its
# child's to $HOME/pids.
FAKE_AGENT = r"""#!/usr/bin/env python3
import json, os, subprocess, sys, time
home = os.environ.get("HOME", "")
with open(os.path.join(home, "argv.json"), "w") as f:
    json.dump(sys.argv[1:], f)
with open(os.path.join(home, "environ.json"), "w") as f:
    json.dump(sorted(os.environ), f)
with open(os.path.join(home, "events.json")) as f:
    events = json.load(f)
pids = [os.getpid()]


def write_pids():
    with open(os.path.join(home, "pids.new"), "w") as f:
        f.write(" ".join(map(str, pids)))
    os.replace(os.path.join(home, "pids.new"), os.path.join(home, "pids"))


write_pids()
for event in events:
    if "sleep" in event:
        time.sleep(event["sleep"])
    elif "exit" in event:
        sys.exit(event["exit"])
    elif "raw" in event:
        print(event["raw"], flush=True)
    elif "child" in event:
        pids.append(subprocess.Popen(["sleep", str(event["child"])]).pid)
        write_pids()
    else:
        print(json.dumps(event), flush=True)
"""


def init():
    return {"type": "system", "subtype": "init", "model": "model-a-1", "apiKeySource": "none"}


def turn(n, model="model-a-1", blocks=1):
    """The events of the agent's turn n: one per content block, each with the response's model and message id."""
    message = {"id": f"msg_{n:04d}", "role": "assistant", "content": [{"type": "text", "text": "..."}]}
    if model is not None:
        message["model"] = model
    return [{"type": "assistant", "message": message, "parent_tool_use_id": None} for _ in range(blocks)]


def result(text=REVIEW, providers=("firstParty",), is_error=False, turns=2):
    usage = {f"model-a-1{'' if i == 0 else f'-{i}'}": {"canonicalModel": "model-a-1", "provider": p}
             for i, p in enumerate(providers)}
    return {"type": "result", "subtype": "success", "is_error": is_error, "result": text, "num_turns": turns,
            "modelUsage": usage}


def check(record, **variables):
    r = subprocess.run([sys.executable, SERVED, "check"], input=record, capture_output=True, text=True,
                       env=child_environment(NO_HOME, **variables))
    return r.returncode, r.stdout.strip()


class StandIn(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-served-")
        self.dir = os.path.realpath(self._tmp.name)
        self.bin = os.path.join(self.dir, "bin")
        os.mkdir(self.bin)
        self.review = os.path.join(self.dir, ".review")
        os.mkdir(self.review)

    def tearDown(self):
        self._tmp.cleanup()

    def agent(self, name, events):
        path = os.path.join(self.bin, name)
        with open(path, "w") as f:
            f.write(FAKE_AGENT)
        os.chmod(path, 0o755)
        with open(os.path.join(self.dir, "events.json"), "w") as f:
            json.dump(events, f)
        return path

    def read(self, name):
        with open(os.path.join(self.review, name)) as f:
            return f.read()


class Run(StandIn):
    """facts-review-served run: the record it writes, its exit status, and that it stops the agent at a turn another
    model answers."""

    def run_agent(self, events, asked=ASKED, **variables):
        agent = self.agent("agent", events)
        env = child_environment(self.dir, **variables)
        started = time.monotonic()
        r = subprocess.run([sys.executable, SERVED, "run", self.review, asked, "--", agent], env=env, cwd=self.dir,
                           capture_output=True, text=True, timeout=120)
        return r.returncode, r.stderr, time.monotonic() - started

    def test_the_provider_asked_for_answered_every_turn(self):
        events = [init()] + turn(1, blocks=2) + turn(2) + [result()]
        code, err, _ = self.run_agent(events)
        self.assertEqual(code, 0, err)
        self.assertEqual(self.read("served"), f"{HEAD}usage firstParty/model-a-1\nfirstParty/model-a-1 2\n")
        self.assertEqual(json.loads(self.read("review.json")), result())
        self.assertEqual(len(self.read("review.jsonl").splitlines()), len(events))
        self.assertEqual(check(self.read("served")), (0, "firstParty/model-a-1 (2 turns)"))

    def test_another_model_at_the_first_turn_stops_the_agent_at_once(self):
        events = [init()] + turn(1, "other-b-1") + [{"sleep": 100}] + turn(2) + [result()]
        code, err, seconds = self.run_agent(events)
        self.assertEqual(code, 4, err)
        self.assertLess(seconds, 60, "the agent was not stopped at its first turn")
        self.assertIn("turn 1 was answered by other-b-1, not model-a-1", err)
        self.assertEqual(self.read("served"), f"{HEAD}none/other-b-1 1\n")
        self.assertEqual(self.read("review.json"), "", "no result: an empty review.json, as `> review.json` left it")
        code, line = check(self.read("served"))
        self.assertEqual(code, 1)
        self.assertIn("but none/other-b-1 (1 turn) answered", line)

    def test_a_turn_that_names_no_model_stops_the_agent(self):
        events = [init()] + turn(1, None) + [{"sleep": 100}, result()]
        code, err, seconds = self.run_agent(events)
        self.assertEqual(code, 4, err)
        self.assertLess(seconds, 60)
        self.assertIn("turn 1 was answered by no model it named", err)
        self.assertEqual(self.read("served"), f"{HEAD}none/none 1\n")
        self.assertEqual(check(self.read("served"))[0], 3)

    def test_an_agent_that_fails_by_itself_keeps_its_status(self):
        events = [init()] + turn(1) + [{"exit": 7}]
        code, err, _ = self.run_agent(events)
        self.assertEqual(code, 7, err)
        self.assertEqual(self.read("served"), f"{HEAD}none/model-a-1 1\n")

    def test_an_endpoint_other_than_the_provider_s_own_starts_no_agent(self):
        """The tool calls its provider firstParty also when ANTHROPIC_BASE_URL names a proxy, which could answer with
        any model under any name (GateReview, finding 1): such a review is refused before the agent runs."""
        for variables, where in (({"ANTHROPIC_BASE_URL": "https://proxy.example/"}, "https:proxy.example"),
                                 ({"ANTHROPIC_BASE_URL": "http://api.anthropic.com"}, "http:api.anthropic.com"),
                                 ({"ANTHROPIC_BASE_URL": "https://api.anthropic.com:8443"},
                                  "https:api.anthropic.com:8443"),
                                 ({"ANTHROPIC_BASE_URL": "https:/" + "/x" + "@api.anthropic.com"},
                                  "https:api.anthropic.com+userinfo"),
                                 ({"ANTHROPIC_BASE_URL": "https://api.anthropic.com.proxy.example"},
                                  "https:api.anthropic.com.proxy.example"),
                                 ({"ANTHROPIC_BASE_URL": ""}, "none:none"),
                                 ({"ANTHROPIC_BASE_URL": "https://[::1"}, "unreadable-url"),
                                 ({"ANTHROPIC_BASE_URL": "https://api.anthropic.com:x"}, "unreadable-url"),
                                 ({"https_proxy": "http://proxy.example"}, "https_proxy"),
                                 ({"NODE_EXTRA_CA_CERTS": "/tmp/ca.pem"}, "NODE_EXTRA_CA_CERTS"),
                                 ({"NODE_TLS_REJECT_UNAUTHORIZED": "0"}, "NODE_TLS_REJECT_UNAUTHORIZED"),
                                 ({"SSL_CERT_FILE": "/tmp/ca.pem"}, "SSL_CERT_FILE"),
                                 ({"SSL_CERT_DIR": "/tmp/certs"}, "SSL_CERT_DIR"),
                                 ({"HTTP_PROXY": "http://proxy.example"}, "HTTP_PROXY"),
                                 ({"all_proxy": "socks5://proxy.example"}, "all_proxy"),
                                 ({"CLAUDE_CODE_EXTRA_BODY": '{"x": 1}'}, "CLAUDE_CODE_EXTRA_BODY"),
                                 ({"ANTHROPIC_BETAS": "x-2026-01-01"}, "ANTHROPIC_BETAS"),
                                 ({"CLAUDE_CODE_MANAGED_SETTINGS_PATH": "/tmp/managed"},
                                  "CLAUDE_CODE_MANAGED_SETTINGS_PATH"),
                                 ({"CLAUDE_CODE_REMOTE_SETTINGS_PATH": "/tmp/remote.json"},
                                  "CLAUDE_CODE_REMOTE_SETTINGS_PATH"),
                                 ({"CLAUDE_CODE_DISABLE_ADMIN_ENV_UNION": "1"}, "CLAUDE_CODE_DISABLE_ADMIN_ENV_UNION"),
                                 ({"CLAUDE_CODE_MOCK_REMOTE_SETTINGS": "1"}, "CLAUDE_CODE_MOCK_REMOTE_SETTINGS"),
                                 ({"ANTHROPIC_CUSTOM_HEADERS": "anthropic-beta: x"}, "ANTHROPIC_CUSTOM_HEADERS"),
                                 ({"CLAUDE_CODE_CUSTOM_OAUTH_URL": "https://claude.ai"},
                                  "CLAUDE_CODE_CUSTOM_OAUTH_URL"),
                                 ({"ANTHROPIC_UNIX_SOCKET": "/tmp/s"}, "ANTHROPIC_UNIX_SOCKET"),
                                 ({"CLAUDE_CODE_API_BASE_URL": "https://proxy.example"}, "CLAUDE_CODE_API_BASE_URL"),
                                 ({"_CLAUDE_CODE_ASSUME_FIRST_PARTY_BASE_URL": "1"},
                                  "_CLAUDE_CODE_ASSUME_FIRST_PARTY_BASE_URL"),
                                 ({"CLAUDE_CODE_USE_BEDROCK": "1"}, "CLAUDE_CODE_USE_BEDROCK"),
                                 ({"CLAUDE_CODE_USE_GATEWAY": "1", "ANTHROPIC_UNIX_SOCKET": "/s"},
                                  "ANTHROPIC_UNIX_SOCKET+CLAUDE_CODE_USE_GATEWAY")):
            with self.subTest(variables=variables):
                code, err, _ = self.run_agent([init()] + turn(1) + [result()], **variables)
                self.assertEqual(code, 4, err)
                self.assertIn(f"did not start the agent: the tool's environment or settings set {where}, which can "
                              f"send its requests elsewhere than {HOST}", err)
                self.assertFalse(os.path.exists(os.path.join(self.dir, "argv.json")), "the agent ran")
                self.assertEqual(self.read("served"), f"asked {ASKED}\nendpoint {where}\n")
                self.assertEqual(check(self.read("served"))[0], 1)

    def test_a_password_in_a_refused_base_url_is_never_shown(self):
        """The record, and so the log and the comment, name a refused URL's scheme, host and port, never its user or
        password (PubGateReview, S1)."""
        code, err, _ = self.run_agent([init()] + turn(1) + [result()],
                                      ANTHROPIC_BASE_URL="https://ci-bot:p4ssw0rdp4ssw0rd" + "@proxy.example:8443/v1")
        self.assertEqual(code, 4, err)
        self.assertEqual(self.read("served"), f"asked {ASKED}\nendpoint https:proxy.example:8443+userinfo\n")
        for text in (err, self.read("served"), check(self.read("served"))[1]):
            self.assertNotIn("p4ssw0rd", text)
            self.assertNotIn("ci-bot", text)


class Check(unittest.TestCase):
    def test_a_record_with_no_asked_line_is_not_attributable(self):
        self.assertEqual(check("firstParty/model-a-1 3\n")[0], 3)
        self.assertEqual(check("")[0], 3)

    def test_another_model_of_the_same_family_is_another_model(self):
        """The review asked for one model: another of its family (a fallback model, say) is another (PubGateReview,
        B1)."""
        for record in (f"{HEAD}firstParty/model-a-1 3\nfirstParty/model-b-2 1\n",
                       f"{HEAD}usage firstParty/model-b-2\nfirstParty/model-a-1 3\n",
                       f"{HEAD}firstParty/model-a-1-x 3\n", f"{HEAD}firstParty/modelx-a-1 3\n",
                       f"{HEAD}firstParty/model-a-1-2025010 3\n"):
            with self.subTest(record=record):
                self.assertEqual(check(record)[0], 1)


@unittest.skipUnless(shutil.which("jq"), "jq is not installed")
class RunScript(StandIn):
    """facts-review-run with a stand-in for the review agent's tool on PATH, under the command's name."""

    def review_run(self, events, **variables):
        self.agent(TOOL, events)
        with open(os.path.join(self.review, "changed.txt"), "w") as f:
            f.write("M\tprojects/zlib/project.yaml\n")
        env = child_environment(self.dir, PATH=self.bin + os.pathsep + os.environ["PATH"], PR="7",
                                REVIEW_MODEL="model-a-1", **variables)
        r = subprocess.run(["bash", RUN, ".review"], cwd=self.dir, env=env, capture_output=True, text=True,
                           timeout=120)
        return r.returncode, r.stdout + r.stderr

    def no_comment(self):
        """No review is in comment.md: it is not there, or empty."""
        path = os.path.join(self.review, "comment.md")
        self.assertFalse(os.path.exists(path) and os.path.getsize(path), "a comment was written")

    def test_a_review_the_provider_asked_for_answered_is_written_with_what_answered(self):
        events = [init()] + turn(1) + turn(2, blocks=2) + [result()]
        code, out = self.review_run(events)
        self.assertEqual(code, 0, out)
        self.assertEqual(self.read("comment.md").strip(), REVIEW.strip())
        self.assertIn(f"asked for {ASKED}, answered by firstParty/model-a-1 (2 turns),", out)
        with open(os.path.join(self.dir, "argv.json")) as f:
            argv = json.load(f)
        self.assertIn("--verbose", argv)
        self.assertEqual(argv[argv.index("--output-format") + 1], "stream-json")
        self.assertEqual(argv[argv.index("--model") + 1], "model-a-1")

    def test_a_review_another_model_answered_writes_no_comment(self):
        events = [init()] + turn(1, "other-b-1") + [{"sleep": 100}, result()]
        code, out = self.review_run(events)
        self.assertEqual(code, 4, out)
        self.assertIn("turn 1 was answered by other-b-1", out)
        self.no_comment()

    def test_a_base_url_of_a_proxy_starts_no_agent_and_writes_no_comment(self):
        code, out = self.review_run([init()] + turn(1) + [result()], ANTHROPIC_BASE_URL="https://proxy.example/v1")
        self.assertEqual(code, 4, out)
        self.assertIn("did not start the agent: the tool's environment or settings set https:proxy.example", out)
        self.assertFalse(os.path.exists(os.path.join(self.dir, "argv.json")), "the agent ran")
        self.no_comment()


class Comment(StandIn):
    """facts-review-comment: the review is posted only with a record that shows the provider asked for."""

    def comment(self, review, record=None, why="", **extra):
        path = os.path.join(self.dir, "review.md")
        with open(path, "w") as f:
            f.write(review)
        # PATH names this interpreter first, so the script's `env python3` is not a version manager's shim, which
        # would read the person's own configuration under this HOME (test_facts_review_scripts.Scripts).
        env = child_environment(self.dir, HEAD_SHA="a" * 40, BASE_REF="main",
                                PATH=os.path.dirname(sys.executable) + os.pathsep + os.environ["PATH"], **extra)
        if record is not None:
            env["SERVED"] = record
        r = subprocess.run(["bash", COMMENT, path, why], env=env, capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr)
        return r.stdout

    def test_a_review_the_provider_asked_for_answered_is_posted_with_what_answered(self):
        out = self.comment(REVIEW, f"{HEAD}usage firstParty/model-a-1\nfirstParty/model-a-1 112\n")
        self.assertIn(REVIEW, out)
        self.assertIn("The review agent's tool reported that firstParty/model-a-1 (112 turns) answered the review.", out)

    def test_a_review_another_provider_answered_is_not_posted(self):
        out = self.comment(REVIEW, f"{HEAD}firstParty/model-a-1 3\nfirstParty/other-b-1 2\n")
        self.assertNotIn(REVIEW.strip(), out)
        lines = out.strip().splitlines()
        self.assertEqual(lines[:2], ["<!-- facts-review -->", "## Facts review"])
        self.assertEqual(len([line for line in lines[2:] if line]), 1, out)
        self.assertIn("No review of commit aaaaaaaaaaaa against `main` is posted. The review asked for "
                      f"{ASKED}, which the tool calls firstParty/model-a-1, but firstParty/model-a-1 (3 turns), "
                      "firstParty/other-b-1 (2 turns) answered, and the tool's usage names nothing.", out)


if __name__ == "__main__":
    unittest.main()
