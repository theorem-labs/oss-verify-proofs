"""check_run.py (oft prove --post-check): the report of `oft prove` as the pull request check theorem/prove, a GitHub
check run on the change's head commit."""
import contextlib
import http.server
import json
import os
import subprocess
import sys
import tempfile
import threading
import unittest

from oft import check_run, classify, prove, symbols
from oft.tests.helpers import Tree, TreeCopy, bytecode_env, ready_for_copies
from oft.tests.test_contracts import LIB, contract_repo
from oft.tests.test_keys import TOOLS, UNIT

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/counterexample.yaml",
    "/tools/oft/schemas/harness.yaml",
    "/tools/oft/schemas/project.yaml",
    "/tools/oft/schemas/release.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_FOLDERS = (
    "/tools/oft/templates",
    "fixtures/findings",
    "fixtures/tree",
)
TEST_NAMED = (
    "/oft",
    "/tools/oft/check_run.py",
    ".",
)

BASE, HEAD = "a" * 40, "b" * 40
# the head commit of the pull request the check goes on (a commit of another repository than the report's)
SHA = "0123456789abcdef0123456789abcdef01234567"
# a token whose every display a test looks for, and the tokens no request may carry: empty, or with whitespace, a
# control character or a character outside ASCII
SECRET = "ghs_s3cr3tTOKENx9"
MALFORMED = ("", " ", SECRET + "\n", "\n" + SECRET, "ghs_s3cr3t TOKENx9", SECRET + "\t", "ghs_s3cr3t\x00TOKENx9",
             "ghs_s3cr3tTOKENé9", SECRET + "\r")


def report(*states, functions=(), unit=UNIT):
    """A Report of unit with one contract in each of states and one function of the plain build of each class in
    functions."""
    p, h = unit.split("/")
    lib = LIB.replace("zlib/checksum_fuzzer", "%s/%s" % (p, h))
    contracts = [{"file": "%s/Prog/c%d_c.v" % (lib, i), "state": s, "why": "stand-in", "base": None, "changed": None,
                  "references": [], "functions": []} for i, s in enumerate(states)]
    rows = []
    for i, cls in enumerate(functions):
        sym = symbols.Sym("f%d" % i, "func", 0x11270 + 16 * i, 8, "1e" * 32, "2d" * 32, "-",
                          "zlib/f.c:%d-%d" % (i, i + 1))
        rows.append(("plain", classify.Row(cls, ("f%d" % i,), None if cls == "added" else sym,
                                           None if cls == "removed" else sym)))
    counts = dict.fromkeys(classify.CLASSES, 0)
    for cls in functions:
        counts[cls] += 1
    return prove.Report(unit, BASE, HEAD, rows, contracts, counts)


class StandIn(http.server.BaseHTTPRequestHandler):
    """GitHub's REST API as far as one POST: records each request, with its target as the client sent it (not
    self.path, which http.server reduces from //repos/... to /repos/...), and answers with the server's reply for that
    target (server.replies), else its one reply; with the server's mode "cut", a Content-Length 100 bytes over the
    body, so the answer ends short, and with "garbage", a line that is no HTTP answer, holding SECRET."""

    def do_POST(self):
        body = self.rfile.read(int(self.headers["Content-Length"]))
        self.server.requests.append((self.command, self.requestline.split()[1],
                                     {k.lower(): v for k, v in self.headers.items()}, json.loads(body)))
        if self.server.mode == "garbage":
            self.wfile.write(b"garbage " + SECRET.encode() + b"\r\n")
            return
        status, headers, reply = self.server.replies.get(self.requestline.split()[1], self.server.reply)
        data = json.dumps(reply).encode()
        length = len(data) + (100 if self.server.mode == "cut" else 0)
        self.send_response(status)
        for k, v in dict(headers, **{"Content-Type": "application/json", "Content-Length": str(length)}).items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(data)

    def log_message(self, *args):
        pass


def created(repo, sha, check_id=4242):
    """GitHub's answer to a POST that made a check run: the check run, in the fields a create returns."""
    return {"id": check_id, "head_sha": sha, "node_id": "CR_stand-in", "external_id": "",
            "url": "https://api.github.com/repos/%s/check-runs/%d" % (repo, check_id),
            "html_url": "https://github.com/%s/runs/%d" % (repo, check_id), "details_url": "https://github.com/apps/x",
            "status": "completed", "conclusion": "success", "started_at": "2026-10-31T00:00:00Z",
            "completed_at": "2026-10-31T00:00:00Z", "output": {"title": "t", "summary": "s", "text": None,
                                                               "annotations_count": 0, "annotations_url": ""},
            "name": "theorem/prove: " + UNIT, "check_suite": {"id": 1}, "app": {"slug": "x"}, "pull_requests": []}


@contextlib.contextmanager
def github(status=201, reply=None, headers=None, mode=None, replies=None):
    """A stand-in for GitHub's REST API on a free local port: (the server, with .requests, and its base URL).  replies
    is {repository: (status, reply)} for the POSTs to that repository's /check-runs, each made check run's id 4242
    plus its place in replies."""
    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), StandIn)
    server.requests, server.mode = [], mode
    server.reply = (status, headers or {}, created("example/libreac", SHA) if reply is None else reply)
    server.replies = {"/repos/%s/check-runs" % repo: (s, {}, created(repo, SHA, 4242 + i) if r is None else r)
                      for i, (repo, (s, r)) in enumerate((replies or {}).items())}
    # serve_forever looks for shutdown() each poll_interval; its default, 0.5 s, made every exit wait that long
    thread = threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.05}, daemon=True)
    thread.start()
    try:
        yield server, "http://127.0.0.1:%d" % server.server_address[1]
    finally:
        server.shutdown()
        server.server_close()
        thread.join()


class Payload(unittest.TestCase):
    """check_run.payload: the check run `theorem/prove: <unit>`, completed, with a conclusion, a title that counts and
    the report's Markdown as its summary."""

    def test_no_work_is_success(self):
        """No contract predicts work, whatever functions moved or are identical, and also with no contract at all."""
        for r in (report("unchanged", "unchanged", functions=("moved", "identical")), report()):
            with self.subTest(contracts=len(r.contracts)):
                self.assertEqual(check_run.payload(r, SHA),
                                 {"name": "theorem/prove: zlib/checksum_fuzzer", "head_sha": SHA,
                                  "status": "completed", "conclusion": "success",
                                  "output": {"title": "0 contracts need work, 0 functions changed",
                                             "summary": prove.markdown(r), "text": text_of(r)}})

    def test_work_is_action_required(self):
        """A contract that needs work, whose own file changed, that is gone, or whose prediction cannot be made, beside
        an unchanged one and a data changed one."""
        for state in ("needs work", "changed contract", "removed", "unknown"):
            with self.subTest(state=state):
                r = report("unchanged", "data changed", state)
                got = check_run.payload(r, SHA)
                self.assertEqual((got["conclusion"], got["output"]["summary"]), ("action_required", prove.markdown(r)))

    def test_a_name_of_the_head_s_facts_stays_text(self):
        """A backtick in a name would close its code and let the rest be a link, an image or HTML in the check: each
        name is code whose fence is longer than any backtick run in it, and the why column escapes Markdown."""
        r = report("needs work", functions=("changed",))
        evil = "f`[x](https://evil.example)`|<img src=x>"
        r = r._replace(rows=[("plain", r.rows[0][1]._replace(names=(evil, "``g")))],
                       contracts=[dict(r.contracts[0], why="plain:%s changed" % evil)])
        md = prove.markdown(r)
        self.assertIn("| plain | changed | ``f`[x](https://evil.example)`\\|<img src=x>``, ``` ``g ``` |", md)
        self.assertIn("| plain:f\\`\\[x\\](https://evil.example)\\`\\|\\<img src=x\\> changed |", md)


def text_of(r):
    """The output.text the theorem CLI reads: the marker line, then the report's JSON alone in one fenced block."""
    return f"<!-- theorem-prove-json -->\n```json\n{json.dumps(prove.as_json(r), sort_keys=True)}\n```\n"


class Post(unittest.TestCase):
    """check_run.post: POST /repos/{repo}/check-runs with the token; the id of the check run GitHub made, and its page.
    A PostError holds the HTTP status of GitHub's refusal, or None when there was no answer."""

    def test_post_sends_the_payload(self):
        """Called with keywords, as the interface names them; also with an API base URL that ends in a slash."""
        payload = check_run.payload(report("needs work", functions=("changed",)), SHA)
        for slash in ("", "/"):
            with self.subTest(slash=slash), github() as (server, api):
                self.assertEqual(check_run.post(repo="example/libreac", payload=payload,
                                                token=check_run.Token("ghs_stand-in"), api=api + slash),
                                 (4242, "https://github.com/example/libreac/runs/4242"))
                self.assertEqual(len(server.requests), 1)
                method, path, headers, body = server.requests[0]
                self.assertEqual((method, path, body), ("POST", "/repos/example/libreac/check-runs", payload))
                self.assertEqual({k: headers.get(k) for k in ("authorization", "accept", "x-github-api-version",
                                                              "content-type")},
                                 {"authorization": "Bearer ghs_stand-in", "accept": "application/vnd.github+json",
                                  "x-github-api-version": "2022-11-28", "content-type": "application/json"})

    def test_an_unreachable_api_is_a_post_error(self):
        with github() as (_server, api):
            pass
        with self.assertRaises(check_run.PostError) as e:
            check_run.post("example/libreac", check_run.payload(report(), SHA), check_run.Token("ghs_stand-in"),
                           api=api)
        self.assertTrue(str(e.exception).startswith("POST /repos/example/libreac/check-runs: "), str(e.exception))
        self.assertIsNone(e.exception.status)

    def test_a_malformed_token_is_refused_once_and_not_shown(self):
        """A token with a newline once made http.client raise ValueError with the whole Authorization value.  The one
        check is check_run.Token's, which the command makes before the report; post sends nothing but a Token."""
        for token in MALFORMED:
            with self.subTest(token=token):
                with self.assertRaises(ValueError) as e:
                    check_run.Token(token)
                self.assertEqual(str(e.exception), "the token is empty or holds whitespace, a control character or a "
                                                   "non-ASCII character; it is not shown")
        with github() as (server, api):
            with self.assertRaises(TypeError) as e:
                check_run.post("example/libreac", check_run.payload(report(), SHA), "ghs\nstand-in", api=api)
            self.assertNotIn("stand-in", str(e.exception))
            self.assertEqual(server.requests, [])

    def test_github_s_answer_never_shows_the_token(self):
        """A refusal whose message, body or header quotes the token shows [token] in its place."""
        for status, reply, headers, says in (
                (403, {"message": "Bad credentials: " + SECRET}, {"X-Accepted-GitHub-Permissions": "checks=" + SECRET},
                 "HTTP 403: Bad credentials: [token] (the token needs checks=[token])"),
                (401, "Bearer %s is no token" % SECRET, {}, 'HTTP 401: "Bearer [token] is no token"'),
                (201, {"echo": SECRET}, {}, "HTTP 201 with no check run id")):
            with self.subTest(status=status), github(status, reply, headers) as (_server, api):
                with self.assertRaises(check_run.PostError) as e:
                    check_run.post("example/libreac", check_run.payload(report(), SHA), check_run.Token(SECRET),
                                   api=api)
                self.assertEqual(str(e.exception), "POST /repos/example/libreac/check-runs: " + says)

    def test_a_body_cut_to_200_characters_shows_no_part_of_the_token(self):
        """A refusal whose body has no message is shown cut to its first 200 characters.  The token is replaced before
        the cut, so a token that the cut splits leaves none of its characters."""
        for kept in range(1, len(SECRET)):
            # the stand-in sends the JSON string '"..."': the token starts at character 200 - kept of the body
            reply = "." * (199 - kept) + SECRET + "-" * 30
            with self.subTest(kept=kept), github(403, reply) as (_server, api):
                with self.assertRaises(check_run.PostError) as e:
                    check_run.post("example/libreac", check_run.payload(report(), SHA), check_run.Token(SECRET),
                                   api=api)
                self.assertEqual(str(e.exception), "POST /repos/example/libreac/check-runs: HTTP 403: "
                                 + ('"%s[token]%s"' % ("." * (199 - kept), "-" * 30))[:200])
                self.assertNotIn(SECRET[:kept], str(e.exception))


class OftChildren:
    """A test class whose tests run tools/oft in Python children: `python -B -m oft` (PostCheckCase), or
    tools/oft/ci/prove-pr, which imports oft, and the ./oft that ./theorem runs (test_prove_pr.Driver).  Two things are
    made once a class, in setUpClass, rather than by each test:
    - the tree they run over (prepare, a function of a fresh tree() that makes it and returns what the tests take from
      it, the class's `made`): each test, and each case of a test that takes a tree of its own, runs in a copy of it of
      its own (tree_copy), which it may write, made ready for its copies as test_keys.Prepared makes its trees
      (ready_for_copies): a copy of contract_repo's tree takes 0.12 to 0.19 s in the 4-CPU pod, where tree() and
      contract_repo take 0.5 s;
    - the bytecode of what those children import, in a cache of the class's own (bytecode), outside the checkout,
      which their environment names (PYTHONPYCACHEPREFIX).  Every one of them writes no bytecode (-B, prove-pr's own
      sys.dont_write_bytecode, ./oft's PYTHONDONTWRITEBYTECODE, and CI's for every process), so without the cache each
      compiles tools/oft and the standard library it imports afresh: `python3 -B -m oft prove` with an argument it
      refuses takes 1.0 s in the pod without the cache and 0.48 s with it, and prove-pr 0.82 s and 0.5 s; the tests of
      PostCheck and PostCheckRefusedBeforeTheReport start 34 such children, and Driver's 35.
    The class holds no test."""

    # the modules the children import, which the seed imports so that their bytecode is in the cache: oft's command
    # line (every module of tools/oft that `oft prove` and prove-pr import, the standard library's and PyYAML's with
    # them), and idna, which ./oft imports to find that the pinned packages are there (none where it is not installed)
    SEED = "import oft.__main__\ntry:\n    import idna\nexcept ImportError:\n    pass\n"

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        scratch = tempfile.TemporaryDirectory(prefix="oft-class-")
        cls.addClassCleanup(scratch.cleanup)
        cls.bytecode = os.path.join(scratch.name, "bytecode")
        # A child that has PYTHONPYCACHEPREFIX looks there for the bytecode of every module, the standard library's
        # too, and reads it although it writes none; so the seed, the one child that writes bytecode (bytecode_env),
        # writes it all there.  Python keeps a module's bytecode there under the path it imports the module from: the
        # seed takes tools/oft from where the children take it, this process's working directory or TOOLS
        # (PYTHONPATH, prove-pr's own sys.path, ./oft's).
        done = subprocess.run([sys.executable, "-c", cls.SEED], capture_output=True, text=True,
                              env=bytecode_env(cls.bytecode, PYTHONPATH=TOOLS))
        if done.returncode:
            raise AssertionError("the seed of the bytecode cache %s failed: %s" % (cls.bytecode, done.stderr[-2000:]))
        cls.prepared = Tree()
        cls.addClassCleanup(cls.prepared.close)
        cls.made = cls.prepare(cls.prepared)
        ready_for_copies(cls.prepared)

    def tree_copy(self):
        """A copy of the class's tree, the test's or the case's own (helpers.TreeCopy), which the test closes, or
        leaves to a `with` statement."""
        return TreeCopy(self.prepared.root)


class PostCheckCase(OftChildren):
    """`oft prove --post-check OWNER/REPO@SHA`: the report to stdout, and the check run on that commit, with the token
    in GH_TOKEN, at GITHUB_API_URL (GitHub's own variable for its API; https://api.github.com when unset).  Each
    --post-check and --post-check-optional is posted, the --post-check ones first, each in the order given; a refusal
    stops no other post.  The exit status is 1 when a post failed, except a --post-check-optional one that GitHub
    refused with 403 or 404 (the App is not installed there, or may not write checks): that is a warning.

    The tree of every test is a copy of contract_repo's (OftChildren), whose one commit (made) is the base and the
    head of the change of every test but one; the report of that change, which several tests compare the command's
    with, is made once a class, at its first use (unchanged), on the class's tree, of which each test's is a copy.

    The 13 tests of these classes start 34 `python -B -m oft prove`.  With the tree made once and the children's
    bytecode in a cache (OftChildren), 23 of those children take 0.5 s each in the pod to refuse an argument before the
    report, and the other 11 1.4 s each with the report, and the tests took 52 to 66 s in the pod as one class while
    other work loaded it, where a class has 60 s on CI's runner; so they are in two classes: PostCheck, the posts, 22
    to 25 s under the same load, and PostCheckRefusedBeforeTheReport, what the command refuses before the report, 16 to
    20 s.  The class holds no test."""

    prepare = staticmethod(contract_repo)

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls._unchanged = None

    def unchanged(self):
        """The report of UNIT on the class's commit against itself, made once a class, for the first test that asks."""
        if self._unchanged is None:
            type(self)._unchanged = prove.report(self.prepared.root, UNIT, self.made, self.made)
        return self._unchanged

    def prove(self, t, *args, **env):
        return subprocess.run([sys.executable, "-B", "-m", "oft", "--root", t.root, "prove", UNIT, *args],
                              capture_output=True, text=True,
                              env=dict({k: v for k, v in os.environ.items() if k not in ("GH_TOKEN", "GITHUB_API_URL")},
                                       PYTHONPATH=TOOLS, PYTHONPYCACHEPREFIX=self.bytecode, **env))


class PostCheck(PostCheckCase, unittest.TestCase):
    """The posts of `oft prove --post-check` (PostCheckCase): the report and each check run, GitHub's refusals of a
    post, a refusal that quotes the token, the API's URL when GITHUB_API_URL is unset or empty, and the modules that
    import check_run.py."""

    def test_a_refused_post_fails_after_the_report(self):
        with self.tree_copy() as t:
            head = self.made
            with github(403, {"message": "Resource not accessible by integration"},
                        {"X-Accepted-GitHub-Permissions": "checks=write"}) as (_server, api):
                done = self.prove(t, "--base", head, "--head", head, "--post-check", "example/libreac@" + SHA,
                                  GH_TOKEN="ghs_stand-in", GITHUB_API_URL=api)
            self.assertEqual((done.returncode, done.stdout), (1, prove.markdown(self.unchanged())))
            self.assertEqual(done.stderr, "FAIL oft prove --post-check: POST /repos/example/libreac/check-runs: HTTP "
                                          "403: Resource not accessible by integration (the token needs "
                                          "checks=write)\n")

    def test_a_refusal_that_quotes_the_token_does_not_show_it(self):
        with self.tree_copy() as t:
            head = self.made
            with github(401, {"message": "Bad credentials for " + SECRET}) as (_server, api):
                done = self.prove(t, "--base", head, "--head", head, "--post-check", "example/libreac@" + SHA,
                                  GH_TOKEN=SECRET, GITHUB_API_URL=api)
            self.assertEqual((done.returncode, done.stderr),
                             (1, "FAIL oft prove --post-check: POST /repos/example/libreac/check-runs: HTTP 401: Bad "
                                 "credentials for [token]\n"))
            self.assertNotIn(SECRET, done.stdout + done.stderr)


class PostCheckRefusedBeforeTheReport(PostCheckCase, unittest.TestCase):
    """What `oft prove --post-check` and --post-check-optional refuse before the report, and so post nothing
    (PostCheckCase): no token in GH_TOKEN, a malformed one, and a commit to post on that is not OWNER/REPO@SHA with a
    full commit id."""

    def test_post_check_without_a_token_fails_before_the_report(self):
        with self.tree_copy() as t:
            head = self.made
            for flag in ("--post-check", "--post-check-optional"):
                with self.subTest(flag=flag), github() as (server, api):
                    done = self.prove(t, "--base", head, "--head", head, flag, "example/libreac@" + SHA,
                                      GITHUB_API_URL=api)
                self.assertEqual((done.returncode, done.stdout, done.stderr, server.requests),
                                 (1, "FAIL oft prove: %s needs a token in GH_TOKEN\n" % flag, "", []))

    def test_a_malformed_gh_token_fails_before_the_report_and_is_not_shown(self):
        """Each malformed token an environment can hold (not an empty one, which is none, nor one with a NUL)."""
        with self.tree_copy() as t:
            head = self.made
            for token in (k for k in MALFORMED if k and "\x00" not in k):
                with self.subTest(token=token), github() as (server, api):
                    done = self.prove(t, "--base", head, "--head", head, "--post-check", "example/libreac@" + SHA,
                                      GH_TOKEN=token, GITHUB_API_URL=api)
                    self.assertEqual((done.returncode, done.stdout, done.stderr, server.requests),
                                     (1, "FAIL oft prove: GH_TOKEN holds whitespace, a control character or a "
                                         "non-ASCII character; it is not shown\n", "", []))

    def test_post_check_is_owner_repo_at_a_full_commit_id(self):
        with self.tree_copy() as t:
            head = self.made
            for flag in ("--post-check", "--post-check-optional"):
                for bad in ("example/libreac", "example/libreac@" + SHA[:12], "example@" + SHA, "../libreac@" + SHA,
                            "example/..@" + SHA, "example/libreac/x@" + SHA, "example/libreac@" + SHA.upper()):
                    with self.subTest(flag=flag, bad=bad):
                        done = self.prove(t, "--base", head, "--head", head, flag, bad, GH_TOKEN="ghs_stand-in")
                        self.assertEqual((done.returncode, done.stdout), (2, ""))
                        self.assertIn("%s: not OWNER/REPO@SHA" % flag, done.stderr)


if __name__ == "__main__":
    unittest.main()
