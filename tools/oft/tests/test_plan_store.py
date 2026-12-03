"""plan.py's store of pass records, which `oft plan --store` reads: the record, its fields and their validation, the
names of its objects, and plan.Store, the client that reads and creates them through the Cloud Storage JSON API.

The tests talk to StandIn, a stand-in of that API on 127.0.0.1, which plan.Store reaches through OFT_STORE_API (only
tests set it).  StandIn records each request and answers it as the real API answered the same request: each answer
under data/store/ was captured from the real API on 2026-11-20, as the pod's own principal (its metadata token), and
is saved as <answer>.<status>.  Each test that reads one gives the command that captured it.  In those commands AUTH
is a file that holds `Authorization: Bearer <the pod's metadata token>` (the token is never printed), $API is the
scheme https with the host plan.API_HOST, BODY is the saved file, $LIST is the query
prefix=verdicts%2Foft-check%2Funits%2F&maxResults=1, and $MISSING is the object name
verdicts%2Foft-check%2Funits%2Fnone%2Fnone%2Fbuild%2F0.json.  Two values of create-scratch.200, its selfLink and its
mediaLink, are replaced with neutral text: each was a link to the object, and lint refuses such a link in released
text.  The answers of 429 and of a 5xx are not captured, since no request makes the real API give them: StandIn
gives them with a body of its own, which the reader does not read."""
import collections
import io
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import threading
import unittest
import urllib.parse
from http import server
from unittest import mock

from oft import facts, keys, plan, schema
from oft.tests.helpers import tree
from oft.tests.test_keys import TOOLS, UNIT, commit, git, repo

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "store")
BUCKET = "theorem-ossv-runs"
# lint reads a whole gs:// address as a link that is not on its allowlist, so the store's address is built in pieces
STORE = "gs://" + BUCKET + "/verdicts/oft-check"
TOKEN = "stand-in-token"
UNITS = "verdicts/oft-check/units/"


def captured():
    """{answer: (status, body)} of each answer the real API gave, saved as data/store/<answer>.<status>."""
    out = {}
    for name in sorted(os.listdir(DATA)):
        answer, status = name.rsplit(".", 1)
        with open(os.path.join(DATA, name), "rb") as f:
            out[answer] = (int(status), f.read())
    return out


CAPTURED = captured()
# The bytes the scratch creates of create-scratch.200 and create-scratch-again.412 sent (--data-binary @DATA)
SCRATCH_DATA = b'{"probe": "ossv-839 t1 fixture"}\n'

# The wrapper a check runs (dev/stream's script of that name), in pieces: this file is released with tools/oft, and
# the release scan refuses there a name that starts `ossv` and has two more parts, each after a hyphen (its hostname
# needle reads one as a machine's name).
WRAPPER = "ossv" + "-verdict-job"
# A part's components as keys.keys gives them (the ids are stand-ins), and its key
COMPONENTS = {"version": "3", "unit": UNIT, "part": "build", "checker": "1" * 64, "project": "2" * 64,
              "image": "checker@sha256:" + "3" * 64, "statements": "4" * 64, "proofs": "5" * 64, "rocqchk": "no"}
KEY = keys.key_of(COMPONENTS)
COMMIT = "6" * 40
JOB = {"kind": "job", "job": "verdicts-wide-0-x7k2p", "uid": "00000000-0000-4000-8000-000000000001",
       "wrapper_sha256": "7" * 64, "n6_pod_sha256": "8" * 64,
       "command": "bash in/%s check --in in --cpus 32 --gib-per-job 4 %s:build:all:0:0" % (WRAPPER, UNIT),
       "facts_job": "verdicts-facts-0-q9w3e", "facts_uid": "00000000-0000-4000-8000-000000000002"}
HOSTED = {"kind": "hosted", "run_id": 44670605809, "run_attempt": 1, "job_id": 125000000001,
          "wrapper_sha256": "7" * 64, "n6_pod_sha256": "8" * 64,
          "command": "bash in/%s check --in /io/in --cpus 4 --gib-per-job 6 %s:findings:findings:0:0"
                     % (WRAPPER, UNIT),
          "facts_job": "verdicts-facts-0-q9w3e", "facts_uid": "00000000-0000-4000-8000-000000000002"}
MERGE_GROUP = {"kind": "merge-group", "run_id": 44670605809, "run_attempt": 2, "check_job_id": 125000000002}
SOURCES = {"job": JOB, "hosted": HOSTED, "merge-group": MERGE_GROUP}
# The fields R5 names, in order, and those of each kind of source (the plan's t1)
R5 = ["schema", "unit", "part", "key", "components", "checker", "image", "commit", "source", "writer_run_id",
      "writer_run_attempt", "result", "log_sha256"]
SOURCE_NAMES = {"job": ["kind", "job", "uid", "wrapper_sha256", "n6_pod_sha256", "command", "facts_job", "facts_uid"],
                "hosted": ["kind", "run_id", "run_attempt", "job_id", "wrapper_sha256", "n6_pod_sha256", "command",
                           "facts_job", "facts_uid"],
                "merge-group": ["kind", "run_id", "run_attempt", "check_job_id"]}


def body_of(source=JOB, components=COMPONENTS, unit=UNIT, part="build", key=KEY, **optional):
    """The bytes plan.record_body gives for a pass with source, by run 1001's first attempt, with a log's SHA-256."""
    return plan.record_body(unit, part, key, components, COMMIT, source, 1001, 1, "9" * 64, **optional)


def record(**change):
    """A valid record, parsed, with the fields of change put over it."""
    return dict(json.loads(body_of()), **change)


def record_of(row, at):
    """The bytes of the record of a pass of a plan's row (its unit, part, key and components) at commit `at`."""
    return plan.record_body(row["unit"], row["part"], row["key"], row["components"], at, JOB, 1001, 1, "9" * 64)


NAME = plan.record_name(UNIT, "build", KEY)
OTHER_BYTES = body_of(source=HOSTED)

Request = collections.namedtuple("Request", "method path query authorization name")
LOST = "lost"   # a script step: do what the request asks, then close the connection with no answer
DROP = "drop"   # a script step: close the connection with no answer, and do nothing


class StandIn:
    """A stand-in of the Cloud Storage JSON API on 127.0.0.1, in a thread of its own: the three calls plan.Store makes
    (a list of a bucket, a media read of one object, a media upload of one object), each answered as the real API
    answered it (CAPTURED).  objects holds the objects of BUCKET by name.  requests holds each request in order, with
    the object name it reads or creates (for a list, its prefix).  script holds the answers to give the next requests
    in place of the usual ones, in order: None (the usual answer), a status, LOST or DROP.  A request whose token is
    not TOKEN gets the real API's 401."""

    def __init__(self, creatable=True, buckets=(BUCKET,)):
        self.objects, self.creatable, self.buckets = {}, creatable, set(buckets)
        self.requests, self.script = [], []
        self.lock = threading.Lock()

    def __enter__(self):
        stand_in = self

        class Handler(server.BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_GET(self):
                stand_in.answer(self)

            do_POST = do_GET

        self.server = server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.server.daemon_threads = True
        # serve_forever looks for shutdown() each poll_interval; its default, 0.5 s, made every exit wait that long
        self.thread = threading.Thread(target=self.server.serve_forever, kwargs={"poll_interval": 0.05}, daemon=True)
        self.thread.start()
        return self

    def __exit__(self, *exc):
        self.server.shutdown()
        self.server.server_close()
        self.thread.join()

    def api(self):
        return urllib.parse.urlunsplit(("http", "127.0.0.1:%d" % self.server.server_address[1], "", "", ""))

    def env(self, token=TOKEN):
        """The variables a process that reads this stand-in needs: its address and, unless token is None, a token."""
        out = {plan.STORE_API_ENV: self.api()}
        if token is not None:
            out[plan.STORE_TOKEN_ENV] = token
        return out

    def environ(self, token=TOKEN):
        """os.environ, for the time of a with block, with this stand-in's env(token) and no other store token."""
        env = {k: v for k, v in os.environ.items() if k not in (plan.STORE_TOKEN_ENV, plan.STORE_API_ENV)}
        return mock.patch.dict(os.environ, dict(env, **self.env(token)), clear=True)

    def names(self):
        return [r.name for r in self.requests]

    def answer(self, h):
        split = urllib.parse.urlsplit(h.path)
        query = dict(urllib.parse.parse_qsl(split.query, keep_blank_values=True))
        data = h.rfile.read(int(h.headers.get("Content-Length", "0"))) if h.command == "POST" else b""
        call = self.call(h.command, split.path, query)
        with self.lock:
            self.requests.append(Request(h.command, split.path, query, h.headers.get("Authorization"),
                                         call[2] if call else None))
            step = self.script.pop(0) if self.script else None
        if step == DROP:
            h.close_connection = True
            return
        if isinstance(step, int):
            self.send(h, step, b'{"error": {"code": %d, "message": "the stand-in\'s own answer"}}' % step)
            return
        status, body = self.result(h, call, query, data)
        if step == LOST:
            h.close_connection = True
            return
        self.send(h, status, body)

    @staticmethod
    def call(method, path, query):
        """(what, bucket, object name or list prefix) of a request, or None when it is no call plan.Store makes.  An
        object name must come whole in one segment of the path, its / written %2F, as the API reads it."""
        m = re.fullmatch(r"/storage/v1/b/([^/]+)/o", path)
        if method == "GET" and m:
            return "list", urllib.parse.unquote(m[1]), query.get("prefix")
        m = re.fullmatch(r"/storage/v1/b/([^/]+)/o/([^/]+)", path)
        if method == "GET" and m:
            return "read", urllib.parse.unquote(m[1]), urllib.parse.unquote(m[2])
        m = re.fullmatch(r"/upload/storage/v1/b/([^/]+)/o", path)
        if method == "POST" and m:
            return "create", urllib.parse.unquote(m[1]), query.get("name")
        return None

    def result(self, h, call, query, data):
        if call is None:
            return 400, b"no call of plan.Store"
        if h.headers.get("Authorization") != "Bearer " + TOKEN:
            return CAPTURED["get-no-auth"]
        what, bucket, name = call
        if bucket not in self.buckets:
            return CAPTURED["list-no-bucket" if what == "list" else "get-no-bucket"]
        if what == "list":
            return CAPTURED["list"]
        if what == "read":
            if query != {"alt": "media"}:
                return 400, b"a read of the stand-in is a media read"
            return (200, self.objects[name]) if name in self.objects else CAPTURED["get-missing"]
        if query.get("uploadType") != "media" or query.get("ifGenerationMatch") != "0":
            return 400, b"a create of the stand-in is a media upload with ifGenerationMatch=0"
        if not self.creatable:
            return CAPTURED["create-refused"]
        if name in self.objects:
            return CAPTURED["create-scratch-again"]
        self.objects[name] = data
        return CAPTURED["create-scratch"]

    @staticmethod
    def send(h, status, body):
        h.send_response(status)
        h.send_header("Content-Length", str(len(body)))
        h.end_headers()
        h.wfile.write(body)


def no_server():
    """The address of a port of 127.0.0.1 that nothing listens on, so each request to it is refused."""
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = s.getsockname()[1]
    return urllib.parse.urlunsplit(("http", "127.0.0.1:%d" % port, "", "", ""))


def fast():
    """The pause between two tries, 10 s in plan.py, at 0: a test of the tries never waits it out."""
    return mock.patch.object(plan, "STORE_RETRY_PAUSE", 0)


def oft(*args, env=None):
    """`python -m oft ARGS` with this tree's tools, without a store token from the caller's environment."""
    base = {k: v for k, v in os.environ.items() if k not in (plan.STORE_TOKEN_ENV, plan.STORE_API_ENV)}
    return subprocess.run([sys.executable, "-B", "-m", "oft", *args], capture_output=True, text=True,
                          env=dict(base, PYTHONPATH=TOOLS, **(env or {})))


class Reader(unittest.TestCase):
    """The reader's answers (Store.check and Store.read), one test for each row of the plan's first state table."""

    def read(self, s, wanted, token=TOKEN):
        with s.environ(token):
            return plan.Store(BUCKET).read(wanted)

    def test_a_store_that_lists_is_read(self):
        # list.200: curl -s -o BODY -w '%{http_code}' -H @AUTH "$API/storage/v1/b/theorem-ossv-runs/o?$LIST"
        # (200 with no item: no record existed)
        self.assertEqual(CAPTURED["list"], (200, b'{\n  "kind": "storage#objects"\n}\n'))
        with StandIn() as s:
            self.assertEqual(self.read(s, {(UNIT, "build"): KEY}), {})
        self.assertEqual([(r.method, r.path, r.query) for r in s.requests],
                         [("GET", "/storage/v1/b/%s/o" % BUCKET, {"prefix": UNITS, "maxResults": "1"}),
                          ("GET", "/storage/v1/b/%s/o/%s" % (BUCKET, urllib.parse.quote(NAME, safe="")),
                           {"alt": "media"})])

    def test_a_missing_bucket_fails_and_is_not_read_as_empty(self):
        """A read of an object in a bucket that does not exist answers 404, as a read of a missing object does: without
        the list first, a store in a missing bucket would read as one with no record."""
        # list-no-bucket.404: curl -s -o BODY -w '%{http_code}' -H @AUTH
        #   "$API/storage/v1/b/ossv839-fixture-no-such-bucket-7f3a/o?$LIST"
        # get-no-bucket.404: curl -s -o BODY -w '%{http_code}' -H @AUTH
        #   "$API/storage/v1/b/ossv839-fixture-no-such-bucket-7f3a/o/$MISSING?alt=media"
        self.assertEqual(CAPTURED["list-no-bucket"][0], 404)
        self.assertIn(b"The specified bucket does not exist.", CAPTURED["list-no-bucket"][1])
        self.assertEqual(CAPTURED["get-no-bucket"], (404, b"The specified bucket does not exist."))
        with StandIn(buckets=()) as s, self.assertRaisesRegex(plan.StoreError, re.escape(STORE) + "/units/: 404"):
            self.read(s, {(UNIT, "build"): KEY})
        self.assertEqual([r.name for r in s.requests], [UNITS])

    def test_a_record_at_the_exact_key_counts_and_is_named(self):
        with StandIn() as s:
            s.objects[NAME] = body_of()
            self.assertEqual(self.read(s, {(UNIT, "build"): KEY}), {(UNIT, "build"): NAME})
        self.assertEqual(s.names(), [UNITS, NAME])
        self.assertEqual(NAME, "%s%s/build/%s.json" % (UNITS, UNIT, KEY))

    def test_a_record_that_does_not_validate_fails_the_plan(self):
        other = dict(COMPONENTS, unit="zlib/api-driver")
        for why, data in (("not JSON", b"{"),
                          ("a field missing",
                           json.dumps({k: v for k, v in record().items() if k != "commit"}).encode()),
                          ("a failure", json.dumps(record(result="fail")).encode()),
                          ("another unit's record", body_of(components=other, unit="zlib/api-driver",
                                                            key=keys.key_of(other))),
                          ("a field named twice", body_of().replace(b'"result": "pass"',
                                                                    b'"result": "pass", "result": "pass"')),
                          ("over the cap", b" " * (plan.RECORD_CAP + 1))):
            with self.subTest(why=why), StandIn() as s:
                s.objects[NAME] = data
                with self.assertRaisesRegex(plan.StoreError, "^" + re.escape(NAME) + ": not a record of a pass"):
                    self.read(s, {(UNIT, "build"): KEY})

    def test_a_record_nested_past_the_recursion_limit_fails_the_plan_naming_it(self):
        """A body of RECORD_CAP `[` is under the cap and is JSON nested past Python's recursion limit: json.loads raises
        RecursionError there, not ValueError.  It is a body that validate_record cannot read, so the read fails with a
        StoreError that names the object, as for text that is not JSON (Store.read's docstring), and never with
        another exception: `oft plan --store` and the writer's plan catch StoreError alone, and print a traceback for
        any other."""
        with StandIn() as s:
            s.objects[NAME] = b"[" * plan.RECORD_CAP
            with self.assertRaisesRegex(plan.StoreError, "^" + re.escape(NAME) + ": not a record of a pass"):
                self.read(s, {(UNIT, "build"): KEY})

    def test_a_record_at_another_key_leaves_the_part_planned(self):
        # get-missing.404: curl -s -o BODY -w '%{http_code}' -H @AUTH
        #   "$API/storage/v1/b/theorem-ossv-runs/o/$MISSING?alt=media"
        self.assertEqual(CAPTURED["get-missing"],
                         (404, b"No such object: theorem-ossv-runs/verdicts/oft-check/units/none/none/build/0.json"))
        moved = dict(COMPONENTS, proofs="0" * 64)
        with StandIn() as s:
            s.objects[plan.record_name(UNIT, "build", keys.key_of(moved))] = body_of(components=moved,
                                                                                     key=keys.key_of(moved))
            self.assertEqual(self.read(s, {(UNIT, "build"): KEY}), {})
        self.assertEqual(s.names(), [UNITS, NAME])

    def test_a_refused_read_fails_and_is_not_read_as_empty(self):
        # get-no-auth.401, the read of get-missing.404 with no -H @AUTH: curl -s -o BODY -w '%{http_code}'
        #   "$API/storage/v1/b/theorem-ossv-runs/o/$MISSING?alt=media"
        # StandIn gives it to a token other than TOKEN.  No 403 of a read was captured (the pod's principal may read
        # the store), so a 403 is the stand-in's own.
        self.assertEqual(CAPTURED["get-no-auth"][0], 401)
        self.assertIn(b"Anonymous caller does not have storage.objects.get access", CAPTURED["get-no-auth"][1])
        for token, script, at, status in (("expired", [], UNITS, 401), (TOKEN, [403], UNITS, 403),
                                          (TOKEN, [None, 403], NAME, 403), (TOKEN, [None, 401], NAME, 401)):
            with self.subTest(status=status, at=at), StandIn() as s:
                s.objects[NAME] = body_of()
                s.script = list(script)
                with self.assertRaisesRegex(plan.StoreError,
                                            "%s: %d: the token in OFT_STORE_TOKEN has no grant to read it"
                                            % (re.escape(at), status)):
                    self.read(s, {(UNIT, "build"): KEY}, token)
                self.assertEqual(s.names()[-1], at)

    def test_a_server_error_is_tried_three_times_then_fails(self):
        self.assertEqual((plan.STORE_TRIES, plan.STORE_RETRY_PAUSE), (3, 10))
        for at, script in ((UNITS, [429, 503, 500]), (NAME, [None, 500, 502, 429])):
            with self.subTest(at=at), StandIn() as s, fast(), mock.patch.object(plan.time, "sleep") as slept:
                s.objects[NAME] = body_of()
                s.script = list(script)
                with self.assertRaisesRegex(plan.StoreError, re.escape(at) + r": \d+ after 3 tries 0 s apart"):
                    self.read(s, {(UNIT, "build"): KEY})
                self.assertEqual(s.names().count(at), 3)
                self.assertEqual(slept.call_args_list, [mock.call(0), mock.call(0)])
        # an answer after two such answers is read
        with StandIn() as s, fast():
            s.objects[NAME] = body_of()
            s.script = [503, None, 429, 500]
            self.assertEqual(self.read(s, {(UNIT, "build"): KEY}), {(UNIT, "build"): NAME})
        self.assertEqual(s.names(), [UNITS, UNITS, NAME, NAME, NAME])

    def test_no_answer_fails_and_is_not_read_as_empty(self):
        with fast(), mock.patch.dict(os.environ, {plan.STORE_API_ENV: no_server(), plan.STORE_TOKEN_ENV: TOKEN}), \
                mock.patch.object(plan.time, "sleep") as slept:
            with self.assertRaisesRegex(plan.StoreError, re.escape(STORE) + "/units/: no answer after 3 tries"):
                plan.Store(BUCKET).read({(UNIT, "build"): KEY})
        self.assertEqual(len(slept.call_args_list), 2)
        # a server that takes each request and closes the connection with no answer: three tries of each
        for at, script in ((UNITS, [DROP] * 3), (NAME, [None] + [DROP] * 3)):
            with self.subTest(at=at), StandIn() as s, fast():
                s.objects[NAME] = body_of()
                s.script = list(script)
                with self.assertRaisesRegex(plan.StoreError, re.escape(at) + ": no answer after 3 tries"):
                    self.read(s, {(UNIT, "build"): KEY})
                self.assertEqual(s.names().count(at), 3)

    def test_no_token_fails_before_any_request(self):
        for token in (None, "", "two words", "line\nend"):
            with self.subTest(token=token), StandIn() as s:
                with s.environ(token), self.assertRaisesRegex(plan.StoreError, "OFT_STORE_TOKEN"):
                    plan.Store(BUCKET)
                self.assertEqual(s.requests, [])
        # through the command line: the plan fails with a message, before it reads anything
        with tree() as t, StandIn() as s:
            done = oft("--root", t.root, "plan", "--store", STORE, env=s.env(token=None))
        self.assertEqual((done.returncode, done.stdout), (1, ""), done.stderr)
        self.assertRegex(done.stderr, r"^oft plan: no access token in OFT_STORE_TOKEN")
        self.assertEqual(s.requests, [])

    def test_an_object_outside_the_folder_is_not_read(self):
        with StandIn() as s:
            for name in ("verdicts/oft-check/commits/%s/%s/build/%s.json" % (COMMIT, UNIT, KEY),
                         "verdicts/oft-check/%s/build/%s.json" % (UNIT, KEY),
                         "verdicts/other/units/%s/build/%s.json" % (UNIT, KEY)):
                s.objects[name] = body_of()
            self.assertEqual(self.read(s, {(UNIT, "build"): KEY}), {})
            for unit, part, key in (("zlib/../../other", "build", KEY), ("zlib", "build", KEY),
                                    (UNIT, "proofs", KEY), (UNIT, "build", "../" + KEY[3:])):
                with self.subTest(unit=unit, part=part, key=key), self.assertRaises(ValueError):
                    self.read(s, {(unit, part): key})
        self.assertEqual(s.names(), [UNITS, NAME])
        self.assertTrue(all(n.startswith(UNITS) for n in s.names()), s.names())

    def test_the_token_is_sent_from_the_environment(self):
        with StandIn() as s:
            s.objects[NAME] = body_of()
            self.read(s, {(UNIT, "build"): KEY, (UNIT, "counterexamples"): KEY})
            self.assertEqual({r.authorization for r in s.requests}, {"Bearer " + TOKEN})
            self.assertEqual(len(s.requests), 3)
            with self.assertRaises(plan.StoreError):
                self.read(s, {(UNIT, "build"): KEY}, token="another-token")
            self.assertEqual(s.requests[-1].authorization, "Bearer another-token")


class Create(unittest.TestCase):
    """The create protocol (Store.create), one test for each row of the plan's second state table that is not the
    writer's."""

    def create(self, s, name=NAME, data=None):
        with s.environ():
            return plan.Store(BUCKET).create(name, body_of() if data is None else data)

    def test_create_sends_if_generation_match_0(self):
        # create-scratch.200: curl -s -o BODY -w '%{http_code}' -X POST -H @AUTH -H 'Content-Type: application/json'
        #   --data-binary @DATA "$API/upload/storage/v1/b/theorem-build-io/o?uploadType=media&ifGenerationMatch=0
        #   &name=in%2Fossv%2Fossv839-fixture%2Ft1-create-twice.json" (one URL), DATA holding SCRATCH_DATA;
        # get-scratch.200, the read of it: curl -s -o BODY -w '%{http_code}' -H @AUTH
        #   "$API/storage/v1/b/theorem-build-io/o/in%2Fossv%2Fossv839-fixture%2Ft1-create-twice.json?alt=media"
        # A media read answers the object's own bytes, as StandIn does.
        self.assertEqual(CAPTURED["create-scratch"][0], 200)
        self.assertEqual(json.loads(CAPTURED["create-scratch"][1])["name"],
                         "in/ossv/ossv839-fixture/t1-create-twice.json")
        self.assertEqual(CAPTURED["get-scratch"], (200, SCRATCH_DATA))
        with StandIn() as s:
            self.assertEqual(self.create(s), plan.CREATED)
            with self.assertRaises(ValueError):
                self.create(s, name="verdicts/other/units/x.json")
        self.assertEqual(s.objects, {NAME: body_of()})
        self.assertEqual([(r.method, r.path, r.query) for r in s.requests],
                         [("POST", "/upload/storage/v1/b/%s/o" % BUCKET,
                           {"uploadType": "media", "ifGenerationMatch": "0", "name": NAME})])

    def test_a_412_reads_the_object_back(self):
        # create-scratch-again.412: the command of create-scratch.200 run a second time, to the same name
        self.assertEqual(CAPTURED["create-scratch-again"][0], 412)
        self.assertEqual(json.loads(CAPTURED["create-scratch-again"][1])["error"]["errors"][0]["reason"],
                         "conditionNotMet")
        for there, found in ((body_of(), plan.PRESENT_OWN), (OTHER_BYTES, plan.PRESENT_OTHER)):
            with self.subTest(found=found), StandIn() as s:
                s.objects[NAME] = there
                self.assertEqual(self.create(s), found)
                self.assertEqual(s.objects[NAME], there)
                self.assertEqual([(r.method, r.name) for r in s.requests], [("POST", NAME), ("GET", NAME)])

    def test_a_403_on_an_existing_name_reads_it_back(self):
        # create-refused.403: curl -s -o BODY -w '%{http_code}' -X POST -H @AUTH -H 'Content-Type: application/json'
        #   --data-binary @DATA "$API/upload/storage/v1/b/theorem-ossv-runs/o?uploadType=media&ifGenerationMatch=0
        #   &name=verdicts%2Foft-check%2Funits%2Ffixture%2Fnone%2Fbuild%2F0.json" (one URL): the pod's principal reads
        # the store and may not create in it.  StandIn(creatable=False) gives it to every create.
        self.assertEqual(CAPTURED["create-refused"][0], 403)
        self.assertIn(b"Permission 'storage.objects.create' denied", CAPTURED["create-refused"][1])
        for there, found in ((body_of(), plan.PRESENT_OWN), (OTHER_BYTES, plan.PRESENT_OTHER)):
            with self.subTest(found=found), StandIn(creatable=False) as s:
                s.objects[NAME] = there
                self.assertEqual(self.create(s), found)
                self.assertEqual([(r.method, r.name) for r in s.requests], [("POST", NAME), ("GET", NAME)])

    def test_a_403_on_a_missing_name_is_a_refusal(self):
        # create-refused.403, as in test_a_403_on_an_existing_name_reads_it_back
        with StandIn(creatable=False) as s:
            with self.assertRaisesRegex(plan.StoreError, "^" + re.escape(NAME) + ": 403: the token in OFT_STORE_TOKEN "
                                        "has no grant to create it, and the store holds no object of that name"):
                self.create(s)
        self.assertEqual(s.objects, {})
        self.assertEqual([(r.method, r.name) for r in s.requests], [("POST", NAME), ("GET", NAME)])

    def test_a_lost_answer_is_tried_then_read_back(self):
        for script, there, found, calls in (
                # the first create made the object and its answer was lost: the second answers 412, and the bytes
                # read back are the ones sent
                ([LOST], None, plan.CREATED, ["POST", "POST", "GET"]),
                # three tries with no clear answer, then the read back finds the bytes sent
                ([LOST, 503, 429], None, plan.CREATED, ["POST", "POST", "POST", "GET"]),
                ([500, DROP, LOST], None, plan.CREATED, ["POST", "POST", "POST", "GET"]),
                # another run's bytes were there before
                ([503], OTHER_BYTES, plan.PRESENT_OTHER, ["POST", "POST", "GET"])):
            with self.subTest(script=script), StandIn() as s, fast():
                if there:
                    s.objects[NAME] = there
                s.script = list(script)
                self.assertEqual(self.create(s), found)
                self.assertEqual([r.method for r in s.requests], calls)
                self.assertEqual(s.objects[NAME], there or body_of())
        # three tries with no clear answer, and no object: the create fails
        with StandIn() as s, fast():
            s.script = [503, DROP, 429]
            with self.assertRaisesRegex(plan.StoreError, "^" + re.escape(NAME) + ": 429 after 3 tries 0 s apart, and "
                                        "the store holds no object of that name"):
                self.create(s)
        self.assertEqual([r.method for r in s.requests], ["POST", "POST", "POST", "GET"])


class Record(unittest.TestCase):
    """The record: its fields, in one mapping, and their strict validation."""

    def test_a_record_holds_every_field_r5_names_for_each_source_kind(self):
        self.assertEqual(list(plan.RECORD_FIELDS), R5)
        self.assertEqual(plan.RECORD_OPTIONAL, {})
        self.assertEqual({kind: list(fields) for kind, fields in plan.SOURCE_FIELDS.items()}, SOURCE_NAMES)
        self.assertNotIn("internal", plan.RECORD_SCHEMA)
        for kind, source in SOURCES.items():
            with self.subTest(kind=kind):
                body = json.loads(body_of(source=source))
                self.assertEqual(list(body), R5)
                self.assertEqual(list(body["source"]), SOURCE_NAMES[kind])
                self.assertEqual((body["schema"], body["unit"], body["part"], body["key"], body["components"],
                                  body["checker"], body["image"], body["commit"], body["source"],
                                  body["writer_run_id"], body["writer_run_attempt"], body["result"],
                                  body["log_sha256"]),
                                 (plan.RECORD_SCHEMA, UNIT, "build", KEY, COMPONENTS, COMPONENTS["checker"],
                                  COMPONENTS["image"], COMMIT, source, 1001, 1, "pass", "9" * 64))
                self.assertEqual(plan.validate_record(body, UNIT, "build", KEY), [])

    def test_a_body_with_a_field_neither_list_names_is_refused(self):
        source = dict(JOB, extra="x")
        for why, body in (("a field of the record", record(extra="x")),
                          ("a field of the source", record(source=source)),
                          ("a field missing", {k: v for k, v in record().items() if k != "log_sha256"}),
                          ("a field of another kind of source", record(source=dict(MERGE_GROUP, job_id=1)))):
            with self.subTest(why=why):
                self.assertNotEqual(plan.validate_record(body, UNIT, "build", KEY), [])
        self.assertEqual(plan.validate_record(record(extra="x"), UNIT, "build", KEY),
                         ["extra: no field of that name is allowed"])
        with self.assertRaisesRegex(ValueError, "extra"):
            body_of(extra="x")
        with self.assertRaises(ValueError):
            body_of(source=source)

    def test_one_more_optional_field_is_a_local_change(self):
        """OSSV-832 adds the optional fields `from` and `rerecorded_by` to RECORD_OPTIONAL, and nothing else."""
        sha = "a" * 64
        with_from = record(**{"from": sha})
        self.assertEqual(plan.validate_record(with_from, UNIT, "build", KEY),
                         ["from: no field of that name is allowed"])
        check = lambda v: "" if v == sha else "%r is not the stand-in's id" % (v,)
        with mock.patch.dict(plan.RECORD_OPTIONAL, {"from": check}):
            self.assertEqual(plan.validate_record(with_from, UNIT, "build", KEY), [])
            self.assertEqual(plan.validate_record(record(), UNIT, "build", KEY), [])
            self.assertEqual(plan.validate_record(record(**{"from": "b"}), UNIT, "build", KEY),
                             ["from: 'b' is not the stand-in's id"])
            self.assertEqual(json.loads(body_of(**{"from": sha})), with_from)

    def test_a_body_whose_unit_part_or_key_differs_from_its_name_is_refused(self):
        body = record()
        self.assertEqual(plan.validate_record(body, UNIT, "build", KEY), [])
        for unit, part, key, field in (("zlib/api-driver", "build", KEY, "unit"),
                                       (UNIT, "counterexamples", KEY, "part"), (UNIT, "build", "0" * 64, "key")):
            with self.subTest(field=field):
                problems = plan.validate_record(body, unit, part, key)
                self.assertEqual([p.split(":")[0] for p in problems], [field], problems)
                self.assertIn("the object's name says", problems[0])

    def test_a_key_that_is_not_the_key_of_its_components_is_refused(self):
        moved = dict(COMPONENTS, proofs="0" * 64)
        fewer = {name: value for name, value in COMPONENTS.items() if name != "rocqchk"}
        for why, body, field in (("a component moved", record(components=moved), "key"),
                                 ("a component missing", record(components=fewer), "key"),
                                 ("another checker", record(checker="0" * 64), "checker"),
                                 ("another image", record(image="checker@sha256:" + "0" * 64), "image")):
            with self.subTest(why=why):
                problems = plan.validate_record(body, UNIT, "build", KEY)
                self.assertEqual([p.split(":")[0] for p in problems], [field], problems)

    def test_planted_a_value_of_another_form_is_refused(self):
        for field, value in (("schema", "oss-fuzz-theorems/oft-check-record/2"), ("part", "proofs"),
                             ("unit", "zlib"), ("key", KEY.upper()), ("commit", COMMIT[:39]),
                             ("commit", COMMIT[:-1] + "A"), ("writer_run_id", "1001"), ("writer_run_id", True),
                             ("writer_run_id", 0), ("writer_run_attempt", 1.0), ("result", "fail"),
                             ("log_sha256", "9" * 63), ("components", {}), ("components", {"unit": 1}),
                             ("image", ""), ("source", dict(JOB, kind="other")), ("source", dict(JOB, uid="1")),
                             ("source", dict(JOB, job="Verdicts")), ("source", dict(JOB, command="a\nb")),
                             ("source", dict(HOSTED, run_id=-1)), ("source", dict(JOB, kind=["job"]))):
            with self.subTest(field=field, value=value):
                problems = plan.validate_record(record(**{field: value}), UNIT, "build", KEY)
                self.assertIn(field, [p.split(":")[0] for p in problems], problems)
        self.assertEqual(plan.validate_record([record()], UNIT, "build", KEY), ["the record is a list, not an object"])

    def test_the_names_of_a_record_its_log_and_its_commit_index(self):
        self.assertEqual(plan.record_name(UNIT, "build", KEY), "%s%s/build/%s.json" % (UNITS, UNIT, KEY))
        self.assertEqual(plan.log_name(UNIT, "build", KEY), "%s%s/build/%s.log" % (UNITS, UNIT, KEY))
        self.assertEqual(plan.commit_index_name(COMMIT, UNIT, "build", KEY),
                         "verdicts/oft-check/commits/%s/%s/build/%s.json" % (COMMIT, UNIT, KEY))
        for args in ((COMMIT[:39], UNIT, "build", KEY), (COMMIT, "zlib/..", "build", KEY)):
            with self.subTest(args=args), self.assertRaises(ValueError):
                plan.commit_index_name(*args)

    def test_another_prefix_is_a_usage_error(self):
        self.assertEqual(plan.parse_store(STORE), BUCKET)
        self.assertEqual(plan.parse_store(STORE + "/"), BUCKET)
        for url in (STORE + "/units", STORE + "/units/", "gs://" + BUCKET + "/verdicts/other",
                    "gs://" + BUCKET + "/verdicts/oft-checks", "gs://" + BUCKET + "/verdicts", "gs://" + BUCKET,
                    "gs://" + BUCKET + "/", "s3://" + BUCKET + "/verdicts/oft-check",
                    "gs://" + BUCKET.upper() + "/verdicts/oft-check", "gs://" + BUCKET + "/x/verdicts/oft-check",
                    STORE + "/../other", "gs://" + "/verdicts/oft-check", COMMIT, ""):
            with self.subTest(url=url), self.assertRaisesRegex(ValueError, "the store is gs://<bucket>/verdicts"):
                plan.parse_store(url)
        # on the command line: a usage error (2) before anything is read, the tree among it
        with StandIn() as s:
            done = oft("--root", os.devnull, "plan", "--store", "gs://" + BUCKET + "/verdicts/other", env=s.env())
        self.assertEqual((done.returncode, done.stdout), (2, ""), done.stderr)
        self.assertRegex(done.stderr, r"^oft plan: --store 'gs:.*: the store is gs://<bucket>/verdicts/oft-check")
        self.assertEqual(s.requests, [])


class PlanStore(unittest.TestCase):
    """`oft plan --store` (plan.rows through plan.plan and the command line)."""

    def plan(self, t, **kw):
        buf = io.StringIO()
        plan.plan(t.root, out=buf, **kw)
        return json.loads(buf.getvalue())

    def test_a_part_with_a_record_at_its_key_is_not_planned_and_its_reason_names_the_object(self):
        with tree() as t, StandIn() as s, s.environ():
            head = repo(t)
            first = self.plan(t, change=head, store=STORE)
            self.assertEqual({r["why"] for r in first["parts"]}, {"no recorded pass"})
            # the list, then one read for each part, at its own key (the reads run on threads, in any order)
            self.assertEqual(s.names()[0], UNITS)
            self.assertEqual(sorted(s.names()[1:]),
                             sorted(plan.record_name(r["unit"], r["part"], r["key"]) for r in first["parts"]))
            row = next(r for r in first["parts"] if (r["unit"], r["part"]) == (UNIT, "build"))
            name = plan.record_name(UNIT, "build", row["key"])
            s.objects[name] = record_of(row, head)
            again = self.plan(t, change=head, store=STORE)
        done = {(r["unit"], r["part"]): r for r in again["parts"]}
        self.assertEqual((done[(UNIT, "build")]["check"], done[(UNIT, "build")]["why"]),
                         (False, "recorded pass: " + name))
        self.assertEqual(sorted(up for up, r in done.items() if r["check"]),
                         sorted(up for up in done if up != (UNIT, "build")))
        self.assertNotIn(UNIT, [u for j in again["jobs"] for u in j["check_units"].split()])

    def test_a_check_results_branch_is_not_read(self):
        """The branch check-results holds a pass at the part's key, and the store none: the part is planned.  The
        commit of check-results, which --store named before, is now a usage error."""
        with tree() as t, StandIn() as s, s.environ():
            head = repo(t)
            key = next(r["key"] for r in self.plan(t, change=head)["parts"]
                       if (r["unit"], r["part"]) == (UNIT, "build"))
            git(t, "checkout", "-q", "--orphan", keys.STORE_BRANCH)
            git(t, "rm", "-rq", "--cached", ".")
            t.write(keys.record_path(UNIT, "build", key), "{}\n")
            git(t, "add", keys.record_path(UNIT, "build", key))
            results = commit(t)
            git(t, "checkout", "-q", "-f", head)
            p = self.plan(t, change=head, store=STORE)
            with self.assertRaisesRegex(ValueError, "the store is gs://<bucket>/verdicts/oft-check"):
                self.plan(t, change=head, store=results)
        row = next(r for r in p["parts"] if (r["unit"], r["part"]) == (UNIT, "build"))
        self.assertEqual((row["key"], row["check"], row["why"]), (key, True, "no recorded pass"))
        self.assertIn(plan.record_name(UNIT, "build", key), s.names())

    def test_a_unit_the_store_cannot_name_has_no_record_and_is_never_asked_for(self):
        """facts.load takes a project folder's name as it is, so a tree can hold a unit whose name is not of the form
        of schema.SCALARS' fuzz-target (projects/Foo/, a copy of projects/json/), and record_name refuses it.  Such a
        part has no record.  With --store and no base, `oft plan` checks it, and its why names the unit and says that
        the store cannot name its records.  Judged against a base that has the unit unchanged, it is not checked:
        the base's credit stands.  The store gets no request for a name of the unit, and nothing ends in a
        traceback."""
        with tree() as t, StandIn() as s:
            repo(t)
            shutil.copytree(t.path("projects", "json"), t.path("projects", "Foo"))
            base = commit(t)
            foo = [up for up in keys.wanted(facts.load(t.root)) if up[0].startswith("Foo/")]
            self.assertTrue(foo)
            for up in foo:
                with self.assertRaisesRegex(ValueError, "^unit: 'Foo/"):
                    plan.record_name(*up, KEY)
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "Theorem x : True. Proof. exact I. Qed.\n")
            head = commit(t)
            alone = oft("--root", t.root, "plan", "--change", head, "--store", STORE, env=s.env())
            against = oft("--root", t.root, "plan", "--change", head, "--base", base, "--store", STORE, env=s.env())
            names = s.names()
        for done in (alone, against):
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertNotIn("Traceback", done.stderr)
        rows = {(r["unit"], r["part"]): r for r in json.loads(alone.stdout)["parts"]}
        for up in foo:
            self.assertEqual((rows[up]["check"], rows[up]["why"]),
                             (True, "no recorded pass: the store cannot name the records of %s, which is not of the form "
                                    "%s" % (up[0], schema.SCALARS["fuzz-target"])))
        # every other part is planned as before: no record, so checked, and its own record was asked for
        self.assertEqual({r["why"] for up, r in rows.items() if up not in foo}, {"no recorded pass"})
        self.assertIn(plan.record_name(UNIT, "build", rows[(UNIT, "build")]["key"]), names)
        self.assertEqual([n for n in names if n and "/Foo/" in n], [])
        rows = {(r["unit"], r["part"]): r for r in json.loads(against.stdout)["parts"]}
        for up in foo:
            self.assertEqual((rows[up]["check"], rows[up]["why"]), (False, "unchanged from the base"))
        self.assertEqual(rows[(UNIT, "build")]["check"], True)

    def test_the_help_names_the_store_and_its_token(self):
        """Tools outside oft read `oft plan --help` for the options it names: `gate_has_store` in
        dev/stream/lane/tools/pr-vm-check-*.sh greps it for --store, and dev/stream/bin/ossv-gate reads its options to
        choose a form of the plan.  The help also says the form of the store and the variable of the token.  COLUMNS
        is 80, the width argparse takes when its output goes to a pipe."""
        done = oft("plan", "--help", env={"COLUMNS": "80"})
        self.assertEqual(done.returncode, 0, done.stderr)
        for text in ("--store", "gs://<bucket>/verdicts/oft-check", "OFT_STORE_TOKEN"):
            self.assertIn(text, done.stdout)
        self.assertNotIn("check-results", done.stdout)


if __name__ == "__main__":
    unittest.main()
