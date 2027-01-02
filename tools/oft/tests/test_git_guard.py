"""git-guard, .github/workflows/stall-guard.py (tools/oft/README.md, "The stall guard"): a relay on 127.0.0.1 through
which git reaches github.com, by the proxy setting http.https://github.com/.proxy in a file that git's global
configuration includes through the supervisor's /proc entry (include.path), so that the setting ends with the
supervisor.  It keeps the client's first bytes (its TLS ClientHello) and sends them again on a new connection when
github.com sends no byte within an attempt's bound, at most 3 attempts in all; once github.com has answered it copies
both ways, and ends a slow connection only where actions/checkout or its git tries the fetch again; and its supervisor
starts it again on the same port when it ends, and withdraws the setting and takes its include line away when it cannot.
Each case starts the guard under a global configuration of its own, with no NO_PROXY, against a stand-in for
github.com:443 on 127.0.0.1: a TCP listener, or a TLS git server (git http-backend) with a certificate made for the
case, and with an attempt's bound of a second in place of 30 s and, for a slow connection, limits of seconds.  No case
uses the network: the run at the guard's own bounds, about 90 s, is too slow for the tests job, and is no case here.

The include's path has two forms, and the guard's probe takes the one that this kernel answers with ENOENT once its
holder has exited, before anything reaps it: cwd on Linux, fd under gVisor.  Ending, GivingUp and Refused run once with
the probe's form and once more, as their ForcedForm subclasses, with the other form (--form), so that each kernel runs
both forms' mechanics.  This kernel answers the other form with EACCES for such an exited process, on which git fails,
so those subclasses wait for the reap before each git read that can follow a supervisor's exit."""
import errno
import http.server
import json
import os
import random
import re
import resource
import shutil
import signal
import socket
import ssl
import subprocess
import tempfile
import threading
import time
import unittest

from oft import yamlio
from oft.tests.helpers import NO_HOME, NO_PR_YML, REPO, child_environment, git, git_repo

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_FOLDERS = ("/.github/workflows",)
TEST_NAMED = ("/.gitattributes", "/.github")
SKIP_REASONS = (
    "the probe's case: a start takes --form or --forms, not both",
    "this kernel answers EACCES for the forced form's path of a zombie",
)
CUT_SKIP_REASONS = ("no .github/workflows/pr.yml beside tools/oft",)

# The guard, the one place that names its path, so that a move of the guard is a one-line change here.
GUARD = os.path.join(REPO, ".github", "workflows", "stall-guard.py")
GUARD_PATH = os.path.relpath(GUARD, REPO)
NO_GUARD = "no %s beside tools/oft" % GUARD_PATH
PR_YML = os.path.join(REPO, ".github", "workflows", "pr.yml")
NO_PROC_FD = "no /proc/self/fd: the guard's include needs Linux's or gVisor's /proc"
KEY = "http.https://github.com/.proxy"
# the relay's address in the guard's start line and in the setting it writes, with %d for its port
RELAY_URL = "http://127.0.0.1:%d"
RELAY_URL_RE = re.escape(RELAY_URL).replace("%d", r"\d+")
STARTED = "git-guard: started"
# the start's line that names the relay, before its last
STARTED_LINE = re.compile(r"git-guard: git reaches (?P<site>\S+) through (?P<url>%s) "
                          r"\(include (?P<form>cwd|fd (?P<n>\d+)), kernel (?P<kernel>\S+), "
                          r"kernel\.pid_max (?P<pid_max>\d+|\?)\); log: (?P<log>.*)" % RELAY_URL_RE)
URL = "https://github.com/o/r"
# what the runner tells a job of the repository at URL, but its GITHUB_WORKSPACE
JOB = {"GITHUB_SERVER_URL": "https://github.com", "GITHUB_REPOSITORY": "o/r"}
BOUND = 1         # the --answer-s of most cases
TRIES = 3
# the guard's seconds: a take-away of an include line, and the grace between SIGTERM and SIGKILL of a git config that
# reaches its time
UNSET_S, TERM_S = 2, 1
FAILS_WITHIN = TRIES * BOUND + 5
RELAY = re.compile(r"the relay \(pid (\d+)\)")
SUPERVISOR = re.compile(r"\(the supervisor is pid (\d+)\)")
NAMED = re.compile(r", and the include (\S+) names it ")
GAVE_UP = "so it does not start again"   # the supervisor's line when it starts no new relay
# The guard's own lines in the job's log, as regular expressions: of a relay that ended and has a new one after it, and
# of a guard that ended, for the reason and the host that fill it in.
AGAIN = (r"::warning::git-guard: the relay ended \(wait status 9\), and a new one runs; a git command that was "
         r"connected through it can fail")
DIRECTLY = (r"::warning::git-guard: the relay ended \(wait status 9\); %s, so the guard ends, and git reaches %s "
            r"directly from now on, where a connection that GitHub leaves unanswered waits 300 s")
ENDS = "the supervisor ends: "           # the supervisor's last line
FETCH = "a blobless fetch"
CHECKOUT = "the sparse checkout of a blobless clone"
SHOW = "a lazy git show in a blobless clone"
ACCESSES = (FETCH, CHECKOUT, SHOW)
NO_OPENSSL = "openssl is not installed: the cases that serve TLS make their certificate with it"
FORMS = ("cwd", "fd")
# the form the guard's probe takes on this kernel, and the other one, which the ForcedForm classes force (setUpModule)
PROBE_FORM = FORCED_FORM = None
# the shell patterns, over ` <arguments> `, of the supervisor's write of its include line and of a take-away of one
WRITE = '*" config --global --add include.path "*'
# A holder of the file `held` of the folder argv[1], as the guard's supervisor holds its own: as its working folder's
# file and at descriptor argv[2], until its standard input ends.
HOLDER = """import os, resource, sys
os.chdir(sys.argv[1])
n = int(sys.argv[2])
resource.setrlimit(resource.RLIMIT_NOFILE, (n + 1, resource.getrlimit(resource.RLIMIT_NOFILE)[1]))
os.dup2(os.open("held", os.O_RDONLY), n)
print("held", flush=True)
sys.stdin.read()
"""
# The driver of a guard whose processes stay zombies once killed: it makes itself the subreaper of what it starts
# (prctl PR_SET_CHILD_SUBREAPER, 36), so that the start's orphans become its children, which nothing but it reaps, and
# runs the start that its arguments give.  On its standard input, `reap PID...` reaps those, and `sleep` starts a sleep,
# whose pid it prints.
SUBREAPER = """import ctypes, json, os, signal, subprocess, sys
signal.signal(signal.SIGCHLD, signal.SIG_DFL)
print("prctl", ctypes.CDLL(None, use_errno=True).prctl(36, 1, 0, 0, 0), flush=True)
r = subprocess.run(sys.argv[1:], stdin=subprocess.DEVNULL, capture_output=True, text=True)
print(json.dumps([r.returncode, r.stdout, r.stderr]), flush=True)
sleeper = None
for line in sys.stdin:
    word, *pids = line.split()
    if word == "reap":
        for pid in pids:
            os.waitpid(int(pid), 0)
        print("reaped", flush=True)
    else:
        sleeper = subprocess.Popen(["sleep", "600"], stdout=subprocess.DEVNULL)
        print(sleeper.pid, flush=True)
if sleeper is not None:
    sleeper.kill()
    sleeper.wait()
"""


def setUpModule():
    global PROBE_FORM, FORCED_FORM
    if not os.path.exists(GUARD):
        raise unittest.SkipTest(NO_GUARD)
    if not os.path.isdir("/proc/self/fd"):
        raise unittest.SkipTest(NO_PROC_FD)
    alive, exited = holder_answers()
    PROBE_FORM = next((form for form in FORMS if (alive[form], exited[form]) == ("ok", "ENOENT")), None)
    FORCED_FORM = "fd" if PROBE_FORM == "cwd" else "cwd"


def descriptor():
    """The guard's descriptor of the fd form: one under the hard RLIMIT_NOFILE, at most 65535."""
    hard = resource.getrlimit(resource.RLIMIT_NOFILE)[1]
    return (65536 if hard == resource.RLIM_INFINITY else min(hard, 65536)) - 1


def answer(path):
    """`ok` where path reads, else the name of the errno its open gave."""
    try:
        with open(path, "rb") as f:
            f.read()
        return "ok"
    except OSError as e:
        return errno.errorcode.get(e.errno, str(e.errno))


def holder_answers():
    """({form: the answer for its path}, the same once the holder has exited, before anything reaps it) of a child of
    this process that holds a file as the guard's supervisor does (HOLDER)."""
    d = tempfile.mkdtemp(prefix="oft-git-guard-holder-")
    try:
        with open(os.path.join(d, "held"), "w") as f:
            f.write("[a]\n\tb = 1\n")
        n = descriptor()
        with subprocess.Popen(["python3", "-c", HOLDER, d, str(n)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              text=True) as p:
            if p.stdout.readline() != "held\n":
                raise AssertionError("the holder did not hold its file")
            paths = {"cwd": "/proc/%d/cwd/held" % p.pid, "fd": "/proc/%d/fd/%d" % (p.pid, n)}
            alive = {form: answer(path) for form, path in paths.items()}
            p.stdin.close()
            os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOWAIT)
            exited = {form: answer(path) for form, path in paths.items()}
        return alive, exited
    finally:
        shutil.rmtree(d, ignore_errors=True)


def environment(home, config=None, **variables):
    """The environment of a case's git and guard: helpers.child_environment, which hands on no NO_PROXY or no_proxy
    (the pod sets both to `*`, and git then passes every proxy by), git's global configuration at config when one is
    given (else home's ~/.gitconfig), no system configuration, and no prompt."""
    env = child_environment(home, GIT_CONFIG_NOSYSTEM="1", GIT_TERMINAL_PROMPT="0", **variables)
    if config is not None:
        env["GIT_CONFIG_GLOBAL"] = config
    return env


def run(argv, cwd, env, timeout=60):
    return subprocess.run(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL, capture_output=True, text=True,
                          timeout=timeout)


def read(path):
    with open(path) as f:
        return f.read()


def whole_lines(text):
    """text up to the end of its last whole line: the process that writes it may be amid its next line."""
    return text[:text.rfind("\n") + 1]


def is_guard(pid):
    """Whether pid is still a process of a guard's start (the step runs the guard as git-guard.py), and not another
    process that took the pid since, nor a zombie, whose cmdline is empty."""
    try:
        with open("/proc/%d/cmdline" % pid, "rb") as f:
            return b"guard.py\0start\0" in f.read()
    except OSError:
        return False


def guards(log, named):
    """The pids that the pattern named, SUPERVISOR or RELAY, finds in log and that are still those of a guard."""
    text = whole_lines(read(log)) if os.path.exists(log) else ""
    return [pid for pid in map(int, named.findall(text)) if is_guard(pid)]


def stop_guards(log):
    """End each guard that log names and that still runs: SIGTERM to its supervisor, which withdraws its setting, kills
    its relay, takes its include line away and exits; then SIGKILL to each relay of the log that still runs, as one
    whose supervisor was killed alone does.  Wait for the supervisors' ends, so that none still writes git's
    configuration when the case's folder goes; a guard that does not end so is killed, and the cleanup fails."""
    running = guards(log, SUPERVISOR)
    for pid in running:
        os.kill(pid, signal.SIGTERM)
    ended = wait_for(lambda: not any(map(is_guard, running)), within=10)
    for pid in running + guards(log, RELAY):
        if is_guard(pid):
            os.kill(pid, signal.SIGKILL)
    if not ended:
        raise AssertionError("a guard did not end on SIGTERM to its supervisor:\n" + read(log))


def kill_guards(log):
    """SIGKILL the session of each guard that log names and that still runs, and wait for the supervisors' ends."""
    running = guards(log, SUPERVISOR)
    for pid in running:
        os.killpg(pid, signal.SIGKILL)
    if not wait_for(lambda: not any(map(is_guard, running))):
        raise AssertionError("a guard did not end on SIGKILL:\n" + read(log))


def relay_closed(log):
    """Whether no process of the guard that writes log holds a socket any more.  The supervisor and its relays hold
    the relay's listening socket and its connections, and each of them holds log open.  The start holds the socket and
    log too, until it has forked the supervisor and closes both (out.close() and listener.close() in stall-guard.py's
    start); each check here runs after that.  A connect to the relay's port cannot tell this: once the socket is
    closed, any process, such as another test that binds port 0, can take that port's number."""
    log_stat = os.stat(log)
    for pid in filter(str.isdigit, os.listdir("/proc")):
        fds = "/proc/%s/fd" % pid
        try:
            names = os.listdir(fds)
        except OSError:  # another user's process (EACCES), or one that has ended since the listing (ENOENT)
            continue
        holds_log = holds_socket = False
        for n in names:
            path = os.path.join(fds, n)
            try:
                if os.readlink(path).startswith("socket:"):
                    holds_socket = True
                elif os.path.samestat(os.stat(path), log_stat):
                    holds_log = True
            except OSError:  # the descriptor was closed after the listing
                continue
        if holds_log and holds_socket:
            return False
    return True


def state(pid):
    """The state of pid in /proc/<pid>/stat, Z for one that has exited and that nothing has reaped yet, or None once
    nothing is left of it (is_guard cannot tell a zombie from a reaped process)."""
    try:
        with open("/proc/%d/stat" % pid) as f:
            return f.read().rsplit(")", 1)[1].split()[0]
    except OSError:
        return None


def attempts(text):
    """{connection number: [(attempt, outcome), ...]} of the connections in a guard's log text."""
    found = {}
    for n, k, outcome in re.findall(r"(?m) connection (\d+) [^ :]+:\d+ attempt (\d+)/3: (.*)$", text):
        found.setdefault(int(n), []).append((int(k), outcome))
    return found


def wait_for(condition, within=60):
    """Whether condition comes to hold: within only stops a wait that would never end."""
    deadline = time.monotonic() + within
    while not condition() and time.monotonic() < deadline:
        time.sleep(0.02)
    return condition()


def kill_group(p):
    """SIGKILL the session p started (a git and the git it started for a lazy fetch), and reap p."""
    try:
        os.killpg(p.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    p.wait()


class Listening:
    """A server socket on 127.0.0.1 whose accept loop runs on a thread of its own, and which gives each connection to
    its subclass's take(connection) on another."""

    def __init__(self):
        self.sock = socket.socket()
        self.sock.bind(("127.0.0.1", 0))
        self.sock.listen(16)
        self.port = self.sock.getsockname()[1]
        self.conns = []
        threading.Thread(target=self.accept_each, daemon=True).start()

    def accept_each(self):
        while True:
            try:
                c, _ = self.sock.accept()
            except OSError:
                return
            self.conns.append(c)
            threading.Thread(target=self.take, args=(c,), daemon=True).start()

    def close(self):
        """Stop listening and end each connection.  close() alone leaves a thread blocked in accept() or recv() holding
        the socket open, and it goes on taking connections, a later case's among them."""
        for c in [self.sock] + self.conns:
            try:
                c.shutdown(socket.SHUT_RDWR)
            except OSError:
                pass
            c.close()


class Upstream(Listening):
    """A stand-in for github.com:443 at the TCP level: it keeps the bytes each connection sends (received, in the
    order accepted, and the Event of each one's end), never answers a connection whose number (from 0) is in silent,
    nor, with only, one whose first bytes do not begin with only, and answers each other's first read with answer,
    when given, and is silent after."""

    def __init__(self, answer=None, silent=(), only=b""):
        self.answer, self.silent, self.only = answer, set(silent), only
        self.received, self.ended = [], []
        super().__init__()

    def accept_each(self):
        while True:
            try:
                c, _ = self.sock.accept()
            except OSError:
                return
            data, ended = bytearray(), threading.Event()
            answer = None if len(self.received) in self.silent else self.answer
            self.conns.append(c)
            self.received.append(data)
            self.ended.append(ended)
            threading.Thread(target=self.keep, args=(c, data, ended, answer), daemon=True).start()

    def keep(self, c, data, ended, answer):
        try:
            while True:
                got = c.recv(65536)
                if not got:
                    break
                first = not data
                data += got
                if answer is not None and first and data.startswith(self.only):
                    c.sendall(answer)
        except OSError:
            pass
        ended.set()


class GitServer(Listening):
    """A stand-in for github.com:443 that serves git: TLS with a certificate for github.com and 127.0.0.1 around
    HTTP/1.1, each request run by `git http-backend` as a CGI program over the repositories under root
    (https://github.com/o/r is root/o/r), one request a connection.  The next `silent` connections it accepts get no
    answer at all, as GitHub leaves a handshake unanswered; it serves every other.  With keep it serves each connection
    until the client closes it, as github.com does.  It answers in TLS records of 1,000 bytes: of one large record cut
    in its middle git holds no byte, and curl then repeats the request inside the same `git fetch`.  requests has
    (the connection's number from 1, the method, the path, the Authorization header or None) of each request.  It
    answers 408, and no more, to what git asks for on the connection times_out."""

    def __init__(self, root, cert, key, keep=False):
        self.root, self.silent, self.keep, self.requests, self.times_out = root, 0, keep, [], None
        self.lock = threading.Lock()
        self.context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        self.context.load_cert_chain(cert, key)
        super().__init__()

    def silence(self, n):
        with self.lock:
            self.silent = n

    def take(self, c):
        with self.lock:
            silent, self.silent = self.silent > 0, max(self.silent - 1, 0)
        try:
            if silent:
                while c.recv(65536):
                    pass
                return
            c.settimeout(None if self.keep else 30)
            # else a record of 1,000 bytes can wait for the acknowledgement of the one before it
            c.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            # wrap_socket takes the descriptor out of the socket it gets, and close() must still reach this connection
            with self.context.wrap_socket(c.dup(), server_side=True) as s, s.makefile("rb") as f:
                for request in iter(f.readline, b""):
                    method, target, _ = request.decode("latin-1").split(" ", 2)
                    headers = {}
                    for line in iter(lambda: f.readline().decode("latin-1").rstrip("\r\n"), ""):
                        name, _, value = line.partition(":")
                        headers[name.strip().lower()] = value.strip()
                    self.requests.append((self.conns.index(c) + 1, method, target.partition("?")[0],
                                          headers.get("authorization")))
                    if "transfer-encoding" in headers:
                        raise ValueError("a chunked request body: git sends one only past http.postBuffer")
                    if headers.get("expect", "").lower() == "100-continue":
                        s.sendall(b"HTTP/1.1 100 Continue\r\n\r\n")
                    body = f.read(int(headers.get("content-length") or 0))
                    if method == "POST" and self.requests[-1][0] == self.times_out:
                        s.sendall(b"HTTP/1.1 408 Request Timeout\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
                        break
                    answer = self.respond(method, target, headers, body)
                    for at in range(0, len(answer), 1000):
                        s.sendall(answer[at:at + 1000])
                    if not self.keep:
                        break
        except (OSError, ValueError):
            pass
        finally:
            c.close()

    def respond(self, method, target, headers, body):
        path, _, query = target.partition("?")
        env = child_environment(NO_HOME, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
                                GIT_PROJECT_ROOT=self.root, GIT_HTTP_EXPORT_ALL="1", PATH_INFO=path,
                                REQUEST_METHOD=method, QUERY_STRING=query, REMOTE_ADDR="127.0.0.1",
                                CONTENT_TYPE=headers.get("content-type", ""), CONTENT_LENGTH=str(len(body)),
                                GIT_PROTOCOL=headers.get("git-protocol", ""),
                                HTTP_CONTENT_ENCODING=headers.get("content-encoding", ""))
        r = subprocess.run(["git", "http-backend"], input=body, env=env, capture_output=True, timeout=30)
        head, out = re.split(rb"\r?\n\r?\n", r.stdout, maxsplit=1) if r.returncode == 0 else (b"Status: 500", b"")
        status, lines = "200 OK", []
        for line in head.decode("latin-1").splitlines():
            name, _, value = line.partition(":")
            if name.lower() == "status":
                status = value.strip()
            else:
                lines.append(line)
        lines += ["Content-Length: %d" % len(out)] + ([] if self.keep else ["Connection: close"])
        return ("HTTP/1.1 %s\r\n%s\r\n\r\n" % (status, "\r\n".join(lines))).encode("latin-1") + out


def certificate(d):
    """(certificate, key) files under d: a self-signed certificate for github.com and 127.0.0.1, made at test time, so
    that no key is kept in the tree."""
    cert, key = os.path.join(d, "server.pem"), os.path.join(d, "server-key.pem")
    subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1", "-nodes",
                    "-keyout", key, "-out", cert, "-days", "2", "-subj", "/CN=github.com",
                    "-addext", "subjectAltName=DNS:github.com,IP:127.0.0.1"], check=True, capture_output=True)
    return cert, key


def make_origin(d, blob=0, attributes=False):
    """The repository the accesses read, as a server keeps it: a bare repository at d/root/o/r with a/one.txt and
    b/two.txt in one commit on main, which serves a fetch without blobs and any object asked for.  (root, the bare
    repository, the commit).  github.com serves a repository at its URL with .git too, so d/root/o/r.git is a link to
    it.  With blob it has a/random.bin too, of that many bytes that do not compress, and is packed here, so that no
    case's clock counts it; with attributes, a root .gitattributes, which git reads for a checkout of a/ alone as
    well."""
    files = {"a/one.txt": b"one\n", "b/two.txt": b"two\n"}
    if blob:
        files["a/random.bin"] = random.Random(1380).randbytes(blob)
    if attributes:
        files[".gitattributes"] = b"*.bin -text\n"
    src = os.path.join(d, "src")
    for rel, data in files.items():
        os.makedirs(os.path.dirname(os.path.join(src, rel)), exist_ok=True)
        with open(os.path.join(src, rel), "wb") as f:
            f.write(data)
    commit = git_repo(src)
    root = os.path.join(d, "root")
    bare = os.path.join(root, "o", "r")
    git(d, "clone", "-q", "--bare", src, bare)
    os.symlink("r", bare + ".git")
    git(bare, "config", "uploadpack.allowFilter", "true")
    git(bare, "config", "uploadpack.allowAnySHA1InWant", "true")
    if blob:
        git(bare, "repack", "-a", "-d", "-q")
    return root, bare, commit


def access(kind, url, origin, work, config):
    """The git command of the access kind to url, ready to run: (its argv, its folder, its environment).  Each is made
    from origin, a bare repository on disk, so that the command itself makes git's one fetch from url: FETCH into an
    empty repository whose origin is url; CHECKOUT of a/ alone, as actions/checkout makes it, after a blobless fetch
    that leaves the blobs to the checkout, under a HOME of its own whose ~/.gitconfig is a copy of config
    (actions/checkout gives git a HOME of its own and copies the runner's ~/.gitconfig there); SHOW of a/one.txt at
    the commit of a blobless clone."""
    repo = os.path.join(work, "repo")
    if kind == FETCH:
        git(work, "init", "-q", repo)
        git(repo, "remote", "add", "origin", url)
        return ["git", "fetch", "-q", "--filter=blob:none", "origin"], repo, environment(work, config)
    if kind == CHECKOUT:
        git(work, "init", "-q", repo)
        git(repo, "remote", "add", "origin", "file://" + origin)
        git(repo, "fetch", "-q", "--filter=blob:none", "origin")
        git(repo, "remote", "set-url", "origin", url)
        git(repo, "sparse-checkout", "set", "a")
        home = os.path.join(work, "home")
        os.mkdir(home)
        shutil.copy(config, os.path.join(home, ".gitconfig"))
        return ["git", "checkout", "-q", "--force", "-B", "main", "refs/remotes/origin/main"], repo, environment(home)
    git(work, "clone", "-q", "--filter=blob:none", "--no-checkout", "file://" + origin, repo)
    git(repo, "remote", "set-url", "origin", url)
    return ["git", "show", git(repo, "rev-parse", "HEAD") + ":a/one.txt"], repo, environment(work, config)


class Guarded(unittest.TestCase):
    """A case with a guard of its own: its folder d (also its HOME), the global configuration config, the log, env,
    which git and the guard run with, and key, the proxy setting the guard names.  The cleanup ends each guard the log
    names.  In a class with FORCED, each start takes FORCED_FORM (--form) in place of the probe's form.  program is the
    guard that it starts.  runner is the stand-in for the runner that each start names (--runner), since a guard without
    one would write its own end into the log of the job that runs these tests; the error output of its step is the file
    errors."""
    FORCED = False
    program = GUARD

    def setUp(self):
        self.d = tempfile.mkdtemp(prefix="oft-git-guard-")
        self.addCleanup(shutil.rmtree, self.d, ignore_errors=True)
        self.config = os.path.join(self.d, "gitconfig")
        open(self.config, "w").close()
        self.log = os.path.join(self.d, "git-guard.log")
        self.env = environment(self.d, self.config)
        self.key = KEY
        self.runner, self.errors = None, os.path.join(self.d, "errors")
        self.addCleanup(stop_guards, self.log)

    # the form that a class's starts take on every kernel (--form), where it needs one
    FORM = None

    def form(self):
        return self.FORM or (FORCED_FORM if self.FORCED else PROBE_FORM)

    def form_options(self):
        return ["--form", self.form()] if self.FORCED or self.FORM else []

    def start_argv(self, upstream_port, options):
        """`stall-guard.py start` against the stand-in at upstream_port, with the class's form, the case's runner (one
        whose step runs, where the case has made none) and options."""
        if self.runner is None:
            self.runs_no_step()
            self.starts_step()
        return ["python3", self.program, "start", *self.form_options(), "--upstream", "127.0.0.1:%d" % upstream_port,
                "--log", self.log, "--runner", str(self.runner.pid), *options]

    def start_runner(self, script, **popen):
        """A shell in the folder d that runs script and stands in for the runner: its child is the step that runs."""
        runner = subprocess.Popen(["sh", "-c", script], cwd=self.d, env=self.env, stdin=subprocess.PIPE, bufsize=0,
                                  start_new_session=True, **popen)
        self.addCleanup(runner.stdin.close)
        self.addCleanup(kill_group, runner)
        return runner

    def runs_no_step(self):
        """Gives the case a runner that runs no step until starts_step()."""
        self.runner = self.start_runner("read go; sh -c 'echo; exec sleep 600' 2>errors; :", stdout=subprocess.PIPE)
        self.addCleanup(self.runner.stdout.close)

    def starts_step(self):
        self.runner.stdin.write(b"\n")
        self.assertEqual(self.runner.stdout.readline(), b"\n")

    def told(self):
        """The lines in the job's log, none before the first step starts."""
        return whole_lines(read(self.errors)).splitlines() if os.path.exists(self.errors) else []

    def assert_told(self, *lines):
        """The job's log gets lines, each a regular expression, and no other."""
        self.assertTrue(wait_for(lambda: len(self.told()) >= len(lines)), self.told())
        told = self.told()
        self.assertEqual(len(told), len(lines), told)
        for text, line in zip(told, lines):
            self.assertRegex(text, r"\A%s\Z" % line)

    def run_start(self, upstream_port, options=("--answer-s", str(BOUND)), env=None):
        """`stall-guard.py start` against the stand-in at upstream_port, with options (by default the cases' bound)."""
        return run(self.start_argv(upstream_port, options), self.d, env or self.env, timeout=30)

    def start_guard(self, upstream_port, answer_s=BOUND, target=None, more=(), started=STARTED):
        """Start the guard against the stand-in at upstream_port, with this bound, target (None: github.com:443) and
        more options, and see it start (assert_started); the relay's URL."""
        options = ["--answer-s", str(answer_s), *(["--target", target] if target else []), *more]
        return self.assert_started(self.run_start(upstream_port, options), target, started)

    def assert_started(self, r, target=None, started=STARTED):
        """See the start r (a CompletedProcess) name the relay, with the class's include form, and print started last;
        and see git's global configuration include, last, the file that the supervisor's log line names, by that form's
        path, through which git reads the relay as the proxy.  The relay's URL."""
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        lines = r.stdout.splitlines()
        self.assertEqual(len(lines), 2, r.stdout + r.stderr)
        m = STARTED_LINE.fullmatch(lines[0])
        self.assertTrue(m, r.stdout)
        self.assertEqual((m["site"], m["log"], lines[1]), (target or "github.com", self.log, started))
        if target:
            self.key = "http.https://%s/.proxy" % target
        self.assertEqual(self.proxy_setting(), m["url"])
        log = self.read_log()
        supervisor, include = SUPERVISOR.findall(log)[-1], NAMED.findall(log)[-1]
        self.assertEqual(self.include_paths()[-1:], [include])
        if self.form() == "cwd":
            self.assertEqual(m["form"], "cwd")
            self.assertRegex(include, r"\A/proc/%s/cwd/[0-9a-f]{32}\.gitconfig\Z" % supervisor)
        else:
            self.assertEqual((m["form"], include), ("fd %s" % m["n"], "/proc/%s/fd/%s" % (supervisor, m["n"])))
            self.assertGreaterEqual(int(m["n"]), 1024)
        return m["url"]

    def relay_pids(self):
        return [int(p) for p in RELAY.findall(self.read_log())]

    def read_log(self):
        return whole_lines(read(self.log)) if os.path.exists(self.log) else ""

    def proxy_setting(self, key=None):
        """The proxy that git reads in its global configuration, through its includes, as git's accesses read it."""
        return run(["git", "config", "--global", "--includes", "--get", key or self.key], self.d,
                   self.env).stdout.strip()

    def include_paths(self):
        return run(["git", "config", "--global", "--get-all", "include.path"], self.d, self.env).stdout.split()

    def after_exit(self, pid):
        """Wait until the supervisor pid has exited, so that a git read meets no live supervisor; where the class's
        form is not the probe's, until something has reaped it too, since that form's path of an exited process not yet
        reaped answers EACCES, on which git fails.  A class of the probe's form reads at once, so its reads also meet
        that window."""
        self.assertTrue(wait_for(lambda: state(pid) in ("Z", None)), "pid %d did not exit" % pid)
        if self.form() != PROBE_FORM:
            self.assertTrue(wait_for(lambda: state(pid) is None), "nothing reaped pid %d in 10 s" % pid)

    def stand_in(self, *branches):
        """self.env with a stand-in git first on PATH: a call whose arguments, between spaces, match the shell pattern
        of one of branches ((pattern, shell text)) runs that text first; then, unless the text exits, the real git."""
        bin_dir = tempfile.mkdtemp(dir=self.d)
        with open(os.path.join(bin_dir, "git"), "w") as f:
            f.write('#!/bin/sh\ncase " $* " in\n')
            for pattern, text in branches:
                f.write("  %s)\n    %s\n    ;;\n" % (pattern, text))
            f.write('esac\nexec "%s" "$@"\n' % shutil.which("git"))
        os.chmod(os.path.join(bin_dir, "git"), 0o755)
        return dict(self.env, PATH=bin_dir + os.pathsep + self.env["PATH"])

    def seen(self, repo):
        """(the remotes that git sees in repo, its settings there that make a remote a promisor)."""
        asked = [run(["git", *args], repo, self.env) for args in
                 (["remote"], ["config", "--get-regexp", r"\.(promisor|partialclonefilter|partialclone)$"])]
        self.assertEqual([r.stderr for r in asked], ["", ""])
        return tuple(r.stdout.splitlines() for r in asked)


class Unanswered(Guarded):
    """A github.com that takes the TCP connection and never answers the TLS handshake.  Unguarded, libcurl waits 300 s
    for each.  The form cwd is the one that carries the names of a first checkout."""
    FORM = "cwd"

    def setUp(self):
        super().setUp()
        self.stall = Upstream()
        self.addCleanup(self.stall.close)
        _, self.origin, _ = make_origin(self.d)

    def test_each_access_fails_after_three_attempts_of_the_same_first_bytes(self):
        """Each access fails after three connections to github.com per git connection, replaying the client's
        ClientHello. A checkout's three promisor names make three git connections. The 30 s hang guard stays far
        below libcurl's unguarded 300 s wait while allowing startup time on a loaded test worker."""
        self.env.update(JOB, GITHUB_WORKSPACE=self.d)
        self.start_guard(self.stall.port)
        fetches = {FETCH: 1, CHECKOUT: 3, SHOW: 1}
        for kind in ACCESSES:
            with self.subTest(access=kind):
                argv, cwd, env = access(kind, URL, self.origin, tempfile.mkdtemp(dir=self.d), self.config)
                before = len(self.stall.received)
                with subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                      stderr=subprocess.PIPE, text=True, start_new_session=True) as p:
                    try:
                        out, err = p.communicate(timeout=30)
                    finally:
                        kill_group(p)
                self.assertNotEqual(p.returncode, 0, out + err)
                got = [bytes(b) for b in self.stall.received[before:]]
                self.assertEqual(len(got), fetches[kind] * TRIES, self.read_log())
                self.assertTrue(all(got), "the client sent no ClientHello")
                for at in range(0, len(got), TRIES):
                    self.assertEqual(set(got[at:at + TRIES]), {got[at]})
        log = self.read_log()
        connections = sum(fetches.values())
        self.assertEqual(list(attempts(log).values()),
                         [[(k, "no byte in 1 s") for k in range(1, TRIES + 1)]] * connections, log)
        self.assertEqual(log.count("no answer in 3 attempts; the client's connection is closed"), connections)

    def test_without_the_guard_each_access_waits_past_three_attempts(self):
        """The control: each access pointed straight at the same listener, with no proxy, is still waiting past three
        attempt bounds, having made one connection and no other."""
        config = os.path.join(self.d, "unguarded-gitconfig")
        open(config, "w").close()
        url = "https://127.0.0.1:%d/o/r" % self.stall.port
        started, errors = [], []
        for kind in ACCESSES:
            work = tempfile.mkdtemp(dir=self.d)
            argv, cwd, env = access(kind, url, self.origin, work, config)
            errors.append(os.path.join(work, "stderr"))
            with open(errors[-1], "w") as err:
                p = subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                     stderr=err, start_new_session=True)
            started.append(p)
            self.addCleanup(kill_group, p)
        began = time.monotonic()
        for p in started:
            try:
                p.wait(timeout=max(began + FAILS_WITHIN - time.monotonic(), 0))
            except subprocess.TimeoutExpired:
                pass
        self.assertEqual([p.poll() for p in started], [None] * len(ACCESSES), [read(e) for e in errors])
        self.assertEqual(len(self.stall.received), len(ACCESSES))
        self.assertTrue(all(self.stall.received))


@unittest.skipUnless(shutil.which("openssl"), NO_OPENSSL)
class Answered(Guarded):
    """A github.com that leaves the first handshake unanswered and answers the next connection."""

    def setUp(self):
        super().setUp()
        root, self.origin, self.commit = make_origin(self.d)
        cert, key = certificate(self.d)
        git(self.d, "config", "--file", self.config, "http.sslCAInfo", cert)
        self.server = GitServer(root, cert, key)
        self.addCleanup(self.server.close)

    def test_each_access_succeeds_on_the_second_attempt(self):
        """The relay's second attempt replays the kept ClientHello to a github.com that answers, and the handshake,
        the fetch and the access complete: TLS stays between git and the server, so each access's result is the
        server's own, and only the first connection of each access waits a bound."""
        self.start_guard(self.server.port)
        seen = 0
        for kind in ACCESSES:
            with self.subTest(access=kind):
                self.server.silence(1)
                argv, cwd, env = access(kind, URL, self.origin, tempfile.mkdtemp(dir=self.d), self.config)
                r = run(argv, cwd, env)
                log = self.read_log()
                self.assertEqual(r.returncode, 0, r.stderr + log)
                if kind == FETCH:
                    self.assertEqual(git(cwd, "rev-parse", "refs/remotes/origin/main"), self.commit)
                elif kind == CHECKOUT:
                    self.assertEqual(read(os.path.join(cwd, "a", "one.txt")), "one\n")
                    self.assertFalse(os.path.exists(os.path.join(cwd, "b", "two.txt")))
                else:
                    self.assertEqual(r.stdout, "one\n")
                new = [v for n, v in sorted(attempts(log).items()) if n > seen]
                self.assertEqual(new[0], [(1, "no byte in 1 s"), (2, "answered")], log)
                self.assertEqual(new[1:], [[(1, "answered")]] * (len(new) - 1), log)
                seen = max(attempts(log))


class Ending(Guarded):
    """When the relay ends, its supervisor starts a new relay on the same port; when it cannot, it withdraws its own
    setting and takes its own include line away, and only that.  Each way the supervisor ends, a kill included, leaves
    git a direct path."""

    def kill_the_relay(self):
        """SIGKILL the relay that runs now, and wait for the supervisor's line of its end and, where a step runs, for
        that of the new relay in the job's log, since a relay that is killed first writes none."""
        ends = self.read_log().count("the relay ended")
        os.kill(self.relay_pids()[-1], signal.SIGKILL)
        self.assertTrue(wait_for(lambda: self.read_log().count("the relay ended") > ends), self.read_log())
        if os.path.exists(self.errors) and GAVE_UP not in self.read_log():
            self.assertTrue(wait_for(lambda: len(self.told()) > ends), self.told())

    def make_the_supervisor_give_up(self):
        """Kill the relay until its supervisor starts no other: more ends in a short time than it restarts.  The port
        is then closed; wait for the supervisor's last line."""
        for _ in range(10):
            if GAVE_UP in self.read_log():
                break
            self.kill_the_relay()
        self.assertTrue(wait_for(lambda: ENDS in self.read_log(), within=UNSET_S + TERM_S + 5), self.read_log())
        self.assertRegex(self.read_log(), r"the relay ended \(wait status 9\); it ended \d+ times in \d+ s, so it "
                                          r"does not start again; its setting is withdrawn\n")

    def git_server(self):
        """A git server, which the guard passes as 127.0.0.1:<its port> in place of github.com:443 (--target), so that
        the server is at the URL's own host and port, and a git that connects directly reaches it with no network:
        (its port, that site, its repository's URL, the commit of that repository's main)."""
        root, _, commit = make_origin(self.d)
        cert, key = certificate(self.d)
        git(self.d, "config", "--file", self.config, "http.sslCAInfo", cert)
        server = GitServer(root, cert, key)
        self.addCleanup(server.close)
        site = "127.0.0.1:%d" % server.port
        return server.port, site, "https://%s/o/r" % site, commit

    def assert_direct(self, url, commit, *envs):
        """git ls-remote url, under each of envs, reaches the server, and not through a relay: no relay logs an
        attempt meanwhile."""
        before = self.read_log()
        for env in envs:
            r = run(["git", "ls-remote", url], self.d, env)
            self.assertEqual(r.returncode, 0, r.stderr + self.read_log())
            self.assertIn(commit, r.stdout)
        self.assertEqual(attempts(self.read_log()[len(before):]), {}, self.read_log())

    def checkout_home(self):
        """A HOME whose ~/.gitconfig is a copy of the global configuration, as actions/checkout makes one when it
        starts, for the whole checkout."""
        home = os.path.join(self.d, "checkout-home")
        os.mkdir(home)
        shutil.copy(self.config, os.path.join(home, ".gitconfig"))
        return home

    @unittest.skipUnless(shutil.which("openssl"), NO_OPENSSL)
    def test_a_killed_relay_starts_again_on_its_port_and_when_it_cannot_git_connects_directly(self):
        """actions/checkout copies ~/.gitconfig into the HOME it gives git when it starts, so that copy names the
        relay's port for the whole checkout: a relay killed under it starts again on that very port, and git through
        the copy and through the global configuration both reach the server.  When the supervisor cannot start the
        relay again, it withdraws its setting and takes its include line away, and git connects directly, through the
        copy too, whose include line names the supervisor's file, which is gone with it."""
        port, site, url, commit = self.git_server()
        relay = self.start_guard(port, target=site)
        [supervisor] = map(int, SUPERVISOR.findall(self.read_log()))
        checkout_home = self.checkout_home()
        first = self.relay_pids()
        self.kill_the_relay()
        restarted = self.read_log()
        for env in (environment(checkout_home), self.env):
            r = run(["git", "ls-remote", url], self.d, env)
            self.assertEqual(r.returncode, 0, r.stderr + self.read_log())
            self.assertIn(commit, r.stdout)
        relayed = self.read_log()[len(restarted):]
        self.assertGreaterEqual(relayed.count(" %s attempt 1/3: answered" % site), 2, relayed)
        self.assertRegex(restarted, r"the relay ended \(wait status 9\); the relay \(pid \d+\) listens on %s again"
                         % re.escape(relay))
        self.assertNotIn(self.relay_pids()[-1], first)
        self.assertEqual(self.proxy_setting(), relay)
        self.assert_told(AGAIN)
        self.make_the_supervisor_give_up()
        restarts = self.read_log().count("the relay ended") - 1
        self.assert_told(*[AGAIN] * restarts, DIRECTLY % (r"it ended \d+ times in \d+ s", re.escape(site)))
        self.assertTrue(wait_for(lambda: relay_closed(self.log), within=5))
        self.assertIn(ENDS + "its include line is taken away\n", self.read_log())
        r = run(["git", "config", "--get-urlmatch", "http.proxy", "https://%s/" % site], self.d, self.env)
        self.assertEqual((r.returncode, r.stdout), (1, ""))
        self.after_exit(supervisor)
        self.assert_direct(url, commit, self.env, environment(checkout_home))

    def test_sigterm_to_the_supervisor_ends_the_relay_and_takes_the_setting_away(self):
        """SIGTERM is how a runner ends what a job left running: the supervisor starts no new relay then, and leaves
        git a direct path."""
        upstream = Upstream()
        self.addCleanup(upstream.close)
        self.start_guard(upstream.port)
        [supervisor] = SUPERVISOR.findall(self.read_log())
        os.kill(int(supervisor), signal.SIGTERM)
        self.assertTrue(wait_for(lambda: ENDS in self.read_log(), within=UNSET_S + TERM_S + 5), self.read_log())
        self.assertIn("the supervisor got SIGTERM, so it does not start again; its setting is withdrawn\n",
                      self.read_log())
        self.assertIn(ENDS + "its include line is taken away\n", self.read_log())
        self.assertEqual((self.proxy_setting(), self.include_paths()), ("", []))
        self.assertTrue(wait_for(lambda: relay_closed(self.log), within=5))
        self.assert_told(DIRECTLY % ("the supervisor got SIGTERM", "github.com"))

    @unittest.skipUnless(shutil.which("openssl"), NO_OPENSSL)
    def test_a_supervisor_and_its_relay_killed_together_leave_git_a_direct_path(self):
        """A SIGKILL of the supervisor's session, as the out-of-memory killer may give, leaves nothing that could take
        the setting away: git, through the global configuration and through actions/checkout's copy of it, connects
        directly once the supervisor has exited.  The guard runs under a driver that is its subreaper (SUBREAPER), so
        the killed supervisor and relay stay zombies until the driver reaps them, and the probe's form answers ENOENT
        then too (the ForcedForm class skips that phase).  Then the include line is made to name a live process of
        the same user, the driver's sleep, as a later process that took the supervisor's pid would be: its
        working folder holds no such file and it holds no such descriptor, so git still connects directly."""
        port, site, url, commit = self.git_server()
        driver = subprocess.Popen(
            ["python3", "-c", SUBREAPER, *self.start_argv(port, ["--answer-s", str(BOUND), "--target", site])],
            cwd=self.d, env=self.env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self.addCleanup(driver.stdout.close)
        self.addCleanup(driver.wait)
        self.addCleanup(driver.stdin.close)
        self.assertEqual(driver.stdout.readline(), "prctl 0\n")
        self.assert_started(subprocess.CompletedProcess([], *json.loads(driver.stdout.readline())), target=site)
        envs = (self.env, environment(self.checkout_home()))
        [supervisor] = map(int, SUPERVISOR.findall(self.read_log()))
        [relay] = self.relay_pids()
        os.killpg(supervisor, signal.SIGKILL)
        self.assertTrue(wait_for(lambda: (state(supervisor), state(relay)) == ("Z", "Z")),
                        (state(supervisor), state(relay)))
        if self.FORCED:
            with self.subTest(phase="zombie"):
                self.skipTest("this kernel answers EACCES for the forced form's path of a zombie")
        else:
            self.assert_direct(url, commit, *envs)
            self.assertEqual((state(supervisor), state(relay)), ("Z", "Z"))
        driver.stdin.write("reap %d %d\n" % (supervisor, relay))
        driver.stdin.flush()
        self.assertEqual(driver.stdout.readline(), "reaped\n")
        self.after_exit(supervisor)
        self.assert_direct(url, commit, *envs)
        driver.stdin.write("sleep\n")
        driver.stdin.flush()
        sleeper = int(driver.stdout.readline())
        for config in (self.config, os.path.join(self.d, "checkout-home", ".gitconfig")):
            text = read(config)
            self.assertIn("/proc/%d/" % supervisor, text)
            with open(config, "w") as f:
                f.write(text.replace("/proc/%d/" % supervisor, "/proc/%d/" % sleeper))
        self.assertNotIn(state(sleeper), ("Z", None))
        self.assert_direct(url, commit, *envs)
        self.assert_told()


class GivingUp(Guarded):
    """A start that no longer waits for its supervisor has said that the guard did not start, so neither a relay nor an
    include line stays, and the start returns in time.  The supervisor here
    takes longer than the start waits: a stand-in git on PATH takes WRITE_S to write the include line (as a git config
    that waits on another step's lock does); as it begins, it writes its parent's pid, the supervisor's, to `writing`
    by a rename, so that the file is whole once it is there, and it creates `written` when its wait is over."""
    WRITE_S = 2
    WARNING = "::warning::git-guard: not started: the relay did not come up in 1 s (log: %s)\n"

    def setUp(self):
        super().setUp()
        self.writing, self.written = os.path.join(self.d, "writing"), os.path.join(self.d, "written")
        self.slow_write = (WRITE, 'echo $PPID > "%s.new" && mv "%s.new" "%s"; sleep %d </dev/null >/dev/null 2>&1; '
                                  ': > "%s"' % (self.writing, self.writing, self.writing, self.WRITE_S, self.written))
        self.direct = self.env
        self.env = self.stand_in(self.slow_write)
        self.upstream = Upstream()
        self.addCleanup(self.upstream.close)

    def assert_gave_up(self, how, became):
        """See the start's last line say how its supervisor ended and what became of its include line, see nothing
        named, and see the relay closed."""
        m = re.search(r"the start gave up on the relay at %s: its supervisor \(pid \d+\) %s; %s\n\Z"
                      % (RELAY_URL_RE, how, re.escape(became)), self.read_log())
        self.assertTrue(m, self.read_log())
        self.assertEqual((self.proxy_setting(), self.include_paths()), ("", []))
        self.assertTrue(relay_closed(self.log))
        self.assertEqual(self.told(), [])

    def test_a_start_that_gives_up_ends_the_supervisor_and_its_relay_and_names_nothing(self):
        """The start waits 1 s (--ready-s), then ends the supervisor's session by SIGTERM: the git config that was
        writing the include line ends before it writes it, the relay ends, and the supervisor leaves the take-away to
        the start, which it does only on that SIGTERM (its own write's bound would end it with another line).  Past the
        stand-in's WRITE_S, nothing names the relay."""
        r = self.run_start(self.upstream.port, ("--answer-s", str(BOUND), "--ready-s", "1"))
        self.assertEqual((r.returncode, r.stdout), (0, self.WARNING % self.log), r.stderr)
        self.assertTrue(os.path.exists(self.writing), "the supervisor never began to write its include line")
        time.sleep(self.WRITE_S + 0.5)
        self.assertFalse(os.path.exists(self.written),
                         "the git config the start gave up on ran on:\n" + self.read_log())
        self.assertNotIn("listens on", self.read_log())
        self.assertIn(ENDS + "the start takes its include line away\n", self.read_log())
        self.assert_gave_up("is ended", "git's global configuration holds no include line of it")


class Refused(Guarded):
    """A start that cannot set the relay up names nothing, leaves no relay, says why in its one warning line and exits
    0: the step never fails its job, and the warning's reason is what a reader of the run acts on."""

    def start_with(self, *options):
        return run(["python3", GUARD, "start", *self.form_options(), *options], self.d, self.env, timeout=30)

    def assert_refused(self, r, why):
        self.assertEqual((r.returncode, r.stderr), (0, ""), r.stdout)
        self.assertRegex(r.stdout, r"\A::warning::git-guard: not started: %s\n\Z" % why)

    def test_a_malformed_upstream_or_target_is_a_warning(self):
        """And a malformed --forms, the probe's test option, which a start that forces its form does not take."""
        for option, value, why in (("--upstream", "no-port", "'no-port' is not HOST:PORT"),
                                   ("--target", "localhost", "'localhost' is not HOST:PORT"),
                                   ("--forms", "cwd,dir", "'dir' is not an include form: cwd or fd")):
            with self.subTest(**{option: value}):
                if option == "--forms" and self.FORCED:
                    self.skipTest("the probe's case: a start takes --form or --forms, not both")
                r = self.start_with(option, value, "--log", self.log)
                self.assert_refused(r, re.escape("ValueError: " + why))
                self.assertEqual(self.proxy_setting(), "")
                self.assertEqual(self.read_log(), "")

    def test_a_proxy_another_step_named_stops_the_start(self):
        """Another step's proxy for github.com, here in a file that git's global configuration includes: the start
        reads the setting through includes, as git does, names nothing and says which proxy it found."""
        with open(os.path.join(self.d, "other.gitconfig"), "w") as f:
            f.write('[http "https://github.com/"]\n\tproxy = http://proxy.invalid:3128\n')
        with open(self.config, "w") as f:
            f.write("[include]\n\tpath = other.gitconfig\n")
        r = self.start_with("--upstream", "127.0.0.1:1", "--log", self.log)
        self.assert_refused(r, re.escape("git's global configuration names http://proxy.invalid:3128 as %s" % KEY))
        self.assertEqual(read(self.config), "[include]\n\tpath = other.gitconfig\n")
        self.assertEqual(self.read_log(), "")


class Api(http.server.BaseHTTPRequestHandler):
    """GitHub's API as the step reads it: /rate_limit, answered with rate_status and `remaining` calls left (None: an
    answer that names no such number), in its JSON and its x-ratelimit headers; and the guard's file at its contents
    path, answered for each query (`ref=...`) with the status that `guard` gives it, by default 200 and the guard's
    bytes, or `guard_bytes` where a case gives other bytes.  It keeps each request's path and authorization header."""
    asked = remaining = rate_status = guard = guard_bytes = None

    def do_GET(self):
        self.asked.append((self.path, self.headers.get("authorization")))
        path, _, query = self.path.partition("?")
        if path == "/rate_limit":
            core = {} if self.remaining is None else {"remaining": self.remaining}
            self.answer(self.rate_status, json.dumps({"resources": {"core": core}}).encode(),
                        {"X-RateLimit-Limit": "5000", "X-RateLimit-Remaining": str(self.remaining)})
        elif path == "/repos/o/r/contents/" + GUARD_PATH:
            status = self.guard.get(query, 200)
            with open(GUARD, "rb") as f:
                served = f.read() if self.guard_bytes is None else self.guard_bytes
            self.answer(status, served if status == 200 else b'{"message": "Not Found"}', {})
        else:
            self.answer(404, b'{"message": "Not Found"}', {})

    def answer(self, status, body, headers):
        self.send_response(status)
        for name, value in headers.items():
            self.send_header(name, value)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *args):
        pass


@unittest.skipUnless(os.path.exists(PR_YML), NO_PR_YML)
class Step(unittest.TestCase):
    """The run of each job's step `the stall guard of github.com (the workflow's env says why)`: `eval
    "$STALL_GUARD"`, with pr.yml's STALL_GUARD and the step's GUARD_TOKEN, against a stand-in of GitHub's API.  It reads
    the API's budget, then the guard, and starts it; the step never fails: under 3000 calls left, a read that fails, a
    guard whose start exits non-zero, or a NO_PROXY the guard would be passed by leaves one warning that says why, and
    no proxy setting."""
    CONTENTS = "/repos/o/r/contents/%s?ref=" % GUARD_PATH
    WARNING = "::warning::git-guard: not started: %s\n"

    def setUp(self):
        self.d = tempfile.mkdtemp(prefix="oft-git-guard-")
        self.addCleanup(shutil.rmtree, self.d, ignore_errors=True)
        self.log = os.path.join(self.d, "git-guard.log")
        # by SIGKILL, since STALL_GUARD names no runner, and a guard that ends by itself says so in the job's log
        self.addCleanup(kill_guards, self.log)
        self.config = os.path.join(self.d, "gitconfig")
        open(self.config, "w").close()
        self.api = type("Handler", (Api,), {"asked": [], "remaining": 4999, "rate_status": 200, "guard": {}})
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), self.api)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        self.url = "http://127.0.0.1:%d" % server.server_address[1]
        self.command = yamlio.load_file(PR_YML)["env"]["STALL_GUARD"]

    def run_step(self, run='eval "$STALL_GUARD"', **extra):
        env = environment(self.d, self.config, STALL_GUARD=self.command, GUARD_TOKEN="a-token",
                          GITHUB_SHA="c" * 40, GITHUB_API_URL=self.url, GITHUB_REPOSITORY="o/r", RUNNER_TEMP=self.d)
        env.update(extra)
        self.api.asked.clear()
        r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", run],
                           env=env, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        return r

    def asked(self):
        return [path for path, _ in self.api.asked]

    def proxy_setting(self):
        r = subprocess.run(["git", "config", "--file", self.config, "--includes", "--get", KEY], capture_output=True,
                           text=True)
        return r.stdout.strip()

    def test_the_step_reads_the_budget_then_the_guard_at_the_run_s_commit_and_starts_it(self):
        """The step's whole output on a start: where git now goes, by which include form, on which kernel and its
        kernel.pid_max, and the log, then the one line that counts a start, with the budget the API's headers gave.
        Both reads carry the job's token."""
        r = self.run_step()
        url = self.proxy_setting()
        self.assertRegex(url, r"\Ahttp://127\.0\.0\.1:\d+\Z")
        lines = r.stdout.splitlines()
        self.assertEqual(len(lines), 2, r.stdout)
        first, last = lines
        m = STARTED_LINE.fullmatch(first)
        self.assertTrue(m, r.stdout)
        with open("/proc/sys/kernel/pid_max") as f:
            pid_max = f.read().strip()
        self.assertEqual((m["site"], m["url"], m["form"].split()[0], m["kernel"], m["pid_max"], m["log"]),
                         ("github.com", url, PROBE_FORM, os.uname().release, pid_max, self.log))
        self.assertEqual(last, "%s (x-ratelimit-limit 5000, x-ratelimit-remaining 4999)" % STARTED)
        self.assertNotIn(STARTED, read(self.log))
        self.assertEqual(self.api.asked, [("/rate_limit", "Bearer a-token"),
                                          (self.CONTENTS + "c" * 40, "Bearer a-token")])

    def test_the_native_step_reads_the_guard_at_its_own_commit_and_leaves_it_no_way_to_an_id_token(self):
        """The step of native-merge-group.yml in a job without id-token and in one with it."""
        run = 'GITHUB_SHA=$W; unset "${!ACTIONS_ID_TOKEN@}"; eval "$STALL_GUARD"'
        native = os.path.join(REPO, ".github", "workflows", "native-merge-group.yml")
        if os.path.isfile(native):   # a release has none
            with open(native, encoding="utf-8") as f:
                text = f.read()
            self.assertEqual(re.findall(r"^ +run: (.*STALL_GUARD.*)$", text, re.M), [run])
            self.assertIn("env: {GUARD_TOKEN: '${{ github.token }}', W: '${{job.workflow_sha}}'}\n        run: " + run,
                          text)
        for given in ({}, {"ACTIONS_ID_TOKEN_REQUEST_URL": "https://token.invalid",
                           "ACTIONS_ID_TOKEN_REQUEST_TOKEN": "planted"}):
            with self.subTest(given=sorted(given)):
                r = self.run_step(run, W="e" * 40, **given)
                self.assertEqual(self.asked(), ["/rate_limit", self.CONTENTS + "e" * 40])
                self.assertNotEqual(self.proxy_setting(), "", r.stdout)
                running = guards(self.log, SUPERVISOR) + guards(self.log, RELAY)
                self.assertEqual(len(running), 2)
                for pid in running:
                    with open("/proc/%d/environ" % pid, "rb") as f:
                        names = [entry.split(b"=")[0] for entry in f.read().split(b"\0")]
                    self.assertIn(b"GUARD_TOKEN", names)
                    self.assertEqual([name for name in names if name.startswith(b"ACTIONS_ID_TOKEN")], [])
                kill_guards(self.log)

    def test_a_job_that_holds_id_token_reads_main_s_guard(self):
        r = self.run_step(ACTIONS_ID_TOKEN_REQUEST_URL="https://token.invalid")
        self.assertEqual(self.asked(), ["/rate_limit", self.CONTENTS + "main"])
        self.assertTrue(r.stdout.splitlines()[-1].startswith(STARTED + " ("), r.stdout)

    def test_a_guard_whose_start_exits_non_zero_is_a_warning_that_says_so(self):
        """A job that holds id-token runs main's guard with the run's own STALL_GUARD, so a start that main's guard
        refuses (an option it does not know: argparse's exit 2), or a guard this Python cannot read (exit 1), must
        fail open like every other failure of the start."""
        for text, code in ((b"import sys\nsys.exit(2)\n", 2), (b"def broken(:\n", 1)):
            with self.subTest(code=code):
                self.api.guard_bytes = text
                r = self.run_step()
                self.assertEqual(r.stdout, self.WARNING % ("the guard's start exited %d" % code))
                self.assertEqual(self.proxy_setting(), "")


if __name__ == "__main__":
    unittest.main()
