"""git-guard, .github/workflows/stall-guard.py (tools/oft/README.md, "The stall guard"): a relay on 127.0.0.1 through
which git reaches github.com, by the proxy setting http.https://github.com/.proxy in a file that git's global
configuration includes through the supervisor's /proc entry (include.path), so that the setting ends with the
supervisor.  It keeps the client's first bytes (its TLS ClientHello) and sends them again on a new connection when
github.com sends no byte within an attempt's bound, at most 3 attempts in all; once github.com has answered it copies
both ways with no time limit; and its supervisor starts it again on the same port when it ends, and withdraws the
setting and takes its include line away when it cannot.  Each case starts the guard under a global configuration of its
own, with no NO_PROXY, against a stand-in for github.com:443 on 127.0.0.1: a TCP listener, or a TLS git server (git
http-backend) with a certificate made for the case, and with an attempt's bound of a second in place of 30 s.  No case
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
import re
import resource
import runpy
import select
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
from oft.tests.helpers import NO_HOME, REPO, child_environment, git, git_repo

# The guard, the one place that names its path, so that a move of the guard is a one-line change here.
GUARD = os.path.join(REPO, ".github", "workflows", "stall-guard.py")
GUARD_PATH = os.path.relpath(GUARD, REPO)
NO_GUARD = "no %s beside tools/oft" % GUARD_PATH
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
BOUND = 1         # the --answer-s of most cases
TRIES = 3
# the guard's seconds: the start's wait for a supervisor's end after SIGTERM, a take-away of an include line, and the
# grace between SIGTERM and SIGKILL of a git config that reaches its time
END_S, UNSET_S, TERM_S = 4, 2, 1
# the longest a guarded access to a github.com that never answers may take: each attempt's bound, and 5 s for git
FAILS_WITHIN = TRIES * BOUND + 5
RELAY = re.compile(r"the relay \(pid (\d+)\)")
SUPERVISOR = re.compile(r"\(the supervisor is pid (\d+)\)")
NAMED = re.compile(r", and the include (\S+) names it ")
GAVE_UP = "so it does not start again"   # the supervisor's line when it starts no new relay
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
TAKE_AWAY = '*" --unset-all "*'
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


def stop_guards(log):
    """End each guard that log names and that still runs: SIGTERM to its supervisor, which withdraws its setting, kills
    its relay, takes its include line away and exits; then SIGKILL to each relay of the log that still runs, as one
    whose supervisor was killed alone does.  Wait for the supervisors' ends, so that none still writes git's
    configuration when the case's folder goes; a guard that does not end so is killed, and the cleanup fails."""
    if not os.path.exists(log):
        return
    running = [pid for pid in map(int, SUPERVISOR.findall(whole_lines(read(log)))) if is_guard(pid)]
    for pid in running:
        os.kill(pid, signal.SIGTERM)
    ended = wait_for(lambda: not any(map(is_guard, running)), within=10)
    for pid in running + [int(p) for p in RELAY.findall(whole_lines(read(log)))]:
        if is_guard(pid):
            os.kill(pid, signal.SIGKILL)
    if not ended:
        raise AssertionError("a guard did not end on SIGTERM to its supervisor:\n" + read(log))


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


def wait_for(condition, within=10):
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
    and answers each other's first read with answer, when given, and is silent after."""

    def __init__(self, answer=None, silent=()):
        self.answer, self.silent = answer, set(silent)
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
                if answer is not None and first:
                    c.sendall(answer)
        except OSError:
            pass
        ended.set()


class GitServer(Listening):
    """A stand-in for github.com:443 that serves git: TLS with a certificate for github.com and 127.0.0.1 around
    HTTP/1.1, each request run by `git http-backend` as a CGI program over the repositories under root
    (https://github.com/o/r is root/o/r), one request a connection.  The next `silent` connections it accepts get no
    answer at all, as GitHub leaves a handshake unanswered; it serves every other."""

    def __init__(self, root, cert, key):
        self.root, self.silent = root, 0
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
            c.settimeout(30)
            with self.context.wrap_socket(c, server_side=True) as s, s.makefile("rb") as f:
                method, target, _ = f.readline().decode("latin-1").split(" ", 2)
                headers = {}
                for line in iter(lambda: f.readline().decode("latin-1").rstrip("\r\n"), ""):
                    name, _, value = line.partition(":")
                    headers[name.strip().lower()] = value.strip()
                if "transfer-encoding" in headers:
                    raise ValueError("a chunked request body: git sends one only past http.postBuffer")
                if headers.get("expect", "").lower() == "100-continue":
                    s.sendall(b"HTTP/1.1 100 Continue\r\n\r\n")
                body = f.read(int(headers.get("content-length") or 0))
                s.sendall(self.respond(method, target, headers, body))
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
        lines += ["Content-Length: %d" % len(out), "Connection: close"]
        return ("HTTP/1.1 %s\r\n%s\r\n\r\n" % (status, "\r\n".join(lines))).encode("latin-1") + out


def certificate(d):
    """(certificate, key) files under d: a self-signed certificate for github.com and 127.0.0.1, made at test time, so
    that no key is kept in the tree."""
    cert, key = os.path.join(d, "server.pem"), os.path.join(d, "server-key.pem")
    subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1", "-nodes",
                    "-keyout", key, "-out", cert, "-days", "2", "-subj", "/CN=github.com",
                    "-addext", "subjectAltName=DNS:github.com,IP:127.0.0.1"], check=True, capture_output=True)
    return cert, key


def make_origin(d):
    """The repository the accesses read, as a server keeps it: a bare repository at d/root/o/r with a/one.txt and
    b/two.txt in one commit on main, which serves a fetch without blobs and any object asked for.  (root, the bare
    repository, the commit)."""
    src = os.path.join(d, "src")
    for rel, text in (("a/one.txt", "one\n"), ("b/two.txt", "two\n")):
        os.makedirs(os.path.dirname(os.path.join(src, rel)), exist_ok=True)
        with open(os.path.join(src, rel), "w") as f:
            f.write(text)
    commit = git_repo(src)
    root = os.path.join(d, "root")
    bare = os.path.join(root, "o", "r")
    git(d, "clone", "-q", "--bare", src, bare)
    git(bare, "config", "uploadpack.allowFilter", "true")
    git(bare, "config", "uploadpack.allowAnySHA1InWant", "true")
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
    names.  In a class with FORCED, each start takes FORCED_FORM (--form) in place of the probe's form."""
    FORCED = False

    def setUp(self):
        self.d = tempfile.mkdtemp(prefix="oft-git-guard-")
        self.addCleanup(shutil.rmtree, self.d, ignore_errors=True)
        self.config = os.path.join(self.d, "gitconfig")
        open(self.config, "w").close()
        self.log = os.path.join(self.d, "git-guard.log")
        self.env = environment(self.d, self.config)
        self.key = KEY
        self.addCleanup(stop_guards, self.log)

    def form_options(self):
        return ["--form", FORCED_FORM] if self.FORCED else []

    def start_argv(self, upstream_port, options):
        """`stall-guard.py start` against the stand-in at upstream_port, with the class's form and options."""
        return ["python3", GUARD, "start", *self.form_options(), "--upstream", "127.0.0.1:%d" % upstream_port, "--log",
                self.log, *options]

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
        if (FORCED_FORM if self.FORCED else PROBE_FORM) == "cwd":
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
        """Wait until the supervisor pid has exited, so that a git read meets no live supervisor; in a FORCED class,
        until something has reaped it too, since that form's path of an exited process not yet reaped answers EACCES,
        on which git fails.  A class of the probe's form reads at once, so its reads also meet that window."""
        self.assertTrue(wait_for(lambda: state(pid) in ("Z", None)), "pid %d did not exit" % pid)
        if self.FORCED:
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

    def tunnel(self, url, timeout=5):
        """A client socket through the relay at url to github.com:443, past the relay's 200."""
        c = socket.create_connection(("127.0.0.1", int(url.rsplit(":", 1)[1])), timeout=timeout)
        self.addCleanup(c.close)
        c.sendall(b"CONNECT github.com:443 HTTP/1.1\r\nHost: github.com:443\r\n\r\n")
        self.assertEqual(c.recv(4096), b"HTTP/1.1 200 Connection established\r\n\r\n")
        return c


class Unanswered(Guarded):
    """A github.com that takes the TCP connection and never answers the TLS handshake.  Unguarded, libcurl waits 300 s
    for each."""

    def setUp(self):
        super().setUp()
        self.stall = Upstream()
        self.addCleanup(self.stall.close)
        _, self.origin, _ = make_origin(self.d)

    def test_each_access_fails_after_three_attempts_of_the_same_first_bytes(self):
        """Each access a job makes, the lazy fetches of a blobless checkout among them, fails within the three bounds
        rather than 300 s, after three connections to github.com that each carry the client's very ClientHello: the
        relay replays what it kept, since git sends nothing more until the server answers."""
        self.start_guard(self.stall.port)
        for kind in ACCESSES:
            with self.subTest(access=kind):
                argv, cwd, env = access(kind, URL, self.origin, tempfile.mkdtemp(dir=self.d), self.config)
                before = len(self.stall.received)
                began = time.monotonic()
                r = run(argv, cwd, env, timeout=FAILS_WITHIN + 30)
                took = time.monotonic() - began
                self.assertNotEqual(r.returncode, 0, r.stdout)
                self.assertLess(took, FAILS_WITHIN, r.stderr)
                got = [bytes(b) for b in self.stall.received[before:]]
                self.assertEqual(len(got), TRIES, self.read_log())
                self.assertTrue(got[0], "the client sent no ClientHello")
                self.assertEqual(set(got), {got[0]})
        log = self.read_log()
        self.assertEqual(list(attempts(log).values()),
                         [[(k, "no byte in 1 s") for k in range(1, TRIES + 1)]] * len(ACCESSES), log)
        self.assertEqual(log.count("no answer in 3 attempts; the client's connection is closed"), len(ACCESSES))

    def test_without_the_guard_each_access_waits_past_three_attempts(self):
        """The control: each access pointed straight at the same listener, with no proxy, is still waiting when the
        test's own timeout kills it at the guarded bound, having made one connection and no other."""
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


class Concurrent(Guarded):
    """Each connection through the relay is handled on a thread of its own."""

    def test_a_connection_that_waits_holds_up_no_other(self):
        """Two clients at once: the first meets a silent github.com, the second an answering one.  The second gets its
        answer at once while the first still waits out its bound, so one unanswered handshake costs no other git
        command of the job its time."""
        upstream = Upstream(answer=b"server hello", silent={0})
        self.addCleanup(upstream.close)
        url = self.start_guard(upstream.port, answer_s=2)
        waiting = self.tunnel(url)
        waiting.sendall(b"the first client's hello")
        self.assertTrue(wait_for(lambda: len(upstream.received) == 1))
        answered = self.tunnel(url)
        began = time.monotonic()
        answered.sendall(b"the second client's hello")
        self.assertEqual(answered.recv(4096), b"server hello")
        self.assertLess(time.monotonic() - began, 1)
        self.assertEqual(select.select([waiting], [], [], 0)[0], [])
        self.assertEqual(waiting.recv(4096), b"server hello")
        found = attempts(self.read_log())
        self.assertEqual(found, {1: [(1, "no byte in 2 s"), (2, "answered")], 2: [(1, "answered")]})


class SplitHello(Guarded):
    """The bytes the relay keeps are every byte the client sent before github.com's first, in their order."""

    def test_first_bytes_sent_in_two_reads_after_the_200_go_whole_to_the_next_attempt(self):
        """A client that sends its first bytes only after the relay's 200, in two parts with a pause between them, to
        a github.com whose first connection is silent: the second attempt's connection gets both parts, in order,
        and nothing else, so the server reads the ClientHello the client sent."""
        upstream = Upstream(answer=b"server hello", silent={0})
        self.addCleanup(upstream.close)
        url = self.start_guard(upstream.port)
        c = self.tunnel(url)
        first, second = b"the first part of the hello, ", b"and its second part"
        c.sendall(first)
        time.sleep(0.3)
        c.sendall(second)
        self.assertEqual(c.recv(4096), b"server hello")
        self.assertTrue(wait_for(lambda: len(upstream.received[1]) >= len(first + second), within=2))
        time.sleep(0.1)
        self.assertEqual(bytes(upstream.received[1]), first + second)
        self.assertEqual(attempts(self.read_log()), {1: [(1, "no byte in 1 s"), (2, "answered")]})


class Tunnel(Guarded):
    def test_an_answered_connection_passes_both_ways_with_no_time_limit(self):
        """Once github.com has answered, a silence of any length cuts nothing, since a server can build a pack for
        minutes before its next byte: here the reply to a request comes after three times the attempt's bound."""
        upstream = Upstream(answer=b"server hello")
        self.addCleanup(upstream.close)
        url = self.start_guard(upstream.port)
        c = self.tunnel(url, timeout=15)
        c.sendall(b"client hello")
        self.assertEqual(c.recv(4096), b"server hello")
        c.sendall(b"a request")
        time.sleep(3 * BOUND)
        upstream.conns[0].sendall(b"the pack")
        self.assertEqual(c.recv(4096), b"the pack")
        self.assertEqual(bytes(upstream.received[0]), b"client hello" + b"a request")
        self.assertFalse(upstream.ended[0].is_set())
        self.assertEqual(attempts(self.read_log()), {1: [(1, "answered")]})

    def test_a_connect_to_another_host_is_refused(self):
        """The relay passes github.com:443 alone: it is no open proxy for anything else on the runner."""
        upstream = Upstream(answer=b"x")
        self.addCleanup(upstream.close)
        url = self.start_guard(upstream.port)
        c = socket.create_connection(("127.0.0.1", int(url.rsplit(":", 1)[1])), timeout=10)
        self.addCleanup(c.close)
        c.sendall(b"CONNECT example.com:443 HTTP/1.1\r\n\r\n")
        self.assertTrue(c.recv(4096).startswith(b"HTTP/1.1 403"))
        self.assertEqual(upstream.received, [])
        self.assertIn("connection 1 example.com:443: refused", self.read_log())


class Ending(Guarded):
    """When the relay ends, its supervisor starts a new relay on the same port; when it cannot, it withdraws its own
    setting and takes its own include line away, and only that.  Each way the supervisor ends, a kill included, leaves
    git a direct path."""

    def kill_the_relay(self):
        """SIGKILL the relay that runs now, and wait for the supervisor's line of its end."""
        ends = self.read_log().count("the relay ended")
        os.kill(self.relay_pids()[-1], signal.SIGKILL)
        self.assertTrue(wait_for(lambda: self.read_log().count("the relay ended") > ends, within=5), self.read_log())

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
        self.make_the_supervisor_give_up()
        self.assertTrue(wait_for(lambda: relay_closed(self.log), within=5))
        self.assertIn(ENDS + "its include line is taken away\n", self.read_log())
        r = run(["git", "config", "--get-urlmatch", "http.proxy", "https://%s/" % site], self.d, self.env)
        self.assertEqual((r.returncode, r.stdout), (1, ""))
        self.after_exit(supervisor)
        self.assert_direct(url, commit, self.env, environment(checkout_home))

    def test_a_proxy_setting_another_step_wrote_stays_when_the_supervisor_gives_up(self):
        """A later step that names another proxy: a restart leaves it alone, and when the supervisor gives up it
        removes only its own include line, so that step's setting stays as it wrote it."""
        upstream = Upstream()
        self.addCleanup(upstream.close)
        self.start_guard(upstream.port)
        run(["git", "config", "--global", KEY, "http://proxy.invalid:3128"], self.d, self.env)
        self.kill_the_relay()
        self.assertEqual(self.proxy_setting(), "http://proxy.invalid:3128")
        self.make_the_supervisor_give_up()
        self.assertEqual(self.proxy_setting(), "http://proxy.invalid:3128")
        self.assertEqual(self.include_paths(), [])
        self.assertIn(ENDS + "its include line is taken away\n", self.read_log())

    def test_an_http_proxy_another_step_added_stays_when_the_supervisor_gives_up(self):
        """A later step that adds http.proxy: the supervisor removes its own include line and leaves http.proxy."""
        upstream = Upstream()
        self.addCleanup(upstream.close)
        self.start_guard(upstream.port)
        run(["git", "config", "--global", "http.proxy", "http://proxy.invalid:3128"], self.d, self.env)
        self.make_the_supervisor_give_up()
        self.assertEqual(self.proxy_setting(), "")
        self.assertEqual(self.proxy_setting("http.proxy"), "http://proxy.invalid:3128")
        self.assertIn(ENDS + "its include line is taken away\n", self.read_log())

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

    def test_a_second_start_while_the_relay_answers_starts_nothing(self):
        """A second start, as a job with two guard steps would make: it names the running relay and starts no other,
        so two supervisors never fight over one setting."""
        upstream = Upstream()
        self.addCleanup(upstream.close)
        url = self.start_guard(upstream.port)
        r = self.run_start(upstream.port)
        self.assertEqual((r.returncode, r.stdout), (0, "git-guard: already running at %s\n" % url), r.stderr)
        time.sleep(0.2)
        self.assertEqual(len(self.relay_pids()), 1, self.read_log())
        self.assertEqual(self.proxy_setting(), url)

    def take_away_that_does_not_end(self):
        """Puts first on self.env's PATH a stand-in git whose take-away of an include line ignores SIGTERM and does
        not end; the file that the take-away makes as it begins."""
        taking_away = os.path.join(self.d, "taking-away")
        self.env = self.stand_in((TAKE_AWAY, ': > "%s"; trap "" TERM; exec sleep 600 </dev/null >/dev/null 2>&1'
                                  % taking_away))
        return taking_away

    @unittest.skipUnless(shutil.which("openssl"), NO_OPENSSL)
    def test_git_connects_directly_while_and_after_the_supervisor_fails_to_take_its_line_away(self):
        """A supervisor's take-away of its include line that does not end, here a stand-in git that ignores SIGTERM:
        git connects directly while that take-away runs, since the supervisor withdrew its setting first, and
        once the supervisor has killed that git at UNSET_S and TERM_S and exited, with the line still in git's
        global configuration, since the line's path is gone with the supervisor."""
        taking_away = self.take_away_that_does_not_end()
        port, site, url, commit = self.git_server()
        self.start_guard(port, target=site)
        include = self.include_paths()
        [supervisor] = map(int, SUPERVISOR.findall(self.read_log()))
        os.kill(supervisor, signal.SIGTERM)
        self.assertTrue(wait_for(lambda: os.path.exists(taking_away), within=5), self.read_log())
        self.assertNotIn(ENDS, self.read_log())
        self.assert_direct(url, commit, self.env)
        self.assertEqual(self.include_paths(), include)
        self.assertTrue(wait_for(lambda: ENDS in self.read_log(), within=UNSET_S + TERM_S + 5), self.read_log())
        self.assertIn(ENDS + "the take-away of its include line did not finish in %d s\n" % UNSET_S, self.read_log())
        self.after_exit(supervisor)
        self.assert_direct(url, commit, self.env)
        self.assertEqual(self.include_paths(), include)

    @unittest.skipUnless(shutil.which("openssl"), NO_OPENSSL)
    def test_git_connects_directly_while_a_supervisor_that_gave_up_on_its_relay_takes_its_line_away(self):
        """A supervisor that gives up on its relay, here after more than RESTARTS ends, withdraws its setting before
        its take-away, as one that gets SIGTERM does: while that take-away runs, here one that does not end, git
        connects directly and waits on no port that no relay serves."""
        taking_away = self.take_away_that_does_not_end()
        port, site, url, commit = self.git_server()
        self.start_guard(port, target=site)
        for _ in range(10):
            if GAVE_UP in self.read_log():
                break
            self.kill_the_relay()
        self.assertTrue(wait_for(lambda: os.path.exists(taking_away), within=5), self.read_log())
        self.assertNotIn(ENDS, self.read_log())
        self.assert_direct(url, commit, self.env)
        self.assertRegex(self.read_log(), r"it ended \d+ times in \d+ s, so it does not start again; its setting is "
                                          r"withdrawn\n")
        self.assertTrue(wait_for(lambda: ENDS in self.read_log(), within=UNSET_S + TERM_S + 5), self.read_log())

    @unittest.skipUnless(shutil.which("openssl"), NO_OPENSSL)
    def test_a_supervisor_killed_alone_leaves_git_a_direct_path(self):
        """A SIGKILL of the supervisor alone leaves it no time to withdraw its setting or take its line away: the relay
        serves on, but the include's path ends with the supervisor, so git connects directly."""
        port, site, url, commit = self.git_server()
        self.start_guard(port, target=site)
        [supervisor] = map(int, SUPERVISOR.findall(self.read_log()))
        os.kill(supervisor, signal.SIGKILL)
        self.after_exit(supervisor)
        self.assert_direct(url, commit, self.env)
        self.assertFalse(relay_closed(self.log))
        r = run(["git", "config", "--get-urlmatch", "http.proxy", "https://%s/" % site], self.d, self.env)
        self.assertEqual((r.returncode, r.stdout), (1, ""))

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


class GivingUp(Guarded):
    """A start that no longer waits for its supervisor has said that the guard did not start, so neither a relay nor an
    include line stays, and the start returns within --ready-s, END_S, UNSET_S and TERM_S.  The supervisor here
    takes longer than the start waits: a stand-in git on PATH takes WRITE_S to write the include line (as a git config
    that waits on another step's lock does); as it begins, it writes its parent's pid, the supervisor's, to `writing`
    by a rename, so that the file is whole once it is there, and it creates `written` when its wait is over."""
    WRITE_S = 2
    WARNING = "::warning::git-guard: not started: the relay did not come up in 1 s (log: %s)\n"
    WITHIN = 1 + END_S + UNSET_S + TERM_S + 5   # that bound with --ready-s 1, and 5 s for git's and Python's starts

    def setUp(self):
        super().setUp()
        self.writing, self.written = os.path.join(self.d, "writing"), os.path.join(self.d, "written")
        self.slow_write = (WRITE, 'echo $PPID > "%s.new" && mv "%s.new" "%s"; sleep %d </dev/null >/dev/null 2>&1; '
                                  ': > "%s"' % (self.writing, self.writing, self.writing, self.WRITE_S, self.written))
        self.direct = self.env
        self.env = self.stand_in(self.slow_write)
        self.upstream = Upstream()
        self.addCleanup(self.upstream.close)

    def give_up(self, **popen):
        """A start that waits 1 s (--ready-s), as a Popen with popen's arguments."""
        return subprocess.Popen(self.start_argv(self.upstream.port, ["--answer-s", str(BOUND), "--ready-s", "1"]),
                                cwd=self.d, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                text=True, **popen)

    def assert_gave_up(self, how, became):
        """See the start's last line say how its supervisor ended and what became of its include line, see nothing
        named, and see the relay closed."""
        m = re.search(r"the start gave up on the relay at %s: its supervisor \(pid \d+\) %s; %s\n\Z"
                      % (RELAY_URL_RE, how, re.escape(became)), self.read_log())
        self.assertTrue(m, self.read_log())
        self.assertEqual((self.proxy_setting(), self.include_paths()), ("", []))
        self.assertTrue(relay_closed(self.log))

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

    def test_a_start_that_gives_up_after_the_write_takes_the_include_line_away(self):
        """The supervisor's write of its include line ends and its self-check does not (a stand-in git that sleeps on
        the self-check's read once the write is done; the start's own read of the setting, before the supervisor, comes
        first and does not sleep): the start gives up with the line in place, and its own take-away, of each include
        line whose path is in /proc/<supervisor>/, takes the line away."""
        write = (WRITE, '"%s" "$@"; s=$?; : > "%s"; exit $s' % (shutil.which("git"), self.written))
        check = ('*" config --global --includes --get "*',
                 '[ ! -e "%s" ] || sleep 5 </dev/null >/dev/null 2>&1' % self.written)
        with self.give_up(env=self.stand_in(write, check)) as p:
            out, err = p.communicate(timeout=60)
        self.assertEqual((p.returncode, out), (0, self.WARNING % self.log), err)
        self.assertTrue(os.path.exists(self.written), "the write did not end within --ready-s:\n" + self.read_log())
        self.assert_gave_up("is ended", "its include line is taken away")

    def test_a_start_that_gives_up_while_another_git_holds_the_lock_ends_within_its_bounds(self):
        """Another git holds ~/.gitconfig.lock, here for good: the supervisor's write is refused and tried again until
        the start's SIGTERM, after which it tries no more and ends, and the start's own take-away is refused and tried
        again until UNSET_S.  So the start returns within its bound, which repo-pair-preview.yml's 2-minute start steps
        hold after two slow API reads."""
        open(self.config + ".lock", "w").close()
        began = time.monotonic()
        with self.give_up(env=self.direct) as p:
            out, err = p.communicate(timeout=60)
        self.assertLess(time.monotonic() - began, self.WITHIN)
        self.assertEqual((p.returncode, out), (0, self.WARNING % self.log), err)
        self.assertRegex(self.read_log(), r"its supervisor \(pid \d+\) is ended; the take-away of its include line did "
                                          r"not finish in %d s\n\Z" % UNSET_S)

    def test_a_supervisor_tries_its_write_no_more_once_the_start_has_given_up(self):
        """Another git holds ~/.gitconfig.lock, so the supervisor's write is refused and tried again until the start's
        SIGTERM, whose handler withdraws the setting first; after it the supervisor tries no more.  A stand-in git
        notes each write that begins once the setting it would name reads empty: at most the one that was running when
        the SIGTERM came."""
        late = os.path.join(self.d, "late")
        note = (WRITE, '[ -s "$5" ] || echo >> "%s"' % late)
        open(self.config + ".lock", "w").close()
        with self.give_up(env=self.stand_in(note)) as p:
            out, err = p.communicate(timeout=60)
        self.assertEqual((p.returncode, out), (0, self.WARNING % self.log), err)
        self.assertLessEqual(len(read(late).splitlines()) if os.path.exists(late) else 0, 1, self.read_log())

    def test_a_supervisor_whose_start_no_longer_waits_ends_its_relay_and_takes_its_setting_away(self):
        """A start that ends with no word to its supervisor (killed while it waits): the supervisor names the relay,
        finds no reader for its answer, ends the relay, withdraws its setting and takes its include line away again."""
        p = subprocess.Popen(self.start_argv(self.upstream.port, ["--answer-s", str(BOUND), "--ready-s", "30"]),
                             cwd=self.d, env=self.env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE)
        self.addCleanup(p.communicate)
        self.assertTrue(wait_for(lambda: os.path.exists(self.writing)), self.read_log())
        p.kill()
        self.assertTrue(wait_for(lambda: ENDS in self.read_log(), within=self.WRITE_S + 10), self.read_log())
        self.assertRegex(self.read_log(), r"the relay ended \(wait status 9\); the start no longer waits for it, so it "
                                          r"does not start again; its setting is withdrawn\n.*%sits include line is "
                                          r"taken away\n" % ENDS)
        self.assertEqual((self.proxy_setting(), self.include_paths()), ("", []))
        self.assertEqual(len(re.findall(r"listens on %s," % RELAY_URL_RE, self.read_log())), 1, self.read_log())
        self.assertTrue(wait_for(lambda: relay_closed(self.log), within=5))

    def test_a_write_that_reaches_its_time_after_it_wrote_the_line_leaves_no_line(self):
        """A supervisor whose start no longer waits (killed while it waits) and whose write of the include line wrote
        the line but did not end within --ready-s and TERM_S, here a stand-in that ignores SIGTERM once the real write
        is done: the write's status cannot say whether the line is there, so the supervisor takes the line away as it
        refuses."""
        write = (WRITE, '"%s" "$@"; : > "%s"; trap "" TERM; sleep 30 </dev/null >/dev/null 2>&1; exit 0'
                        % (shutil.which("git"), self.written))
        p = subprocess.Popen(self.start_argv(self.upstream.port, ["--answer-s", str(BOUND), "--ready-s", "2"]),
                             cwd=self.d, env=self.stand_in(write), stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE)
        self.addCleanup(p.communicate)
        self.assertTrue(wait_for(lambda: os.path.exists(self.written)), self.read_log())
        p.kill()
        self.assertTrue(wait_for(lambda: ENDS in self.read_log(), within=2 + TERM_S + UNSET_S + TERM_S + 5),
                        self.read_log())
        self.assertRegex(self.read_log(), r"include\.path \S+ did not finish in %d s: [^\n]*\n[^\n]*%sits include line "
                                          r"is taken away\n" % (2 + TERM_S, ENDS))
        self.assertEqual((self.proxy_setting(), self.include_paths()), ("", []))

    def test_a_stopped_supervisor_is_killed_within_the_bound(self):
        """A supervisor that does not end on the start's SIGTERM, here one stopped (SIGSTOP) while the start waits:
        after END_S the start kills what is left of its session, takes away any include line of it and returns within
        its bound.  The stand-in git here says it is ready only once its mv has ended, and ignores SIGTERM: under
        gVisor, the end of a process of the stopped supervisor's session that is not the supervisor's own child (mv),
        or that leaves a child (the stand-in on the start's SIGTERM), makes the kernel send the session SIGHUP and
        SIGCONT, as for a process group that becomes orphaned, and the supervisor would end on that SIGHUP."""
        w = self.writing
        stopped = (WRITE, 'echo $PPID > "%s.new" && mv "%s.new" "%s" && : > "%s.ready"; trap "" TERM; '
                          'sleep 30 </dev/null >/dev/null 2>&1; : > "%s"' % (w, w, w, w, self.written))
        began = time.monotonic()
        with self.give_up(env=self.stand_in(stopped)) as p:
            self.assertTrue(wait_for(lambda: os.path.exists(w + ".ready")), self.read_log())
            os.kill(int(read(w)), signal.SIGSTOP)
            out, err = p.communicate(timeout=60)
        took = time.monotonic() - began
        self.assertEqual((p.returncode, out), (0, self.WARNING % self.log), err)
        self.assertGreater(took, 1 + END_S)
        self.assertLess(took, self.WITHIN)
        self.assertFalse(os.path.exists(self.written), self.read_log())
        self.assert_gave_up(r"did not end in %d s and is killed" % END_S,
                            "git's global configuration holds no include line of it")

    def test_a_supervisor_killed_before_it_names_the_relay_leaves_nothing(self):
        """A supervisor killed outright (SIGKILL) while it writes its include line: the start reads the end of its
        pipe, ends what is left of the session, the relay and that git config among them, and takes away any include
        line of it."""
        p = subprocess.Popen(self.start_argv(self.upstream.port, ["--answer-s", str(BOUND), "--ready-s", "30"]),
                             cwd=self.d, env=self.env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, text=True)
        with p:
            self.assertTrue(wait_for(lambda: os.path.exists(self.writing)), self.read_log())
            os.kill(int(read(self.writing)), signal.SIGKILL)
            out, err = p.communicate(timeout=60)
        warning = "::warning::git-guard: not started: the supervisor ended before it named the relay (log: %s)\n"
        self.assertEqual((p.returncode, out), (0, warning % self.log), err)
        time.sleep(self.WRITE_S + 0.5)
        self.assertFalse(os.path.exists(self.written), self.read_log())
        self.assert_gave_up("is ended", "git's global configuration holds no include line of it")

    def test_a_take_away_that_reaches_its_time_ends_its_git_by_sigterm_and_leaves_no_lock(self):
        """A take-away whose git config does not end, here a stand-in that holds ~/.gitconfig.lock until SIGTERM and
        then removes it, as git does: at UNSET_S the start ends it by SIGTERM, not SIGKILL, so that no stale lock fails
        the job's later `git config --global`, and the start returns within its bound."""
        taking_away, lock = os.path.join(self.d, "taking-away"), self.config + ".lock"
        hold = ('trap \'rm -f "%s"; kill $! 2>/dev/null; exit 143\' TERM; : > "%s"; : > "%s"; '
                'sleep 30 </dev/null >/dev/null 2>&1 & wait $!; rm -f "%s"; exit 255'
                % (lock, taking_away, lock, lock))
        began = time.monotonic()
        with self.give_up(env=self.stand_in(self.slow_write, (TAKE_AWAY, hold))) as p:
            out, err = p.communicate(timeout=60)
        self.assertLess(time.monotonic() - began, self.WITHIN)
        self.assertEqual((p.returncode, out), (0, self.WARNING % self.log), err)
        self.assertTrue(os.path.exists(taking_away), self.read_log())
        self.assertFalse(os.path.exists(lock))
        self.assertRegex(self.read_log(), r"its supervisor \(pid \d+\) is ended; the take-away of its include line did "
                                          r"not finish in %d s\n\Z" % UNSET_S)
        r = run(["git", "config", "--global", "user.name", "a later step"], self.d, self.direct)
        self.assertEqual(r.returncode, 0, r.stderr)



class NoProxy(Guarded):
    """A NO_PROXY that covers github.com makes git pass every proxy by, so the guard would protect nothing."""

    def test_a_no_proxy_that_covers_github_com_stops_the_start_and_one_that_does_not_lets_it_run(self):
        """curl's rules: `*`, the host itself, or a domain it ends in with a leading dot ignored; either case of the
        name.  The start then names nothing and says why in a warning, and exits 0; api.github.com does not cover
        github.com."""
        upstream = Upstream()
        self.addCleanup(upstream.close)
        for name, value in (("NO_PROXY", "*"), ("no_proxy", "github.com"), ("NO_PROXY", "localhost,.github.com")):
            with self.subTest(**{name: value}):
                r = self.run_start(upstream.port, env=dict(self.env, **{name: value}))
                self.assertEqual(r.returncode, 0, r.stderr)
                self.assertEqual(r.stdout, "::warning::git-guard: not started: %s=%s, so git would pass the relay "
                                           "by\n" % (name, value))
                self.assertEqual(self.proxy_setting(), "")
                self.assertEqual(self.relay_pids(), [])
        r = self.run_start(upstream.port, env=dict(self.env, NO_PROXY="localhost,api.github.com"))
        self.assertEqual(r.stdout.splitlines()[-1], STARTED, r.stdout + r.stderr)
        self.assertRegex(self.proxy_setting(), r"\Ahttp://127\.0\.0\.1:\d+\Z")


class RateLimit(Guarded):
    """--api-headers: the start's line gives the GitHub API's rate limit from the headers of an API answer, so that the
    run's log shows what each job's start left of the budget."""

    def headers(self, text):
        path = os.path.join(self.d, "api-headers")
        with open(path, "w", newline="") as f:
            f.write(text)
        return path

    def test_the_start_line_gives_the_last_answer_s_rate_limit_whatever_the_case_of_its_names(self):
        """curl -D writes each answer it gets, a redirect's among them, so the last answer's headers count."""
        upstream = Upstream()
        self.addCleanup(upstream.close)
        path = self.headers("HTTP/1.1 302 Found\r\nX-RateLimit-Remaining: 1\r\nLocation: /rate_limit\r\n\r\n"
                            "HTTP/2 200\r\nX-RateLimit-Limit: 5000\r\nx-ratelimit-remaining: 4321\r\n\r\n")
        self.start_guard(upstream.port, more=("--api-headers", path),
                         started="git-guard: started (x-ratelimit-limit 5000, x-ratelimit-remaining 4321)")

    def test_a_header_the_answer_lacks_is_a_question_mark(self):
        upstream = Upstream()
        self.addCleanup(upstream.close)
        path = self.headers("HTTP/2 200\r\nx-ratelimit-limit: 5000\r\n\r\n")
        self.start_guard(upstream.port, more=("--api-headers", path),
                         started="git-guard: started (x-ratelimit-limit 5000, x-ratelimit-remaining ?)")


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

    def test_a_log_that_cannot_be_opened_is_a_warning_that_names_it(self):
        log = os.path.join(self.d, "missing", "git-guard.log")
        r = self.start_with("--upstream", "127.0.0.1:1", "--log", log)
        self.assert_refused(r, "FileNotFoundError: .*%s.*" % re.escape(log))
        self.assertEqual(self.proxy_setting(), "")

    def test_api_headers_that_cannot_be_read_are_a_warning(self):
        headers = os.path.join(self.d, "missing", "headers")
        r = self.start_with("--upstream", "127.0.0.1:1", "--api-headers", headers, "--log", self.log)
        self.assert_refused(r, "FileNotFoundError: .*%s.*" % re.escape(headers))
        self.assertEqual(self.proxy_setting(), "")
        self.assertEqual(self.read_log(), "")

    def test_a_global_configuration_git_cannot_write_is_a_warning_that_says_so(self):
        """A ~/.gitconfig that git cannot parse: the supervisor cannot name the relay, so it withdraws its setting and
        ends the relay, and the warning sends the reader to the log, which holds git's exit status."""
        with open(self.config, "w") as f:
            f.write("[broken\n")
        r = self.start_with("--upstream", "127.0.0.1:1", "--log", self.log)
        self.assert_refused(r, re.escape("git config --global could not name the relay (log: %s)" % self.log))
        self.assertEqual(read(self.config), "[broken\n")
        m = re.search(r"git config --global --add include\.path /proc/\d+/\S+ exited \d+: the setting is withdrawn and "
                      r"the relay at %s ends\n" % RELAY_URL_RE, self.read_log())
        self.assertTrue(m, self.read_log())
        self.assertTrue(wait_for(lambda: relay_closed(self.log), within=5))

    def test_a_descriptor_the_supervisor_cannot_hold_is_a_warning_and_ends_the_relay(self):
        """The fd form taken without the probe (--form fd) under a hard RLIMIT_NOFILE of 1024: the supervisor cannot
        hold its setting's file at a descriptor of 1024 or more, so it names nothing, ends the relay and says why in
        the log, and the warning sends the reader there."""
        if self.FORCED:
            self.skipTest("the case takes its form itself")
        limited = ("import os, resource, sys; resource.setrlimit(resource.RLIMIT_NOFILE, (1024, 1024)); "
                   "os.execvp(sys.argv[1], sys.argv[1:])")
        r = run(["python3", "-c", limited, "python3", GUARD, "start", "--form", "fd", "--upstream", "127.0.0.1:1",
                 "--log", self.log], self.d, self.env, timeout=30)
        self.assert_refused(r, re.escape("git config --global could not name the relay (log: %s)" % self.log))
        m = re.search(r"the setting's file could not be made \(the hard RLIMIT_NOFILE, 1024, leaves no descriptor of "
                      r"1024 or more\): the relay at %s ends\n.*%sthe relay is not named\n"
                      % (RELAY_URL_RE, ENDS), self.read_log())
        self.assertTrue(m, self.read_log())
        self.assertEqual((self.proxy_setting(), self.include_paths()), ("", []))
        self.assertTrue(wait_for(lambda: relay_closed(self.log), within=5))

    def test_a_later_setting_that_hides_the_include_is_a_warning_and_leaves_the_file_as_it_was(self):
        """git config --add puts the include line at the end of the file's last [include] section, so a setting of a
        later section wins over the included one: here an empty proxy, which turns proxies off and which the start
        reads as no proxy named.  The supervisor's self-check reads that, not the relay's URL, so it withdraws its
        setting, takes its include line away and ends the relay, and the warning sends the reader to the log."""
        extra = os.path.join(self.d, "extra.gitconfig")
        with open(extra, "w") as f:
            f.write("[user]\n\tname = an earlier step\n")
        text = '[include]\n\tpath = %s\n[http "https://github.com/"]\n\tproxy =\n' % extra
        with open(self.config, "w") as f:
            f.write(text)
        r = self.start_with("--upstream", "127.0.0.1:1", "--log", self.log)
        self.assert_refused(r, re.escape("git config --global could not name the relay (log: %s)" % self.log))
        self.assertEqual(read(self.config), text)
        m = re.search(r"the self-check read '' as %s, not %s: the setting is withdrawn and the relay ends\n.*%sits "
                      r"include line is taken away\n" % (re.escape(KEY), RELAY_URL_RE, ENDS), self.read_log())
        self.assertTrue(m, self.read_log())
        self.assertTrue(wait_for(lambda: relay_closed(self.log), within=5))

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

    def test_no_form_that_answers_enoent_is_a_warning(self):
        """The probe takes a form only where this kernel answers ENOENT for its path once its holder has exited:
        with the fd form alone (--forms) and a hard RLIMIT_NOFILE of 1024, no descriptor of 1024 or more can hold the
        file, so the start names nothing and its warning gives that form's answer."""
        if self.FORCED:
            self.skipTest("the probe's case: a start takes --form or --forms, not both")
        limited = ("import os, resource, sys; resource.setrlimit(resource.RLIMIT_NOFILE, (1024, 1024)); "
                   "os.execvp(sys.argv[1], sys.argv[1:])")
        r = run(["python3", "-c", limited, "python3", GUARD, "start", "--forms", "fd", "--upstream", "127.0.0.1:1",
                 "--log", self.log], self.d, self.env, timeout=30)
        self.assert_refused(r, re.escape("no include form that this kernel answers with ENOENT once its holder has "
                                         "exited: fd: the hard RLIMIT_NOFILE, 1024, leaves no descriptor of 1024 or "
                                         "more"))
        self.assertEqual((self.proxy_setting(), self.include_paths(), self.read_log()), ("", [], ""))

    def test_a_form_this_kernel_does_not_answer_enoent_for_is_a_warning_with_its_answer(self):
        """With only the form that the probe does not take on this kernel (--forms), the start names nothing, and its
        warning gives the answer for that form's path once its holder had exited, the answer that a child of this case
        reads, holding a file as the supervisor holds its own."""
        if self.FORCED:
            self.skipTest("the probe's case: a start takes --form or --forms, not both")
        alive, exited = holder_answers()
        if exited[FORCED_FORM] == "ENOENT":
            self.skipTest("this kernel answers ENOENT for both forms")
        self.assertEqual(alive[FORCED_FORM], "ok")
        r = run(["python3", GUARD, "start", "--forms", FORCED_FORM, "--upstream", "127.0.0.1:1", "--log", self.log],
                self.d, self.env, timeout=30)
        answered = "read" if exited[FORCED_FORM] == "ok" else exited[FORCED_FORM]
        self.assert_refused(r, re.escape("no include form that this kernel answers with ENOENT once its holder has "
                                         "exited: %s: %s once its holder had exited" % (FORCED_FORM, answered)))
        self.assertEqual((self.proxy_setting(), self.include_paths(), self.read_log()), ("", [], ""))


class EndingForcedForm(Ending):
    """Ending's cases with the form that the probe does not take on this kernel."""
    FORCED = True


class GivingUpForcedForm(GivingUp):
    """GivingUp's cases with the form that the probe does not take on this kernel."""
    FORCED = True


class RefusedForcedForm(Refused):
    """Refused's cases with the form that the probe does not take on this kernel."""
    FORCED = True


class WorstCase(unittest.TestCase):
    """The start step's bounds, from the guard's own constants and STALL_GUARD's curl options: a supervisor's own
    take-away ends before the start's SIGKILL, and a start step that gives up after two slow API reads ends within the
    timeout-minutes of each start step of repo-pair-preview.yml, with STARTS_S for Python's and git's starts."""
    STARTS_S = 10

    def setUp(self):
        self.guard = runpy.run_path(GUARD)

    def test_a_supervisor_s_own_take_away_ends_before_the_start_s_sigkill(self):
        g = self.guard
        self.assertGreater(g["END_S"], g["UNSET_S"] + g["TERM_S"])

    def test_a_start_step_that_gives_up_after_two_slow_api_reads_ends_within_its_time_limit(self):
        """An API read that answers does so within curl's --retry-max-time, the back-off before its last retry and
        that retry's -m (a read with no answer starts no guard); then come the start's read of the setting and its
        connect, the probe, the wait for the supervisor, its end and the take-away."""
        preview = os.path.join(REPO, ".github", "workflows", "repo-pair-preview.yml")
        if not os.path.exists(preview):
            self.skipTest("no repo-pair-preview.yml, whose start steps have the time limits: a public release has none")
        step = yamlio.load_file(os.path.join(REPO, ".github", "workflows", "pr.yml"))["env"]["STALL_GUARD"]

        def option(name):
            return int(re.search(r"(?<!\S)%s (\d+)" % re.escape(name), step).group(1))

        read = option("--retry-max-time") + 2 ** (option("--retry") - 1) + option("-m")
        g = self.guard
        worst = (2 * read + g["READ_S"] + g["TERM_S"] + g["CONNECT_S"] + g["PROBE_S"] + g["READY_S"] + g["END_S"]
                 + g["UNSET_S"] + g["TERM_S"])
        jobs = yamlio.load_file(preview)["jobs"].values()
        limits = [s["timeout-minutes"] for job in jobs for s in job.get("steps", ())
                  if s.get("name", "").startswith("the stall guard of github.com")]
        self.assertTrue(limits)
        for minutes in limits:
            self.assertLessEqual(worst + self.STARTS_S, 60 * minutes, worst)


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
        self.addCleanup(stop_guards, self.log)
        self.config = os.path.join(self.d, "gitconfig")
        open(self.config, "w").close()
        self.api = type("Handler", (Api,), {"asked": [], "remaining": 4999, "rate_status": 200, "guard": {}})
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), self.api)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        self.url = "http://127.0.0.1:%d" % server.server_address[1]
        self.command = yamlio.load_file(os.path.join(REPO, ".github", "workflows", "pr.yml"))["env"]["STALL_GUARD"]

    def run_step(self, **extra):
        env = environment(self.d, self.config, STALL_GUARD=self.command, GUARD_TOKEN="a-token",
                          GITHUB_SHA="c" * 40, GITHUB_API_URL=self.url, GITHUB_REPOSITORY="o/r", RUNNER_TEMP=self.d)
        env.update(extra)
        self.api.asked.clear()
        r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", 'eval "$STALL_GUARD"'],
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

    def test_a_job_that_holds_id_token_reads_main_s_guard(self):
        r = self.run_step(ACTIONS_ID_TOKEN_REQUEST_URL="https://token.invalid")
        self.assertEqual(self.asked(), ["/rate_limit", self.CONTENTS + "main"])
        self.assertTrue(r.stdout.splitlines()[-1].startswith(STARTED + " ("), r.stdout)

    def test_a_main_without_the_guard_is_a_warning_that_says_so(self):
        """Until the guard is on main, a job that holds id-token finds none there."""
        self.api.guard["ref=main"] = 404
        r = self.run_step(ACTIONS_ID_TOKEN_REQUEST_URL="https://token.invalid")
        self.assertEqual(r.stdout, self.WARNING % "main does not hold the guard yet")
        self.assertEqual(self.asked(), ["/rate_limit", self.CONTENTS + "main"])
        self.assertEqual(self.proxy_setting(), "")

    def test_a_read_that_does_not_answer_200_is_a_warning_that_names_its_status(self):
        """Each failed read says which read failed and how; a guard missing at the run's own commit is such a failure,
        not main's absence."""
        for rate_status, guard, why in ((401, {}, "the read of the API's rate limit answered 401"),
                                        (200, {"ref=" + "c" * 40: 403}, "the read of the guard at %s answered 403"
                                         % ("c" * 40)),
                                        (200, {"ref=" + "c" * 40: 404}, "the read of the guard at %s answered 404"
                                         % ("c" * 40))):
            with self.subTest(why=why):
                self.api.rate_status, self.api.guard = rate_status, guard
                r = self.run_step()
                self.assertEqual(r.stdout, self.WARNING % why)
                self.assertEqual(self.proxy_setting(), "")

    def test_an_api_that_cannot_be_reached_is_a_warning(self):
        closed = socket.socket()
        closed.bind(("127.0.0.1", 0))
        port = closed.getsockname()[1]
        closed.close()
        r = self.run_step(GITHUB_API_URL="http://127.0.0.1:%d" % port)
        self.assertEqual(r.stdout, self.WARNING % "the read of the API's rate limit answered nothing")
        self.assertEqual(self.proxy_setting(), "")

    def test_a_budget_under_3000_calls_is_a_warning_and_no_read_of_the_guard(self):
        """The guard's read costs a call of the budget the run's other jobs share, so under 3000 calls left the step
        reads nothing more; 3000 is enough."""
        for remaining, why in ((2999, "2999 API calls left this hour, under 3000"),
                               (None, "python3 read no count of calls left from the API's rate limit")):
            with self.subTest(remaining=remaining):
                self.api.remaining = remaining
                r = self.run_step()
                self.assertEqual(r.stdout, self.WARNING % why)
                self.assertEqual(self.asked(), ["/rate_limit"])
                self.assertEqual(self.proxy_setting(), "")
        self.api.remaining = 3000
        r = self.run_step()
        self.assertEqual(r.stdout.splitlines()[-1], STARTED + " (x-ratelimit-limit 5000, x-ratelimit-remaining 3000)")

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

    def test_a_guard_that_no_proxy_would_pass_by_leaves_a_warning_and_no_proxy(self):
        """The step's fail-open start with NO_PROXY='*' (NoProxy holds the guard's reading of NO_PROXY), and a NO_PROXY
        that leaves github.com to the relay."""
        r = self.run_step(NO_PROXY="*")
        self.assertEqual(r.stdout, self.WARNING % "NO_PROXY=*, so git would pass the relay by")
        self.assertEqual(self.proxy_setting(), "")
        r = self.run_step(NO_PROXY="localhost,api.github.com")
        self.assertTrue(r.stdout.splitlines()[-1].startswith(STARTED + " ("), r.stdout)


if __name__ == "__main__":
    unittest.main()
