#!/usr/bin/env python3
"""git-guard: a relay on 127.0.0.1 through which git reaches github.com (http.https://github.com/.proxy).

GitHub can leave the TLS handshake of a new connection unanswered.  libcurl then waits for its connect timeout of
300 s, and no git setting shortens that wait: http.lowSpeedLimit counts only once the handshake is over.  The relay
passes each CONNECT to github.com:443 through as it is, so TLS stays between git and GitHub, but it keeps the bytes the
client sends before GitHub's first byte (its ClientHello).  When GitHub sends no byte within ANSWER_S of the start of
an attempt, the TCP connect included, the relay sends the same bytes on a new connection, at most TRIES attempts in
all, and then closes the client's connection.  Once GitHub has answered, the relay copies both ways with no time
limit, but for a slow connection (Limits, verdict) of two fetches of actions/checkout, which are tried again: the
action's own, and the lazy one of its `git checkout`.  It never ends the last try of either, nor a fetch that it does
not know (Fetches).

Until a clone's first checkout ends, git has two more names for the job's repository, its URL and its URL with .git,
each a promisor remote (ExtraNames says which clone has them).  git asks each promisor in turn for the files that
a blobless clone lacks, on a connection each, and `origin` last, so it repeats that fetch by itself.

It never fails a job by itself.  `start` exits 0 in every case: it names the relay in git's global configuration only
once the relay listens, and where it cannot it prints a warning and leaves nothing running or named (a supervisor that
has not named the relay within READY_S is ended, with its relay).  The setting is in a file of the supervisor's private
folder, which git's global configuration includes (include.path) through the supervisor's /proc entry: as the file of
its working folder, /proc/<pid>/cwd/<token>.gitconfig (the form cwd), or as the file it holds at a high descriptor N,
/proc/<pid>/fd/<N> (the form fd).  git skips an include whose path does not exist, so the setting ends with the
supervisor, after a SIGKILL too.  A process that has exited keeps its pid until something reaps it, and for such a
process the kernel answers ENOENT for the path of one form and EACCES, on which git fails, for the other: Linux for cwd
and gVisor for fd.  So the start first probes which form this kernel answers with ENOENT for an exited child of its own,
and where neither, it fails open.  A supervisor keeps the listening socket and starts a new relay on it when the relay
ends, so the port stays the same: actions/checkout copies ~/.gitconfig into the HOME it gives git, and that copy keeps
naming the port.  Connections wait in the socket's backlog meanwhile.  When the supervisor cannot start the relay
again (it ended more than RESTARTS times within RESTART_S, a fork failed, or the supervisor got SIGTERM), it withdraws
the setting, so that git then reaches github.com directly, takes its include line away within UNSET_S and TERM_S,
closes its port, and says in the job's log that the guard is gone.  It waits up to UNTOLD_S for a step that takes that
line, and after a SIGTERM not at all.  The start step of each guarded job, in ci.yml, pr.yml and the workflows of a
merge queue group, fetches this file at the run's commit, or at main in each job of ci.yml and in one that holds
id-token (tools/oft/README.md, "The stall guard", says why).

    stall-guard.py start [--api-headers FILE] [--target HOST:PORT] [--upstream HOST:PORT] [--answer-s S] [--ready-s S]
                         [--limits PACK_S,BEGUN,WINDOW_S,RATE,TOLD_S] [--runner PID] [--forms FORM,... | --form FORM]
                         [--log FILE]

--api-headers names the headers of a GitHub API answer, as `curl -D` writes them; the line of a start then gives the
API's rate limit there.  The options --target to --form are for tests: --target is the one host the relay passes, in
place of github.com:443, and the setting is then http.https://HOST:PORT/.proxy; --upstream is where the relay connects,
the target by default; --ready-s is the start's wait in place of READY_S; --limits is for the class Limits; --runner is
the process whose children are the job's steps; --forms names the forms the probe may take (cwd,fd); --form takes that
form without the probe.  The log holds one line for each attempt, for the end of each connection that GitHub answered,
for each connection that is open for TOLD_S, and for each start and end of a relay.
"""

import argparse
import collections
import contextlib
import enum
import errno
import functools
import os
import re
import resource
import secrets
import select
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
from typing import NamedTuple

TRIES = 3
ANSWER_S = 30
# How many tries of actions/checkout's own fetch the relay may end: the action makes 3, and nothing follows the last.
ACTION_ENDS = 2
# The script that the runner's node runs for actions/checkout, at any ref.
ACTION = re.compile(r".*/_actions/actions/checkout/[^/]+/dist/index\.js")
# github.com's machine is asked for a sign of life KEEPALIVE_S after its last packet and then every KEEPALIVE_AGAIN_S,
# and counts as gone once it gave none for SILENT_S.  The kernel ends a connection after KEEPALIVES unanswered probes,
# about 21 minutes, which counts only where the relay does not end it sooner.
KEEPALIVE_S = 15
KEEPALIVE_AGAIN_S = 10
KEEPALIVES = 127
SILENT_S = 20
RESEND_S = 120  # the longest time between two sends of a lost segment by Linux (TCP_RTO_MAX)
# How often the thread that waits for a connection's end looks at it, and a line that the job's log did not take is
# tried again; and how long it is tried.
TURN_S = 1
UNTOLD_S = 10
# A relay that ends more often than RESTARTS times within RESTART_S has a fault that a new relay would meet again,
# and each end drops the connections it held; one killed now and then is started again.
RESTARTS = 3
RESTART_S = 60
# How long the start waits for the supervisor to name the relay.  A start step that gives up takes at most:
# STALL_GUARD's two API reads, about 26 s each, since a read that ends with no answer starts no guard and so comes
# before no give-up: --retry-max-time 12 stops curl deciding on a new attempt after 12 s, but stops neither the
# back-off before that attempt (1, 2, then 4 s) nor the attempt's -m 10, so a third retry decided at 12 s answers by
# 12 + 4 + 10 s; the start's read of the setting (one git config, within READ_S and TERM_S) and its connect to a relay
# that the setting names (CONNECT_S), the probe (PROBE_S), READY_S, END_S, and the take-away (UNSET_S and TERM_S):
# 52 + 3 + 2 + 1 + 10 + 4 + 3 = 75 s, and Python's and git's starts, which repo-pair-preview.yml's timeout-minutes: 2
# holds.
READY_S = 10
# Once the start gives up, how long it waits for the supervisor's end after SIGTERM.  It exceeds UNSET_S + TERM_S: a
# supervisor that named the relay just as the start gave up takes the start's SIGTERM as one after its answer and takes
# its include line away itself, and that ends before the start's SIGKILL.
END_S = 4
# How long a take-away of an include line may take, and the grace between SIGTERM and SIGKILL of a git config that
# reaches its time: git removes its lock file on SIGTERM, and a stale ~/.gitconfig.lock would fail each later
# `git config --global` of the job.
UNSET_S = 2
TERM_S = 1
# How long the start's read of the setting, through its includes, may take, and its connect to a relay that the setting
# names, before the start makes anything; and how long the supervisor's two questions to git for the names may take
# together, within READY_S.
READ_S = 2
CONNECT_S = 2
PROBE_S = 1
HASCONFIG = (2, 36)  # the first git that can include a file by the URL of a remote
LOOK_S = 0.5  # how often a thread looks whether a checkout's processes still run
READINGS = 3  # of the table of sockets, where one leaves out git's row
FORMS = ("cwd", "fd")
TARGET = "github.com:443"
STARTED = "git-guard: started"
ENDS = "the supervisor ends: "
# The relay's address, %d its port.  The pattern is built from it, so that no line holds the address in a form that
# lint's link rule cannot read (tools/oft/lint.py, scan_links).
RELAY_URL = "http://127.0.0.1:%d"
RELAY_URL_PATTERN = re.compile(re.escape(RELAY_URL).replace("%d", r"(\d+)"))


def stamp():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def log(text):
    # one write, so that the lines of two threads do not run together
    print(f"{stamp()} {text}\n", end="", file=sys.stderr, flush=True)


def git_config(*args, deadline, stop=lambda: False):
    """git config --global ARGS: (its exit status, or None where it did not finish by DEADLINE, a time.monotonic(); its
    output).  A git that reaches the deadline gets SIGTERM, on which it removes its lock file, and SIGKILL after TERM_S.
    Another step's `git config --global` can hold ~/.gitconfig.lock for a moment, so a refused write is tried again
    while time is left, and no more once STOP()."""
    while True:
        with subprocess.Popen(["git", "config", "--global", *args], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, text=True) as p:
            try:
                out, err = p.communicate(timeout=max(deadline - time.monotonic(), 0))
            except subprocess.TimeoutExpired:
                p.terminate()
                try:
                    p.wait(TERM_S)
                except subprocess.TimeoutExpired:
                    p.kill()
                return None, ""
        # 1: no such key; 5: --unset of a key not set
        if p.returncode in (0, 1, 5) or "lock" not in err or stop():
            return p.returncode, out.strip()
        if time.monotonic() + 0.1 >= deadline:
            return None, ""
        time.sleep(0.1)


def take_away(path, fixed, stop=lambda: False):
    """Takes away, within UNSET_S and TERM_S, each include line of git's global configuration whose path is PATH
    (FIXED) or matches the pattern PATH; what became of them, for the log."""
    status, _ = git_config(*(["--fixed-value"] if fixed else []), "--unset-all", "include.path", path,
                           deadline=time.monotonic() + UNSET_S, stop=stop)
    if status is None:
        return f"the take-away of its include line did not finish in {UNSET_S:g} s"
    return {0: "its include line is taken away", 5: "git's global configuration holds no include line of it"}.get(
        status, f"the take-away of its include line exited {status}"
    )


def descriptor():
    """N of the fd form: the highest descriptor under the hard RLIMIT_NOFILE, at most 65535, so that another process
    holds it only with that many files open or by an explicit dup2.  The form needs it at 1024 or more, the usual soft
    limit and select's FD_SETSIZE."""
    hard = resource.getrlimit(resource.RLIMIT_NOFILE)[1]
    return (65536 if hard == resource.RLIM_INFINITY else min(hard, 65536)) - 1


def hold(path, n):
    """Opens PATH at descriptor N, past this process's soft limit if need be, and not passed on by exec."""
    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    if soft != resource.RLIM_INFINITY and soft <= n:
        resource.setrlimit(resource.RLIMIT_NOFILE, (n + 1, hard))
    fd = os.open(path, os.O_RDONLY)
    os.dup2(fd, n, inheritable=False)
    os.close(fd)


def answer(path):
    """`ok` where PATH reads, else the name of the errno its open gave."""
    try:
        with open(path, "rb") as f:
            f.read()
        return "ok"
    except OSError as e:
        return errno.errorcode.get(e.errno, str(e.errno))


def probe(forms, folder):
    """(the first of FORMS, cwd before fd, whose path this kernel answers with ENOENT once its holder has exited and
    before anything reaps it, so that git skips the include then, or None; why none, for the warning).  The holder is
    a child that holds a file of a private folder in FOLDER as the supervisor holds its own, and a form counts only
    where it read while the child lived.  The probe takes at most PROBE_S; where its child does not report or exit in
    that time, the probe kills it.  It reaps its child and removes the folder."""
    n = descriptor()
    d = tempfile.mkdtemp(prefix="git-guard-probe-", dir=folder)
    told, tell = os.pipe()  # the child says that it holds its file
    go, let = os.pipe()  # the end of this pipe lets the child exit, also where the start is killed
    child = os.fork()
    if child == 0:
        try:
            os.close(told)
            os.close(let)
            os.chdir(d)
            with open("probe.gitconfig", "x") as f:
                f.write("[git-guard]\n\tprobe = 1\n")
            if "fd" in forms and n >= 1024:
                hold("probe.gitconfig", n)
            os.write(tell, b"ok")
            os.read(go, 1)
        finally:
            os._exit(0)
    os.close(tell)
    os.close(go)
    deadline = time.monotonic() + PROBE_S
    paths = {"cwd": f"/proc/{child}/cwd/probe.gitconfig", "fd": f"/proc/{child}/fd/{n}"}
    try:
        if not select.select([told], [], [], PROBE_S)[0] or os.read(told, 2) != b"ok":
            return None, f"the probe's child did not hold its file in {PROBE_S:g} s"
        alive = {form: answer(paths[form]) for form in forms}
        os.close(let)
        let = None
        while os.waitid(os.P_PID, child, os.WEXITED | os.WNOHANG | os.WNOWAIT) is None:
            if time.monotonic() >= deadline:
                return None, f"the probe's child did not exit in {PROBE_S:g} s"
            time.sleep(0.002)
        exited = {form: answer(paths[form]) for form in forms}
    finally:
        os.close(told)
        if let is not None:
            os.close(let)
        os.kill(child, signal.SIGKILL)  # unreaped until the waitpid, so the pid is still the child's
        os.waitpid(child, 0)
        shutil.rmtree(d, ignore_errors=True)
    whys = []
    for form in (f for f in FORMS if f in forms):
        if form == "fd" and n < 1024:
            whys.append(f"fd: the hard RLIMIT_NOFILE, {n + 1}, leaves no descriptor of 1024 or more")
        elif alive[form] != "ok":
            whys.append(f"{form}: {alive[form]} while its holder lived")
        elif exited[form] == "ENOENT":
            return form, None
        else:
            whys.append(f"{form}: {'read' if exited[form] == 'ok' else exited[form]} once its holder had exited")
    return None, "no include form that this kernel answers with ENOENT once its holder has exited: " + "; ".join(whys)


def kernel():
    """(the kernel's release, its kernel.pid_max), `?` for one that cannot be read, for the start's line."""
    try:
        release = os.uname().release
    except OSError:
        release = "?"
    try:
        with open("/proc/sys/kernel/pid_max") as f:
            pid_max = f.read().strip()
    except OSError:
        pid_max = "?"
    return release, pid_max


def names(site, environ):
    """(the URL of the job's repository at SITE, the job's workspace, the branch on which git starts a repository), by
    which git knows the clones that have the two more names, from the job's ENVIRON; or why there are none.  The
    workspace is given by its real path, since git compares a clone's real path with it."""
    for name in ("GITHUB_SERVER_URL", "GITHUB_REPOSITORY", "GITHUB_WORKSPACE"):
        if not environ.get(name):
            return f"no {name}"
    server = "https://" + site
    if environ["GITHUB_SERVER_URL"] != server:
        return f"GITHUB_SERVER_URL is not {server}"
    deadline = time.monotonic() + READ_S

    def git(*args):
        left = max(deadline - time.monotonic(), 0)
        return subprocess.run(["git", *args], env=environ, stdin=subprocess.DEVNULL, capture_output=True, text=True,
                              timeout=left, check=True).stdout.strip()

    version = git("version")
    m = re.match(r"git version (\d+)\.(\d+)", version)
    if m is None or (int(m[1]), int(m[2])) < HASCONFIG:
        return f"{version!r} is not git {HASCONFIG[0]}.{HASCONFIG[1]} or later"
    url, workspace = f"{server}/{environ['GITHUB_REPOSITORY']}", os.path.realpath(environ["GITHUB_WORKSPACE"])
    found = url, workspace, git("var", "GIT_DEFAULT_BRANCH")
    for value in found:
        if not value.isprintable() or set(value) & set('"\\*?['):
            return f"{value!r} holds a character that git's configuration quotes or takes as a pattern"
    return found


def read_connect(client, answer_s):
    """(host, port, the bytes after the request) of the client's CONNECT, or None."""
    client.settimeout(answer_s)
    head = b""
    while b"\r\n\r\n" not in head:
        data = client.recv(4096)
        if not data or len(head) > 16384:
            return None
        head += data
    request, rest = head.split(b"\r\n\r\n", 1)
    words = request.split(b"\r\n", 1)[0].split()
    if len(words) != 3 or words[0] != b"CONNECT":
        return None
    host, _, port = words[1].decode("ascii", "replace").rpartition(":")
    return host, port, rest


def attempt(n, upstream, hello, client, answer_s):
    """(the upstream socket, once it sent its first byte, or None; what the log says; the bytes of that first read,
    which the caller sends on to the client after it logs the attempt, so that the log holds it once the client has
    them).  Bytes the client sends meanwhile join HELLO, a bytearray, so that the next attempt sends them too."""
    deadline = time.monotonic() + answer_s
    up = None
    try:
        addrs = socket.getaddrinfo(upstream[0], upstream[1], type=socket.SOCK_STREAM)
        family, kind, proto, _, addr = addrs[(n - 1) % len(addrs)]  # another of GitHub's addresses each attempt
        up = socket.socket(family, kind, proto)
        up.settimeout(max(deadline - time.monotonic(), 0.1))
        up.connect(addr)
        if hello:
            up.sendall(hello)
        while True:
            left = deadline - time.monotonic()
            if left <= 0:
                outcome = f"no byte in {answer_s:g} s"
                break
            ready, _, _ = select.select([client, up], [], [], left)
            if up in ready:
                data = up.recv(65536)
                if not data:
                    outcome = "closed before its first byte"
                    break
                return up, "answered", data
            if client in ready:
                data = client.recv(65536)
                if not data:
                    up.close()
                    raise ConnectionAbortedError("the client closed its connection")
                hello += data
                up.sendall(data)
    except ConnectionAbortedError:
        raise
    except OSError as e:
        outcome = f"{type(e).__name__}: {e}"
        time.sleep(max(min(deadline - time.monotonic(), 1), 0))
    if up is not None:
        up.close()
    return None, outcome, b""


class Limits(NamedTuple):
    """When a connection that github.com has answered is slow.  A lazy fetch may wait PACK_S for its pack, about twice
    the longest wait of a healthy one that was measured.  The pack has begun once github.com has sent BEGUN bytes: less
    than 10,000 come before it, and a crawl at 100 kB/s passes BEGUN in 2 s.  It is slow under RATE bytes a second over
    WINDOW_S, a whole number of seconds.  A connection that is open for TOLD_S gets its line in the job's log."""
    pack_s: float = 60
    begun: int = 200_000
    window_s: int = 30
    rate: int = 1_000_000
    told_s: float = 120


class Rule(enum.Enum):
    """What the relay may end a fetch for.  NONE is for a try that nothing repeats, and PACK for a fetch whose long
    wait can be healthy, since GitHub takes minutes to build the pack of a whole tree."""
    NONE = "nothing"
    PACK = "a slow pack"
    ALL = "a slow pack, or a long wait for one"


class Meter:
    """What the relay measures of one connection, by LIMITS.  The caller gives each time, in seconds, and calls got()
    before it sends those bytes on to git and waits() once git has taken them.

    The clock runs from github.com's first byte, while the relay waits for github.com and holds nothing for git.  After
    git has held the relay up, the clock stands for as long again, up to RESEND_S.  While git reads nothing, the kernel
    can drop a segment.  TCP sends it again by a timer that doubles, and git's reading on does not shorten that wait,
    so it can last as long as the pause did.  The bytes that come at once are those that the kernel had kept, so they
    do not end it.  The pack's marks are the whole seconds of the clock since the pack began.  The bytes change only at
    an event, so each event and each question first gives the marks that have passed the bytes from before it, and no
    figure depends on when the relay asks."""

    def __init__(self, limits):
        self.from_github = self.from_git = 0
        self.holds = False  # bytes of github.com's that git has not taken
        self._limits = limits
        self._now = None
        self._clock = 0.0
        self._since = 0.0  # when the bytes came that the relay holds for git
        self._stands = 0.0  # until when the clock stands after git's pauses
        self._began = None  # the clock's time at which the pack began
        self._passed = 0  # how many marks have passed since
        self._marks = collections.deque(maxlen=limits.window_s + 1)  # github.com's bytes at the last of them
        self._lowest = None
        self._quiet = self._held = 0.0  # the seconds since the last byte either way, and those with bytes held for git
        self._longest = (0.0, "GitHub's")

    @property
    def begun(self):
        """Whether the pack has begun."""
        return self._began is not None

    def _pass(self, now):
        """Brings the clock, the marks and the silence that runs up to NOW."""
        last = now if self._now is None else self._now
        now = self._now = max(now, last)  # a turn reads its time before it has the lock, so an event can overtake it
        seconds = now - last
        self._quiet += seconds
        if self.holds:
            self._held += seconds
        elif self.from_github:
            self._clock += max(now - max(last, self._stands), 0)
        while self.begun and self._clock - self._began >= self._passed + 1:
            self._passed += 1
            self._marks.append(self.from_github)
            rate = self._rate()
            if rate is not None and (self._lowest is None or rate < self._lowest):
                self._lowest = rate

    def _rate(self):
        if len(self._marks) <= self._limits.window_s:
            return None
        return (self._marks[-1] - self._marks[0]) / self._limits.window_s

    def _silence(self, ended_by_git=False):
        """The longest silence, the one that runs included.  The relay holds bytes at the start of each silence that
        follows github.com's bytes, so such a silence is git's only where it held them for the greater part."""
        if self._quiet <= self._longest[0]:
            return self._longest
        return self._quiet, "git's" if ended_by_git or self._held > self._quiet / 2 else "GitHub's"

    def waits(self, now):
        """The relay starts to wait for github.com's bytes."""
        self._pass(now)
        if self.holds:
            self._stands = max(self._stands, now + min(now - self._since, RESEND_S))
        self.holds = False

    def got(self, now, n):
        """N bytes came from github.com, and the relay holds them for git."""
        self._pass(now)
        self._longest = self._silence()
        self._quiet = self._held = 0.0
        self.from_github += n
        self.holds, self._since = True, now
        if not self.begun and self.from_github >= self._limits.begun:
            self._began = self._clock
            self._marks.append(self.from_github)

    def sent(self, now, n):
        """N bytes came from git."""
        self._pass(now)
        self._longest = self._silence(ended_by_git=True)
        self._quiet = self._held = 0.0
        self.from_git += n

    def waited(self, now):
        """The clock: the seconds in which the relay waited for github.com and held nothing for git, but for those
        after a pause of git's in which it stood."""
        self._pass(now)
        return self._clock

    def rate(self, now):
        """Bytes a second over the last full window, or None before the first is full."""
        self._pass(now)
        return self._rate()

    def slow(self, now):
        """Whether the last full window ran under the limits' rate.  Its seconds are the clock's, so the answer also
        holds while the relay has bytes for git, and no pause of git's makes a healthy connection slow."""
        rate = self.rate(now)
        return rate is not None and rate < self._limits.rate

    def before_pack(self, now):
        """The clock at the moment at which the pack began, or now where it has not."""
        self._pass(now)
        return self._began if self.begun else self._clock

    def lowest(self, now):
        """The rate of the slowest full window so far, or None before the first is full."""
        self._pass(now)
        return self._lowest

    def silence(self, now):
        """(the seconds of the longest time so far with no byte either way, whose it was: `git's` or `GitHub's`)."""
        self._pass(now)
        return self._silence()


def verdict(meter, rule, limits, now):
    """Why the relay ends METER's connection now, or None.  It ends nothing while it holds bytes for git, which can be
    the last of an answer that git then has whole."""
    if rule is Rule.NONE or meter.holds:
        return None
    if not meter.begun:
        late = rule is Rule.ALL and meter.waited(now) >= limits.pack_s
        return f"no pack in {limits.pack_s:g} s" if late else None
    return f"under {limits.rate / 1e6:.2f} MB/s over {limits.window_s} s" if meter.slow(now) else None


def seconds(s):
    """S seconds as a line gives them: whole from 10 on, else with one decimal."""
    return f"{s:.0f}" if round(s, 1) >= 10 else f"{s:.1f}"


def peer(tcp_info):
    """Whether github.com's machine still answers, by TCP_INFO, the kernel's struct tcp_info of the relay's socket.  A
    live one answers each keepalive probe, the first KEEPALIVE_S after its last packet, so none leaves SILENT_S without
    one.  A kernel that counts no received segment (tcpi_segs_in), as gVisor, does not time the last one either."""
    def field(at):
        return int.from_bytes(tcp_info[at:at + 4], sys.byteorder)

    if len(tcp_info) < 144 or field(140) == 0:
        return "not known"
    ago = field(56) / 1000  # tcpi_last_ack_recv, which each packet that acknowledges starts again
    return "acknowledges" if ago < SILENT_S else f"no longer acknowledges (last packet {seconds(ago)} s ago)"


class End(enum.Enum):
    """How a connection ended, or that it is open, as its line says it first: with its seconds, and with the relay's
    reason or the error's name."""
    OPEN = "open for {} s"
    BY_GIT = "closed by git after {} s"
    BY_GITHUB = "closed by GitHub after {} s"
    BY_AN_ERROR = "closed after {} s ({})"
    BY_THE_RELAY = "ended by git-guard after {} s, {}; the fetch is tried again if its answer was not complete"


def line(how, why, took, now, address, meter, limits, machine, fetch, nth):
    """What METER and MACHINE, peer's answer, say at NOW of a connection to ADDRESS that is TOOK seconds old.  HOW, an
    End, and WHY say how it ended or that it is open, and FETCH and NTH whose it is and which try, 0 where that is not
    known.  A measuring run's reader takes the figures from it, so each fact has its place and one form, and it holds
    nothing that a workflow command of the runner would need escaped (a percent sign, a line's end)."""
    longest, side = meter.silence(now)
    waited, lowest = seconds(meter.before_pack(now)), meter.lowest(now)
    if meter.begun:
        pack = f"the pack began after {waited} s"
    elif how in (End.OPEN, End.BY_THE_RELAY):
        pack = f"no pack began in {waited} s"
    else:  # the whole answer can have been that small
        pack = f"under {limits.begun} bytes, so no pack is counted"
    window = f"{limits.window_s} s"
    return "; ".join((
        f"{how.value.format(seconds(took), why)}. {address} sent {meter.from_github} bytes and git {meter.from_git},"
        f" {meter.from_github / took / 1e6:.2f} MB/s in all",
        pack,
        f"no full {window} of pack" if lowest is None else f"the slowest {window} ran at {lowest / 1e6:.2f} MB/s",
        f"the longest silence was {seconds(longest)} s, {side}",
        "not known whether GitHub's machine acknowledges" if machine == "not known" else f"GitHub's machine {machine}",
        f"{fetch}, try {nth}" if nth else fetch,
    ))


def process(pid, proc):
    """(name, parent's pid, start time in the kernel's ticks) of the process PID in the folder PROC."""
    with open(f"{proc}/{pid}/stat", errors="replace") as f:
        name, rest = f.read().split("(", 1)[1].rsplit(")", 1)  # a name can hold both
    fields = rest.split()
    return name, int(fields[1]), int(fields[19])


def running_step(proc="/proc", runner=None):
    """The pid of the step that runs now, or None: the youngest child of the process RUNNER, else of the runner's
    worker.  A job's container shows no worker, and there the runner starts each step with the parent 0, as it does the
    container's own process 1."""
    found = {}
    for pid in filter(str.isdigit, os.listdir(proc)):
        with contextlib.suppress(OSError, IndexError):  # it has ended since the listing
            found[int(pid)] = process(pid, proc)
    workers = [pid for pid, (name, _, _) in found.items() if name == "Runner.Worker"] if runner is None else [runner]
    steps = [(start, pid) for pid, (_, parent, start) in found.items()
             if (parent in workers if workers else parent == 0 and pid != 1)]
    return max(steps)[1] if steps else None


def tell(text, runner=None):
    """Writes TEXT as a line to the error output of the step that runs now (running_step), and so into the job's log,
    also where the step captures the output of its git; whether it did.  It never waits, and it adds to a file that the
    step writes, where a write from the start would overwrite the step's own."""
    step = running_step(runner=runner)
    if step is None:
        return False
    data = f"{text}\n".encode()
    try:
        fd = os.open(f"/proc/{step}/fd/2", os.O_WRONLY | os.O_NONBLOCK | os.O_APPEND)
        try:
            return os.write(fd, data) == len(data)
        finally:
            os.close(fd)
    except OSError:
        return False


class JobLog:
    """The lines for the job's log that no step has taken yet, in their order.  RUNNER is tell's.  Between two steps no
    process takes one, so each stays for a later try, until UNTOLD_S after the last one was due."""

    def __init__(self, runner):
        self._runner, self._lines, self._until = runner, [], 0.0

    def add(self, text, now):
        """TEXT is due at NOW."""
        self._lines.append(text)
        self._until = now + UNTOLD_S

    def hand_on(self, now):
        """Writes the lines that the step which runs now takes."""
        while self._lines and tell(self._lines[0], self._runner):
            self._lines.pop(0)
        if now >= self._until:
            self._lines.clear()

    def drain(self, stop=lambda: False):
        """Hands the lines on, at least once, until none is left or STOP()."""
        self.hand_on(time.monotonic())
        while self._lines and not stop():
            time.sleep(TURN_S)
            self.hand_on(time.monotonic())


def warn(text, opts, stop=lambda: False):
    """Writes TEXT, what became of the guard itself, as a warning into the job's log, for UNTOLD_S at most or until
    STOP().  A fault here costs the line alone."""
    try:
        job = JobLog(opts.runner)
        job.add(f"::warning::git-guard: {text}", time.monotonic())
        job.drain(stop)
    except Exception as e:
        with contextlib.suppress(Exception):
            log(f"the job's log gets no line of this: {type(e).__name__}: {e}")


def fails_open(method):
    """METHOD of Watch, whose first error turns the watch off and gets one line in the guard's log: a fault of the
    watch costs a connection its line, and never a byte or its life."""
    @functools.wraps(method)
    def watched(self, *args):
        if self.off:
            return None
        try:
            return method(self, *args)
        except Exception as e:
            with self.lock:
                first, self.off = not self.off, True
            if first:
                with contextlib.suppress(Exception):
                    log(f"{self.name}: no longer watched: {type(e).__name__}: {e}")
            return None
    return watched


class Watch:
    """What the relay knows of one connection that github.com answered, through the socket UP: what its meter reads, by
    the Limits of OPTS; what RULE lets end it, for the fetch that FETCH and NTH name; and its lines for the job's log.
    The two pumps and the thread that waits for them share it."""

    def __init__(self, name, up, opts, rule, fetch, nth):
        self.name, self.off, self.lock = name, False, threading.Lock()
        self._up, self._limits, self._job = up, opts.limits, JobLog(opts.runner)
        self._rule, self._fetch, self._nth = rule, fetch, nth
        self._meter = Meter(opts.limits)
        self._told = False

    def _meets(self, event, *n):
        with self.lock:
            event(time.monotonic(), *n)

    @fails_open
    def answered(self, asked, n):
        """github.com's first N bytes came, after git had sent ASKED."""
        self._began = time.monotonic()
        self._meets(self._meter.sent, asked)
        self._meets(self._meter.got, n)
        self._address = self._up.getpeername()[0]
        for option, value in ((socket.TCP_KEEPIDLE, KEEPALIVE_S), (socket.TCP_KEEPINTVL, KEEPALIVE_AGAIN_S),
                              (socket.TCP_KEEPCNT, KEEPALIVES)):
            self._up.setsockopt(socket.IPPROTO_TCP, option, value)
        self._up.setsockopt(socket.SOL_SOCKET, socket.SO_KEEPALIVE, 1)

    @fails_open
    def waits(self):
        """The relay's next act is to read github.com's bytes."""
        self._meets(self._meter.waits)

    @fails_open
    def got(self, n):
        """N bytes came from github.com, and the relay has yet to send them on."""
        self._meets(self._meter.got, n)

    @fails_open
    def sent(self, n):
        """N bytes came from git."""
        self._meets(self._meter.sent, n)

    @fails_open
    def turn(self, now):
        """Why the relay ends the connection now, or None; and what is due by now of its lines."""
        if not self._told and now - self._began >= self._limits.told_s:
            self._told = True
            self._say(End.OPEN, None, now)
        self._job.hand_on(now)
        with self.lock:
            return verdict(self._meter, self._rule, self._limits, now)

    @fails_open
    def ended(self, how, why):
        """The connection's sockets are shut down.  HOW and WHY are line's."""
        self._say(how, why, time.monotonic())
        self._job.drain()

    def _say(self, how, why, now):
        """Writes the connection's line to the guard's log, and keeps it for the job's where that is to have it: once
        it was open for TOLD_S, and where the relay ended it."""
        machine = peer(self._up.getsockopt(socket.IPPROTO_TCP, socket.TCP_INFO, 280))
        with self.lock:
            text = f"{self.name}: " + line(how, why, now - self._began, now, self._address, self._meter,
                                           self._limits, machine, self._fetch, self._nth)
            slow = self._meter.slow(now)
        log(text)
        cut = how is End.BY_THE_RELAY
        if self._told or cut:
            self._job.add(("::warning::" if slow or cut else "") + f"git-guard: {text}", now)


def splice(client, up, first, watch):
    """Sends FIRST, the bytes of github.com's first read, on to the client and then copies both ways, until either side
    closes or WATCH gives a reason to end the connection."""
    over = threading.Event()
    ends = []

    def from_git():
        while data := client.recv(65536):
            watch.sent(len(data))
            up.sendall(data)

    def from_github():
        client.sendall(first)
        watch.waits()
        buffer = memoryview(bytearray(262144))  # large, so that the watch, which meets each read, slows no fast fetch
        while n := up.recv_into(buffer):
            watch.got(n)
            client.sendall(buffer[:n])
            watch.waits()

    def pump(copy, how):
        try:
            copy()
            ends.append((how, None))
        except Exception as e:
            ends.append((End.BY_AN_ERROR, type(e).__name__))
        over.set()

    for copy, how in ((from_git, End.BY_GIT), (from_github, End.BY_GITHUB)):
        threading.Thread(target=pump, args=(copy, how), daemon=True).start()
    while not over.wait(TURN_S):
        why = watch.turn(time.monotonic())
        if why is not None:
            ends.append((End.BY_THE_RELAY, why))
            break
    for s in (client, up):
        try:
            s.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass
    watch.ended(*ends[0])


class Process(NamedTuple):
    """A process as the owner of a connection is read from it: its pid and start time together, since a pid is taken
    again, and its arguments."""
    identity: tuple
    argv: list


def arguments(pid):
    with open(f"/proc/{pid}/cmdline", errors="replace") as f:
        return f.read().split("\0")[:-1]


def lineage(pid):
    """The Process of PID and that of each one above it, from PID on."""
    found = []
    while pid:
        _, parent, start = process(pid, "/proc")
        found.append(Process((pid, start), arguments(pid)))
        pid = parent
    return found


def holders(client):
    """The pid of each process that holds git's end of CLIENT, the highest first: git has just started them."""
    def end(address):
        return f"{int.from_bytes(socket.inet_aton(address[0]), sys.byteorder):08X}:{address[1]:04X}"

    ends = [end(client.getpeername()), end(client.getsockname())]
    for _ in range(READINGS):  # Linux can leave a row out while other connections open and close, or give it again
        with open("/proc/net/tcp") as f:
            inodes = {fields[9] for fields in map(str.split, f) if fields[1:3] == ends}
        if inodes:
            break
    [inode] = inodes
    for pid in sorted(map(int, filter(str.isdigit, os.listdir("/proc"))), reverse=True):
        with contextlib.suppress(OSError):  # it has ended since the listing, or is another user's
            if any(os.readlink(f"/proc/{pid}/fd/{fd}") == f"socket:[{inode}]" for fd in os.listdir(f"/proc/{pid}/fd")):
                yield pid


def git_command(argv):
    """The words of ARGV from git's subcommand on; none where it runs another program."""
    if not argv or os.path.basename(argv[0]) != "git":
        return []
    at = 1
    while argv[at:] and argv[at].startswith("-"):
        at += 2 if argv[at] in ("-c", "-C") else 1
    return argv[at:]


def is_action(argv):
    """Whether ARGV is that of actions/checkout's process."""
    return len(argv) > 1 and os.path.basename(argv[0]) == "node" and ACTION.fullmatch(argv[1]) is not None


def fetch_chain(client):
    """The outermost `git fetch` at git's end of CLIENT and each Process above it, or none where the connection belongs
    to no fetch.  The process that holds the connection, git-remote-https, stands below the fetch."""
    chain = None
    for chain in map(lineage, holders(client)):
        fetches = [at for at, p in enumerate(chain) if git_command(p.argv)[:1] == ["fetch"]]
        if fetches:
            return chain[fetches[-1]:]
    if chain is None:
        raise LookupError("no process that the relay can read holds the connection")
    return []


def runs(identity):
    """Whether the process of IDENTITY, a Process's, still runs."""
    pid, start = identity
    try:
        with open(f"/proc/{pid}/cmdline") as f:
            # one that has exited has no arguments, and stays there until its parent reaps it
            return process(pid, "/proc")[2] == start and f.read(1) != ""
    except OSError:
        return False


def gits_in(folder):
    """The identity of each git whose working folder is FOLDER."""
    found = []
    for pid in filter(str.isdigit, os.listdir("/proc")):
        with contextlib.suppress(OSError):  # it has ended since the listing, or is another user's
            if os.readlink(f"/proc/{pid}/cwd") == folder and git_command(arguments(pid)):
                found.append((int(pid), process(pid, "/proc")[2]))
    return found


class ExtraNames:
    """The names that git has for the job's repository beside `origin` until a clone's first checkout ends, for the
    guard with the options OPTS.  The supervisor writes their files into its working folder, beside the setting's, and a
    relay takes them away there: the two share OPTS.token, with which each file's name begins, and no memory."""

    def __init__(self, opts):
        self._opts = opts
        self._lock = threading.Lock()

    def in_order(self):
        """The names, in the order in which git asks them.  A name is the remote's URL where none is set, and github.com
        serves the repository at each of these."""
        url = f"https://{self._opts.site}/{os.environ.get('GITHUB_REPOSITORY')}"
        return url, url + ".git"

    def write(self):
        """(what the setting's file holds after the proxy, what the log says of it).  Writes the names' files, each of
        which includes the next where one condition holds: the setting's file, <token>.branch where the clone is in the
        workspace; that one, <token>.repository while its HEAD names the first branch, which the end of its first
        checkout changes; that one, <token>.names where a remote has exactly the repository's URL.  The paths are
        relative, so git reads the names no longer once the supervisor has ended; a git that had read them before writes
        each that it then misses into its clone's own configuration.  <token>.none is empty: renamed over <token>.names,
        it takes the names away with no moment at which the path is missing.  Whatever goes wrong here leaves the proxy
        alone in the setting's file."""
        opts, token = self._opts, self._opts.token
        try:
            found = names(opts.site, os.environ) if opts.form == "cwd" else "the include form fd holds one file"
            if not isinstance(found, str):
                url, workspace, branch = found
                for end, text in (
                    ("none", ""),
                    ("names", "".join(f'[remote "{name}"]\n\tpromisor = true\n\tpartialCloneFilter = blob:none\n'
                                      for name in self.in_order())),
                    ("repository", f'[includeIf "hasconfig:remote.*.url:{url}"]\n\tpath = {token}.names\n'),
                    ("branch", f'[includeIf "onbranch:{branch}"]\n\tpath = {token}.repository\n'),
                ):
                    with open(f"{token}.{end}", "x") as f:
                        f.write(text)
                return (f'[includeIf "gitdir:{workspace}/"]\n\tpath = {token}.branch\n',
                        f"git has two more names of {url} until a clone's first checkout in {workspace} ends")
        except Exception as e:
            found = f"{type(e).__name__}: {e}"
        return "", f"git has no more names of the repository: {found}"

    def take_away_after(self, parent, folder):
        """Once the process PARENT has ended, takes the extra names from git where the clone in FOLDER still stands on
        its first branch: its checkout did not end, so each later git there would ask them all.  The runner cancels a
        job by a signal to the action's process alone, which leaves its git behind, and a git that has read the names
        writes each that it no longer finds into the clone's own configuration: so they stay until that git has
        ended."""
        try:
            while runs(parent):
                time.sleep(LOOK_S)
            left = gits_in(folder)
            while any(map(runs, left)):
                time.sleep(LOOK_S)
            files = f"/proc/{os.getppid()}/cwd/{self._opts.token}"  # the supervisor's folder
            git_dir = os.path.join(folder, ".git")
            with self._lock:  # the action and its `git checkout`, each with its thread, can end together
                if not os.path.exists(files + ".none"):  # git has no extra names, or no longer
                    return
                with open(os.path.join(git_dir if os.path.isdir(git_dir) else folder, "HEAD")) as f:
                    branch = f.read().strip().removeprefix("ref: refs/heads/")
                with open(files + ".branch") as f:
                    first = f'"onbranch:{branch}"' in f.read()
                if first:
                    os.rename(files + ".none", files + ".names")
                    log("git has the two more names no longer: a checkout ended before its clone left the first branch")
        except Exception as e:
            with contextlib.suppress(Exception):
                log(f"after a checkout, git's more names stay: {type(e).__name__}: {e}")


class Owner(NamedTuple):
    """Whose a connection is: what the relay may end its fetch for; the words for the fetch in the connection's line,
    and which try it is, 0 where that is not known."""
    rule: Rule
    fetch: str
    nth: int = 0


class Fetches:
    """Which try each fetch of actions/checkout is, for one relay with the options OPTS.  The action tries its own fetch
    again, and git the lazy one of the action's `git checkout`, from the extra names and then from `origin`.  A try is
    one `git fetch`, however many connections it makes, and it counts from its first connection on, since a try that
    github.com never answers counts too."""

    def __init__(self, opts):
        self._lock = threading.Lock()
        # by the identity of the process that makes them: the identities of the action's fetches, or the remotes that a
        # `git checkout`, which can need more than one lazy fetch, has asked, in their order
        self._tries = {}
        self._failed = 0  # when the last lookup failed, in the kernel's ticks, as process gives a start
        self._extra = ExtraNames(opts)
        self._names = self._extra.in_order()

    def owner(self, client):
        """The Owner of CLIENT, whose git waits for the relay's answer meanwhile.  A fetch that cannot be looked up is
        left alone: an error that went on from here would cost git its connection.  So is each later fetch of a process
        that ran then, since the one that failed can be a try of its own."""
        try:
            return self._owner(client)
        except Exception as e:
            self._failed = time.clock_gettime(time.CLOCK_BOOTTIME) * os.sysconf("SC_CLK_TCK")
            with contextlib.suppress(Exception):
                log(f"a connection's fetch could not be looked up: {type(e).__name__}: {e}")
            return Owner(Rule.NONE, "an unknown fetch")

    def _owner(self, client):
        chain = fetch_chain(client)
        if not chain:
            return Owner(Rule.NONE, "no fetch")
        fetch, parent = chain[:2]
        own = is_action(parent.argv)
        if not own and not (git_command(parent.argv)[:1] == ["checkout"] and is_action(chain[2].argv)):
            return Owner(Rule.NONE, "another fetch")
        one = fetch.identity if own else next(x for x in git_command(fetch.argv)[1:] if not x.startswith("-"))
        with self._lock:
            new = parent.identity not in self._tries
            tries = self._tries.setdefault(parent.identity, [])
            if one not in tries:
                tries.append(one)
            tries = list(tries)
        if own:
            words, nth = "actions/checkout's own fetch", tries.index(one) + 1
            last = nth > ACTION_ENDS
            rule = Rule.NONE if last else Rule.PACK
        else:
            words, last = "the lazy fetch of actions/checkout's git checkout", one not in self._names
            nth = len(tries) if last else self._names.index(one) + 1
            rule = Rule.ALL if set(tries) <= set(self._names) else Rule.NONE
        # an earlier try of a parent that is older can be another relay's, or the one whose lookup failed
        if parent.identity[1] <= max(process(os.getpid(), "/proc")[2], self._failed):
            rule, nth, last = Rule.NONE, 0, False
        if new:
            folder = os.readlink(f"/proc/{fetch.identity[0]}/cwd")
            threading.Thread(target=self._extra.take_away_after, args=(parent.identity, folder), daemon=True).start()
        return Owner(rule, f"{words} (its last try, so left alone)" if last else words, nth)


def handle(client, number, opts, fetches):
    up = None
    try:
        connect = read_connect(client, opts.answer_s)
        if connect is None:
            return
        host, port, rest = connect
        target = f"{host}:{port}"
        if (host, port) != opts.target:
            log(f"connection {number} {target}: refused, only {opts.target[0]}:{opts.target[1]} passes")
            client.sendall(b"HTTP/1.1 403 Forbidden\r\n\r\n")
            return
        owner = fetches.owner(client)
        client.sendall(b"HTTP/1.1 200 Connection established\r\n\r\n")
        client.settimeout(None)
        hello = bytearray(rest)
        for n in range(1, TRIES + 1):
            up, outcome, first = attempt(n, opts.upstream, hello, client, opts.answer_s)
            log(f"connection {number} {target} attempt {n}/{TRIES}: {outcome}")
            if up is not None:
                break
        if up is None:
            log(f"connection {number} {target}: no answer in {TRIES} attempts; the client's connection is closed")
            return
        watch = Watch(f"connection {number} {target}", up, opts, owner.rule, owner.fetch, owner.nth)
        watch.answered(len(hello), len(first))
        up.settimeout(None)
        splice(client, up, first, watch)
    except OSError as e:
        log(f"connection {number}: {type(e).__name__}: {e}")
    finally:
        for s in (client, up):
            if s is not None:
                s.close()


def serve(listener, opts):
    number, fetches = 0, Fetches(opts)
    while True:
        client, _ = listener.accept()
        number += 1
        threading.Thread(target=handle, args=(client, number, opts, fetches), daemon=True).start()


def fork_relay(listener, opts, ready=None, told=None):
    """Forks a relay that serves listener; its pid.  The relay closes READY, the start's pipe, and warns of TOLD, each
    when given."""
    relay = os.fork()
    if relay == 0:
        signal.signal(signal.SIGTERM, signal.SIG_DFL)
        if ready is not None:
            os.close(ready)
        try:
            if told is not None:
                with contextlib.suppress(RuntimeError):  # no thread can start: that costs the line alone
                    threading.Thread(target=warn, args=(told, opts), daemon=True).start()
            serve(listener, opts)
        finally:
            os._exit(1)
    return relay


def supervise(listener, url, ready, out, opts):
    """In a session of its own: forks the relay, names it in git's global configuration by an include of its setting's
    file (the module's docstring says how), checks that git reads the relay through it, tells the start on READY, and
    forks a new relay on the same listening socket each time the relay ends, until it cannot (the module's docstring
    says when).  On each way to its end once it has named the relay, it first withdraws the setting, then logs, then
    takes its include line away, and last closes its port and warns of its end; a SIGTERM before it has named the relay
    comes from a start that gave up, whose own take-away follows the end of this session.  A start that no longer waits
    for READY has said that the guard did not start, so then the relay ends at once, and no warning follows.  OUT, the
    log, becomes its standard output and error."""
    # A start that still waits ends the write below with its SIGTERM at --ready-s; this bound, TERM_S later so that the
    # two do not race, ends the write of a supervisor whose start no longer waits.
    deadline = time.monotonic() + opts.ready_s + TERM_S
    os.setsid()
    with open(os.devnull, "rb") as null:
        os.dup2(null.fileno(), 0)
    os.dup2(out.fileno(), 1)
    os.dup2(out.fileno(), 2)
    out.close()
    token = opts.token = secrets.token_hex(16)  # before the first relay, so that each relay knows the files' names
    relay = [fork_relay(listener, opts, ready)]
    asked_to_end = []
    held = {}

    def withdraw():
        """Empties the setting: the empty file replaces the setting's file in one rename, so that the include's path
        never goes missing while this process lives (git checks that the path exists before it opens it, and fails
        where it went missing between the two), and descriptor N then holds /dev/null."""
        if "file" in held:
            with contextlib.suppress(FileNotFoundError):  # withdrawn already
                os.rename(held["empty"], held["file"])
        if "n" in held:
            os.dup2(held["null"], held["n"], inheritable=False)

    def end(*_):
        asked_to_end.append(True)
        withdraw()
        if relay[0] is not None:
            os.kill(relay[0], signal.SIGKILL)

    def refuse(text, path=None):
        """Withdraws the setting, takes the include line PATH away where given, ends the relay, logs TEXT and what
        became of the include line, answers `no` and ends."""
        withdraw()
        became = "the relay is not named"
        if path is not None:
            became = take_away(path, fixed=True, stop=lambda: bool(asked_to_end))
        os.kill(relay[0], signal.SIGKILL)
        log(text)
        log(ENDS + became)
        with contextlib.suppress(OSError):  # a start that gave up closed its end
            os.write(ready, b"no")
        os._exit(0)

    def left_to_the_start():
        """Ends after the start's SIGTERM, which came before the relay was named, so the start no longer reads READY;
        the handler has withdrawn the setting and ended the relay."""
        log(f"the start gave up: the setting is withdrawn and the relay at {url} ends")
        log(ENDS + "the start takes its include line away")
        os._exit(0)

    signal.signal(signal.SIGTERM, end)
    try:
        folder = tempfile.mkdtemp(prefix="git-guard-", dir=os.path.dirname(os.path.abspath(opts.log)))
        os.chdir(folder)
        empty, setting = os.path.join(folder, token + ".empty"), os.path.join(folder, token + ".gitconfig")
        open(empty, "x").close()
        more, told = ExtraNames(opts).write()
        with open(setting, "x") as f:
            f.write(f'[http "https://{opts.site}/"]\n\tproxy = {url}\n{more}')
        held.update(empty=empty, file=setting)
        if opts.form == "fd":
            n = descriptor()
            if n < 1024:
                raise OSError(f"the hard RLIMIT_NOFILE, {n + 1}, leaves no descriptor of 1024 or more")
            held["null"] = os.open(os.devnull, os.O_RDONLY)
            hold(setting, n)
            held["n"] = n
            path = f"/proc/{os.getpid()}/fd/{n}"
        else:
            path = f"/proc/{os.getpid()}/cwd/{token}.gitconfig"
    except OSError as e:
        refuse(f"the setting's file could not be made ({e}): the relay at {url} ends")
    if asked_to_end:
        left_to_the_start()
    status, _ = git_config("--add", "include.path", path, deadline=deadline, stop=lambda: bool(asked_to_end))
    if asked_to_end:
        left_to_the_start()
    if status != 0:
        did = f"exited {status}" if status is not None else f"did not finish in {opts.ready_s + TERM_S:g} s"
        # a git config that reached its time can have written the line before its SIGTERM
        refuse(f"git config --global --add include.path {path} {did}: the setting is withdrawn and the relay at {url}"
               " ends", path if status is None else None)
    _, value = git_config("--includes", "--get", opts.key, deadline=deadline)
    if asked_to_end:
        left_to_the_start()
    if value != url:  # a later setting hides the included one
        refuse(f"the self-check read {value!r} as {opts.key}, not {url}: the setting is withdrawn and the relay ends",
               path)
    log(
        f"the relay (pid {relay[0]}) listens on {url}, and the include {path} names it"
        f" (the supervisor is pid {os.getpid()}); {told}"
    )
    try:
        os.write(ready, b"ok")
        gave_up = False
    except OSError:  # the start gave up waiting, or ended
        gave_up = True
        os.kill(relay[0], signal.SIGKILL)
    os.close(ready)
    ends = []
    while True:
        # WNOWAIT: unreaped, the relay's pid stays its own while a SIGTERM's handler may kill it; SIGTERM then waits
        # while the reap and the forget run, so that the handler never kills a pid that something else can take.
        os.waitid(os.P_PID, relay[0], os.WEXITED | os.WNOWAIT)
        signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM})
        _, ended = os.waitpid(relay[0], 0)
        relay[0] = None
        signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGTERM})
        now = time.monotonic()
        ends = [t for t in ends if now - t < RESTART_S] + [now]
        if gave_up:
            why = "the start no longer waits for it"
        elif asked_to_end:
            why = "the supervisor got SIGTERM"
        elif len(ends) > RESTARTS:
            why = f"it ended {len(ends)} times in {RESTART_S:g} s"
        else:
            try:
                relay[0] = fork_relay(listener, opts, told=(
                    f"the relay ended (wait status {ended}), and a new one runs; a git command that was connected"
                    " through it can fail"))
            except OSError as e:
                why = f"a new relay could not be forked ({e})"
            else:
                if asked_to_end:  # SIGTERM came during the fork, before its handler could see this relay
                    os.kill(relay[0], signal.SIGKILL)
                log(f"the relay ended (wait status {ended}); the relay (pid {relay[0]}) listens on {url} again")
                continue
        break
    withdraw()
    log(f"the relay ended (wait status {ended}); {why}, so it does not start again; its setting is withdrawn")
    if gave_up and asked_to_end:  # the start gave up, and its own take-away follows the end of this session
        became = "the start takes its include line away"
    else:
        became = take_away(path, fixed=True, stop=lambda: gave_up and bool(asked_to_end))
    log(ENDS + became)
    if not gave_up:  # a start that gave up says itself that the guard did not start
        listener.close()  # so that no git waits on a port that nobody serves
        warn(f"the relay ended (wait status {ended}); {why}, so the guard ends, and git reaches {opts.site} directly"
             " from now on, where a connection that GitHub leaves unanswered waits 300 s", opts,
             stop=lambda: bool(asked_to_end))
    os._exit(0)


def no_proxy_covers(host):
    """`name=value` of the NO_PROXY setting that makes curl, and so git, pass host by every proxy, or None (curl's
    rules: `*`, the host, or a domain it ends in, a leading dot ignored)."""
    for name in ("no_proxy", "NO_PROXY"):
        for entry in os.environ.get(name, "").split(","):
            e = entry.strip().lower().lstrip(".")
            if e == "*" or e and (host == e or host.endswith("." + e)):
                return f"{name}={os.environ[name]}"
    return None


def named_relay(key):
    """(the target's proxy that git's global configuration names, read through its includes as git reads it; whether
    it is a relay that answers)."""
    _, url = git_config("--includes", "--get", key, deadline=time.monotonic() + READ_S)
    m = RELAY_URL_PATTERN.fullmatch(url)
    if m:
        try:
            socket.create_connection(("127.0.0.1", int(m.group(1))), timeout=CONNECT_S).close()
            return url, True
        except OSError:
            pass
    return url, False


def end_guard(supervisor, url, opts):
    """Ends SUPERVISOR, a child of this process, with all of its session, and takes its include line away: the start
    says that the guard did not start, so nothing of it stays.  SIGTERM first, on which a git config of the session
    ends with its lock file removed, and the supervisor withdraws its setting, ends its relay and tries no further
    write; SIGKILL to what is left of the session after END_S.  The take-away, of each include line whose path is in
    /proc/<supervisor>/, ends within UNSET_S and TERM_S."""
    try:
        os.killpg(supervisor, signal.SIGTERM)
    except ProcessLookupError:  # before its os.setsid(), which comes before any relay
        os.kill(supervisor, signal.SIGTERM)
    deadline = time.monotonic() + END_S
    # WNOWAIT: unreaped, its pid stays its session's, so the SIGKILL below reaches no process that took the pid since
    while (ended := os.waitid(os.P_PID, supervisor, os.WEXITED | os.WNOHANG | os.WNOWAIT)) is None:
        if time.monotonic() >= deadline:
            break
        time.sleep(0.05)
    with contextlib.suppress(ProcessLookupError):
        os.killpg(supervisor, signal.SIGKILL)
    os.waitpid(supervisor, 0)
    became = take_away(f"^/proc/{supervisor}/", fixed=False)
    how = "is ended" if ended is not None else f"did not end in {END_S:g} s and is killed"
    line = f"{stamp()} the start gave up on the relay at {url}: its supervisor (pid {supervisor}) {how}; {became}\n"
    with open(opts.log, "a") as f:
        f.write(line)


def start(opts):
    """The line the start prints."""
    release, pid_max = kernel()
    covered = no_proxy_covers(opts.target[0])
    if covered:
        return f"::warning::git-guard: not started: {covered}, so git would pass the relay by"
    url, answers = named_relay(opts.key)
    if answers:
        return f"git-guard: already running at {url}"
    if url and not RELAY_URL_PATTERN.fullmatch(url):
        return f"::warning::git-guard: not started: git's global configuration names {url} as {opts.key}"
    out = open(opts.log, "ab", buffering=0)  # here, so that a log that cannot be opened is the warning's reason
    # An inherited ignore of SIGCHLD would let the kernel reap the probe's child, and the supervisor, as they exit.
    signal.signal(signal.SIGCHLD, signal.SIG_DFL)
    if opts.form is None:
        opts.form, why = probe(opts.forms, os.path.dirname(os.path.abspath(opts.log)))
        if opts.form is None:
            out.close()
            return f"::warning::git-guard: not started: {why}"
    listener = socket.socket()
    listener.bind(("127.0.0.1", 0))
    listener.listen(128)
    url = RELAY_URL % listener.getsockname()[1]
    ready, told = os.pipe()
    supervisor = os.fork()
    if supervisor == 0:
        os.close(ready)
        try:
            supervise(listener, url, told, out, opts)
        finally:
            os._exit(1)
    os.close(told)
    out.close()
    listener.close()
    answer = os.read(ready, 2) if select.select([ready], [], [], opts.ready_s)[0] else None
    os.close(ready)
    if answer == b"ok":
        form = "cwd" if opts.form == "cwd" else f"fd {descriptor()}"
        print(
            f"git-guard: git reaches {opts.site} through {url} (include {form}, kernel {release}, kernel.pid_max"
            f" {pid_max}); log: {opts.log}",
            flush=True,
        )
        if opts.rate is None:
            return STARTED
        limit, remaining = opts.rate
        return f"{STARTED} (x-ratelimit-limit {limit}, x-ratelimit-remaining {remaining})"
    if answer == b"no":  # the supervisor ended its relay, and ends
        return f"::warning::git-guard: not started: git config --global could not name the relay (log: {opts.log})"
    end_guard(supervisor, url, opts)
    if answer is None:
        return f"::warning::git-guard: not started: the relay did not come up in {opts.ready_s:g} s (log: {opts.log})"
    return f"::warning::git-guard: not started: the supervisor ended before it named the relay (log: {opts.log})"


def host_port(text):
    """(host, port) of TEXT, HOST:PORT, the port as text."""
    host, _, port = text.rpartition(":")
    if not host or not port.isdigit():
        raise ValueError(f"{text!r} is not HOST:PORT")
    return host, port


def include_forms(text):
    """The include forms that TEXT, comma-separated, names."""
    forms = text.split(",")
    for form in forms:
        if form not in FORMS:
            raise ValueError(f"{form!r} is not an include form: cwd or fd")
    return forms


def limits_of(text):
    """The Limits that TEXT names, comma-separated."""
    pack_s, begun, window_s, rate, told_s = text.split(",")
    return Limits(float(pack_s), int(begun), int(window_s), int(rate), float(told_s))


def rate_limit(path):
    """(x-ratelimit-limit, x-ratelimit-remaining) among the headers that curl -D wrote to PATH, those of its last
    answer where it holds several; `?` for one that answer lacks."""
    headers = {}
    with open(path, encoding="latin-1") as f:
        for line in f:
            if line.startswith("HTTP/"):
                headers = {}
            name, colon, value = line.partition(":")
            if colon:
                headers[name.strip().lower()] = value.strip()
    return headers.get("x-ratelimit-limit", "?"), headers.get("x-ratelimit-remaining", "?")


def main(argv):
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = p.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("start", help="start the relay in the background and name it in git's global configuration")
    s.add_argument("--api-headers", help="headers of a GitHub API answer (curl -D), whose rate limit the start gives")
    s.add_argument("--target", default=TARGET, help="HOST:PORT the relay passes, in place of github.com:443")
    s.add_argument("--upstream", help="HOST:PORT the relay connects to; the target by default")
    s.add_argument("--answer-s", type=float, default=ANSWER_S, help="seconds an attempt waits for the first byte")
    s.add_argument("--ready-s", type=float, default=READY_S, help="seconds the start waits for the relay to be named")
    forms = s.add_mutually_exclusive_group()
    forms.add_argument("--forms", default=",".join(FORMS), help="the include forms the probe may take, comma-separated")
    forms.add_argument("--form", choices=FORMS, help="the include form to take without the probe")
    s.add_argument("--limits", help="PACK_S,BEGUN,WINDOW_S,RATE,TOLD_S in place of the guard's own Limits")
    s.add_argument("--runner", type=int, help="the pid whose children are the job's steps, in place of Runner.Worker's")
    s.add_argument(
        "--log", default=os.path.join(os.environ.get("RUNNER_TEMP") or tempfile.gettempdir(), "git-guard.log")
    )
    opts = p.parse_args(argv)
    try:
        opts.rate = None if opts.api_headers is None else rate_limit(opts.api_headers)
        opts.target = host_port(opts.target)
        host, port = host_port(opts.upstream or ":".join(opts.target))
        opts.upstream = (host, int(port))
        opts.forms = include_forms(opts.forms)
        opts.limits = Limits() if opts.limits is None else limits_of(opts.limits)
        opts.site = opts.target[0] if opts.target[1] == "443" else ":".join(opts.target)
        opts.key = f"http.https://{opts.site}/.proxy"
        line = start(opts)
    except Exception as e:  # the start never fails its step
        line = f"::warning::git-guard: not started: {type(e).__name__}: {e}"
    print(line, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
