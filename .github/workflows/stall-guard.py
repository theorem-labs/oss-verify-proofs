#!/usr/bin/env python3
"""git-guard: a relay on 127.0.0.1 through which git reaches github.com (http.https://github.com/.proxy).

GitHub can leave the TLS handshake of a new connection unanswered.  libcurl then waits for its connect timeout of
300 s, and no git setting shortens that wait: http.lowSpeedLimit counts only once the handshake is over.  The relay
passes each CONNECT to github.com:443 through as it is, so TLS stays between git and GitHub, but it keeps the bytes the
client sends before GitHub's first byte (its ClientHello).  When GitHub sends no byte within ANSWER_S of the start of
an attempt, the TCP connect included, the relay sends the same bytes on a new connection, at most TRIES attempts in
all, and then closes the client's connection.  Once GitHub has answered, the relay copies both ways with no time
limit, so that it never cuts a fetch while GitHub builds a pack.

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
the setting, so that git then reaches github.com directly, takes its include line away within UNSET_S and TERM_S, and
ends.  The start step of each guarded job, in pr.yml and in the workflows of a merge queue group, fetches this file at
the run's commit, or at main in a job that holds id-token (tools/oft/README.md, "The stall guard", says why).

    stall-guard.py start [--api-headers FILE] [--target HOST:PORT] [--upstream HOST:PORT] [--answer-s S] [--ready-s S]
                         [--forms FORM,... | --form FORM] [--log FILE]

--api-headers names the headers of a GitHub API answer, as `curl -D` writes them; the line of a start then gives the
API's rate limit there.  --target, --upstream, --answer-s, --ready-s, --forms and --form are for tests: --target is the
one host the relay passes, in place of github.com:443, and the setting is then http.https://HOST:PORT/.proxy;
--upstream is where the relay connects, the target by default; --ready-s is the start's wait in place of READY_S;
--forms names the forms the probe may take (cwd,fd); --form takes that form without the probe.  The log holds one line
for each attempt, and one for each start and end of a relay.
"""

import argparse
import contextlib
import errno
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

TRIES = 3
ANSWER_S = 30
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
# holds (test_git_guard.py, WorstCase).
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
# names, before the start makes anything.
READ_S = 2
CONNECT_S = 2
PROBE_S = 1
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
    print(f"{stamp()} {text}", file=sys.stderr, flush=True)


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


def splice(client, up):
    """Copies both ways until either side closes."""
    over = threading.Event()

    def pump(src, dst):
        try:
            while True:
                data = src.recv(65536)
                if not data:
                    break
                dst.sendall(data)
        except OSError:
            pass
        over.set()

    for src, dst in ((client, up), (up, client)):
        threading.Thread(target=pump, args=(src, dst), daemon=True).start()
    over.wait()
    for s in (client, up):
        try:
            s.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass


def handle(client, number, opts):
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
        client.sendall(b"HTTP/1.1 200 Connection established\r\n\r\n")
        client.settimeout(None)
        hello = bytearray(rest)
        for n in range(1, TRIES + 1):
            up, outcome, first = attempt(n, opts.upstream, hello, client, opts.answer_s)
            log(f"connection {number} {target} attempt {n}/{TRIES}: {outcome}")
            if up is not None:
                client.sendall(first)
                break
        if up is None:
            log(f"connection {number} {target}: no answer in {TRIES} attempts; the client's connection is closed")
            return
        up.settimeout(None)
        splice(client, up)
    except OSError as e:
        log(f"connection {number}: {type(e).__name__}: {e}")
    finally:
        for s in (client, up):
            if s is not None:
                s.close()


def serve(listener, opts):
    number = 0
    while True:
        client, _ = listener.accept()
        number += 1
        threading.Thread(target=handle, args=(client, number, opts), daemon=True).start()


def fork_relay(listener, opts, ready=None):
    """Forks a relay that serves listener; its pid.  The relay closes READY, the start's pipe, when given."""
    relay = os.fork()
    if relay == 0:
        signal.signal(signal.SIGTERM, signal.SIG_DFL)
        if ready is not None:
            os.close(ready)
        try:
            serve(listener, opts)
        finally:
            os._exit(1)
    return relay


def supervise(listener, url, ready, out, opts):
    """In a session of its own: forks the relay, names it in git's global configuration by an include of its setting's
    file (the module's docstring says how), checks that git reads the relay through it, tells the start on READY, and
    forks a new relay on the same listening socket each time the relay ends, until it cannot (the module's docstring
    says when).  On each way to its end once it has named the relay, it first withdraws the setting, then logs, then
    takes its include line away; a SIGTERM before it has named the relay comes from a start that gave up, whose own
    take-away follows the end of this session.  A start that no longer waits for READY has said that the guard did not
    start, so then the relay ends at once.  OUT, the log, becomes its standard output and error."""
    # A start that still waits ends the write below with its SIGTERM at --ready-s; this bound, TERM_S later so that the
    # two do not race, ends the write of a supervisor whose start no longer waits.
    deadline = time.monotonic() + opts.ready_s + TERM_S
    os.setsid()
    with open(os.devnull, "rb") as null:
        os.dup2(null.fileno(), 0)
    os.dup2(out.fileno(), 1)
    os.dup2(out.fileno(), 2)
    out.close()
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
        token = secrets.token_hex(16)
        empty, setting = os.path.join(folder, token + ".empty"), os.path.join(folder, token + ".gitconfig")
        open(empty, "x").close()
        with open(setting, "x") as f:
            f.write(f'[http "https://{opts.site}/"]\n\tproxy = {url}\n')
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
        f" (the supervisor is pid {os.getpid()})"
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
                relay[0] = fork_relay(listener, opts)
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
        opts.site = opts.target[0] if opts.target[1] == "443" else ":".join(opts.target)
        opts.key = f"http.https://{opts.site}/.proxy"
        line = start(opts)
    except Exception as e:  # the start never fails its step
        line = f"::warning::git-guard: not started: {type(e).__name__}: {e}"
    print(line, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
