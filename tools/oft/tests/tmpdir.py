"""A TMPDIR of each test process's own, removed when that process ends (INFRA-1547).

`oft check` makes its work directory with `tempfile.mkdtemp(prefix="oft-check-")` and keeps it on purpose, printing
`work files in ...`, so that a build-cluster job can copy a failure's logs out of a container that is about to be removed.  On
a build-cluster pod that directory dies with the pod.  On a box it does not, and nothing reads it after the run that made it:
2,828 `oft-check-*` directories had piled up in one shared box's temporary directory by 2026-11-07, and 1,049 of them
are traceable to the trees these tests make -- 856 to `helpers.Tree`, 132 to the stand-in docker of
test_fetch_check.py, 61 to plain `mkdtemp()` end-to-end cases.  A lane session runs these tests in its own clone on
the box and leaves them behind.

So `oft/tests/__init__.py` calls `own_tmpdir()`, which every runner of these tests imports before a test module:
`python3 -B -m unittest discover -s oft/tests -t .` (oft/README.md), `python -m oft.tests.parallel` (the tests
job of .github/workflows/pr.yml, which runs it over oft/tests) and pytest alike.  A checker, a
container stand-in or a git a test starts inherits that TMPDIR and leaves its files inside it, and the whole subtree
goes when the process does.  A conftest.py would hold only the pytest runs, and the runner this repository's own CI
uses is unittest.

The same thing, for the tests of dev/stream/, is dev/stream/conftest.py.  The two cannot share a file: a deploy of
the stream tools copies dev/stream/ alone, and a check job copies tools/ alone.  Keep them in step.

OSSV_KEEP_TMPDIR, set to a non-empty value, leaves the directory where it is and prints its path, for somebody
looking at what a failing run left behind.
"""
import atexit
import os
import shutil
import signal
import stat
import sys
import tempfile
import threading

# The directory this process made for itself, as "<pid>:<path>", so that a second call in one process -- a test that
# loads this module, or a stream conftest that ran first -- gives back the one directory instead of nesting another
# inside it.  The pid is in the value because a child inherits the variable: its pid differs, so it makes a directory
# of its own under ours and removes that one, never the one its parent is still using.
OWN_TMPDIR = "OSSV_TESTS_TMPDIR"


def make_removable(top):
    """Give this process the right to empty every directory of the tree at top, top itself included.

    A file is unlinked by writing the directory that holds it, not the file, so repairing the directories is enough
    for a read-only file too.  A symbolic link is left alone: what it points at is not ours to change.  os.walk does
    not follow a link below top, but it does walk the target of a top that is itself a link, so such a top is not
    walked at all.
    """
    if os.path.islink(top):
        return

    def repair(path):
        try:
            mode = os.lstat(path).st_mode
        except OSError:
            return
        if stat.S_ISDIR(mode) and stat.S_IMODE(mode) & stat.S_IRWXU != stat.S_IRWXU:
            try:
                os.chmod(path, stat.S_IMODE(mode) | stat.S_IRWXU)
            except OSError:
                pass

    repair(top)
    # topdown, so each directory is repaired before the walk reads it: one it could not have been entered otherwise
    # is entered.
    for parent, dirs, _ in os.walk(top, topdown=True):
        for name in dirs:
            path = os.path.join(parent, name)
            if not os.path.islink(path):
                repair(path)


def remove_tree(top):
    """Remove top and all it holds; give back [(path, error)] for whatever is left, which is [] when it is gone.

    `shutil.rmtree(top, ignore_errors=True)` is not enough, and says nothing when it is not: a directory this
    process cannot write cannot be emptied, so it walks away from that subtree without a word.  A checker's work
    directory holds an opam switch and a dune build, both of which hold read-only directories.  So the permissions
    are repaired first; then every error is collected rather than raised, since raising on the first one would
    leave behind everything the walk had not reached yet, and the caller reports them.
    """
    if not os.path.lexists(top):
        return []
    if os.path.islink(top):
        # the link alone, never walked (make_removable says why): what it points at is not ours
        try:
            os.unlink(top)
        except OSError as error:
            return [(top, error)]
        return []
    make_removable(top)
    left = []
    shutil.rmtree(top, onexc=lambda _function, path, error: left.append((path, error)))
    return left


# At most this many lines about one failed removal: an unreadable tree of thousands would otherwise bury the run's
# own output under its own error report.
REPORT_LIMIT = 20


def remove_own_tmpdir(top):
    """Remove this run's TMPDIR, and say on stderr what was left behind rather than pass silently."""
    left = remove_tree(top)
    for path, error in left[:REPORT_LIMIT]:
        print("oft.tests: this run's TMPDIR %s keeps %s: %s" % (top, path, error), file=sys.stderr)
    if len(left) > REPORT_LIMIT:
        print("oft.tests: and %d more under %s" % (len(left) - REPORT_LIMIT, top), file=sys.stderr)


def keep_nothing_behind(top):
    """Remove top when this process ends, by exit or by SIGTERM.

    atexit covers a normal end and an exception.  It does not cover SIGTERM, which is how `timeout -s TERM`, a
    cancelled lane job and the OOM killer end a run, so that signal is caught and the process then dies of it,
    leaving a caller the status it sent.  SIGKILL cannot be caught.  Nor does the handler stop a subprocess still
    running, a checker or a container stand-in a case started: it outlives the run, and what it writes after the
    removal stays, or is still being written while the removal runs.  On dev/stream/conftest.py's copy, a SIGTERM
    to pytest at a random moment of a case whose driver was running left part of the TMPDIR in 2 of 20 runs (a
    review of round 4 of pull request 3675).  SIGINT needs nothing: it raises KeyboardInterrupt and the
    interpreter exits through atexit.

    A forked child inherits both and owns no part of the directory, so each is answered by the pid it was made
    under: in a child, the registration removes nothing, and the handler removes nothing and then dies of the
    signal.  Nor does a forked child keep the handler (hand_back_in_a_child): while it is still the one installed,
    the child gets back what was in place before it, SIG_DFL, and the kernel ends the child at the signal.  An
    inherited Python-level handler runs only once the child's main thread is back in Python, so a SIGTERM its
    C-level half took just before a blocking call waited out that call: a forked worker waiting in `os.system`, or
    one the signal reached just before `time.sleep` entered the kernel, outlived its SIGTERM (round 5 of pull
    request 3675).

    The parent's handler is never swapped out around a fork.  Until the review of pull request 3675 it was, by fork
    hooks that took it down and put it back, and that swap left the wrong handler in the parent twice over: another
    module's fork callback that installed a handler had it replaced, and two threads forking at once left the parent
    at SIG_DFL.  The child's handler is changed in the child alone, which has one thread and a handler table of its
    own, so neither comes back.

    What a fork does need is SIGTERM blocked across it, in the thread that forks (block_sigterm_across_forks).
    `os.fork()` clears the interpreter's pending-signal flags in the child (`_PySignal_AfterFork`), so a SIGTERM the
    inherited handler caught in that window is dropped instead of killing the child -- and `terminate()` on a
    process that has only just started is exactly that window.  Measured on sami-devbox, a fork and an immediate
    `terminate()`, 200 times each: with the handler inherited **about half the children outlived their SIGTERM**
    (91 of 200 in one run, 106 of 200 in another); with SIG_DFL across the fork, and with no handler at all, none
    did.  `lint.forked_map` stops its pool's workers that way, and a pool that cannot stop a worker is a hung run --
    a worse failure than the one this exists to fix.  A blocked SIGTERM waits in the kernel and arrives once the
    mask is put back, after that clearing, in the child as in the parent; so neither loses it, and the parent's
    handler is not touched.  Measured again on 2026-11-24, in an agent box, with a pid-checked handler, 200 times
    each: with nothing blocked 113 children outlived their SIGTERM, and with SIGTERM blocked across the fork none
    did.
    """
    owner = os.getpid()

    def remove_if_ours():
        if os.getpid() == owner:
            remove_own_tmpdir(top)

    atexit.register(remove_if_ours)

    def on_sigterm(signum, frame):
        remove_if_ours()
        signal.signal(signum, signal.SIG_DFL)
        os.kill(os.getpid(), signum)

    on_sigterm.in_a_fork_child = signal.SIG_DFL     # what was in place before it, which a forked child gets back
    try:
        if signal.getsignal(signal.SIGTERM) is not signal.SIG_DFL:
            return              # somebody else's handler; atexit still holds the normal end
        signal.signal(signal.SIGTERM, on_sigterm)
    except ValueError:          # not the main thread
        return
    hand_back_in_a_child(on_sigterm)    # first: in a child it runs before the mask hook puts the mask back
    block_sigterm_across_forks()


def hand_back_in_a_child(handler):
    """In a forked child, put back the SIGTERM handler that was in place before HANDLER, `handler.in_a_fork_child`,
    while HANDLER is still the one installed (keep_nothing_behind says why a child must not keep it).  A handler
    another module installed over it, after it or in its own fork callback, is left where it is.

    `after_in_child` callbacks run in the order they were registered, and this one is registered before
    block_sigterm_across_forks, so it runs while the child still has SIGTERM blocked: a SIGTERM sent during the
    fork waits, and meets the handler put back.  The child has one thread, the one that forked, and a handler table
    of its own, so nothing here touches the parent's handler, and a fork in another thread of the parent can
    neither see the change nor undo it."""
    def put_back():
        if signal.getsignal(signal.SIGTERM) is handler:
            signal.signal(signal.SIGTERM, handler.in_a_fork_child)

    os.register_at_fork(after_in_child=put_back)


def block_sigterm_across_forks():
    """Block SIGTERM in the thread that forks, for the length of each fork, and give that thread its own mask back
    after it, in the parent and in the child (keep_nothing_behind says why).  The mask is the forking thread's alone
    and is kept per thread, so a fork in another thread at the same time, or another module's fork callback, neither
    sees it nor changes it.

    Each thread keeps a stack of saved masks: each `before` pushes the mask it found, and each `after` pops that
    entry and puts it back.  A fork made inside a fork callback -- another module's `before`, say -- runs its own
    `before` and `after` between the outer fork's, so its entry goes on top of the outer one and comes off first.
    With one saved mask per thread, that inner `before` overwrote the outer one's with a mask that already blocked
    SIGTERM, and its `after` then took it away: the outer fork left SIGTERM blocked for good, in the parent and in
    the child, and a SIGTERM then neither ended the run nor removed its directory (the Sol review of round 4 of pull
    request 3675).  An `after` with nothing on the stack -- a callback registered while a fork was being made --
    does nothing."""
    masks = threading.local()

    def before():
        saved = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM})
        masks.__dict__.setdefault("saved", []).append(saved)

    def after():
        saved = masks.__dict__.get("saved")
        if saved:
            signal.pthread_sigmask(signal.SIG_SETMASK, saved.pop())

    os.register_at_fork(before=before, after_in_parent=after, after_in_child=after)


def own_tmpdir(environ=None):
    """Make a scratch directory under environ's TMPDIR, point TMPDIR at it, and give back its path.

    Called again in the same process, it gives back the directory that process already made.  `tempfile.tempdir` is
    set as well, because `tempfile.gettempdir()` caches the first value it reads and would otherwise hand later
    callers in this process the old one.
    """
    live = environ is None
    environ = os.environ if live else environ
    if live:
        mine = (environ.get(OWN_TMPDIR) or "").split(":", 1)
        if len(mine) == 2 and mine[0] == str(os.getpid()) and os.path.isdir(mine[1]):
            environ["TMPDIR"] = mine[1]
            tempfile.tempdir = mine[1]
            return mine[1]
    # The directory is made under the ambient TMPDIR, not under /tmp, so scratch stays on the filesystem the box
    # chose for it, which is the one with the room for it.  A TMPDIR naming a directory that is not there -- one a
    # reboot or a sweep took away -- is no reason to run nothing: the run goes where tempfile would have put it
    # without the variable, and says so.
    named = environ.get("TMPDIR")
    parent = named if named and os.path.isdir(named) else tempfile.gettempdir()
    if named and parent != named:
        print("oft.tests: TMPDIR names %s, which is not a directory; this run's scratch goes under %s"
              % (named, parent), file=sys.stderr)
    work = tempfile.mkdtemp(prefix="oft-tests-run-", dir=parent)
    environ["TMPDIR"] = work
    if live:
        environ[OWN_TMPDIR] = "%d:%s" % (os.getpid(), work)
        tempfile.tempdir = work
        if environ.get("OSSV_KEEP_TMPDIR"):
            print("oft.tests: OSSV_KEEP_TMPDIR is set; this run's TMPDIR %s is left behind" % work)
        else:
            keep_nothing_behind(work)
    return work
