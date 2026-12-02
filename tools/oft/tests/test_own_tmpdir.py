"""oft/tests/tmpdir.py: a run of these tests leaves no scratch behind (INFRA-1547).

`oft check` keeps its work directory on purpose and prints `work files in ...`, so a test that reaches the checker
adds an `oft-check-*` directory to whatever TMPDIR it inherited; 2,828 of them had piled up in one shared box's
temporary directory by 2026-11-07, 1,049 of them traceable to the trees these tests make.  Importing `oft.tests`
gives the process a TMPDIR of its own and removes it when the process ends.  These cases hold both ends: the
directory is made where it should be, and a child process that leaves work files in its TMPDIR -- read-only ones
too, and when it is killed with SIGTERM -- leaves nothing in the caller's.
"""
import os
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock

import oft.tests
from oft.tests import tmpdir

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.dirname(os.path.dirname(HERE))          # tools/oft/tests -> tools

# A child that imports oft.tests the way a test runner does, then keeps a work directory in its TMPDIR as
# `oft check` keeps one.  It prints the run's TMPDIR and that work directory, so a case can say where they went.
#
#   read-only    leave behind a directory this process may not write, holding a file it may not write, as a built
#                switch and a dune build do.  `shutil.rmtree(..., ignore_errors=True)` leaves both where they are.
#   fork         fork children and stop them with SIGTERM, as `lint.forked_map`'s pool stops its workers, then
#                write in the TMPDIR again: a stopped child must not have taken it away, and must have died.
#   atexit-fork  fork a child that ends normally, so that the atexit registration it inherited runs in it.
#   sleep        stay alive after printing, for a case that sends a signal.
#   later-handler-fork  put in a SIGTERM handler after this package's, one that touches LATER_MARK and dies of the
#                signal, then fork a child that exits and reap it: a SIGTERM must still run the later handler.
#   foreign-callback  before the package loads, register another module's fork callback that puts in that
#                LATER_MARK handler in the parent after a fork; then fork a child that exits and reap it.
#   threaded-forks  before the package loads, register a fork callback that, in the main thread's fork only, waits
#                while a worker thread forks and reaps a child; then make those two forks.
#   mask-kept    block SIGTERM in the main thread before the package loads, then fork a child that exits: each of
#                the two writes to MASK_LOG whether SIGTERM is still blocked after the fork.
#   nested-fork  before the package loads, register a fork callback that, once armed, makes and reaps a fork of its
#                own in its `before`; then arm it and fork a child that exits: each of the two writes to MASK_LOG
#                whether SIGTERM is still blocked after the fork.
#   worker-in-c  start a fork-context worker that waits in os.system, running a shell that writes its pid to a file
#                and becomes `sleep 60`; once that file is there, terminate() the worker and give it 5 s to die of
#                the SIGTERM, then kill the sleep.  os.system's wait does not go back to Python on a signal.
#   child-callback  before the package loads, register a fork callback of another module that puts in the
#                LATER_MARK handler in a child; then fork a child that sends itself SIGTERM, and reap it.
LEAVES_WORK = """
import multiprocessing, os, shlex, signal, sys, tempfile, threading, time, warnings
warnings.simplefilter("ignore", DeprecationWarning)   # a fork while another thread runs (threaded-forks)
sys.path.insert(0, sys.argv[1])
def later(signum, frame):
    open(os.environ["LATER_MARK"], "w").close()
    signal.signal(signum, signal.SIG_DFL)
    os.kill(os.getpid(), signum)
def fork_and_reap():
    sys.stdout.flush()
    forked = os.fork()
    if forked == 0:
        os._exit(0)
    os.waitpid(forked, 0)
def blocked():
    return signal.SIGTERM in signal.pthread_sigmask(signal.SIG_BLOCK, set())
if "foreign-callback" in sys.argv[2:]:
    os.register_at_fork(after_in_parent=lambda: signal.signal(signal.SIGTERM, later))
if "threaded-forks" in sys.argv[2:]:
    go, done, main = threading.Event(), threading.Event(), threading.get_ident()
    def pause():
        if threading.get_ident() == main:
            go.set()
            if not done.wait(30):
                os._exit(97)   # the worker never forked while this fork waited: the case would test nothing
    os.register_at_fork(before=pause)   # before the package's: `before` callbacks run last-registered first
if "mask-kept" in sys.argv[2:]:
    signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM})
if "nested-fork" in sys.argv[2:]:
    armed = []
    def fork_inside():
        if armed:
            armed.clear()   # one fork inside the next fork, and none inside that one
            fork_and_reap()
    os.register_at_fork(before=fork_inside)   # before the package's: so it runs after it, with SIGTERM blocked
if "child-callback" in sys.argv[2:]:
    os.register_at_fork(after_in_child=lambda: signal.signal(signal.SIGTERM, later))   # before the package's
import oft.tests
work = tempfile.mkdtemp(prefix="oft-check-")       # as oft/check.py does, and never removes
open(os.path.join(work, "dune.log"), "w").close()
if "read-only" in sys.argv[2:]:
    built = os.path.join(work, "view", "_build")
    os.makedirs(built)
    with open(os.path.join(built, "log"), "w") as f:
        f.write("built\\n")
    os.chmod(os.path.join(built, "log"), 0o444)
    os.chmod(built, 0o555)
    os.chmod(os.path.dirname(built), 0o555)
if "fork" in sys.argv[2:]:
    assert "fork" in multiprocessing.get_all_start_methods(), "no fork on this platform"
    ctx = multiprocessing.get_context("fork")
    outlived = []
    for _ in range(20):      # 20, because an inherited handler loses the signal about half the time, not always
        stopped = ctx.Process(target=time.sleep, args=(300,))
        stopped.start()
        stopped.terminate()                        # SIGTERM, as lint.forked_map's pool stops a worker
        # 5 s, not 60: SIG_DFL is the kernel's to deliver and needs no scheduling, so a child still alive after
        # it is the defect.  Twenty slow joins would outlast the caller's own timeout, and the case would fail
        # as that timeout rather than by saying what it found.
        stopped.join(5)
        if stopped.is_alive():                     # never leave one running: this process's exit joins it forever
            stopped.kill()
            stopped.join(5)
            outlived.append(stopped.pid)
    os.mkdir(os.path.join(oft.tests.TMPDIR, "after-the-fork"))   # ENOENT if a stopped child removed it
    assert not outlived, "forked children outlived the SIGTERM that stopped them: %s" % outlived
if "atexit-fork" in sys.argv[2:]:
    sys.stdout.flush()                             # nothing buffered for the child to print a second time
    forked = os.fork()
    if forked == 0:
        sys.exit(0)                                # a normal end, so the inherited atexit registration runs
    assert os.waitpid(forked, 0)[1] == 0
    os.mkdir(os.path.join(oft.tests.TMPDIR, "after-the-atexit-fork"))   # ENOENT if that child removed it
if "later-handler-fork" in sys.argv[2:]:
    signal.signal(signal.SIGTERM, later)
    fork_and_reap()
if "foreign-callback" in sys.argv[2:]:
    fork_and_reap()
if "threaded-forks" in sys.argv[2:]:
    def worker():
        go.wait(30)
        fork_and_reap()
        done.set()
    thread = threading.Thread(target=worker)
    thread.start()
    fork_and_reap()
    thread.join()
if "nested-fork" in sys.argv[2:]:
    armed.append(True)
if "mask-kept" in sys.argv[2:] or "nested-fork" in sys.argv[2:]:
    sys.stdout.flush()
    forked = os.fork()
    if forked == 0:
        with open(os.environ["MASK_LOG"], "a") as f:
            f.write("child %s\\n" % blocked())
        os._exit(0)
    os.waitpid(forked, 0)
    with open(os.environ["MASK_LOG"], "a") as f:
        f.write("parent %s\\n" % blocked())
if "worker-in-c" in sys.argv[2:]:
    pidfile = os.path.join(oft.tests.TMPDIR, "sleep.pid")
    shell = "echo $$ > {0}.part && mv {0}.part {0} && exec sleep 60".format(shlex.quote(pidfile))
    worker = multiprocessing.get_context("fork").Process(target=os.system, args=(shell,))
    worker.start()
    deadline = time.time() + 60
    while not os.path.exists(pidfile) and time.time() < deadline:
        time.sleep(0.05)
    worker.terminate()                             # SIGTERM, with the worker waiting inside os.system
    worker.join(5)
    alive = worker.is_alive()
    if alive:
        worker.kill()
        worker.join(5)
    # the shell's sleep, which outlives the worker either way.  A pid whose command is no longer that sleep is one
    # the kernel gave to somebody else.
    with open(pidfile) as f:
        sleeping = int(f.read())
    try:
        with open("/proc/%d/cmdline" % sleeping, "rb") as f:
            if f.read().split(b"\\0")[0].endswith(b"sleep"):
                os.kill(sleeping, signal.SIGKILL)
    except OSError:
        pass
    assert not alive and worker.exitcode == -signal.SIGTERM, (
        "the worker waiting in os.system outlived its SIGTERM: %s" % ("alive 5 s on" if alive else worker.exitcode))
if "child-callback" in sys.argv[2:]:
    sys.stdout.flush()
    forked = os.fork()
    if forked == 0:
        os.kill(os.getpid(), signal.SIGTERM)
        time.sleep(5)
        os._exit(0)
    status = os.waitpid(forked, 0)[1]
    assert os.WIFSIGNALED(status) and os.WTERMSIG(status) == signal.SIGTERM, "the child ended with %d" % status
print(oft.tests.TMPDIR)
print(work)
sys.stdout.flush()
if "sleep" in sys.argv[2:]:
    time.sleep(300)
"""


class OwnTmpdir(unittest.TestCase):
    def setUp(self):
        self.outer = tempfile.mkdtemp(prefix="oft-tests-case-")
        self.addCleanup(tmpdir.remove_tree, self.outer)
        self.given = os.path.join(self.outer, "tmpdir")
        os.mkdir(self.given)
        self.script = os.path.join(self.outer, "leaves_work.py")
        with open(self.script, "w", encoding="utf-8") as f:
            f.write(LEAVES_WORK)

    def start(self, *flags, **variables):
        """The child, started with self.given as its TMPDIR, its stdout a pipe."""
        env = dict(os.environ, TMPDIR=self.given, PYTHONPATH=os.pathsep.join([TOOLS, os.environ.get("PYTHONPATH", "")]),
                   **variables)
        return subprocess.Popen([sys.executable, self.script, TOOLS, *flags], env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)

    def leaves_work(self, *flags, **variables):
        """Run the child to its end: (the run's TMPDIR, the work directory it kept, its whole output)."""
        child = self.start(*flags, **variables)
        out, err = child.communicate(timeout=300)
        self.assertEqual(child.returncode, 0, out + err)
        run, work = out.strip().splitlines()[-2:]
        self.assertEqual(os.path.dirname(run), self.given, run)
        self.assertEqual(os.path.dirname(work), run, work)
        return run, work, out + err

    def test_a_directory_is_made_under_the_tmpdir_it_is_given(self):
        environ = {"TMPDIR": self.given}
        work = tmpdir.own_tmpdir(environ)
        self.assertEqual(environ["TMPDIR"], work)
        self.assertTrue(os.path.isdir(work))
        self.assertEqual(os.path.dirname(work), self.given)
        self.assertTrue(os.path.basename(work).startswith("oft-tests-run-"))

    def test_a_tmpdir_that_is_not_there_is_fallen_back_from(self):
        """A TMPDIR a reboot or a sweep took away must not be the end of a run."""
        gone = os.path.join(self.outer, "taken-away")
        environ = {"TMPDIR": gone}
        work = tmpdir.own_tmpdir(environ)
        self.assertTrue(os.path.isdir(work))
        self.assertNotEqual(os.path.dirname(work), gone)
        os.rmdir(work)

    def test_importing_the_package_points_tmpdir_at_a_directory_of_its_own(self):
        self.assertEqual(os.environ["TMPDIR"], oft.tests.TMPDIR)
        self.assertEqual(tempfile.gettempdir(), oft.tests.TMPDIR)
        self.assertTrue(os.path.isdir(oft.tests.TMPDIR))

    def test_a_second_call_in_one_process_makes_no_second_directory(self):
        """One process, one scratch directory: nesting one per call would grow every path a later case makes."""
        self.assertEqual(tmpdir.own_tmpdir(), oft.tests.TMPDIR)
        self.assertEqual([n for n in os.listdir(oft.tests.TMPDIR) if n.startswith("oft-tests-run-")], [])

    def test_a_run_leaves_nothing_in_the_tmpdir_it_was_given(self):
        run, work, out = self.leaves_work()
        self.assertFalse(os.path.exists(work), out)
        self.assertEqual(os.listdir(self.given), [], out)

    def test_a_run_that_leaves_a_read_only_tree_leaves_nothing_in_the_tmpdir_it_was_given(self):
        """`shutil.rmtree(..., ignore_errors=True)` abandons a 0o555 directory and says nothing; this does not."""
        run, work, out = self.leaves_work("read-only")
        self.assertFalse(os.path.exists(work), out)
        self.assertEqual(os.listdir(self.given), [], out)
        self.assertNotIn("could not be removed", out)

    def test_a_forked_child_stopped_with_sigterm_does_not_take_the_tmpdir_with_it(self):
        """A forked child owns no part of the directory, and it still dies of the signal that stopped it.

        `lint.forked_map` stops its pool's workers with SIGTERM, and test_lint.py's Memory cases do exactly that.
        Two things went wrong there and both are held here: a stopped worker that runs the inherited cleanup
        removes the TMPDIR its parent is still working in, and a worker that inherits the SIGTERM handler at all
        survives the signal about half the time, because `os.fork()` clears the interpreter's pending-signal flags
        in the child and a signal that lands in that window is dropped.
        """
        run, work, out = self.leaves_work("fork")
        self.assertFalse(os.path.exists(work), out)
        self.assertEqual(os.listdir(self.given), [], out)

    def test_a_forked_child_that_ends_normally_does_not_take_the_tmpdir_with_it(self):
        """The other half of the guard: a plain `os.fork()` child runs the atexit registration it inherited.

        `multiprocessing` ends its children with `os._exit`, which skips atexit, so only the signal path is
        exercised by the case above.  A child of a bare fork that returns normally does run it, and the pid it was
        registered under is what stops it removing its parent's directory.
        """
        run, work, out = self.leaves_work("atexit-fork")
        self.assertFalse(os.path.exists(work), out)
        self.assertEqual(os.listdir(self.given), [], out)

    def test_sigterm_removes_the_run_s_tmpdir(self):
        """SIGTERM is how `timeout -s TERM`, a cancelled job and the OOM killer end a run; atexit does not see it."""
        child = self.start("sleep")
        try:
            run = child.stdout.readline().strip()
            work = child.stdout.readline().strip()
            self.assertEqual(os.path.dirname(run), self.given, run)
            child.send_signal(signal.SIGTERM)
            self.assertEqual(child.wait(timeout=300), -signal.SIGTERM)
        finally:
            child.kill()
            child.communicate()
        self.assertFalse(os.path.exists(work))
        self.assertEqual(os.listdir(self.given), [])

    def test_a_handler_installed_later_keeps_sigterm_across_a_fork(self):
        """The fork hooks gave the parent this package's handler back after every fork, so a handler installed after
        it lost SIGTERM at the first fork (the review of pull request 3675, on the same hooks in
        dev/stream/bin/test_ossv_n6.py)."""
        mark = os.path.join(self.outer, "later-mark")
        child = self.start("later-handler-fork", "sleep", LATER_MARK=mark)
        try:
            run = child.stdout.readline().strip()
            child.stdout.readline()
            self.assertEqual(os.path.dirname(run), self.given, run)
            child.send_signal(signal.SIGTERM)
            self.assertEqual(child.wait(timeout=300), -signal.SIGTERM)
        finally:
            child.kill()
            child.communicate()
        self.assertTrue(os.path.exists(mark), "the later handler did not run")
        self.assertTrue(os.path.isdir(run), "this package's handler ran instead of the later one")

    def sigterm_after(self, *flags, **variables):
        """Start the child with FLAGS and `sleep`, send it SIGTERM once it has printed, and give back its run."""
        child = self.start(*flags, "sleep", **variables)
        try:
            run = child.stdout.readline().strip()
            child.stdout.readline()
            self.assertEqual(os.path.dirname(run), self.given, run)
            child.send_signal(signal.SIGTERM)
            self.assertEqual(child.wait(timeout=300), -signal.SIGTERM)
        finally:
            child.kill()
            child.communicate()
        return run

    def test_a_handler_another_fork_callback_installs_is_kept(self):
        """A parent-side fork callback of another module, registered before this package's hooks, put in its handler
        after a fork, and this package's hook then put its own back over it (the Sol review of round 3 of pull
        request 3675)."""
        mark = os.path.join(self.outer, "later-mark")
        self.sigterm_after("foreign-callback", LATER_MARK=mark)
        self.assertTrue(os.path.exists(mark), "the callback's handler did not run")

    def test_two_threads_forking_at_once_leave_the_handler_in_place(self):
        """With the main thread's fork paused after this package's hook took the handler down, a worker thread's fork
        overwrote the hook's one shared flag, so the parent stayed at SIG_DFL and a SIGTERM then left the run's TMPDIR
        (the Sol review of round 3 of pull request 3675)."""
        run = self.sigterm_after("threaded-forks")
        self.assertFalse(os.path.exists(run), "the SIGTERM after the two forks left the run's TMPDIR")
        self.assertEqual(os.listdir(self.given), [])

    def test_a_fork_gives_each_thread_back_the_mask_it_had(self):
        """block_sigterm_across_forks puts back the mask the forking thread had, so a SIGTERM that thread had blocked
        stays blocked after the fork, in the parent and in the child."""
        log = os.path.join(self.outer, "mask.log")
        self.leaves_work("mask-kept", MASK_LOG=log)
        with open(log, encoding="utf-8") as f:
            self.assertEqual(f.read(), "child True\nparent True\n")

    def test_a_fork_made_inside_another_fork_s_callback_leaves_sigterm_unblocked(self):
        """Another module's `before` callback, registered before this package's hooks, made a fork of its own inside
        the outer fork.  That fork's pair of hooks overwrote the one saved mask with the blocked one and took it away,
        so the outer fork left SIGTERM blocked in the parent and in the child, and a SIGTERM then neither ended the run
        nor removed its TMPDIR (the Sol review of round 4 of pull request 3675)."""
        log = os.path.join(self.outer, "mask.log")
        child = self.start("nested-fork", "sleep", MASK_LOG=log)
        try:
            run = child.stdout.readline().strip()
            child.stdout.readline()
            self.assertEqual(os.path.dirname(run), self.given, run)
            # first, since a SIGTERM still blocked would wait out the timeout below and say nothing of why
            with open(log, encoding="utf-8") as f:
                self.assertEqual(f.read(), "child False\nparent False\n")
            child.send_signal(signal.SIGTERM)
            self.assertEqual(child.wait(timeout=300), -signal.SIGTERM)
        finally:
            child.kill()
            child.communicate()
        self.assertFalse(os.path.exists(run), "the SIGTERM after the forks left the run's TMPDIR")
        self.assertEqual(os.listdir(self.given), [])

    def test_a_forked_child_waiting_outside_python_dies_of_its_sigterm_at_once(self):
        """A forked child kept this package's handler, and a Python-level handler runs only once the child's main
        thread is back in Python: a worker waiting in os.system outlived its SIGTERM for as long as the command ran,
        and so did one the signal reached just before time.sleep entered the kernel -- the 20-child fork case above
        failed that way 1 run in 12 under load (round 5 of pull request 3675).  The child now gets back the handler
        that was in place before this package's, SIG_DFL, and the kernel ends it."""
        run, work, out = self.leaves_work("worker-in-c")
        self.assertEqual(os.listdir(self.given), [], out)

    def test_a_handler_another_fork_callback_installs_in_a_child_is_kept(self):
        """The child gets the earlier handler back only while this package's is still the one installed: a handler
        another module's fork callback put in the child first stays, and runs at the child's SIGTERM."""
        mark = os.path.join(self.outer, "later-mark")
        self.leaves_work("child-callback", LATER_MARK=mark)
        self.assertTrue(os.path.exists(mark), "the callback's handler did not run in the child")

    def test_a_fork_whose_before_the_hook_did_not_see_raises_nothing(self):
        """A fork callback can run without its `before`: one registered while a fork was being made.  The hook then has
        no mask saved for the thread, and leaves the mask as it is."""
        with mock.patch.object(os, "register_at_fork") as register:
            tmpdir.block_sigterm_across_forks()
        hooks = register.call_args.kwargs
        mask = signal.pthread_sigmask(signal.SIG_BLOCK, set())
        errors = []

        def in_a_thread():
            try:
                hooks["after_in_parent"]()
                hooks["after_in_child"]()
            except Exception as error:  # noqa: BLE001 -- the case is that nothing is raised
                errors.append(error)

        thread = threading.Thread(target=in_a_thread)
        thread.start()
        thread.join()
        hooks["after_in_parent"]()
        self.assertEqual(errors, [])
        self.assertEqual(signal.pthread_sigmask(signal.SIG_BLOCK, set()), mask)
        # and a `before` it did see is answered once, with the mask the thread had
        hooks["before"]()
        hooks["after_in_parent"]()
        hooks["after_in_parent"]()
        self.assertEqual(signal.pthread_sigmask(signal.SIG_BLOCK, set()), mask)

    def test_the_kept_tmpdir_is_left_behind_and_named(self):
        """OSSV_KEEP_TMPDIR is the way to look at what a failing run left: the directory stays, and its path is said."""
        run, work, out = self.leaves_work(OSSV_KEEP_TMPDIR="1")
        self.assertEqual(os.listdir(self.given), [os.path.basename(run)])
        self.assertIn(run, out)
        self.assertTrue(os.path.isfile(os.path.join(work, "dune.log")))

    @unittest.skipIf(os.geteuid() == 0, "root removes an entry whatever its directory's mode forbids")
    def test_what_could_not_be_removed_is_reported(self):
        """The one entry that cannot go is named, and it does not save the entries beside it.

        `make_removable` is stood down for this case.  The only directory it cannot repair is one this process does
        not own, and a test owns everything it makes; standing it down leaves the shape of the real thing, which is
        the root-owned tree the container stand-in of test_fetch_check.py can leave behind.  Every error has to be
        collected rather than raised for `goes` to go: a remover that raises at `locked/file` never reaches it, and
        never reaches the last `rmdir` of `top` either, which is why the count of what is reported is held here and
        not only its content.
        """
        top = os.path.join(self.outer, "top")
        locked = os.path.join(top, "locked")
        os.makedirs(locked)
        os.makedirs(os.path.join(top, "goes", "under"))
        with open(os.path.join(locked, "file"), "w", encoding="utf-8") as f:
            f.write("x")
        os.chmod(locked, 0o555)
        try:
            with mock.patch.object(tmpdir, "make_removable"):
                left = tmpdir.remove_tree(top)
            self.assertFalse(os.path.exists(os.path.join(top, "goes")))     # what could go, went
            self.assertEqual(os.listdir(top), ["locked"])
            self.assertEqual(sorted(os.path.basename(p) for p, _ in left), ["file", "locked", "top"])
        finally:
            os.chmod(locked, 0o755)

    def test_a_symbolic_link_out_of_the_tree_is_neither_followed_nor_chmoded(self):
        """What a link points at is not ours: it keeps its mode and its files, and only the link goes."""
        outside = os.path.join(self.outer, "outside")
        os.makedirs(os.path.join(outside, "under"))
        with open(os.path.join(outside, "under", "file"), "w", encoding="utf-8") as f:
            f.write("x")
        os.chmod(os.path.join(outside, "under"), 0o500)
        top = os.path.join(self.outer, "top")
        os.mkdir(top)
        os.symlink(outside, os.path.join(top, "link"))
        try:
            self.assertEqual(tmpdir.remove_tree(top), [])
            self.assertFalse(os.path.exists(top))
            self.assertTrue(os.path.isfile(os.path.join(outside, "under", "file")))
            self.assertEqual(stat.S_IMODE(os.stat(os.path.join(outside, "under")).st_mode), 0o500)
        finally:
            os.chmod(os.path.join(outside, "under"), 0o700)

    def outside_with_a_read_only_child(self):
        """A directory outside any tree a case removes, holding a 0o500 child with one file, and a link to it."""
        outside = os.path.join(self.outer, "outside")
        os.makedirs(os.path.join(outside, "under"))
        with open(os.path.join(outside, "under", "file"), "w", encoding="utf-8") as f:
            f.write("x")
        os.chmod(os.path.join(outside, "under"), 0o500)
        self.addCleanup(os.chmod, os.path.join(outside, "under"), 0o700)
        link = os.path.join(self.outer, "link")
        os.symlink(outside, link)
        return outside, link

    def outside_now(self, outside):
        with open(os.path.join(outside, "under", "file"), encoding="utf-8") as f:
            return stat.S_IMODE(os.stat(os.path.join(outside, "under")).st_mode), f.read()

    def test_make_removable_of_a_top_that_is_a_link_walks_nothing(self):
        """os.walk walks the target of a top that is itself a link, so the repair gave the target's directories rwx
        (the review of pull request 3675, on dev/stream/conftest.py's copy).  own_tmpdir always hands remove_tree a
        directory it made itself, so no caller reached this; the guard makes the helper safe for any caller."""
        outside, link = self.outside_with_a_read_only_child()
        tmpdir.make_removable(link)
        self.assertEqual(self.outside_now(outside), (0o500, "x"))

    def test_remove_tree_of_a_top_that_is_a_link_unlinks_the_link_alone(self):
        outside, link = self.outside_with_a_read_only_child()
        self.assertEqual(tmpdir.remove_tree(link), [])
        self.assertFalse(os.path.lexists(link))
        self.assertEqual(self.outside_now(outside), (0o500, "x"))

    def test_remove_tree_of_a_top_that_is_a_dangling_link_removes_the_link(self):
        """A link whose target is gone is still an entry to remove.  os.path.exists follows the link and reads it as
        nothing, so with it remove_tree answered [] and left the link (the CI review of pull request 3675)."""
        link = os.path.join(self.outer, "link")
        os.symlink(os.path.join(self.outer, "gone"), link)
        self.assertEqual(tmpdir.remove_tree(link), [])
        self.assertFalse(os.path.lexists(link))

    @unittest.skipIf(os.geteuid() == 0, "root removes an entry whatever its directory's mode forbids")
    def test_a_top_link_that_cannot_be_unlinked_is_reported_as_left(self):
        """A link at top is the whole of what remove_tree removes there, so an unlink that fails leaves all of it: the
        link is given back with its error, as any entry that could not go is, and the caller reports it."""
        outside = os.path.join(self.outer, "outside")
        os.mkdir(outside)
        holder = os.path.join(self.outer, "holder")
        os.mkdir(holder)
        link = os.path.join(holder, "link")
        os.symlink(outside, link)
        os.chmod(holder, 0o555)
        self.addCleanup(os.chmod, holder, 0o755)
        left = tmpdir.remove_tree(link)
        self.assertEqual([(path, type(error)) for path, error in left], [(link, PermissionError)])
        self.assertTrue(os.path.lexists(link))
        self.assertTrue(os.path.isdir(outside))

    def test_the_directory_is_this_user_s_alone(self):
        """0o700, where the shared temporary directory a box exports is open to every user."""
        work = tmpdir.own_tmpdir({"TMPDIR": self.given})
        self.assertEqual(stat.S_IMODE(os.stat(work).st_mode), 0o700)
