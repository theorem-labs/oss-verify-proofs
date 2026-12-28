#!/usr/bin/env python3
"""Tests of dev/licence/made_from.py, the one generator of every unit's made-from record.

Run: python3 -B -m unittest discover -s dev/licence -t dev/licence -v   (from the top of the checkout)

Every case builds a scratch checkout under tempfile.mkdtemp(), with the repository's layout: dev/licence/made_from.py
copied from the file beside this one (so an edit of it is what runs), tools/oft/rocq.py copied from the repository,
one unit with a unit file of the shape the generator accepts, images/dune, first-added.tsv and the .v files the case
needs; OtherUnit's cases, and some of Measure's and Coupling's, add a second fuzz target beside the unit (OTHER),
whose files the unit's files name, and CopyInOtherUnits' cases add two other units, each with a made-from record and
the files its rows name (OSSV-552's R7).  Winnow's cases build none: they call the generator's fingerprints alone.  The
Fixture cases start from one file with Anthropic's lines, one copied from it with none (`made from`), one with
Anthropic's tag alone (its tag becomes MIT) and two written here, and a record made as each real record was, by one
run with --apply.  No case reads a real unit's record or proofs (the made-from job of pr.yml runs each unit's
--check); one case checks each unit file the checkout holds with --unit-file, and one reads the strip step of
.github/workflows/pr.yml, when the checkout holds it.  Each case that runs the command line holds its exit code to 0,
1, 2, 3, 4 or 5, the codes of the generator's docstring.  Only --check exits 3 (drift): when the record names no path
twice, every row that differs is one a run gives again, and no such row names a path that the record holds in a row a
run does not give again (the cases of Drift and CheckC2).  5 (DEFECT) is a defect of the generator's own code.
"""
import ast
import collections
import contextlib
import glob
import hashlib
import importlib.util
import io
import itertools
import os
import random
import re
import runpy
import shutil
import signal
import stat
import subprocess
import sys
import sysconfig
import tempfile
import textwrap
import threading
import time
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))   # the checkout this file is in: it lives in dev/licence
SCRIPT = os.path.join(HERE, "made_from.py")
EXAMPLE = os.path.join(HERE, "copy-sources-example.tsv")
_spec = importlib.util.spec_from_file_location("licence_made_from", SCRIPT)
mf = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(mf)
mf.load_lexer(REPO)   # for the cases that call licence_comments, own_and_rest and unclosed directly

EXITS = {0, 1, 2, 3, 4, 5, 7}   # the exit codes of the generator's docstring; --check alone exits 3 (drift), 5 and 7
# the line --check prints after the rows that differ when the difference is drift (exit 3), and only then
DRIFT_SAYS = ("made_from.py --check: every row that differs is one a run gives again, for a file that the record "
              "holds in no row of another kind: `made_from.py --record` brings the record up to date")
# seconds a command of a forged generator may take, the two runs of its --check among them (Tree.cli): a run on a test
# tree ends in under 1 s, and the walk that the fault case forges would, without its guard, never end, growing a list
# by some 37 MiB/s a run, so that 10 s holds the two runs of a forged --check to about 750 MiB
FORGED = 10
ANTHROPIC = ["(* Copyright 2026 Anthropic PBC *)", "(* SPDX-License-Identifier: Apache-2.0 OR MIT *)"]
UNIT = ("demo", "fuzz_demo")
HISTORY = "history-named.tsv"
# A `Modified by` comment of several lines, as 86 of Anthropic's sources in curl/fuzz_fnmatch carry
MULTI = ["(* Modified by Theorem Labs, 2026-10: new file, written for this test; it goes on over three lines,",
         "   as such comments do in this repository,",
         "   so the comment ends only here. *)"]
OWN = "(* Modified by Theorem Labs, 2026-10: a line of the file's own, closed on its line. *)"


def code(word, n):
    """n distinctive lines of code, each its own after made_from.py's masks (no digits in them) and of 20 or more
    characters, in which every run of 5 tokens (R1's tokens, across line ends) holds a token with word in it: two texts
    of different words share no run of K tokens, so neither holds a fingerprint of the other."""
    out = []
    for i in range(n):
        x = "%s_%s" % (word, chr(97 + i // 26) + chr(97 + i % 26))
        out.append("Lemma {0} : forall {0}_x {0}_y : nat, {0}_x + {0}_y = {0}_y + {0}_x.".format(x))
    return out


def short(word, n):
    """n lines of code of fewer than 20 characters after the masks, each its own and each with a token that holds
    word: lines that the measure before OSSV-552 left out (its DISTINCT), and that R1's tokens read."""
    return ["  exact %s_%s." % (word, chr(97 + i // 26) + chr(97 + i % 26)) for i in range(n)]


def token(word, i):
    """word's token i, of 17,576: word, `_` and three letters (no digit, which DECIMAL would mask)."""
    return "%s_%s%s%s" % (word, chr(97 + i // 676 % 26), chr(97 + i // 26 % 26), chr(97 + i % 26))


def stream(word, n):
    """n lines of code of one token each, word's tokens 0 to n - 1, which no mask changes: a text whose fingerprints a
    case counts token by token."""
    return [token(word, i) for i in range(n)]


OTHER = ("other", "fuzz_other")   # a second fuzz target beside the unit, whose files the unit's files name (R4)


def far(rel, new=False):
    """rel under the proofs/ of OTHER, as a note of a file of the unit names it: proofs/<p>/<h>/<rel>, the layout
    before projects/ and the spelling of a row's source column (as of every path of a `Modified by` line), or, with
    new, projects/<p>/<h>/proofs/<rel>."""
    return ("projects/%s/%s/proofs/%s" if new else "proofs/%s/%s/%s") % (OTHER + (rel,))


def ported(path, after=" at c0ffee123456"):
    """A relocation's note as the files of curl/fuzz_bufq relocated from plugin-hostd/fuzz_reply open with it:
    `Relocated from <path>`, then after (by default the commit the path was read at), then how."""
    return "(* Relocated from %s%s by port_core onto demo/fuzz_demo (asan). *)" % (path, after)


# The names that R1's measure adds to the generator (OSSV-552's plan, PD1 to PD5), none of which made_from.py before
# OSSV-552 has: {name: what it is}.  A case reads each with NewNames.new, in the case itself and never at import or in
# setUp, so that this module imports with that generator (check c1's negative control runs a case of Measure against
# it) and a case that needs a name it lacks fails on an assertion that names the name.
NEW = {"K": "R1's k: the tokens of each run that is hashed",
       "W": "R1's window: the hashes in a row of which the smallest is kept",
       "CUTOFF": "R1's base cutoff: a hash held by more of the unit's files is base",
       "HELD_F": "the non-base fingerprints of a file that a source holds that make a block",
       "MIN_F": "the fewest non-base fingerprints of a file that its best source holds",
       "RUN_F": "the distinct hashes of a file's non-base fingerprints, held in a row by a source, that make a run",
       "tokens": "R1's tokens of the masked lines of code",
       "kgram_hash": "R1's hash of a run of K tokens",
       "fingerprints": "R1's winnowed fingerprints of a list of tokens",
       "base": "the hashes held by more than CUTOFF of the unit's files",
       "prints": "the fingerprints of a file's lines of code"}


class NewNames:
    """A case that reads a name of NEW: new(name) is made_from.py's name (of None) or of's (of an instance of its Unit),
    after an assertion that it is there."""

    def new(self, name, of=None):
        owner = mf if of is None else of
        self.assertTrue(hasattr(owner, name), "made_from.py has no %s%s (%s; OSSV-552's R1, winnowed fingerprints)"
                        % ("" if of is None else "Unit.", name, NEW[name]))
        return getattr(owner, name)


def docstring(unit):
    return ('"""made_from.py of %s/%s: this unit\'s data for the rule of dev/licence/made_from.py, which decides '
            "which\nof the unit's proof files were made from a file that carries Anthropic's licence lines and the "
            'lines each takes."""\n' % unit)


def unit_file_text(unit=UNIT, donors=(), history=HISTORY):
    """A unit file of the shape the generator accepts."""
    return ("#!/usr/bin/env python3\n" + docstring(unit) + "# the fuzz targets this unit's history copied from\n"
            + "DONORS = %r\n" % (tuple(donors),) + "HISTORY = %r\n\n" % history + mf.FIXED_BLOCK)


def first_lines_only(text):
    """The licence lines as fuzz_bufq's earlier copy took them, one line at a time, whatever a line's comment does:
    what left twenty files of curl/fuzz_bufq with an unclosed comment."""
    lines, j = text.split("\n"), 0
    while j < min(len(lines), mf.HEADER_LINES) and mf.LICENCE.match(lines[j]):
        j += 1
    return lines[:j], "\n".join(lines[j:])


@contextlib.contextmanager
def sigterm_interrupts():
    """While the block runs, a SIGTERM of this process raises KeyboardInterrupt in it, so that the clauses around it
    run (Tree.cli's kill of its command's group) and unittest then stops (a SystemExit it would record as an error,
    and go on); when the block ends, however it ends, the handler before it is back.  Only the main thread can set a
    handler (signal.signal raises in another), so in another thread the block runs with none."""
    if threading.current_thread() is not threading.main_thread():
        yield
        return

    def interrupt(_signum, _frame):
        raise KeyboardInterrupt("SIGTERM")

    before = signal.signal(signal.SIGTERM, interrupt)
    try:
        yield
    finally:
        signal.signal(signal.SIGTERM, before)


class Tree(unittest.TestCase):
    """A scratch checkout: dev/licence/made_from.py (the file under test), tools/oft/rocq.py, and one unit."""
    unit, donors, history = UNIT, (), HISTORY

    def setUp(self):
        self.top = tempfile.mkdtemp(prefix="made_from-test-")
        self.addCleanup(shutil.rmtree, self.top)
        for rel, src in (("dev/licence/made_from.py", SCRIPT),) + tuple((r, os.path.join(REPO, r)) for r in mf.READS):
            os.makedirs(os.path.join(self.top, os.path.dirname(rel)), exist_ok=True)
            shutil.copy(src, os.path.join(self.top, rel))
        self.root = "projects/%s/%s/proofs" % self.unit
        self.licence = self.root + "/provenance/evidence/licence"
        self.unit_file = os.path.join(self.top, self.licence, "made_from.py")
        self.layout = mf.Layout(self.unit_file, self.donors, self.history)
        self.put(self.layout.images_dune, "(rule (targets Img.v) (action (run true)))\n")
        self.put_unit_file(unit_file_text(self.unit, self.donors, self.history))
        if self.history:
            self.put(self.layout.history, "path\tsource\n")
        self.record = os.path.join(self.top, self.layout.record)

    def put(self, rel, text):
        path = os.path.join(self.top, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8", newline="") as f:
            f.write(text)

    def put_far(self, rel, lines):
        """rel under OTHER's proofs/: lines joined, each ended by a newline, or bytes as they are."""
        path = os.path.join(self.top, far(rel, new=True))
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "wb") as f:
            f.write(lines if isinstance(lines, bytes) else ("\n".join(lines) + "\n").encode("utf-8"))

    def put_unit_file(self, text):
        self.put(os.path.relpath(self.unit_file, self.top), text)

    def write(self, rel, lines):
        self.put(os.path.join(self.root, rel), "\n".join(lines) + "\n")

    def read(self, rel):
        with open(os.path.join(self.top, self.root, rel), encoding="utf-8", newline="") as f:
            return f.read()

    def born(self, **times):
        """first-added.tsv: lib/<stem>.v first came at each time."""
        self.put(self.layout.first_added, "path\tfirst_added_commit_time\n" + "".join(
            "lib/%s.v\t%d\n" % (n, t) for n, t in sorted(times.items())))

    def history_args(self):
        return ["--history", os.path.join(self.top, self.layout.history)] if self.history else []

    def cli(self, *args, script=None, cwd=None, env=None, timeout=None):
        """(exit code, stdout + stderr) of the unit file (or script) run with args; the code is one the docstring
        names.  Untimed (timeout None), the command stays in this process's group, so an outer `timeout`, which
        signals its own group, stops it with this process.  Timed, it runs in a session of its own, so that its whole
        process group, the two runs a --check starts among them, can be killed: past timeout seconds (the case fails),
        and when another stop comes while it waits (test_random_units' alarm, or a SIGTERM of this process, which that
        group does not get and which sigterm_interrupts makes a KeyboardInterrupt).  An untimed command that an
        exception stops is killed alone."""
        cmd = [sys.executable, script or self.unit_file] + list(args)
        timed = timeout is not None
        p = subprocess.Popen(cmd, cwd=cwd or self.top, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             text=True, start_new_session=timed)
        try:
            with sigterm_interrupts() if timed else contextlib.nullcontext():
                stdout, stderr = p.communicate(timeout=timeout)
        except BaseException as e:   # the timeout, or another stop (the alarm, a SIGTERM): leave no process running
            if timed:
                # the command's whole group: it is its own session's, so no signal to this process's group reached it
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(p.pid, signal.SIGKILL)
            else:
                # the command alone: its group is this process's own, which a kill of the group would kill as well
                p.kill()
            p.communicate()
            if isinstance(e, subprocess.TimeoutExpired):
                self.fail("%s did not end within %s s: its process group was killed" % (" ".join(cmd), timeout))
            raise
        self.assertIn(p.returncode, EXITS, stdout + stderr)
        return p.returncode, stdout + stderr

    def run_plain(self, *extra, out="out.tsv", env=None, timeout=None):
        """A plain run on the tree, OUT at the top of the scratch checkout."""
        return self.cli("--top", self.top, os.path.join(self.top, out), *(self.history_args() + list(extra)),
                        env=env, timeout=timeout)

    def refresh(self, *extra):
        return self.cli(self.layout.record, "--record", *(self.history_args() + list(extra)))

    def check(self, *extra, timeout=None):
        """(exit code, stdout + stderr) of `made_from.py --check` run from outside the tree, with no --top."""
        return self.cli("--check", *extra, cwd=tempfile.gettempdir(), timeout=timeout)

    def assert_check(self, rc, signed):
        """--check exits rc and prints, for the rows that differ, exactly the `-` and `+` lines of signed, in order;
        with rc 3 it then prints the line of drift, and with no other code that line.  Returns its output."""
        got, out = self.check()
        self.assertEqual(got, rc, out)
        lines = out.split("\n")
        at = [i for i, x in enumerate(lines) if x.startswith(("- ", "+ "))]
        self.assertEqual([lines[i] for i in at], signed, out)
        if signed:
            self.assertIn("is not what this generator gives on this tree; the rows that differ", out)
        if rc == 3:
            self.assertEqual(lines[at[-1] + 1], DRIFT_SAYS, out)   # the rows as for exit 1, then the line of drift
        else:
            self.assertNotIn(DRIFT_SAYS, out)
        return out

    def call(self, *args):
        """main() of the generator under test, in this process (so a case may patch it): (exit code, output)."""
        out = io.StringIO()
        with mock.patch.object(sys, "argv", [self.unit_file] + list(args)), contextlib.redirect_stdout(out), \
                contextlib.redirect_stderr(out):
            try:
                mf.main(self.unit_file)
                status = 0
            except SystemExit as e:
                status = e.code
        rc = 0 if status is None else status if isinstance(status, int) else 1
        self.assertIn(rc, EXITS, out.getvalue())
        return rc, out.getvalue() + (status if isinstance(status, str) else "")

    def apply(self, *extra, out="out.tsv"):
        """A run with --apply in this process: (exit code, output)."""
        return self.call("--top", self.top, os.path.join(self.top, out), "--apply", *(self.history_args()
                                                                                       + list(extra)))

    def rows(self, path=None):
        return [r.split("\t") for r in mf.rows_of(path or self.record)[1:]]

    def decisions(self, path=None):
        return {r[0]: r[6] for r in self.rows(path)}

    def given(self, path, lines_of_code, source, decision, line):
        """The row a plain run on the tree gives path (OUT given.tsv), as one line: the row --check prints for it.  Its
        lines_of_code, source, decision and line are asserted, and its counts (held, held_distinctive, share) are the
        measure's own, which a case of a decision does not pin (OSSV-552 changed them, with the measure)."""
        rc, out = self.run_plain(out="given.tsv")
        self.assertEqual(rc, 0, out)
        row = next((r for r in self.rows(os.path.join(self.top, "given.tsv")) if r[0] == path), None)
        self.assertIsNotNone(row, "a run gives %s no row:\n%s" % (path, out))
        self.assertEqual(row[5:], [source, decision, line], "\t".join(row))
        self.assertEqual(row[3], lines_of_code, "\t".join(row))
        return "\t".join(row)

    def snapshot(self):
        """Every file of the scratch checkout, as bytes, but Python's bytecode cache (__pycache__), which the fixed
        block's import of the generator may write before the generator reads anything."""
        out = {}
        for d, dirs, names in os.walk(self.top):
            dirs[:] = [x for x in dirs if x != "__pycache__"]
            for n in names:
                with open(os.path.join(d, n), "rb") as f:
                    out[os.path.join(d, n)] = f.read()
        return out

    def assert_a_second_apply_changes_nothing(self, *extra):
        """A second --apply (with extra), OUT again.tsv, writes no file but again.tsv, which holds the header alone."""
        before = self.snapshot()
        rc, out = self.apply(*extra, out="again.tsv")
        self.assertEqual(rc, 0, out)
        after = self.snapshot()
        self.assertEqual(after.pop(os.path.join(self.top, "again.tsv")), mf.HEADER.encode() + b"\n")
        self.assertEqual(before, after)


class Fixture(Tree):
    def setUp(self):
        super().setUp()
        self.write("lib/Src.v", ANTHROPIC + code("src", 40))
        self.write("lib/Copy.v", code("src", 40))                     # made from lib/Src.v
        self.write("lib/Tag.v", ANTHROPIC[1:] + code("tag", 10))      # written here: its tag becomes MIT
        self.write("lib/Own.v", code("own", 10))                      # written here
        self.write("lib/Mine.v", code("mine", 10))                    # written here
        self.born(Copy=2, Mine=2, Own=2, Src=1, Tag=2)
        rc, out = self.cli(self.layout.record, "--apply", *self.history_args())
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.decisions(), {"lib/Copy.v": "made from (block)",
                                            "lib/Tag.v": "written here (Apache-2.0 OR MIT tag becomes MIT)",
                                            "lib/Own.v": "written here", "lib/Mine.v": "written here"})

    def edit_record(self, change):
        rows = mf.rows_of(self.record)
        with open(self.record, "w", encoding="utf-8") as f:
            f.write("".join(r + "\n" for r in change(rows)))

    def row(self, path):
        return next(r for r in mf.rows_of(self.record) if r.startswith(path + "\t"))

    def record_with(self, row):
        """The record with row among its rows, in path order, where --record would put it."""
        self.edit_record(lambda rows: rows[:1] + sorted(rows[1:] + [row], key=lambda r: r.split("\t")[0]))

    def record_bytes(self):
        with open(self.record, "rb") as f:
            return f.read()


# OuterTimeout's command: it writes its pid to the file argv[1] names (whole, by a rename), then sleeps
SLEEPER = """import os, sys, time
with open(sys.argv[1] + ".new", "w") as f:
    f.write(str(os.getpid()))
os.rename(sys.argv[1] + ".new", sys.argv[1])
time.sleep(60)
"""
# OuterTimeout's command of two processes, as a --check is three: it starts a child that sleeps, in its own process
# group and with pipes of its own, as generate() starts a --check's runs, writes its pid and the child's, then sleeps
SLEEPER_AND_CHILD = """import os, subprocess, sys, time
child = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"], stdout=subprocess.DEVNULL,
                         stderr=subprocess.DEVNULL)
with open(sys.argv[1] + ".new", "w") as f:
    f.write("%d %d" % (os.getpid(), child.pid))
os.rename(sys.argv[1] + ".new", sys.argv[1])
time.sleep(60)
"""
# OuterTimeout's test run: one Tree case whose cli runs that command (argv: the directory of this file, the pid file,
# the command, and cli's timeout, "" for none)
SLEEPS = """import sys, unittest
sys.path.insert(0, sys.argv[1])
import test_made_from as t


class Sleeps(t.Tree):
    def test_sleeps(self):
        self.cli(sys.argv[2], script=sys.argv[3], timeout=float(sys.argv[4]) if sys.argv[4] else None)


unittest.main(argv=["sleeps"])
"""


def running(pid):
    """Whether the process pid is there and has not ended: a zombie (a process that ended, which its parent, or init,
    has not reaped yet) has ended."""
    try:
        os.kill(pid, 0)
        with open("/proc/%d/stat" % pid) as f:
            return f.read().rpartition(")")[2].split()[0] != "Z"
    except (ProcessLookupError, FileNotFoundError):
        return False


@unittest.skipUnless(os.path.isfile("/proc/self/stat"), "it reads the state of a process in /proc")
class OuterTimeout(unittest.TestCase):
    """A command that Tree.cli starts does not outlive a SIGTERM of the test run's process group, which is how GNU
    timeout stops what it runs (the tests step of pr.yml's made-from job: timeout 900 python3 -B -m unittest ...):
    a test run in a group of its own, as timeout runs it, whose Tree case runs a command that sleeps, untimed and with
    a timeout of 50 s."""

    def test_a_command_does_not_outlive_a_sigterm_of_the_test_runs_group(self):
        for timeout in (None, 50):
            # sigterm_interrupts: a SIGTERM of this test, too, leaves nothing of it running
            with self.subTest(timeout=timeout), sigterm_interrupts():
                self.sigterm_of_the_group(timeout)

    def test_a_command_s_children_do_not_outlive_a_sigterm_of_the_test_runs_group(self):
        # a --check's two runs are children of its process: a kill of the command alone would leave them running
        for timeout in (None, 50):
            with self.subTest(timeout=timeout), sigterm_interrupts():
                self.sigterm_of_the_group(timeout, SLEEPER_AND_CHILD)

    def sigterm_of_the_group(self, timeout, command=SLEEPER):
        scratch = tempfile.mkdtemp(prefix="made_from-sigterm-")
        self.addCleanup(shutil.rmtree, scratch)
        pid_file, sleeper, said = (os.path.join(scratch, n) for n in ("pid", "sleeper.py", "said.txt"))
        with open(sleeper, "w") as f:
            f.write(command)
        # in a session of its own, as GNU timeout runs what it runs in a group of its own; its TMPDIR is scratch, where
        # the checkout of its Tree stays when the SIGTERM stops it before its cleanup
        with open(said, "w") as out:
            child = subprocess.Popen([sys.executable, "-B", "-c", SLEEPS, HERE, pid_file, sleeper,
                                      "" if timeout is None else str(timeout)],
                                     stdout=out, stderr=subprocess.STDOUT, start_new_session=True,
                                     env=dict(os.environ, TMPDIR=scratch))

        def output():
            with open(said, encoding="utf-8", errors="replace") as f:
                return f.read()

        pids, gone = [], False
        try:
            end = time.monotonic() + 10
            while not os.path.exists(pid_file):
                if child.poll() is not None or time.monotonic() > end:
                    self.fail("the test run started no command within 10 s:\n" + output())
                time.sleep(0.02)
            with open(pid_file) as f:
                pids = [int(x) for x in f.read().split()]
            os.killpg(child.pid, signal.SIGTERM)   # what GNU timeout does at its limit
            try:
                child.wait(10)
            except subprocess.TimeoutExpired:
                self.fail("the test run did not end within 10 s of the SIGTERM:\n" + output())
            end = time.monotonic() + 3
            while any(map(running, pids)) and time.monotonic() < end:
                time.sleep(0.02)
            left = [pid for pid in pids if running(pid)]
            if left:
                self.fail("of its command's processes %s, %s outlive a SIGTERM of the test run's group by 3 s; the "
                          "test run said:\n%s" % (pids, left, output()))
            gone = True
        finally:
            if not gone:   # leave nothing running: the test run's group while it runs, and the command by its pid
                if child.poll() is None:
                    with contextlib.suppress(ProcessLookupError):
                        os.killpg(child.pid, signal.SIGKILL)
                    child.wait()
                for pid in pids:
                    if running(pid):
                        os.kill(pid, signal.SIGKILL)


class Mask(unittest.TestCase):
    def test_mask_reads_ossverify_module_paths(self):
        # since the namespace rename, a module path is spelled OSSVerify. as well as OssFuzzTheorems.
        for old, new in (("From OssFuzzTheorems.Proofs.curl.fuzz_bufq.lib.U Require Import Agree.",
                          "From OSSVerify.Proofs.curl.fuzz_bufq.lib.U Require Import Agree."),
                         ("Require Import OssFuzzTheorems.curl.fuzz_bufq.images.Plain.",
                          "Require Import OSSVerify.curl.fuzz_bufq.images.Plain.")):
            with self.subTest(new=new):
                self.assertEqual(mf.masked(new, set()), mf.masked(old, set()))
                self.assertNotIn("OSSVerify", mf.masked(new, set()))

    def test_mask_is_no_wider(self):
        # a module path of two parts (OSSVerify.curl.fuzz_bufq) is not masked: that wider mask is not measured
        self.assertEqual(mf.MODULE.pattern,
                         r"(?:OssFuzzTheorems|OSSVerify)\.(?:Proofs\.\w+\.\w+\.lib(?:\.\w+)*|\w+\.\w+\.images)")
        self.assertIn("OSSVerify.curl.fuzz_bufq Require", mf.masked("From OSSVerify.curl.fuzz_bufq Require X.", set()))


def _lcs_table(a, b):
    """The length of a longest common subsequence of a and b by the textbook table: the reference lcs_len must equal."""
    prev = [0] * (len(b) + 1)
    for x in a:
        row = [0]
        for j, y in enumerate(b):
            row.append(prev[j] + 1 if x == y else max(prev[j + 1], row[j]))
        prev = row
    return prev[-1]


class LcsLen(unittest.TestCase):
    """lcs_len, which Unit.best and align read for every pair of files a run compares, is exactly the length of a
    longest common subsequence, for lines as a run gives them (strings) and for any order of the two arguments."""

    def test_equals_the_table_on_random_sequences(self):
        rng = random.Random(552)
        for case in range(2000):
            alphabet = ["line %d" % i for i in range(rng.choice((1, 2, 3, 5, 12, 60)))]
            a = [rng.choice(alphabet) for _ in range(rng.randrange(0, 70))]
            b = [rng.choice(alphabet) for _ in range(rng.randrange(0, 70))]
            with self.subTest(case=case):
                want = _lcs_table(a, b)
                self.assertEqual(mf.lcs_len(a, b), want)
                self.assertEqual(mf.lcs_len(b, a), want)

    def test_equals_the_table_on_long_files_that_share_blocks(self):
        # two long files made of the same blocks, moved and edited, as a copied proof file and its source are
        rng = random.Random(400)
        blocks = [["block %d line %d" % (k, i) for i in range(rng.randrange(5, 40))] for k in range(30)]
        a = [line for k in rng.sample(range(30), 25) for line in blocks[k]]
        b = [line for k in rng.sample(range(30), 25) for line in blocks[k] if rng.random() > 0.1]
        self.assertEqual(mf.lcs_len(a, b), _lcs_table(a, b))

    def test_edges(self):
        for a, b, want in (([], [], 0), (["x"], [], 0), ([], ["x"], 0), (["x"], ["x"], 1), (["x"], ["y"], 0),
                           (["a", "b", "c"], ["a", "c"], 2), (["a"] * 9, ["a"] * 4, 4)):
            with self.subTest(a=a, b=b):
                self.assertEqual(mf.lcs_len(a, b), want)


class LicenceLines(unittest.TestCase):
    def test_licence_lines_stops_at_a_comment_that_does_not_close(self):
        text = "\n".join([OWN] + MULTI + code("x", 2))
        lic, rest = mf.licence_lines(text)
        self.assertEqual(lic, [OWN])
        self.assertTrue(rest.startswith(MULTI[0]))

    def test_tagged_with_the_bundle_tag(self):
        self.assertTrue(mf.tagged("\n".join([mf.BUNDLE_TAG] + code("x", 2))))
        self.assertTrue(mf.tagged("\n".join([mf.APACHE_TAG, OWN] + code("x", 2))))
        self.assertFalse(mf.tagged("\n".join(ANTHROPIC + code("x", 2))))
        self.assertFalse(mf.tagged("\n".join([mf.MIT_TAG] + code("x", 2))))

    def test_modified_only(self):
        self.assertTrue(mf.modified_only("\n".join([OWN, OWN] + code("x", 2))))
        self.assertFalse(mf.modified_only("\n".join(code("x", 2))))
        self.assertFalse(mf.modified_only("\n".join([mf.APACHE_TAG, OWN] + code("x", 2))))
        self.assertFalse(mf.modified_only("\n".join([ANTHROPIC[0], OWN] + code("x", 2))))

    def test_own_and_rest_keeps_whole_comments(self):
        # a RelimCut.v-shaped file: one closed `Modified by` line, then one over three lines
        text = "\n".join([OWN] + MULTI + code("x", 2))
        self.assertTrue(mf.modified_only(text))
        self.assertEqual(mf.own_and_rest(text)[0], [OWN, "\n".join(MULTI)])
        self.assertEqual(mf.own_and_rest("\n".join([mf.APACHE_TAG] + MULTI + code("x", 2)))[0], ["\n".join(MULTI)])
        self.assertEqual(mf.own_and_rest("\n".join(code("x", 2)))[0], [])

    def test_lint_lexer_reads_strings_and_nesting(self):
        # the comment rule is oft lint's: a string literal inside a comment is read as one, so its `*)` closes
        # nothing, and comments nest
        head = '(* Modified by X: a string "*)" and a (* nested *) comment\n   go on to here. *)\nLemma a : True.'
        lic, rest = mf.licence_comments(head)
        self.assertEqual(lic, [head.split("\nLemma")[0]])
        self.assertEqual(rest, "Lemma a : True.")
        self.assertIsNone(mf.unclosed(head))
        self.assertEqual(mf.unclosed('(* a "*)" *'), "comment")
        self.assertEqual(mf.unclosed('(* a (* b *)'), "comment")
        self.assertIsNone(mf.unclosed('Definition s := "a ""quoted"" word".'))
        two = ("(* Copyright 2026 Anthropic PBC *) (* SPDX-License-Identifier: Apache-2.0 OR MIT *)\n"
               "(* Modified by X *)\nA.")
        self.assertEqual(mf.licence_comments(two), (two.split("\n")[:2], "A."))
        self.assertEqual(mf.unclosed('Definition s := "open "".'), "string literal")


class Winnow(NewNames, unittest.TestCase):
    """OSSV-552's R1: the fingerprints of a text (its plan's PD1 and PD2), from made_from.py's functions alone: its
    tokens, the hash of each run of K tokens in a row (across line ends), and in each window of W hashes in a row the
    smallest, the rightmost of equal ones (winnowing, Schleimer et al. 2003), one entry (position, hash) for
    each position kept, in position order."""
    # a process of its own that prints the fingerprints of the lines it reads on stdin, masked as a unit's lines of
    # code are (its stems Src and Copy), by the generator at argv[1]
    PRINTS = """import importlib.util, sys
spec = importlib.util.spec_from_file_location("licence_made_from", sys.argv[1])
mf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mf)
lines = [mf.masked(x, {"Src", "Copy"}) for x in sys.stdin.read().split("\\n")]
print(repr(mf.fingerprints(mf.tokens(lines))))
"""

    def hashes(self, toks):
        """kgram_hash of each run of K tokens of toks, in order."""
        k, kgram_hash = self.new("K"), self.new("kgram_hash")
        return [kgram_hash(toks[i:i + k]) for i in range(len(toks) - k + 1)]

    def test_tokens_of_masked_lines(self):
        tokens = self.new("tokens")
        # the four masks, an identifier with a prime, runs of other characters, and digits that no mask takes (in 1x)
        line = mf.masked("rewrite (OSSVerify.Proofs.demo.fuzz_demo.lib.Src.f Src 0x1f 42) in h'; a:=b->c 1x.", {"Src"})
        self.assertEqual(line, "rewrite (\x01 \x02 \x03 \x04) in h'; a:=b->c 1x.")
        self.assertEqual(tokens([line, "  exact src_aa."]),
                         ["rewrite", "(", "\x01", "\x02", "\x03", "\x04", ")", "in", "h'", ";", "a", ":=", "b", "->",
                          "c", "1", "x", ".", "exact", "src_aa", "."])

    def test_a_text_of_fewer_than_k_tokens_has_no_fingerprint(self):
        k, fingerprints, kgram_hash = self.new("K"), self.new("fingerprints"), self.new("kgram_hash")
        toks = stream("few", k)
        for n in range(k):
            self.assertEqual(fingerprints(toks[:n]), [], "a text of %d tokens, fewer than K (%d)" % (n, k))
        # K tokens: one run, hashed by blake2b with a digest of 8 bytes, of the tokens joined by blanks, read big-endian
        h = int.from_bytes(hashlib.blake2b(" ".join(toks).encode("utf-8"), digest_size=8).digest(), "big")
        self.assertEqual(kgram_hash(toks), h)
        self.assertEqual(fingerprints(toks), [(0, h)])

    def test_a_text_shorter_than_a_window_keeps_its_smallest_hash(self):
        k, w, fingerprints = self.new("K"), self.new("W"), self.new("fingerprints")
        toks = stream("short", k + w - 1)
        for n in range(k, k + w):   # 1 to W hashes: one window at most
            hs = self.hashes(toks[:n])
            self.assertEqual(fingerprints(toks[:n]), [(hs.index(min(hs)), min(hs))], "a text of %d tokens" % n)
        # fewer than W hashes, the smallest of them at more than one position: the rightmost.  K tokens three times
        # over give each hash again K positions on
        toks = stream("again", k) * ((w - 2) // k + 1)
        hs = self.hashes(toks)
        at = [i for i, h in enumerate(hs) if h == min(hs)]
        self.assertTrue(len(hs) < w and len(at) > 1, "this case needs W - 2 >= 2 K: K %d, W %d" % (k, w))
        self.assertEqual(fingerprints(toks), [(at[-1], min(hs))], "of equal smallest hashes, the rightmost")

    def test_equal_smallest_hashes_keep_the_rightmost(self):
        k, w, fingerprints = self.new("K"), self.new("W"), self.new("fingerprints")
        # K tokens again and again: each hash comes again K positions on, so each window of W holds its smallest more
        # than once, and the smallest of every window is one hash
        toks = stream("tie", k) * (4 * w // k + 2)
        hs = self.hashes(toks)

        def kept(pick):
            out = set()
            for s in range(len(hs) - w + 1):
                least = min(hs[s:s + w])
                out.add(pick(i for i in range(s, s + w) if hs[i] == least))
            return sorted(out)

        rightmost = kept(max)
        self.assertNotEqual(rightmost, kept(min))
        got = fingerprints(toks)
        self.assertEqual(got, [(i, hs[i]) for i in rightmost], "of equal smallest hashes in a window, the rightmost")
        # one entry for each position kept: one hash, at more than one position
        self.assertEqual(len({h for _, h in got}), 1)
        self.assertGreater(len(got), 1)

    def test_a_shared_run_of_w_plus_k_minus_1_tokens_shares_a_fingerprint(self):
        # the guarantee of winnowing: two texts that share a run of W + K - 1 tokens, whatever stands around it, share
        # a fingerprint, the hash of a run of K tokens of it
        k, w, fingerprints = self.new("K"), self.new("W"), self.new("fingerprints")
        rnd = random.Random(552)
        for trial in range(30):
            word = "t" + chr(97 + trial // 26) + chr(97 + trial % 26)
            shared = stream(word + "s", w + k - 1)
            a = stream(word + "a", rnd.randint(0, 3 * w)) + shared + stream(word + "b", rnd.randint(0, 3 * w))
            b = stream(word + "c", rnd.randint(0, 3 * w)) + shared + stream(word + "d", rnd.randint(0, 3 * w))
            common = {h for _, h in fingerprints(a)} & {h for _, h in fingerprints(b)}
            self.assertTrue(common & set(self.hashes(shared)), "trial %d: two texts that share a run of W + K - 1 = %d "
                                                               "tokens share no fingerprint of it" % (trial, w + k - 1))

    def test_fingerprints_are_the_same_under_two_hash_seeds(self):
        # no Python hash() and no set or dict read in its order of iteration: two processes with two hash seeds, and
        # this one, give one list
        tokens, fingerprints = self.new("tokens"), self.new("fingerprints")
        lines = (code("seed", 30) + short("seed", 20)
                 + ["  rewrite Src.Copy_aa 0x1f 7.", "From Copy Require Import Src."])
        outs = []
        for seed in ("1", "2"):
            r = subprocess.run([sys.executable, "-B", "-c", self.PRINTS, SCRIPT], input="\n".join(lines),
                               capture_output=True, text=True, env=dict(os.environ, PYTHONHASHSEED=seed), timeout=60)
            self.assertEqual(r.returncode, 0, r.stderr)
            outs.append(r.stdout)
        self.assertEqual(outs[0], outs[1], "two hash seeds give two lists of fingerprints")
        self.assertEqual(outs[0], repr(fingerprints(tokens([mf.masked(x, {"Src", "Copy"}) for x in lines]))) + "\n")


class Writes(Tree):
    """What a run writes: whole comments, in R4's order, the code of no file changed, every refusal before a write."""

    def setUp(self):
        super().setUp()
        self.files = {"Src": ANTHROPIC + code("src", 40), "Copy": code("src", 40)}

    def tree(self):
        for stem, lines in self.files.items():
            self.write("lib/%s.v" % stem, lines)
        self.born(**{stem: 1 if stem == "Src" else 2 for stem in self.files})

    def assert_refused_before_any_write(self, rc, out, says):
        self.assertEqual(rc, 1, out)
        self.assertIn(says, out)
        self.assertFalse(os.path.exists(os.path.join(self.top, "out.tsv")), "OUT written before the refusal")
        for stem, lines in self.files.items():
            self.assertEqual(self.read("lib/%s.v" % stem), "\n".join(lines) + "\n", stem)

    def test_apply_copies_a_multi_line_source_comment_whole(self):
        self.files["Src"] = ANTHROPIC + MULTI + code("src", 40)
        self.tree()
        rc, out = self.apply()
        self.assertEqual(rc, 0, out)
        copy = self.read("lib/Copy.v").split("\n")
        src = ANTHROPIC + MULTI
        self.assertEqual(copy[:len(src)], src)
        self.assertRegex(copy[len(src)], r"^\(\* Modified by Theorem Labs, 2026-11: (made|copied) from "
                                         r"proofs/demo/fuzz_demo/lib/Src\.v\b.* \*\)$")
        self.assertEqual(copy[len(src) + 1:], code("src", 40) + [""])
        self.assertIsNone(mf.unclosed("\n".join(copy)))

    def test_own_comments_written_whole_in_r4_order(self):
        # a RelimCut.v-shaped file: one closed `Modified by` line, then one over three lines.  Written: the source's
        # whole leading licence comments, then the file's own `Modified by` lines, then one new line, then its code
        self.files["Src"] = ANTHROPIC + MULTI + code("src", 40)
        mine = ["(* Modified by Theorem Labs, 2026-10: the file's own change, in other words than the source's;",
                "   it goes on over three lines too,",
                "   and closes only on this one. *)"]
        self.files["Copy"] = [OWN] + mine + code("src", 40)
        self.tree()
        rc, out = self.apply()
        self.assertEqual(rc, 0, out)
        copy = self.read("lib/Copy.v").split("\n")
        head = ANTHROPIC + MULTI + [OWN] + mine
        self.assertEqual(copy[:len(head)], head)
        self.assertTrue(copy[len(head)].startswith("(* Modified by Theorem Labs, 2026-11: "), copy[len(head)])
        self.assertEqual(copy[len(head) + 1:], code("src", 40) + [""])
        self.assertEqual(self.decisions(os.path.join(self.top, "out.tsv"))["lib/Copy.v"], "made from (block)")

    def test_modified_only_file_is_decided_and_keeps_its_lines(self):
        self.files["Copy"] = [OWN] + code("src", 40)
        self.tree()
        rc, out = self.apply()
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.decisions(os.path.join(self.top, "out.tsv")), {"lib/Copy.v": "made from (block)"})
        copy = self.read("lib/Copy.v").split("\n")
        self.assertEqual(copy[:3], ANTHROPIC + [OWN])
        self.assertTrue(copy[3].startswith("(* Modified by Theorem Labs, 2026-11: "))

    def test_tagged_file_with_the_bundle_tag_is_decided(self):
        self.files["Tag"] = [mf.BUNDLE_TAG, OWN] + code("tag", 10)
        self.tree()
        rc, out = self.apply()
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.decisions(os.path.join(self.top, "out.tsv"))["lib/Tag.v"],
                         "written here (Apache-2.0 OR MIT tag becomes MIT)")
        self.assertEqual(self.read("lib/Tag.v"), "\n".join([mf.MIT_TAG, OWN] + code("tag", 10)) + "\n")

    def test_tag_pass_rewrites_the_bundle_tag(self):
        self.files["Old"] = [ANTHROPIC[0], mf.BUNDLE_TAG] + code("old", 10)
        self.tree()
        rc, out = self.apply()
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.read("lib/Old.v"), "\n".join(ANTHROPIC + code("old", 10)) + "\n")
        # a plain run's order: the decided files in path order, then the rows of the tag pass
        self.assertEqual([(r[0], r[6]) for r in self.rows(os.path.join(self.top, "out.tsv"))],
                         [("lib/Copy.v", "made from (block)"),
                          ("lib/Old.v", "Anthropic-licensed: tag Apache-2.0 becomes Apache-2.0 OR MIT")])

    def test_code_check_on_an_mit_tag_write(self):
        # a write of the MIT tag is checked too: one that changed the file's code is refused, and nothing written
        self.files["Tag"] = [mf.APACHE_TAG] + code("tag", 10)
        self.tree()
        with mock.patch.object(mf, "MIT_TAG", mf.MIT_TAG + " Definition leak := tt."):
            rc, out = self.apply()
        self.assert_refused_before_any_write(rc, out, "the licence lines would change the code of")
        self.assertIn("lib/Tag.v", out)

    def test_code_check_on_a_tag_pass_write(self):
        self.files["Old"] = [ANTHROPIC[0], mf.BUNDLE_TAG] + code("old", 10)
        self.tree()
        with mock.patch.object(mf, "APACHE_TAG", mf.APACHE_TAG + " Definition leak := tt."):
            rc, out = self.apply()
        self.assert_refused_before_any_write(rc, out, "the licence lines would change the code of")
        self.assertIn("lib/Old.v", out)

    def test_ten_line_rule_lets_modified_by_lines_go_below_line_10(self):
        # the copyright and the tag within the first 10 lines; the `Modified by` lines may go on below them
        many = ["(* Modified by Theorem Labs, 2026-10: change %s. *)" % chr(97 + i) for i in range(8)]
        self.files["Src"] = ANTHROPIC + many + code("src", 40)
        self.tree()
        rc, out = self.apply()
        self.assertEqual(rc, 0, out)
        copy = self.read("lib/Copy.v").split("\n")
        self.assertEqual(copy[:10], ANTHROPIC + many)
        self.assertTrue(copy[10].startswith("(* Modified by Theorem Labs, 2026-11: "))

    def test_copyright_or_tag_below_line_10_is_refused_before_any_write(self):
        # the 10 lines are counted in the lines of the file as written (lines_of): a copyright or a tag that would
        # start below line 10 is refused
        self.tree()
        with mock.patch.object(mf, "lines_of", lambda items: [n + mf.HEADER_LINES for n in range(len(items))]):
            rc, out = self.apply()
        self.assert_refused_before_any_write(rc, out, "not fit in the first 10 lines of, or hold no Anthropic "
                                                      "copyright line for: lib/Copy.v")

    def test_source_licence_passes_over_a_note_above_anthropic_lines(self):
        # a source whose copyright and tag stand below a note of the branch it was carried from, under a Modified by
        # line of its own (lib/R/Reusable/YP0iR.v of curl/fuzz_bufq): the copy takes every licence comment of the
        # source's opening comments, in order, and not the note; so it carries Anthropic's lines, and a second run
        # no longer decides it
        note = ["(* CARRIED from commit 0123abc, proofs/other/fuzz_other/lib/Src.v.", "   DO NOT EDIT in this tree. *)"]
        self.files["Src"] = [OWN] + note + ANTHROPIC + MULTI + code("src", 40)
        self.tree()
        rc, out = self.apply()
        self.assertEqual(rc, 0, out)
        copy = self.read("lib/Copy.v").split("\n")
        head = [OWN] + ANTHROPIC + MULTI
        self.assertEqual(copy[:len(head)], head)
        self.assertTrue(copy[len(head)].startswith("(* Modified by Theorem Labs, 2026-11: "), copy[len(head)])
        self.assertEqual(copy[len(head) + 1:], code("src", 40) + [""])
        rc, out = self.run_plain(out="again.tsv")
        self.assertEqual(rc, 0, out)
        self.assertNotIn("lib/Copy.v", self.decisions(os.path.join(self.top, "again.tsv")))

    def test_apply_copies_the_source_s_modified_by_lines_below_its_line_10(self):
        # a source whose `Modified by` lines go on below its line 10, as lib/KindBGlue.v of curl/fuzz_bufq does (its
        # lines 11 and 12) and as this generator's own writes leave a file (the 10-line rule needs only the copyright
        # and the tag there): the copy takes every one of the source's leading licence comments, unchanged, then its
        # own line (R4: the source's whole leading licence comments; docs/adding-a-proof.md, requirement 7, case 2,
        # the table's row 2: Anthropic's lines and the Modified by lines under them, unchanged)
        mods = ["(* Modified by Theorem Labs, 2026-10: change %d of the source, closed on its line. *)" % n
                for n in range(1, 11)]
        self.files["Src"] = ANTHROPIC + mods + code("src", 40)
        self.tree()
        rc, out = self.apply()
        self.assertEqual(rc, 0, out)
        copy = self.read("lib/Copy.v").split("\n")
        src = ANTHROPIC + mods
        self.assertEqual(copy[:len(src)], src, "the copy lacks licence lines of its source")
        self.assertRegex(copy[len(src)], r"^\(\* Modified by Theorem Labs, 2026-11: (made|copied) from "
                                         r"proofs/demo/fuzz_demo/lib/Src\.v\b.* \*\)$")
        self.assertEqual(copy[len(src) + 1:], code("src", 40) + [""])

    def test_a_source_written_in_this_run_gives_its_own_lines_below_a_note(self):
        # a file licensed in this run that holds a `Modified by` line of its own below a note (lib/R/Reusable/YG0dH.v
        # of curl/fuzz_bufq): its write takes that line up, under its other own line and above the new one (a new line
        # goes under the last one that is there: docs/adding-a-proof.md, requirement 7), and the note stays below them;
        # a file made from it later in the run takes that line too, as it would take it from a source this run does
        # not write (the licence comments among the opening comments of the source as written).  The run licenses one
        # file at a time: lib/Copy.v and lib/Mid.v hold lib/Src.v's 40 lines alike, so the first path, lib/Copy.v,
        # joins first, and is then the source of lib/Mid.v (on a tie, path order), which is then the source of
        # lib/Leaf.v
        note = ["(* CARRIED from commit 0123abc, proofs/other/fuzz_other/lib/Mid.v.", "   DO NOT EDIT in this tree. *)"]
        below = "(* Modified by Theorem Labs, 2026-10: a second line of the file's own, below the note. *)"
        self.files["Mid"] = [OWN] + note + [below] + code("src", 40) + code("mid", 40)
        self.files["Leaf"] = code("mid", 40)   # shares nothing with lib/Src.v or lib/Copy.v: made from lib/Mid.v
        self.tree()
        self.born(Copy=2, Leaf=3, Mid=2, Src=1)
        rc, out = self.apply()
        self.assertEqual(rc, 0, out)
        rows = {r[0]: r for r in self.rows(os.path.join(self.top, "out.tsv"))}
        self.assertEqual({p: (r[5], r[6]) for p, r in rows.items()},
                         {"lib/Copy.v": ("lib/Src.v", "made from (block)"),
                          "lib/Mid.v": ("lib/Copy.v", "made from (block)"),
                          "lib/Leaf.v": ("lib/Mid.v", "made from (block)")})
        copied = ("(* Modified by Theorem Labs, 2026-11: copied from proofs/demo/fuzz_demo/lib/Src.v, with only its "
                  "comments or blank lines changed. *)")
        made = ("(* Modified by Theorem Labs, 2026-11: made from proofs/demo/fuzz_demo/lib/Copy.v; 40 of its 80 lines "
                "of code are new or changed. *)")
        self.assertEqual(self.read("lib/Copy.v"), "\n".join(ANTHROPIC + [copied] + code("src", 40)) + "\n")
        self.assertEqual(self.read("lib/Mid.v"), "\n".join(ANTHROPIC + [copied, OWN, below, made] + note
                                                           + code("src", 40) + code("mid", 40)) + "\n",
                         "Mid's own line below the note does not stand under its other own line")
        leaf = ("(* Modified by Theorem Labs, 2026-11: made from proofs/demo/fuzz_demo/lib/Mid.v; 40 lines of the "
                "source are left out. *)")
        self.assertEqual(self.read("lib/Leaf.v"), "\n".join(ANTHROPIC + [copied, OWN, below, made, leaf]
                                                            + code("mid", 40)) + "\n",
                         "the copy lacks the line its source keeps below a note")

    def test_a_modified_only_file_s_own_line_below_a_note_goes_under_its_other_own_lines(self):
        # a file of `Modified by` lines alone with one more, over several lines, below a note (lib/R/A/RepMmapcf.v of
        # curl/fuzz_bufq: a Modified by line, a Relocated from comment and a note, then one at its line 23), made from a
        # source: the source's lines, then the file's own `Modified by` comments, whole and in their order, the one
        # below the note among them, then the new line, then the note and the code.  No comment is lost, and the new
        # line is under the last own one
        note = ["(* CARRIED from commit 0123abc, proofs/other/fuzz_other/lib/Cp.v.", "   DO NOT EDIT in this tree. *)"]
        below = ["(* Modified by Theorem Labs, 2026-10: a second line of the file's own, below the note; it goes on",
                 "   over two lines. *)"]
        self.files["Copy"] = [OWN] + note + below + code("src", 40)
        self.tree()
        rc, out = self.apply()
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.decisions(os.path.join(self.top, "out.tsv")), {"lib/Copy.v": "made from (block)"})
        copied = ("(* Modified by Theorem Labs, 2026-11: copied from proofs/demo/fuzz_demo/lib/Src.v, with only its "
                  "comments or blank lines changed. *)")
        self.assertEqual(self.read("lib/Copy.v"), "\n".join(ANTHROPIC + [OWN] + below + [copied] + note
                                                            + code("src", 40)) + "\n")
        self.assert_a_second_apply_changes_nothing()

    def test_a_headerless_file_s_own_line_below_its_line_10_goes_under_the_lines_it_takes(self):
        # a file with no licence lines in its first 10 lines and a `Modified by` comment below its notes, at line 11
        # (lib/R/A/ReplyStartWitA.v of curl/fuzz_bufq has one at its line 15, below a note), made from a source: the
        # source's lines, then that comment, then the new line, then the notes and the code
        notes = ["(* A note of the port, number %d. *)" % n for n in range(10)]
        self.files["Copy"] = notes + [OWN] + code("src", 40)
        self.tree()
        rc, out = self.apply()
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.decisions(os.path.join(self.top, "out.tsv")), {"lib/Copy.v": "made from (block)"})
        copied = ("(* Modified by Theorem Labs, 2026-11: copied from proofs/demo/fuzz_demo/lib/Src.v, with only its "
                  "comments or blank lines changed. *)")
        self.assertEqual(self.read("lib/Copy.v"), "\n".join(ANTHROPIC + [OWN, copied] + notes + code("src", 40)) + "\n")
        self.assert_a_second_apply_changes_nothing()

    def test_an_own_line_equal_to_a_source_line_is_written_once(self):
        # a file that carries, as its own, a `Modified by` line its source gives too (a copy that came with the
        # source's line): that line is not written again, so it stands once, as the source's, then the file's other
        # own line, then the new line
        same = "(* Modified by Theorem Labs, 2026-10: a change of the source, closed on its line. *)"
        self.files["Src"] = ANTHROPIC + [same] + code("src", 40)
        self.files["Copy"] = [same, OWN] + code("src", 40)
        self.tree()
        rc, out = self.apply()
        self.assertEqual(rc, 0, out)
        copy = self.read("lib/Copy.v").split("\n")
        head = ANTHROPIC + [same, OWN]
        self.assertEqual(copy[:len(head)], head, "a line is written twice at the top")
        self.assertRegex(copy[len(head)], r"^\(\* Modified by Theorem Labs, 2026-11: (made|copied) from "
                                          r"proofs/demo/fuzz_demo/lib/Src\.v\b.* \*\)$")
        self.assertEqual(copy[len(head) + 1:], code("src", 40) + [""])

    def test_licence_lines_with_no_anthropic_copyright_line_are_refused_before_any_write(self):
        # Anthropic's copyright stands only inside a note, which is no licence line: the copy would carry no
        # copyright, and be a file this generator still decides
        self.files["Src"] = ["(* A note that restates Copyright 2026 Anthropic PBC in its words. *)"] + code("src", 40)
        self.tree()
        rc, out = self.apply()
        self.assert_refused_before_any_write(rc, out, "hold no Anthropic copyright line for: lib/Copy.v")

    def test_unclosed_comment_is_refused_before_any_write(self):
        # copying the licence lines one line at a time, as before, gives a copy whose comment never closes: refused,
        # and nothing written
        self.files["Src"] = ANTHROPIC + MULTI + code("src", 40)
        self.tree()
        with mock.patch.object(mf, "source_licence", lambda text: first_lines_only(text)[0]):
            rc, out = self.apply()
        self.assert_refused_before_any_write(rc, out, "refusing to write a file with an unclosed comment")
        self.assertIn("lib/Copy.v", out)

    def test_unclosed_string_is_refused_before_any_write(self):
        # a file the run writes (its tag becomes MIT) whose text leaves a string literal open
        self.files["Tag"] = ANTHROPIC[1:] + code("tag", 10) + ['Definition s := "never closed.']
        self.tree()
        rc, out = self.apply()
        self.assert_refused_before_any_write(rc, out, "refusing to write a file with an unclosed string literal")
        self.assertIn("lib/Tag.v", out)

    def test_missing_lexer(self):
        # oft lint's lexer is an input of every run: a run on a checkout without it is refused before it reads the
        # tree, naming it, and writes nothing
        self.tree()
        os.remove(os.path.join(self.top, mf.LEXER))
        before = self.snapshot()
        rc, out = self.run_plain()
        self.assertEqual(rc, 4, out)
        self.assertIn("made_from.py: refusing the run: %s is missing" % mf.LEXER, out)
        self.assertEqual(self.snapshot(), before)

    def test_run_on_its_own_output_changes_nothing(self):
        self.files["Copy"] = [OWN] + MULTI + code("src", 40)
        self.tree()
        self.assertEqual(self.apply()[0], 0)
        self.assert_a_second_apply_changes_nothing()


REMOVED = "(* Modified by Theorem Labs, 2026-11: internal commit ids in comments removed. *)"
REPLACED = ("(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or "
            "removed. *)")
INTERNAL = "7a6b5c4d3e2f0123456789abcdef0123456789ab"
CARRIED = "(* Modified by Theorem Labs, 2026-10: ported to v2's binaries at %s; the theorem statements restated. *)"
WITH_ID = CARRIED % INTERNAL[:12]
WITHOUT_ID = CARRIED.replace(" %s", "")
PRIVATE = "zzprivatezz"
# The case's publication matcher (--publication-matcher), so that no case reads a file of the internal tree
MATCHER = '''"""The case's publication matcher (test_made_from.RemovedWords)."""
import re

RUN = re.compile(r"(?<![0-9A-Za-z])[0-9A-Fa-f]{{7,40}}(?![0-9A-Za-z])")


def refused(text):
    out = [(m.group(), "commit") for m in RUN.finditer(text) if {internal!r}.startswith(m.group().lower())]
    return out + [(m.group(), "name") for m in re.finditer({private!r}, text)]
'''
COPY = "projects/%s/%s/proofs/lib/Copy.v" % UNIT
TRAIL = "(* Modified by Theorem Labs, 2026-10: checked again. *)"


def assert_written_as_it_was(case, copies, extra):
    """copies: {rel: (head, rest, by the rule)}, each copy rel written as head + rest.  --record --apply, then --check,
    each given extra, exit 0, and each copy as written is Anthropic's two lines, head, the `made from` line of its row
    for a copy made by the rule, then rest: --apply adds what a decided file lacks and moves, doubles and drops none of
    its lines."""
    for rel, (head, rest, _rule) in copies.items():
        case.write(rel, head + rest)
    case.put(case.layout.record, mf.HEADER + "\n")
    for run in (lambda: case.refresh("--apply", *extra), lambda: case.check(*extra)):
        rc, out = run()
        case.assertEqual(rc, 0, out)
    rows = {r[0]: r for r in case.rows()}
    for rel, (head, rest, rule) in copies.items():
        case.assertEqual(case.read(rel).split("\n"), ANTHROPIC + head + ([rows[rel][7]] if rule else []) + rest + [""],
                         rel)


class RemovedWords(Tree):
    """--copy-sources and --publication-matcher.  Without either, a run is as on a release's tree, which holds
    neither."""

    def setUp(self):
        super().setUp()
        folder = tempfile.mkdtemp(prefix="made_from-matcher-")
        self.addCleanup(shutil.rmtree, folder)
        self.matcher = os.path.join(folder, "matcher.py")
        self.put_matcher()
        self.record_file = os.path.join(self.top, "copy-sources.tsv")
        self.write("lib/Src.v", ANTHROPIC + [WITH_ID] + code("src", 40))
        self.put(self.layout.record, mf.HEADER + "\n")

    def put_matcher(self, text=None):
        with open(self.matcher, "w", encoding="utf-8") as f:
            f.write(MATCHER.format(internal=INTERNAL, private=PRIVATE) if text is None else text)

    def put_sources(self, *removed, replaced=(), ambiguous=False, text=None):
        """The record of --copy-sources: a comment, the header, lib/Copy.v's source row (or, with ambiguous, its
        ambiguous row), then a removed row of lib/Copy.v for each (kind, word) of removed and a replaced row for each
        (kind, word, replacement) of replaced, a newline in a word or a replacement written `\\n`; or text."""
        def esc(x):
            return x.replace("\n", "\\n")

        if text is None:
            first = ("ambiguous\t#1\t%s\t-\t%s\t-\ttheorem-own: demo/fuzz_demo\t-\t-\n" % (COPY, "3" * 40) if ambiguous
                     else "source\t#1\t%s\t%s\t%s\t%s\t-\t-\t-\n"
                     % (COPY, COPY.replace("Copy", "Src"), "1" * 40, "2" * 64))
            text = ("# the case's record\n" + mf.COPY_SOURCES_HEADER + "\n" + first
                    + "".join("removed\t#1\t%s\t-\t-\t-\t-\t%s\t%s\n" % (COPY, k, esc(w)) for k, w in removed)
                    + "".join("replaced\t#1\t%s\t-\t-\t-\t%s\t%s\t%s\n" % (COPY, esc(n), k, esc(w))
                              for k, w, n in replaced))
        with open(self.record_file, "w", encoding="utf-8") as f:
            f.write(text)

    def sources(self):
        return ("--copy-sources", self.record_file)

    def both(self):
        return self.sources() + ("--publication-matcher", self.matcher)

    def copy_of_src(self, head):
        """lib/Copy.v: head, then lib/Src.v's code, so that the rule finds it made from lib/Src.v (block)."""
        self.write("lib/Copy.v", head + code("src", 40))
        self.born(Copy=2, Src=1)

    def assert_kept(self, sentence):
        """lib/Copy.v carries sentence and WITHOUT_ID, and the record names INTERNAL[:12] for it: --record --apply
        writes lib/Src.v's licence lines with WITHOUT_ID in WITH_ID's place, and no second line.  Then, with the record
        and as a release's tree, which holds neither file, --check passes and a second --apply changes no byte."""
        self.put_sources(("commit", INTERNAL[:12]))
        self.copy_of_src([sentence, WITHOUT_ID])
        rc, out = self.refresh("--apply", *self.both())
        self.assertEqual(rc, 0, out)
        made = next(r for r in self.rows() if r[0] == "lib/Copy.v")[7]
        self.assertEqual(self.read("lib/Copy.v"),
                         "\n".join(ANTHROPIC + [WITHOUT_ID, sentence, made] + code("src", 40)) + "\n")
        for check, apply in ((self.sources(), self.both()), ((), ())):
            with self.subTest(check=check):
                with contextlib.suppress(FileNotFoundError):
                    os.remove(os.path.join(self.top, "again.tsv"))   # the OUT of the second --apply before this one
                rc, out = self.check(*check)
                self.assertEqual(rc, 0, out)
                self.assert_a_second_apply_changes_nothing(*apply)

    def test_a_copy_with_the_recorded_id_taken_out_and_the_short_line_keeps_its_own_line(self):
        self.assert_kept(REMOVED)

    def test_a_copy_with_the_recorded_id_taken_out_and_the_long_line_keeps_its_own_line(self):
        self.assert_kept(REPLACED)

    def assert_refused(self, line, says):
        """--apply with the record and the matcher refuses with exit 1 to write line into lib/Copy.v, naming the file
        and the line and saying says, and writes nothing, OUT neither.  A run without --apply, which takes no matcher,
        exits 0."""
        before = self.snapshot()
        rc, out = self.apply(*self.both())
        self.assertEqual(rc, 1, out)
        self.assertIn("refusing to write a line with words that the publication matcher %s refuses: " % self.matcher,
                      out)
        self.assertIn("lib/Copy.v takes %s: %s" % (line, says), out)
        self.assertEqual(self.snapshot(), before)
        rc, out = self.run_plain(*self.sources())
        self.assertEqual(rc, 0, out)

    def test_a_line_with_a_refused_word_that_a_file_would_take_is_refused_and_named(self):
        more = WITHOUT_ID.replace("statements restated", "statements are restated")
        fewer = WITHOUT_ID.replace("v2's binaries", "binaries")
        for why, removed, head in (("no licence lines", [("commit", INTERNAL[:12])], []),
                                   ("the id taken out, and no line that names its kind", [("commit", INTERNAL[:12])],
                                    [WITHOUT_ID]),
                                   ("the id taken out and one more word", [("commit", INTERNAL[:12])],
                                    [REMOVED, more]),
                                   ("the id and one more word taken out", [("commit", INTERNAL[:12])],
                                    [REPLACED, fewer]),
                                   ("the line with its id", [("commit", INTERNAL[:12])], [REMOVED, WITH_ID]),
                                   ("the id taken out and a letter before it changed", [("commit", INTERNAL[:12])],
                                    [REMOVED, WITHOUT_ID.replace("v2", "v3")]),
                                   ("the id taken out, which the record does not name", [], [REMOVED, WITHOUT_ID])):
            with self.subTest(why=why):
                self.put_sources(*removed)
                self.copy_of_src(head)
                self.assert_refused(WITH_ID, "%s (commit)" % INTERNAL[:12])

    def test_a_word_the_record_does_not_name_for_the_copy_leaves_the_lines_unequal(self):
        fewer = WITHOUT_ID.replace("v2's binaries", "binaries")
        self.put_sources(("commit", INTERNAL[:12]))
        self.copy_of_src([REMOVED, fewer])
        rc, out = self.apply(*self.sources())
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.read("lib/Copy.v").split("\n")[:5], ANTHROPIC + [WITH_ID, REMOVED, fewer])

    def test_a_made_from_line_with_a_refused_word_is_refused(self):
        self.put_sources()
        self.write("lib/Src.v", ANTHROPIC + code("src", 40))
        os.rename(os.path.join(self.top, self.root, "lib/Src.v"),
                  os.path.join(self.top, self.root, "lib/at-%s.v" % INTERNAL[:9]))
        self.write("lib/Copy.v", code("src", 40))
        self.put(self.layout.first_added, "path\tfirst_added_commit_time\nlib/Copy.v\t2\nlib/at-%s.v\t1\n"
                 % INTERNAL[:9])
        rc, out = self.run_plain(out="given.tsv")
        self.assertEqual(rc, 0, out)
        made = next(r for r in self.rows(os.path.join(self.top, "given.tsv")) if r[0] == "lib/Copy.v")[7]
        self.assertIn("lib/at-%s.v" % INTERNAL[:9], made)
        self.assert_refused(made, "%s (commit)" % INTERNAL[:9])

    def test_a_run_of_hex_digits_that_the_matcher_does_not_refuse_is_written_as_it_is(self):
        public = CARRIED % "0f0f0f0f0f0f"
        self.put_sources(("commit", INTERNAL[:12]))
        self.write("lib/Src.v", ANTHROPIC + [public] + code("src", 40))
        self.copy_of_src([REMOVED, WITHOUT_ID])
        rc, out = self.apply(*self.both())
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.read("lib/Copy.v").split("\n")[:5], ANTHROPIC + [public, REMOVED, WITHOUT_ID])

    def test_words_of_two_kinds_go_out_with_their_prepositions_where_the_file_names_both_kinds(self):
        line = "(* Modified by Theorem Labs, 2026-10: ported at %s by %s. *)" % (INTERNAL[:12], PRIVATE)
        bare = "(* Modified by Theorem Labs, 2026-10: ported. *)"
        both = "(* Modified by Theorem Labs, 2026-11: internal commit ids and internal names in comments removed. *)"
        self.put_sources(("commit", INTERNAL[:12]), ("name", PRIVATE))
        self.write("lib/Src.v", ANTHROPIC + [line] + code("src", 40))
        with self.subTest(said="the line that names commit ids alone"):
            self.copy_of_src([REMOVED, bare])
            self.assert_refused(line, "%s (commit), %s (name)" % (INTERNAL[:12], PRIVATE))
        with self.subTest(said="the line that names both kinds"):
            self.copy_of_src([both, bare])
            rc, out = self.apply(*self.both())
            self.assertEqual(rc, 0, out)
            self.assertEqual(self.read("lib/Copy.v").split("\n")[:4], ANTHROPIC + [bare, both])

    def test_a_removed_phrase_of_one_sentence_goes_out_as_a_removed_word_does(self):
        # the record names a whole sentence (`branch`) for lib/Copy.v, which only its branch name gave meaning
        sentence = "The inputs are on the branch wip/%s." % PRIVATE
        line = "(* Modified by Theorem Labs, 2026-10: ported to v2's binaries. %s *)" % sentence
        bare = "(* Modified by Theorem Labs, 2026-10: ported to v2's binaries. *)"
        said = "(* Modified by Theorem Labs, 2026-11: branch names in comments removed. *)"
        self.write("lib/Src.v", ANTHROPIC + [line] + code("src", 40))
        self.copy_of_src([said, bare])
        with self.subTest(removed="the branch name alone"):
            self.put_sources(("branch", "wip/" + PRIVATE))
            self.assert_refused(line, "%s (name)" % PRIVATE)
        with self.subTest(removed="the sentence"):
            self.put_sources(("branch", sentence))
            rc, out = self.apply(*self.both())
            self.assertEqual(rc, 0, out)
            self.assertEqual(self.read("lib/Copy.v").split("\n")[:4], ANTHROPIC + [bare, said])

    def assert_kept_line(self, line, own, removed, said=REMOVED, replaced=()):
        """lib/Src.v carries line, lib/Copy.v carries said and own, and the record names removed and replaced for
        lib/Copy.v: --apply with the record and the matcher writes own in line's place, under Anthropic's lines, and
        refuses nothing."""
        self.put_sources(*removed, replaced=replaced)
        self.write("lib/Src.v", ANTHROPIC + [line] + code("src", 40))
        self.copy_of_src([said, own])
        rc, out = self.apply(*self.both())
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.read("lib/Copy.v").split("\n")[:4], ANTHROPIC + [own, said])

    def test_a_recorded_word_goes_out_with_the_separator_right_after_it(self):
        self.assert_kept_line("(* Modified by Theorem Labs, 2026-10: ported (%s v2's build). *)" % INTERNAL[:12],
                              "(* Modified by Theorem Labs, 2026-10: ported (v2's build). *)",
                              [("commit", INTERNAL[:12])])

    def test_a_recorded_word_goes_out_alone_between_two_characters_that_are_no_separators(self):
        self.assert_kept_line("(* Modified by Theorem Labs, 2026-10: ported (%s). *)" % INTERNAL[:12],
                              "(* Modified by Theorem Labs, 2026-10: ported (). *)", [("commit", INTERNAL[:12])])

    def test_each_place_where_a_recorded_word_stands_goes_out(self):
        self.assert_kept_line("(* Modified by Theorem Labs, 2026-10: ported at %s, rebuilt at %s. *)"
                              % (INTERNAL[:12], INTERNAL[:12]),
                              "(* Modified by Theorem Labs, 2026-10: ported, rebuilt. *)", [("commit", INTERNAL[:12])])

    def test_of_two_recorded_words_that_start_together_the_longest_goes_out(self):
        self.assert_kept_line("(* Modified by Theorem Labs, 2026-10: ported at %s; restated. *)" % INTERNAL,
                              "(* Modified by Theorem Labs, 2026-10: ported; restated. *)",
                              [("commit", INTERNAL[:12]), ("commit", INTERNAL)])

    def test_only_commit_ids_take_the_line_that_says_they_were_replaced_by_public_commits(self):
        line = "(* Modified by Theorem Labs, 2026-10: restated by %s for this harness. *)" % PRIVATE
        said = ("(* Modified by Theorem Labs, 2026-11: internal names in comments replaced by public commits or "
                "removed. *)")
        self.put_sources(("name", PRIVATE))
        self.write("lib/Src.v", ANTHROPIC + [line] + code("src", 40))
        self.copy_of_src([said, "(* Modified by Theorem Labs, 2026-10: restated for this harness. *)"])
        self.assert_refused(line, "%s (name)" % PRIVATE)

    def test_a_record_row_of_another_unit_s_copy_takes_nothing_out(self):
        other = COPY.replace("/demo/", "/demx/")
        self.assertEqual(len(other), len(COPY))
        self.put_sources(text=mf.COPY_SOURCES_HEADER + "\nremoved\t#1\t%s\t-\t-\t-\t-\tcommit\t%s\n"
                         % (other, INTERNAL[:12]))
        self.copy_of_src([REMOVED, WITHOUT_ID])
        self.assert_refused(WITH_ID, "%s (commit)" % INTERNAL[:12])

    def test_a_record_that_names_words_for_another_file_of_the_unit_takes_nothing_out_here(self):
        self.put_sources(text=mf.COPY_SOURCES_HEADER + "\nremoved\t#1\t%s\t-\t-\t-\t-\tcommit\t%s\n"
                         % (COPY.replace("Copy.v", "Other.v"), INTERNAL[:12]))
        self.copy_of_src([REMOVED, WITHOUT_ID])
        self.assert_refused(WITH_ID, "%s (commit)" % INTERNAL[:12])

    def test_a_character_after_the_word_that_is_no_separator_stays(self):
        line = "(* Modified by Theorem Labs, 2026-10: ported (%s) here. *)" % INTERNAL[:12]
        self.put_sources(("commit", INTERNAL[:12]))
        self.write("lib/Src.v", ANTHROPIC + [line] + code("src", 40))
        self.copy_of_src([REMOVED, "(* Modified by Theorem Labs, 2026-10: ported ( here. *)"])
        self.assert_refused(line, "%s (commit)" % INTERNAL[:12])

    def test_two_recorded_words_side_by_side_go_out_together(self):
        self.assert_kept_line("(* Modified by Theorem Labs, 2026-10: restated by %s for this harness. *)" % PRIVATE,
                              "(* Modified by Theorem Labs, 2026-10: restated for this harness. *)",
                              [("name", PRIVATE[:5]), ("name", PRIVATE[5:])],
                              "(* Modified by Theorem Labs, 2026-11: internal names in comments removed. *)")

    PHRASE = "a TEAM-X lane, "
    PHRASED = "(* Modified by Theorem Labs, 2026-10: ported (%srev-x). *)"
    NAMES = "(* Modified by Theorem Labs, 2026-11: internal names in comments removed. *)"

    def test_a_removed_phrase_that_ends_with_its_separator_goes_out_with_it(self):
        self.assert_kept_line(self.PHRASED % self.PHRASE, self.PHRASED % "", [("name", self.PHRASE)], self.NAMES)

    def test_a_copy_that_keeps_the_separator_of_a_removed_phrase_is_not_equal(self):
        line, kept = self.PHRASED % self.PHRASE, self.PHRASED % ", "
        self.put_sources(("name", self.PHRASE))
        self.write("lib/Src.v", ANTHROPIC + [line] + code("src", 40))
        self.copy_of_src([self.NAMES, kept])
        rc, out = self.apply(*self.both())
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.read("lib/Copy.v").split("\n")[:5], ANTHROPIC + [line, self.NAMES, kept])

    REPLACEMENT = "example/proofs@" + "a" * 12
    AT = "(* Modified by Theorem Labs, 2026-10: ported at %s; restated. *)"
    AT_FOR = "(* Modified by Theorem Labs, 2026-10: ported at %s for %s harness. *)"

    def test_a_replaced_row_keeps_the_copys_line_and_check_passes(self):
        kept = self.AT % self.REPLACEMENT
        self.put_sources(replaced=[("commit", INTERNAL, self.REPLACEMENT)])
        self.write("lib/Src.v", ANTHROPIC + [self.AT % INTERNAL[:12]] + code("src", 40))
        self.copy_of_src([REPLACED, kept])
        rc, out = self.refresh("--apply", *self.both())
        self.assertEqual(rc, 0, out)
        made = next(r for r in self.rows() if r[0] == "lib/Copy.v")[7]
        self.assertEqual(self.read("lib/Copy.v"),
                         "\n".join(ANTHROPIC + [kept, REPLACED, made] + code("src", 40)) + "\n")
        for check, apply in ((self.sources(), self.both()), ((), ())):
            with self.subTest(check=check):
                with contextlib.suppress(FileNotFoundError):
                    os.remove(os.path.join(self.top, "again.tsv"))   # the OUT of the second --apply before this one
                rc, out = self.check(*check)
                self.assertEqual(rc, 0, out)
                self.assert_a_second_apply_changes_nothing(*apply)

    def test_a_replaced_row_needs_the_copy_to_keep_the_replacement_and_say_so(self):
        line, kept = self.AT % INTERNAL[:12], self.AT % self.REPLACEMENT
        for why, rows, head in (("no record row", [], [REPLACED, kept]),
                                ("the replacement and no line that says so",
                                 [("commit", INTERNAL, self.REPLACEMENT)], [kept]),
                                ("the scrub line and the id dropped, where the record replaces it",
                                 [("commit", INTERNAL, self.REPLACEMENT)],
                                 [REPLACED, "(* Modified by Theorem Labs, 2026-10: ported; restated. *)"]),
                                ("the scrub line and another public commit", [("commit", INTERNAL, self.REPLACEMENT)],
                                 [REPLACED, self.AT % ("example/proofs@" + "b" * 12)])):
            with self.subTest(why=why):
                self.put_sources(replaced=rows)
                self.write("lib/Src.v", ANTHROPIC + [line] + code("src", 40))
                self.copy_of_src(head)
                self.assert_refused(line, "%s (commit)" % INTERNAL[:12])

    def test_a_replaced_word_and_a_removed_word_in_one_line(self):
        line = self.AT_FOR % (INTERNAL[:12], PRIVATE)
        own = self.AT_FOR.replace(" for %s harness", " for harness") % self.REPLACEMENT
        for said in (self.NAMES, REPLACED):
            with self.subTest(said=said):
                self.assert_kept_line(line, own, [("name", PRIVATE)], said, [("commit", INTERNAL, self.REPLACEMENT)])

    def test_the_scrub_line_is_not_taken_for_commit_ids_that_the_record_does_not_name(self):
        line = self.AT_FOR % (INTERNAL[:12], PRIVATE)
        own = self.AT_FOR.replace(" for %s harness", " for harness") % INTERNAL[:12]
        self.put_sources(("name", PRIVATE))
        self.write("lib/Src.v", ANTHROPIC + [line] + code("src", 40))
        self.copy_of_src([REPLACED, own])
        self.assert_refused(line, "%s (commit)" % INTERNAL[:12])

    def test_a_recorded_full_id_matches_the_prefix_the_source_prints(self):
        self.assert_kept_line(WITH_ID, WITHOUT_ID, [("commit", INTERNAL)])
        self.assert_kept_line(CARRIED % INTERNAL[:7], WITHOUT_ID, [("commit", INTERNAL)])
        self.assert_kept_line(CARRIED % INTERNAL, WITHOUT_ID, [("commit", INTERNAL)])
        self.assert_kept_line(CARRIED % INTERNAL[:12].upper(), WITHOUT_ID, [("commit", INTERNAL)])
        for why, printed, own in (("six digits", INTERNAL[:6], WITHOUT_ID),
                                  ("twelve digits, the last one changed", INTERNAL[:11] + "0", WITHOUT_ID),
                                  ("a letter touches the digits", "x" + INTERNAL[:12], WITHOUT_ID),
                                  ("a letter touches the whole id", "x" + INTERNAL, CARRIED % "x")):
            with self.subTest(why=why):
                line = CARRIED % printed
                self.put_sources(("commit", INTERNAL))
                self.write("lib/Src.v", ANTHROPIC + [line] + code("src", 40))
                self.copy_of_src([REMOVED, own])
                rc, out = self.apply(*self.both())
                self.assertEqual(rc, 0, out)
                self.assertEqual(self.read("lib/Copy.v").split("\n")[:5], ANTHROPIC + [line, REMOVED, own])

    def test_words_of_the_record_that_overlap_are_replaced_once(self):
        text = "(* Modified by: ab cd ef *)"
        self.assertEqual(mf.swapped(text, []), text)
        self.assertEqual(mf.swapped(text, [("ab cd", "Z"), ("cd ef", "Y")]), "(* Modified by: Z ef *)")
        self.assertEqual(mf.swapped(text, [("ab", "P"), ("ab cd", "Q")]), "(* Modified by: Q ef *)")
        self.assertEqual(mf.swapped(text, [("ab", "P"), ("ef", "R"), ("zz", "N")]), "(* Modified by: P cd R *)")

    def test_a_word_with_a_newline_in_the_record_goes_out_with_the_newline(self):
        line = "(* Modified by Theorem Labs, 2026-10: restated by %s\n   for this harness. *)" % PRIVATE
        own = "(* Modified by Theorem Labs, 2026-10: restated by for this harness. *)"
        self.assert_kept_line(line, own, [("name", PRIVATE + "\n   ")], self.NAMES)

    def test_a_preposition_goes_out_with_the_white_space_around_it(self):
        own = "(* Modified by Theorem Labs, 2026-10: made from lib/A: its lines 22-72. *)"
        for why, gap in (("two blanks", "  "), ("a tab", "\t"), ("a line end and an indent", "\n   ")):
            with self.subTest(why=why):
                line = "(* Modified by Theorem Labs, 2026-10: made from lib/A%sat%s%s: its lines 22-72. *)" % (
                    gap, gap, INTERNAL[:12])
                self.assert_kept_line(line, own, [("commit", INTERNAL)])

    def test_one_or_two_prepositions_go_out_with_the_id_and_not_three(self):
        line = "(* Modified by Theorem Labs, 2026-10: the tool set from at commit %s done. *)" % INTERNAL[:12]
        for why, own in (("two", "(* Modified by Theorem Labs, 2026-10: the tool set from done. *)"),
                         ("one", "(* Modified by Theorem Labs, 2026-10: the tool set from at done. *)")):
            with self.subTest(why=why):
                self.assert_kept_line(line, own, [("commit", INTERNAL)])
        with self.subTest(why="three"):
            self.put_sources(("commit", INTERNAL))
            self.write("lib/Src.v", ANTHROPIC + [line] + code("src", 40))
            self.copy_of_src([REMOVED, "(* Modified by Theorem Labs, 2026-10: the tool set done. *)"])
            self.assert_refused(line, "%s (commit)" % INTERNAL[:12])

    def test_words_in_parentheses_go_out_with_the_parentheses(self):
        both = "(* Modified by Theorem Labs, 2026-11: internal commit ids and internal names in comments removed. *)"
        form = "(* Modified by Theorem Labs, 2026-10: follows the shared form%s: four fields. *)"
        removed = [("commit", INTERNAL), ("name", PRIVATE)]
        self.assert_kept_line(form % (" (%s %s)" % (PRIVATE, INTERNAL[:12])), form % "", removed, both)
        self.assert_kept_line(form % (" (%s)" % INTERNAL[:12]), form % "", removed[:1], REMOVED)
        self.assert_kept_line(form % (" (%s)" % INTERNAL[:12]), form % " ()", removed[:1], REMOVED)
        for why, group in (("a word of the parentheses the record does not name", " (%s and more)" % INTERNAL[:12]),
                           ("two blanks between the words", " (%s  %s)" % (PRIVATE, INTERNAL[:12]))):
            with self.subTest(why=why):
                self.put_sources(*removed)
                self.write("lib/Src.v", ANTHROPIC + [form % group] + code("src", 40))
                self.copy_of_src([both, form % ""])
                self.assert_refused(form % group, "%s (commit)" % INTERNAL[:12])

    def test_words_in_parentheses_make_one_span_with_the_blanks_before_the_opening_one(self):
        self.assertEqual(mf.grouped("x  (ab) y", [(4, 6)]), [(1, 7)])
        self.assertEqual(mf.grouped("(ab) y", [(1, 3)]), [(0, 4)])
        self.assertEqual(mf.grouped("x foo (ab) y", [(2, 6), (7, 9)]), [(2, 6), (6, 10)])
        self.assertEqual(mf.grouped("x (ab cd) y", [(3, 5), (6, 8)]), [(1, 9)])
        self.assertEqual(mf.grouped("x (ab) cd y", [(3, 5), (7, 9)]), [(1, 6), (7, 9)])
        self.assertEqual(mf.grouped("x (ab  cd) y", [(3, 5), (7, 9)]), [(3, 5), (7, 9)])

    def test_a_replaced_word_that_the_copy_kept_is_kept(self):
        line = self.AT_FOR % (INTERNAL[:12], PRIVATE)
        own = self.AT_FOR.replace(" for %s harness", " for harness") % INTERNAL[:12]
        self.put_sources(("name", PRIVATE), replaced=[("commit", INTERNAL, self.REPLACEMENT)])
        self.write("lib/Src.v", ANTHROPIC + [line] + code("src", 40))
        self.copy_of_src([self.NAMES, own])
        rc, out = self.apply(*self.sources())
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.read("lib/Copy.v").split("\n")[:4], ANTHROPIC + [own, self.NAMES])

    OTHER_ID = "b" * 40
    PORTED = "(* Modified by Theorem Labs, 2026-10: ported at %s. *)"

    def test_one_own_line_takes_the_place_of_one_source_line_only(self):
        self.put_sources(("commit", INTERNAL), ("commit", self.OTHER_ID))
        self.write("lib/Src.v", ANTHROPIC + [self.PORTED % self.OTHER_ID[:12], self.PORTED % INTERNAL[:12]]
                   + code("src", 40))
        self.copy_of_src([REMOVED, "(* Modified by Theorem Labs, 2026-10: ported. *)"])
        self.assert_refused(self.PORTED % INTERNAL[:12], "%s (commit)" % INTERNAL[:12])

    def test_an_own_copied_from_line_in_the_far_origin_s_place_holds_back_the_made_from_line(self):
        origin_line = ("(* Modified by Theorem Labs, 2026-10: copied from %s at %s, with its module paths changed. *)"
                       % (far("lib/O.v"), INTERNAL[:12]))
        own_line = ("(* Modified by Theorem Labs, 2026-10: copied from %s, with its module paths changed. *)"
                    % far("lib/O.v"))
        self.put_far("lib/O.v", ANTHROPIC + [origin_line] + code("far", 10))
        self.write("lib/Copy.v", [REMOVED, own_line, relocated(far("lib/O.v"))] + code("near", 10))
        self.born(Copy=2, Src=1)
        self.put_sources(("commit", INTERNAL))
        for extra in ((), self.sources()):
            with self.subTest(record=bool(extra)):
                rc, out = self.run_plain(*extra)
                self.assertEqual(rc, 0, out)
                row = next(r for r in self.rows(os.path.join(self.top, "out.tsv")) if r[0] == "lib/Copy.v")
                self.assertEqual(row[7], "-", out)

    PLAIN = "(* Modified by Theorem Labs, 2026-10: ported. *)"

    def test_an_own_line_that_is_exactly_the_source_s_line_takes_its_place_before_one_with_the_id_taken_out(self):
        self.put_sources(("commit", INTERNAL))
        self.copy_of_src([REMOVED, WITH_ID, WITHOUT_ID])
        self.assert_refused(WITH_ID, "%s (commit)" % INTERNAL[:12])
        rc, out = self.apply("--publication-matcher", self.matcher)
        self.assertEqual(rc, 1, out)

    def test_an_own_line_that_is_exactly_a_later_source_line_stands_there_once(self):
        self.put_sources(("commit", INTERNAL))
        self.write("lib/Src.v", ANTHROPIC + [self.PORTED % INTERNAL[:12], self.PLAIN] + code("src", 40))
        self.copy_of_src([REMOVED, self.PLAIN])
        rc, out = self.apply(*self.sources())
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.read("lib/Copy.v").split("\n")[:5],
                         ANTHROPIC + [self.PORTED % INTERNAL[:12], self.PLAIN, REMOVED])

    def test_every_case_of_up_to_three_source_lines_and_three_own_lines_of_four_kinds(self):
        # taken_lines is join's step, and join refuses the run when the matcher refuses a word of a line it takes
        idline = self.PORTED % INTERNAL[:12]
        other = "(* Modified by Theorem Labs, 2026-10: checked by %s. *)" % PRIVATE
        matchers = {}
        for name, private in (("ids", "zz-no-such-name-zz"), ("ids and names", PRIVATE)):
            exec(MATCHER.format(internal=INTERNAL, private=private), matchers.setdefault(name, {}))
        replaced = [("commit", INTERNAL, self.REPLACEMENT)]
        configs = (("a source row", {}, REMOVED, self.PLAIN, False),
                   ("a removed commit", {"removed": [("commit", INTERNAL)]}, REMOVED, self.PLAIN, True),
                   ("a replaced commit", {"replaced": replaced}, REPLACED, self.PORTED % self.REPLACEMENT, True),
                   ("a replaced commit, the copy's line without it", {"replaced": replaced}, REPLACED, self.PLAIN,
                    False),
                   ("an ambiguous row and a removed commit", {"removed": [("commit", INTERNAL)], "ambiguous": True},
                    REMOVED, self.PLAIN, True),
                   ("an ambiguous row", {"ambiguous": True}, REMOVED, self.PLAIN, False),
                   ("a removed name, the copy's line without the id", {"removed": [("name", PRIVATE)]}, self.NAMES,
                    self.PLAIN, False))
        cases, failures = 0, []
        for config, rows, said, form, matches in configs:
            self.put_sources(*rows.get("removed", []), replaced=rows.get("replaced", ()),
                             ambiguous=rows.get("ambiguous", False))
            record = mf.copy_sources_of(self.record_file, self.layout.root_dir).get("lib/Copy.v")
            named = [w for _k, w in record[0]] + [w for _k, w, _n in record[1]] if record else []
            kinds = (idline, form, said, other)
            shapes = [list(s) for n in range(4) for s in itertools.product(kinds, repeat=n)]
            for source, own in itertools.product(shapes, repeat=2):
                cases += 1
                lines = ANTHROPIC + source
                got = [mf.taken_lines(lines, own), mf.taken_lines(lines, own, record)]
                want, free, untaken = list(lines), list(own), []
                if record and said in own:
                    for i, x in enumerate(lines):
                        if x in free:
                            free.remove(x)
                        else:
                            untaken.append(i)
                    for i in untaken:
                        if matches and lines[i] == idline and form in free:
                            free.remove(form)
                            want[i] = form
                bad = [] if got[0] == (lines, [y for y in own if y not in lines]) else ["without the record"]
                bad += [] if got[1] == (want, [y for y in own if y not in want]) else ["with it"]
                for name, ns in matchers.items():
                    words = [[w for x in taken for w, _k in ns["refused"](x)] for taken, _under in got]
                    if [w for w in words[0] if not any(x.startswith(w.lower()) for x in named)] and not words[1]:
                        bad.append("matcher of %s: no refusal with the record" % name)
                    if not words[1] and [w for w in words[0] if any(w in x for x in got[1][0] + got[1][1])]:
                        bad.append("matcher of %s: a word refused without the record written with it" % name)
                if bad:
                    failures.append((config, source, own, bad, got[1]))
        self.assertEqual(cases, 7 * 85 * 85)
        self.assertEqual(len(failures), 0, "cases failing by each property: %r; the first: %r" % (
            collections.Counter(b for f in failures for b in f[3]), failures[:1]))

    def test_apply_with_the_record_moves_doubles_and_drops_no_line_of_a_copy(self):
        named = "(* Modified by Theorem Labs, 2026-10: restated by %s for this harness. *)"
        kinds = (("a source row alone", {}, [WITH_ID], [WITH_ID], []),
                 ("a removed commit", {"removed": [("commit", INTERNAL)]}, [WITH_ID], [WITHOUT_ID], [REMOVED]),
                 ("a removed name", {"removed": [("name", PRIVATE)]}, [named % PRIVATE],
                  ["(* Modified by Theorem Labs, 2026-10: restated by for this harness. *)"], [self.NAMES]),
                 ("a replaced commit", {"replaced": [("commit", INTERNAL, self.REPLACEMENT)]},
                  [self.AT % INTERNAL[:12]], [self.AT % self.REPLACEMENT], [REPLACED]),
                 ("an ambiguous row and a removed commit", {"removed": [("commit", INTERNAL)], "ambiguous": True},
                  [WITH_ID], [WITHOUT_ID], [REMOVED]),
                 ("an own line for the first of two lines that differ only in recorded ids",
                  {"removed": [("commit", INTERNAL), ("commit", self.OTHER_ID)]},
                  [self.PORTED % INTERNAL[:12], self.PORTED % self.OTHER_ID[:12]],
                  [self.PORTED % "", self.PORTED % self.OTHER_ID[:12]], [REMOVED]))
        copied = ("(* Modified by Theorem Labs, 2026-10: copied from %s, with its module paths changed. *)"
                  % far("lib/O.v"))
        origins = (("the rule", [], code("src", 40), True),
                   ("its named origin in the unit", [], [relocated("lib/Src.v")] + code("own", 10), False),
                   ("its named origin in another fuzz target", [copied],
                    [relocated(far("lib/O.v"))] + code("near", 10), False))
        fixtures = 0
        for kind, rows, lines, own, said in kinds:
            for origin, more, rest, rule in origins:
                with self.subTest(kind=kind, origin=origin):
                    fixtures += 1
                    self.put_sources(*rows.get("removed", []), replaced=rows.get("replaced", ()),
                                     ambiguous=rows.get("ambiguous", False))
                    self.write("lib/Src.v", ANTHROPIC + lines + [TRAIL] + code("src", 40))
                    self.put_far("lib/O.v", ANTHROPIC + lines + [TRAIL] + code("far", 10))
                    self.born(Copy=2, Src=1)
                    assert_written_as_it_was(self, {"lib/Copy.v": (own + [TRAIL] + said + more, rest, rule)},
                                             self.sources())
        with self.subTest(kind="the origin's own `copied from` line, carried"):
            fixtures += 1
            self.put_sources(("commit", INTERNAL))
            self.put_far("lib/O.v", ANTHROPIC + [copied.replace(", with", " at %s, with" % INTERNAL[:12]), TRAIL]
                         + code("far", 10))
            assert_written_as_it_was(self, {"lib/Copy.v": ([copied, TRAIL, REMOVED],
                                                           [relocated(far("lib/O.v"))] + code("near", 10), False)},
                                     self.sources())
        self.assertEqual(fixtures, 19)

    def test_an_ambiguous_row_is_read_and_changes_nothing(self):
        self.copy_of_src([REMOVED, WITHOUT_ID])
        self.put_sources(ambiguous=True)
        self.assert_refused(WITH_ID, "%s (commit)" % INTERNAL[:12])
        rc, out = self.refresh("--apply", *self.sources())
        self.assertEqual(rc, 0, out)
        made = next(r for r in self.rows() if r[0] == "lib/Copy.v")[7]
        self.assertEqual(self.read("lib/Copy.v"),
                         "\n".join(ANTHROPIC + [WITH_ID, REMOVED, WITHOUT_ID, made] + code("src", 40)) + "\n")
        rc, out = self.check(*self.sources())
        self.assertEqual(rc, 0, out)

    def test_an_ambiguous_row_of_the_same_tree_form_is_read(self):
        # `-` for the commit that added the copy: the form the copy check writes when that is the squash commit, for a
        # copy that two donors hold with different blocks
        row = f"ambiguous\t#9\t{COPY}\t-\t-\t-\ttheorem-own: demo/d1, demo/d2\t-\t-\n"
        self.put_sources(text=mf.COPY_SOURCES_HEADER + "\n" + row)
        self.assertTrue(mf.copy_sources_row_ok(row.rstrip("\n").split("\t")))
        self.assertEqual(mf.copy_sources_of(self.record_file, self.layout.root_dir), {})
        self.born(Src=1)
        rc, out = self.check(*self.sources())
        self.assertEqual(rc, 0, out)

    def test_the_removed_rows_of_an_ambiguous_copy_apply_as_any_removed_row_does(self):
        self.put_sources(("commit", INTERNAL), ambiguous=True)
        self.copy_of_src([REMOVED, WITHOUT_ID])
        rc, out = self.apply(*self.both())
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.read("lib/Copy.v").split("\n")[:4], ANTHROPIC + [WITHOUT_ID, REMOVED])

    def test_copy_sources_of_unescapes_a_newline_in_a_word_and_in_a_replacement(self):
        path = os.path.join(self.top, "escaped.tsv")
        removed = "removed\t#1\t%s\t-\t-\t-\t-\tname\ta\\nb\n" % COPY
        replaced = "replaced\t#1\t%s\t-\t-\t-\tx\\ny\tcommit\t%s\n" % (COPY, INTERNAL)
        with open(path, "w", encoding="utf-8") as f:
            f.write(mf.COPY_SOURCES_HEADER + "\n" + removed + replaced)
        self.assertEqual(mf.copy_sources_of(path, self.layout.root_dir),
                         {"lib/Copy.v": ([("name", "a\nb")], [("commit", INTERNAL, "x\ny")])})

    def test_copy_sources_of_reads_a_removed_comment_row_as_no_licence_line_word(self):
        path = os.path.join(self.top, "comment.tsv")
        comment = "removed\t#1\t%s\t-\t-\t-\t-\tcomment\t (an older statement, 2025)\n" % COPY
        name = "removed\t#1\t%s\t-\t-\t-\t-\tname\tTEAM-X, \n" % COPY
        with open(path, "w", encoding="utf-8") as f:
            f.write(mf.COPY_SOURCES_HEADER + "\n" + comment + name)
        self.assertTrue(mf.copy_sources_row_ok(comment.rstrip("\n").split("\t")))
        self.assertEqual(mf.copy_sources_of(path, self.layout.root_dir),
                         {"lib/Copy.v": ([("name", "TEAM-X, ")], [])})

    def test_listing_rows_are_valid_but_not_generator_removal_words(self):
        row = f"removed\t#1\t{COPY}\t-\t-\t-\t-\tlisting\t, Z_to_bv 32 0x01490533\\n"
        self.put_sources(text=mf.COPY_SOURCES_HEADER + "\n" + row + "\n")
        self.assertTrue(mf.copy_sources_row_ok(row.split("\t")))
        replaced = ["replaced", "#1", COPY, "-", "-", "-", "new", "listing", "old"]
        self.assertFalse(mf.copy_sources_row_ok(replaced))
        self.assertEqual(mf.copy_sources_of(self.record_file, self.layout.root_dir), {})
        self.born(Src=1)
        rc, out = self.check(*self.sources())
        self.assertEqual(rc, 0, out)

    def test_copy_sources_of_reads_the_example_record(self):
        got = mf.copy_sources_of(EXAMPLE, "projects/p/h/proofs")
        self.assertEqual(got, {
            "lib/Kinds.v": ([("commit", "8" * 40), ("agent", " (AGENT-A 01:00Z / 01:05Z)"),
                             ("agent", "AGENT-B's\n   ")], []),
            "lib/Name.v": ([("name", "TEAM-X, ")], []),
            "lib/Rep.v": ([], [("commit", "3" * 40, "example/proofs@" + "a" * 12)])})
        self.assertEqual(mf.copy_sources_of(EXAMPLE, "projects/other/fuzz_other/proofs"), {})
        # --record and --check take the whole file, the ambiguous row and rows of other units among its rows
        self.born(Src=1)
        rc, out = self.refresh("--apply", "--copy-sources", EXAMPLE)
        self.assertEqual(rc, 0, out)
        rc, out = self.check("--copy-sources", EXAMPLE)
        self.assertEqual(rc, 0, out)

    def test_a_record_of_another_form_is_refused_with_exit_4(self):
        self.copy_of_src([REMOVED, WITHOUT_ID])
        row = "removed\t#1\t%s\t-\t-\t-\t-\t%s\t%s\n"
        rep = "replaced\t#1\t%s\t%s\t-\t-\t%s\t%s\t%s\n"
        amb = "ambiguous\t#1\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n"
        head = mf.COPY_SOURCES_HEADER + "\n"
        for why, text in (("no header", row % (COPY, "commit", INTERNAL[:12])),
                          ("comment lines alone", "# a comment alone\n"),
                          ("an empty record", ""),
                          ("a kind that is no kind of the form", head + row % (COPY, "colour", "x")),
                          ("a removed row with no word", head + row % (COPY, "commit", "-")),
                          ("a removed row with an empty word", head + row % (COPY, "commit", "")),
                          ("a copy outside a fuzz target's proofs", head + row % ("lib/Copy.v", "commit", "x")),
                          ("a row of eight columns", head + "removed\t#1\t%s\t-\t-\t-\tcommit\tx\n" % COPY),
                          ("a row of ten columns", head + "removed\t#1\t%s\t-\t-\t-\t-\tcommit\tx\ty\n" % COPY),
                          ("a row that is no row of the record's form",
                           head + "dropped\t#1\t%s\t-\t-\t-\t-\tcommit\tx\n" % COPY),
                          ("a row of no known name with an ambiguous row's columns",
                           head + (amb % (COPY, "-", "3" * 40, "-", "how: a", "-", "-")).replace(
                               "ambiguous", "dropped", 1)),
                          ("a source row with a kind and a word",
                           head + "source\t#1\t%s\tlib/Src.v\t%s\t%s\t-\tcommit\tx\n" % (COPY, "1" * 40, "2" * 64)),
                          ("a removed row with a value in one of its four `-` columns",
                           head + "removed\t#1\t%s\tlib/Src.v\t-\t-\t-\tcommit\tx\n" % COPY),
                          ("a replaced row with no replacement", head + rep % (COPY, "-", "-", "commit", "x")),
                          ("a replaced row with an empty replacement", head + rep % (COPY, "-", "", "commit", "x")),
                          ("a replaced row with a kind that is no kind of the form",
                           head + rep % (COPY, "-", "y", "colour", "x")),
                          ("a replaced row with no word", head + rep % (COPY, "-", "y", "commit", "-")),
                          ("a replaced row with an empty word", head + rep % (COPY, "-", "y", "commit", "")),
                          ("a replaced row with a source path", head + rep % (COPY, "lib/Src.v", "y", "commit", "x")),
                          ("a replaced row of eight columns", head + "replaced\t#1\t%s\t-\t-\ty\tcommit\tx\n" % COPY),
                          ("an ambiguous row with a short commit",
                           head + amb % (COPY, "-", "3" * 12, "-", "how: a", "-", "-")),
                          ("an ambiguous row with a commit that is no hex",
                           head + amb % (COPY, "-", "z" * 40, "-", "how: a", "-", "-")),
                          ("an ambiguous row with a source path",
                           head + amb % (COPY, "lib/Src.v", "3" * 40, "-", "how: a", "-", "-")),
                          ("an ambiguous row with a hash",
                           head + amb % (COPY, "-", "3" * 40, "2" * 64, "how: a", "-", "-")),
                          ("an ambiguous row with no account of its candidates",
                           head + amb % (COPY, "-", "3" * 40, "-", "-", "-", "-")),
                          ("an ambiguous row with an empty account",
                           head + amb % (COPY, "-", "3" * 40, "-", "", "-", "-")),
                          ("an ambiguous row with a kind and a word",
                           head + amb % (COPY, "-", "3" * 40, "-", "how: a", "commit", "x"))):
            says = {"no header": "line 1 is not the header %r", "comment lines alone": "it has no header %r",
                    "an empty record": "it has no header %r"}.get(why)
            says = (says % mf.COPY_SOURCES_HEADER if says else "line 2 is not a `source`, `removed`, `replaced` or "
                    "`ambiguous` row of the record's form: %r" % text[len(head):].rstrip("\n"))
            with self.subTest(why=why):
                self.put_sources(text=text)
                before = self.snapshot()
                for run in (lambda: self.apply(*self.sources()), lambda: self.check(*self.sources())):
                    rc, out = run()
                    self.assertEqual(rc, 4, out)
                    self.assertIn("copy-sources.tsv cannot be read: " + says, out)
                self.assertEqual(self.snapshot(), before)

    EXITS = ("import sys\n\n\nclass Exits(Exception):\n    def __str__(self):\n        sys.exit(0)\n\n\n"
             "class ExitingWord(str):\n    def __str__(self):\n        sys.exit(0)\n\n\n"
             "class ExitingText(Exception):\n    def __str__(self):\n        return ExitingWord('x')\n\n\n")

    def test_a_matcher_that_cannot_be_loaded_is_refused_with_exit_4(self):
        self.put_sources(("commit", INTERNAL[:12]))
        self.copy_of_src([REMOVED, WITHOUT_ID])
        before = self.snapshot()
        for why, text, says in (
                ("no such file", None, "FileNotFoundError: [Errno 2] No such file or directory: %r" % self.matcher),
                ("an error while it loads", "raise RuntimeError('the case')\n", "RuntimeError: the case"),
                ("an exit while it loads", "import sys\nsys.exit(0)\n", "SystemExit: 0"),
                ("an error whose text exits while it loads", self.EXITS + "raise Exits()\n", "Exits"),
                ("no refused", "REFUSED = []\n", "ImportError: it has no callable refused"),
                ("a refused that is no function", "refused = 1\n", "ImportError: it has no callable refused")):
            with self.subTest(why=why):
                if text is None:
                    os.remove(self.matcher)
                else:
                    self.put_matcher(text)
                rc, out = self.apply(*self.both())
                self.assertEqual(rc, 4, out)
                self.assertIn(self.LOADS % (self.matcher, says), out)
                self.assertEqual(self.snapshot(), before)

    def test_a_matcher_that_fails_on_a_line_stops_the_run_with_exit_4(self):
        self.put_sources()
        self.copy_of_src([])
        before = self.snapshot()
        for why, body, says in (("it raises", "raise ValueError('the case')", "ValueError: the case"),
                                ("it exits", "raise SystemExit(0)", "SystemExit: 0"),
                                ("it raises an error whose text exits", "raise Exits()", "Exits"),
                                ("no (word, kind) pairs", "return [(0, 1, 'commit')]",
                                 "it gives [(0, 1, 'commit')]" + self.NO_LIST),
                                ("a word that is no string", "return [(0, 'commit')]",
                                 "it gives [(0, 'commit')]" + self.NO_LIST),
                                ("a word whose text exits", "return [(ExitingWord('x'), 'commit')]", "SystemExit: 0"),
                                ("no list", "return 7", "it gives 7" + self.NO_LIST)):
            with self.subTest(why=why):
                self.put_matcher(self.EXITS + "def refused(text):\n    %s\n" % body)
                rc, out = self.apply(*self.both())
                self.assertEqual(rc, 4, out)
                self.assertIn(self.FAILS % (self.matcher, ANTHROPIC[0], says), out)
                self.assertEqual(self.snapshot(), before)

    def assert_matcher_stops_the_run(self, text, *says):
        """--apply with the record and the matcher whose module is text exits 4, saying each of says, and writes
        nothing."""
        self.put_sources(("commit", INTERNAL[:12]))
        self.copy_of_src([REMOVED, WITHOUT_ID])
        self.put_matcher(text)
        before = self.snapshot()
        rc, out = self.apply(*self.both())
        self.assertEqual(rc, 4, out)
        for x in says:
            self.assertIn(x, out)
        self.assertEqual(self.snapshot(), before)

    FAILS = "made_from.py: refusing the run: the publication matcher %s fails on the line %s (%s)"
    LOADS = "made_from.py: refusing the run: the publication matcher %s cannot be loaded: %s"
    NO_LIST = ", no list of (word, kind) pairs of strings"

    def test_a_matcher_whose_error_gives_a_text_that_exits_stops_the_run_with_exit_4(self):
        self.assert_matcher_stops_the_run(self.EXITS + "def refused(text):\n    raise ExitingText()\n",
                                          self.FAILS % (self.matcher, ANTHROPIC[0], "ExitingText"))

    def test_a_matcher_that_raises_such_an_error_while_it_loads_is_refused_with_exit_4(self):
        self.assert_matcher_stops_the_run(self.EXITS + "raise ExitingText()\n",
                                          self.LOADS % (self.matcher, "ExitingText"))

    def test_a_matcher_that_gives_a_dict_stops_the_run_with_exit_4(self):
        self.assert_matcher_stops_the_run("def refused(text):\n    return {'ab': 'commit'}\n",
                                          self.FAILS % (self.matcher, ANTHROPIC[0], "it gives {'ab': 'commit'}"
                                                        + self.NO_LIST))

    def test_a_matcher_that_gives_strings_for_pairs_stops_the_run_with_exit_4(self):
        self.assert_matcher_stops_the_run("def refused(text):\n    return ['ab']\n",
                                          self.FAILS % (self.matcher, ANTHROPIC[0], "it gives ['ab']" + self.NO_LIST))

    def test_a_matcher_that_gives_a_generator_stops_the_run_with_exit_4(self):
        # the generator's text holds its address, so the reason is asserted on each side of it
        self.assert_matcher_stops_the_run("def refused(text):\n    yield ('ab', 'commit')\n",
                                          self.FAILS[:-1] % (self.matcher, ANTHROPIC[0], "it gives <generator object "
                                                             "refused at 0x"), self.NO_LIST + ")")

    def test_a_keyboard_interrupt_in_the_matcher_is_never_taken_for_its_fault(self):
        self.put_sources(("commit", INTERNAL[:12]))
        self.copy_of_src([REMOVED, WITHOUT_ID])
        before = self.snapshot()
        interrupts = "class Interrupts(Exception):\n    def __str__(self):\n        raise KeyboardInterrupt\n\n\n"
        for why, text in (("refused raises it", "def refused(text):\n    raise KeyboardInterrupt\n"),
                          ("the text of an error refused raises raises it",
                           interrupts + "def refused(text):\n    raise Interrupts()\n"),
                          ("the module raises it while it loads", "raise KeyboardInterrupt\n")):
            with self.subTest(why=why):
                self.put_matcher(text)
                with self.assertRaises(KeyboardInterrupt):
                    self.apply(*self.both())
                self.assertEqual(self.snapshot(), before)

    def test_the_own_line_with_the_replaced_id_replaced_takes_the_place_before_the_one_that_keeps_it(self):
        # lib/Copy.v holds two own lines for lib/Src.v's line, each with the removed name taken out: one with the
        # replaced commit id replaced, and one with it kept
        line = self.AT_FOR % (INTERNAL[:12], PRIVATE)
        own = self.AT_FOR.replace(" for %s harness", " for harness")
        swapped, kept = own % self.REPLACEMENT, own % INTERNAL[:12]
        self.put_sources(("name", PRIVATE), replaced=[("commit", INTERNAL, self.REPLACEMENT)])
        self.write("lib/Src.v", ANTHROPIC + [line] + code("src", 40))
        self.copy_of_src([self.NAMES, swapped, kept])
        rc, out = self.apply(*self.sources())
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.read("lib/Copy.v").split("\n")[:5], ANTHROPIC + [swapped, self.NAMES, kept])

    def test_the_commit_ids_sentence_does_not_cover_a_name_taken_out_beside_them(self):
        # the record removes a commit id and a name; lib/Copy.v carries the sentence that names commit ids alone, and
        # the line with both taken out: no line names both kinds, so the source's line is taken
        line = "(* Modified by Theorem Labs, 2026-10: ported at %s by %s. *)" % (INTERNAL[:12], PRIVATE)
        self.put_sources(("commit", INTERNAL[:12]), ("name", PRIVATE))
        self.write("lib/Src.v", ANTHROPIC + [line] + code("src", 40))
        self.copy_of_src([REPLACED, "(* Modified by Theorem Labs, 2026-10: ported. *)"])
        self.assert_refused(line, "%s (commit), %s (name)" % (INTERNAL[:12], PRIVATE))

    def test_a_word_at_the_start_of_the_text_is_found(self):
        self.assertEqual(mf.word_spans("ab cd", ["ab"]), [(0, 2)])

    def test_each_of_two_adjacent_places_of_a_one_character_word_is_found(self):
        self.assertEqual(mf.word_spans("(* xx *)", ["x"]), [(3, 4), (4, 5)])

    def test_two_adjacent_replaced_words_are_both_replaced(self):
        self.assertEqual(mf.swapped("(* abcd *)", [("ab", "P"), ("cd", "Q")]), "(* PQ *)")

    def test_the_own_line_with_the_word_alone_taken_out_takes_the_place_before_the_one_without_its_parentheses(self):
        # lib/Copy.v holds two own lines for lib/Src.v's line: one with the id alone taken out, one with the id and its
        # parentheses
        form = "(* Modified by Theorem Labs, 2026-10: follows the shared form%s: four fields. *)"
        alone, grouped = form % " ()", form % ""
        self.put_sources(("commit", INTERNAL))
        self.write("lib/Src.v", ANTHROPIC + [form % (" (%s)" % INTERNAL[:12])] + code("src", 40))
        self.copy_of_src([REMOVED, grouped, alone])
        rc, out = self.apply(*self.sources())
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.read("lib/Copy.v").split("\n")[:5], ANTHROPIC + [alone, REMOVED, grouped])

    def test_a_record_that_is_missing_or_not_utf8_is_refused_with_exit_4(self):
        self.copy_of_src([REMOVED, WITHOUT_ID])
        for why, data, says in (("no such file", None, "copy-sources.tsv is missing"),
                                ("a byte that is not UTF-8", b"\xff\xfe" + mf.COPY_SOURCES_HEADER.encode() + b"\n",
                                 "copy-sources.tsv cannot be read: 'utf-8' codec can't decode byte 0xff in position 0: "
                                 "invalid start byte")):
            with self.subTest(why=why):
                if data is None:
                    with contextlib.suppress(FileNotFoundError):
                        os.remove(self.record_file)
                else:
                    with open(self.record_file, "wb") as f:
                        f.write(data)
                before = self.snapshot()
                for run in (lambda: self.apply(*self.sources()), lambda: self.check(*self.sources())):
                    rc, out = run()
                    self.assertEqual(rc, 4, out)
                    self.assertIn(says, out)
                self.assertEqual(self.snapshot(), before)

    def test_only_apply_takes_the_matcher(self):
        self.put_sources()
        for args in ((self.layout.record, "--record"), ("--check",), ("--top", self.top, "out.tsv")):
            with self.subTest(args=args):
                rc, out = self.cli(*args, "--publication-matcher", self.matcher)
                self.assertEqual(rc, 2, out)
                self.assertIn("--publication-matcher is read only by --apply's refusal: it takes --apply", out)

    def test_check_gives_the_record_to_each_of_its_runs(self):
        self.put_sources(("commit", INTERNAL[:12]))
        self.copy_of_src([REMOVED, WITHOUT_ID])
        real, runs = subprocess.Popen, []

        def popen(cmd, *args, **kwargs):
            if isinstance(cmd, list) and cmd[1:2] == ["-I"]:
                runs.append(cmd)
            return real(cmd, *args, **kwargs)

        with mock.patch.object(mf.subprocess, "Popen", popen):
            rc, out = self.call("--check", "--top", self.top, "--copy-sources", os.path.relpath(self.record_file))
        self.assertEqual(rc, 1, out)
        self.assertEqual(len(runs), 2, out)
        for cmd in runs:
            self.assertIn("--copy-sources", cmd, cmd)
            self.assertEqual(cmd[cmd.index("--copy-sources") + 1], self.record_file, cmd)

    def test_without_either_option_a_run_is_as_on_a_release_tree(self):
        # the scratch checkout holds the generator, the lexer and the unit, and no publication tool, as a release's
        # tree holds none
        self.copy_of_src([REMOVED, WITHOUT_ID])
        rc, out = self.refresh("--apply")
        self.assertEqual(rc, 0, out)
        made = next(r for r in self.rows() if r[0] == "lib/Copy.v")[7]
        self.assertEqual(self.read("lib/Copy.v"),
                         "\n".join(ANTHROPIC + [WITH_ID, REMOVED, WITHOUT_ID, made] + code("src", 40)) + "\n")
        rc, out = self.check()
        self.assertEqual(rc, 0, out)
        self.assert_a_second_apply_changes_nothing()

    def test_the_shipped_generator_names_no_internal_folder(self):
        # a release carries dev/licence/made_from.py and its fixed block, which every unit file holds
        with open(SCRIPT, encoding="utf-8") as f:
            text = f.read()
        self.assertNotIn("dev/stream", text)
        self.assertNotIn("dev/stream", mf.FIXED_BLOCK)


class ExampleRecordCopies(Tree):
    """The copies that copy-sources-example.tsv names, in a unit projects/p/h made for them."""
    unit = ("p", "h")

    def test_apply_with_the_example_record_moves_doubles_and_drops_no_line(self):
        copies = {}
        for name, line, own, said in (
                ("Kinds", ("(* Modified by Theorem Labs, 2026-10: ported at %s (AGENT-A 01:00Z / 01:05Z) by AGENT-B's\n"
                           "   team. *)" % ("8" * 12)), "(* Modified by Theorem Labs, 2026-10: ported by team. *)",
                 ["(* Modified by Theorem Labs, 2026-11: internal commit ids and agent ids in comments removed. *)"]),
                ("Name", "(* Modified by Theorem Labs, 2026-10: restated for TEAM-X, the harness. *)",
                 "(* Modified by Theorem Labs, 2026-10: restated for the harness. *)",
                 ["(* Modified by Theorem Labs, 2026-11: internal names in comments removed. *)"]),
                ("Rep", "(* Modified by Theorem Labs, 2026-10: ported at %s; restated. *)" % ("3" * 12),
                 "(* Modified by Theorem Labs, 2026-10: ported at example/proofs@%s; restated. *)" % ("a" * 12),
                 [REPLACED]),
                ("Amb", TRAIL.replace("checked again", "kept"), TRAIL.replace("checked again", "kept"), [])):
            self.write("lib/S%s.v" % name, ANTHROPIC + [line, TRAIL] + code(name.lower(), 40))
            copies["lib/%s.v" % name] = ([own, TRAIL] + said, code(name.lower(), 40), True)
        self.born(Kinds=2, Name=2, Rep=2, Amb=2, SKinds=1, SName=1, SRep=1, SAmb=1)
        assert_written_as_it_was(self, copies, ("--copy-sources", EXAMPLE))



class HistoryNamed(Tree):
    """A history row whose source carries no licence lines yet: no KeyError; the named file waits until its source is
    licensed in the run and is then made from it, and when the source never is, the wait fails at the end and the rule
    decides the file."""

    def setUp(self):
        super().setUp()
        self.write("lib/Src.v", ANTHROPIC + code("src", 40))
        self.write("lib/Mid.v", code("src", 40))      # made from lib/Src.v by the rule
        self.write("lib/Early.v", code("early", 12))  # shares nothing: the rule finds it written here
        self.write("lib/Own.v", code("own", 10))      # written here, and never takes lines
        self.born(Early=2, Mid=2, Own=2, Src=1)

    def name(self, path, source):
        self.put(self.layout.history, "path\tsource\n%s\t%s\n" % (path, source))

    def test_source_that_never_takes_lines(self):
        self.name("lib/Early.v", "lib/Own.v")
        rc, out = self.run_plain()
        self.assertEqual(rc, 0, out)
        self.assertNotIn("KeyError", out)
        self.assertEqual(self.decisions(os.path.join(self.top, "out.tsv"))["lib/Early.v"], "written here")

    def test_source_licensed_later_in_the_run(self):
        # lib/Early.v comes before lib/Mid.v in path order; its history row waits until lib/Mid.v is licensed, by the
        # rule, and then decides it, whatever the rule finds for it
        self.name("lib/Early.v", "lib/Mid.v")
        rc, out = self.apply()
        self.assertEqual(rc, 0, out)
        rows = {r[0]: r for r in self.rows(os.path.join(self.top, "out.tsv"))}
        self.assertEqual(rows["lib/Mid.v"][5:7], ["lib/Src.v", "made from (block)"])
        copied = ("(* Modified by Theorem Labs, 2026-11: copied from proofs/demo/fuzz_demo/lib/Src.v, with only its "
                  "comments or blank lines changed. *)")
        made = ("(* Modified by Theorem Labs, 2026-11: made from proofs/demo/fuzz_demo/lib/Mid.v; 12 of its 12 lines "
                "of code are new or changed and 40 lines of the source are left out. *)")
        self.assertEqual(rows["lib/Early.v"][5:], ["lib/Mid.v", "made from (history)", made])
        self.assertEqual(rows["lib/Early.v"][3], "12")
        self.assertEqual(self.read("lib/Mid.v"), "\n".join(ANTHROPIC + [copied] + code("src", 40)) + "\n")
        self.assertEqual(self.read("lib/Early.v"), "\n".join(ANTHROPIC + [copied, made] + code("early", 12)) + "\n")


def derived(path):
    """derive_y.py's note of its first form, in a `Modified by` line, as curl/fuzz_fnmatch's copies carry it."""
    return ("(* Modified by Theorem Labs, 2026-11: derived from %s of this library by derive_y.py: module names "
            "A.Axyz -> AU.Yxyz. *)" % path)


def relocated(path):
    """A relocation's comment, as curl/fuzz_fnmatch's lib/A/Prog/ files open with it."""
    return "(* Relocated from %s (the plain image) to the ASan image (fuzz_demo.asan): module paths changed. *)" % path


class Origins(unittest.TestCase):
    """What names a file's origin, read from its text alone (origins_named), and a file of another fuzz target
    (far_named, OSSV-552's R4)."""

    def named(self, *lines):
        return mf.origins_named("\n".join(list(lines) + code("x", 2)), UNIT)

    def there(self, *lines):
        return mf.far_named("\n".join(list(lines) + code("x", 2)), UNIT)

    def test_derive_y_first_form_far_down_and_split_over_lines(self):
        # read however far down the opening comments go (lib/AU/YFk0g.v of curl/fuzz_fnmatch has its derive_y line at
        # line 90), below a comment that is no licence line, and the words may be split by any blanks
        notes = ["(* A note of the copy step, number %d. *)" % n for n in range(12)]
        self.assertEqual(self.named(OWN, *notes, "(* Modified by Theorem Labs, 2026-11: derived from",
                                    "   lib/A/X.v of this", "   library by derive_y.py: module names. *)"),
                         ["lib/A/X.v"])
        self.assertEqual(self.named(derived("lib/A/X.v")), ["lib/A/X.v"])
        self.assertEqual(self.named("(* derived from lib/A/X.v of this library, by derive_y.py *)"), [])

    def test_derive_y_first_form_without_the_generator_s_name(self):
        self.assertEqual(self.named("(* Modified by Theorem Labs, 2026-10: derived from lib/A/X.v of this library: "
                                    "module names A.Axyz -> AU.Yxyz. *)"), ["lib/A/X.v"])
        self.assertEqual(self.named("(* Modified by Theorem Labs, 2026-10: derived from", "   lib/A/X.v of this",
                                    "   library: module names. *)"), ["lib/A/X.v"])
        self.assertEqual(self.named("(* Modified by Theorem Labs, 2026-10: derived from lib/A/X.v of this library by "
                                    "derive_y.py: module names. *)"), ["lib/A/X.v"])
        self.assertEqual(self.named("(* derived from lib/A/X.v of this library. *)"), [])

    def test_derive_y_second_form(self):
        self.assertEqual(self.named("(* Modified by X: copied from proofs/demo/fuzz_demo/lib/A/X.v; then by "
                                    "derive_y.py *)"), ["lib/A/X.v"])
        self.assertEqual(self.named("(* copied from proofs/demo/fuzz_demo/lib/A/X.v by hand *)"), [])
        self.assertEqual(self.named("(* by derive_y.py, copied from proofs/demo/fuzz_demo/lib/A/X.v *)"), [])
        self.assertEqual(self.named("(* copied from lib/A/X.v by derive_y.py *)"), [])

    def test_relocated_from_at_the_start_of_a_comment(self):
        self.assertEqual(self.named(relocated("lib/A/X.v")), ["lib/A/X.v"])
        self.assertEqual(self.named("(*", "   Relocated from lib/A/X.v. *)"), ["lib/A/X.v"])
        # in the middle of a comment, or in small letters, it names nothing
        self.assertEqual(self.named("(* A note.", "   Relocated from lib/A/X.v at the plain image. *)"), [])
        self.assertEqual(self.named("(* Modified by Theorem Labs, 2026-10: relocated from lib/A/X.v by hand. *)"), [])

    def test_each_comment_of_a_line_on_its_own(self):
        self.assertEqual(self.named(ANTHROPIC[0] + " " + relocated("lib/A/X.v")), ["lib/A/X.v"])

    def test_a_line_inside_another_comment_names_nothing(self):
        self.assertEqual(self.named("(* A note (* " + derived("lib/A/X.v")[3:] + " *)"), [])
        self.assertEqual(self.named("(* A note. " + relocated("lib/A/X.v") + " *)"), [])
        # the words around a comment inside it stay apart
        self.assertEqual(self.named("(* Relocated from lib/A/X.v(* a note *)by hand *)"), ["lib/A/X.v"])

    def test_only_the_opening_comments(self):
        self.assertEqual(mf.origins_named("\n".join(code("x", 1) + [relocated("lib/A/X.v")]), UNIT), [])
        self.assertEqual(self.named("(* never closed", relocated("lib/A/X.v")), [])

    def test_paths_that_name_no_file_of_the_unit(self):
        self.assertEqual(self.named("(* Relocated from lib/A/X.v at 0123abc4567 by wlreloc.py *)"), [])
        self.assertEqual(self.named("(* Relocated from lib/A/X.v at abcdef by hand *)"), ["lib/A/X.v"])   # 6 digits
        # R4: a path of another fuzz target, in either layout, names no file of the unit, and names the file there,
        # spelled proofs/<p>/<h>/<rest>; a path of proofs/lib/, or of the unit, names none there
        for path in ("proofs/other/fuzz_other/lib/A/X.v", "projects/other/fuzz_other/proofs/lib/A/X.v"):
            self.assertEqual(self.named(relocated(path)), [])
            self.assertEqual(self.there(relocated(path)), ["proofs/other/fuzz_other/lib/A/X.v"])
        self.assertEqual(self.named(relocated("proofs/lib/A/X.v")), [])
        self.assertEqual(self.there(relocated("proofs/lib/A/X.v")), [])
        self.assertEqual(self.named(relocated("proofs/demo/fuzz_demo/lib/A/X.v")), ["lib/A/X.v"])
        self.assertEqual(self.named(relocated("projects/demo/fuzz_demo/proofs/lib/A/X.v;")), ["lib/A/X.v"])
        self.assertEqual(self.there(relocated("projects/demo/fuzz_demo/proofs/lib/A/X.v;")), [])

    def test_a_path_of_another_fuzz_target_outside_its_proofs_folder_names_nothing_there(self):
        # R4: the path's rest is not under provenance/, and no part of it is empty, `.` or `..`, which could name a
        # file outside that folder, a file of the unit among them
        for path in ("proofs/other/fuzz_other/provenance/X.v", "projects/other/fuzz_other/proofs/provenance/X.v",
                     "proofs/other/fuzz_other/../../demo/fuzz_demo/lib/X.v", "proofs/other/fuzz_other/lib//X.v",
                     "proofs/other/fuzz_other/./lib/X.v", "proofs/other/fuzz_other", "projects/other/fuzz_other/X.v"):
            with self.subTest(path=path):
                self.assertEqual(self.there(relocated(path)), [])
                self.assertEqual(self.there("(* copied from %s *)" % path), [])

    def test_a_path_that_the_comment_s_close_ends(self):
        # R4: a `Relocated from` line names its origin when its path is a file of the unit.  When the comment closes
        # right after the path, its `*)` is the comment's close, not part of the path
        self.assertEqual(self.named("(* Relocated from lib/A/X.v*)"), ["lib/A/X.v"])
        self.assertEqual(self.named("(* Relocated from lib/A/X.v.*)"), ["lib/A/X.v"])

    def test_a_path_at_a_commit_in_parentheses(self):
        # R4: ` (at <commit>)` after the path, as ` at <commit>` after it, is the path at another commit and names
        # no origin: its digits in either case, the comment's close right after it, and in derive_y's second form
        self.assertEqual(self.named("(* Relocated from lib/A/X.v (at 0123abcd4567) by wlreloc.py *)"), [])
        self.assertEqual(self.named("(* Relocated from lib/A/X.v (at 0123ABC)*)"), [])
        self.assertEqual(self.named("(* Relocated from lib/A/X.v at 0123abc4567*)"), [])
        self.assertEqual(self.named("(* Modified by X: copied from proofs/demo/fuzz_demo/lib/A/X.v (at 0123abcd4567) "
                                    "by derive_y.py *)"), [])
        self.assertEqual(self.named("(* Relocated from lib/A/X.v (at abcdef) by hand *)"), ["lib/A/X.v"])   # 6 digits


class Cases(Tree):
    """The rule's cases, each written by a method under a prefix k of its file names and its code's words, so that one
    tree can hold several (case 14).  Each gives its first-added times, history rows and left-bare rows."""

    def setUp(self):
        super().setUp()
        self.times, self.named, self.declared = {}, [], []

    def files(self, k, times, **files):
        for stem, lines in files.items():
            self.write("lib/%s%s.v" % (k, stem), lines)
            self.times[k + stem] = times[stem]

    def finish(self):
        self.born(**self.times)
        self.put(self.layout.history, "path\tsource\n" + "".join("%s\t%s\n" % r for r in self.named))
        self.put(self.layout.left_bare_tsv, "path\treason\n" + "".join("%s\t%s\n" % r for r in self.declared))

    def out(self, apply=False):
        """{path: row} of a run on the tree (with --apply in this process when apply), and its output."""
        self.finish()
        rc, out = self.apply() if apply else self.run_plain()
        self.assertEqual(rc, 0, out)
        return {r[0]: r for r in self.rows(os.path.join(self.top, "out.tsv"))}, out

    def apply_then_check(self):
        """A run with --apply whose OUT is the unit's record, then --check, each with exit 0: ({path: row} of the record
        that run writes, its output).  --check writes nothing, so the record and files stay as --apply wrote them."""
        self.finish()
        rc, out = self.cli(self.layout.record, "--apply", *self.history_args())
        self.assertEqual(rc, 0, out)
        rows = {r[0]: r for r in self.rows()}
        rc, checked = self.check()
        self.assertEqual(rc, 0, checked)
        return rows, out

    def outs_under_two_hash_seeds(self, timeout=None):
        """The command line run twice on the tree, with PYTHONHASHSEED 1 and 2, each run exiting 0 (within timeout
        seconds, as cli), and its two OUT files equal byte for byte: that OUT, as bytes."""
        outs = []
        for seed in ("1", "2"):
            out = "seed%s.tsv" % seed
            rc, said = self.run_plain(out=out, env=dict(os.environ, PYTHONHASHSEED=seed), timeout=timeout)
            self.assertEqual(rc, 0, said)
            with open(os.path.join(self.top, out), "rb") as f:
                outs.append(f.read())
        self.assertEqual(outs[0], outs[1], "two hash seeds give two OUT files")
        return outs[0]

    def forge(self, old, new):
        """The unit's record, by a run of the generator as it is; then the scratch checkout's generator, the one its
        unit file runs, forged: its one text old made new."""
        rc, out = self.cli(self.layout.record, *self.history_args())
        self.assertEqual(rc, 0, out)
        path = os.path.join(self.top, "dev/licence/made_from.py")
        with open(path, encoding="utf-8") as f:
            text = f.read()
        self.assertEqual(text.count(old), 1)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text.replace(old, new))

    def direct(self, order, shortcut):
        """licensed_in_order on the tree, after the tag pass, of the files a run decides (to_decide, as decide() takes
        them), in path order, reversed, or shuffled with the seed order."""
        u = mf.Unit(self.top, self.layout)
        files = mf.to_decide(u)[1]
        if order == "reversed":
            files.reverse()
        elif order != "path":
            random.Random(order).shuffle(files)
        return mf.licensed_in_order(u, files, self.layout, mf.left_bare(self.top, u.files, self.layout),
                                    mf.history_of(os.path.join(self.top, self.layout.history)),
                                    mf.first_added_of(os.path.join(self.top, self.layout.first_added)), shortcut)

    def text(self, *parts):
        return "\n".join(x for part in parts for x in part) + "\n"

    def deep_checkout(self):
        """A copy of the scratch checkout in a folder 3550 bytes below the root of the file system, folders of 200
        bytes and one shorter, under the checkout's top (that chain itself left out of the copy): (that folder, the unit
        file in it).  It is made from the folder above it, by paths relative to that folder, since a path of 4096 bytes
        or more from the root cannot be given to the system."""
        deep = self.top
        while len(os.fsencode(deep)) + 201 < 3550:
            deep = os.path.join(deep, "d" * 200)
        deep = os.path.join(deep, "e" * (3550 - len(os.fsencode(deep)) - 1))
        os.makedirs(os.path.dirname(deep))
        here = os.getcwd()
        os.chdir(os.path.dirname(deep))
        try:
            shutil.copytree(self.top, os.path.basename(deep),
                            ignore=lambda d, names: ["d" * 200] if d == self.top else [])
        finally:
            os.chdir(here)
        return deep, os.path.join(deep, os.path.relpath(self.unit_file, self.top))

    def case1(self, k=""):
        # a derive_y copy whose origin is younger than it by first-added.tsv, and a second Anthropic copy that holds
        # all of it, where the origin holds a third
        self.files(k, dict(Orig=3, Near=1, Copy=2),
                   Orig=ANTHROPIC + code(k + "a", 20), Near=ANTHROPIC + code(k + "a", 20) + code(k + "c", 40),
                   Copy=[derived("lib/%sOrig.v" % k)] + code(k + "a", 20) + code(k + "c", 40))

    def case6(self, k=""):
        # origins the run does not license: written here, borderline, left bare (twice); and a tagged file.  lib/B.v
        # and lib/P1.v hold 10 lines of lib/Orig.v one at a time, each followed by a line of their own: below the rule,
        # and borderline by it
        a = code(k + "a", 40)
        self.files(k, dict(Orig=1, W=2, B=2, L=2, L2=2, P1=2, P2=2, P3=2, P4=2, T=2),
                   Orig=ANTHROPIC + a, W=code(k + "w", 10), B=interleaved(a[:10], code(k + "b", 10)),
                   L=code(k + "l", 10), L2=a[10:],
                   P1=[relocated("lib/%sW.v" % k)] + interleaved(a[:10], code(k + "p", 10)),
                   P2=[relocated("lib/%sB.v" % k)] + code(k + "q", 10),
                   P3=[relocated("lib/%sL.v" % k)] + code(k + "s", 10),
                   P4=[relocated("lib/%sL2.v" % k)] + code(k + "u", 10),
                   T=[mf.APACHE_TAG, relocated("lib/%sW.v" % k)] + code(k + "t", 10))
        self.declared += [("lib/%sL.v" % k, "ours: written for this test, not copied"),
                          ("lib/%sL2.v" % k, "ours: not copied from lib/%sOrig.v" % k)]

    def case8(self, k=""):
        # a history row and a named origin, both licensed; and a history row whose source is never licensed
        self.files(k, dict(Orig=1, H=1, P=2, W=2, Q=2),
                   Orig=ANTHROPIC + code(k + "a", 40), H=ANTHROPIC + code(k + "h", 40),
                   P=[derived("lib/%sOrig.v" % k)] + code(k + "a", 40) + code(k + "h", 10), W=code(k + "w", 10),
                   Q=[relocated("lib/%sOrig.v" % k)] + code(k + "q", 10))
        self.named += [("lib/%sP.v" % k, "lib/%sH.v" % k), ("lib/%sQ.v" % k, "lib/%sW.v" % k)]

    def case10(self, k=""):
        # the origin is made from a file with Anthropic's lines in the same run
        self.files(k, dict(Src=1, Mid=2, P=2),
                   Src=ANTHROPIC + code(k + "a", 40), Mid=code(k + "a", 40) + code(k + "m", 10),
                   P=[relocated("lib/%sMid.v" % k)] + code(k + "m", 10) + code(k + "p", 5))

    def case12(self, k=""):
        # Q holds 31 lines of R and a block of its own; P holds Q's own block and 6 lines of R in a row
        self.files(k, dict(R=1, Q=2, P=3),
                   R=ANTHROPIC + code(k + "r", 40), Q=code(k + "r", 31) + code(k + "q", 40),
                   P=code(k + "q", 40) + code(k + "r", 6))

    def case13(self, k="", equal=False):
        # P and Q share a block R lacks, and each holds a block of R: Q's the longer, or, when equal, the same block of
        # R, so that the two tie
        r = code(k + "r", 80)
        self.files(k, dict(R=1, Q=2, P=2),
                   R=ANTHROPIC + r, Q=r[:40] + code(k + "s", 40), P=(r[:40] if equal else r[40:72]) + code(k + "s", 40))

    def case_bare_origin(self, k=""):
        # a file with Anthropic's tag alone whose origin is left bare, overruling the source the rule finds for it
        a = code(k + "a", 40)
        self.files(k, dict(X=1, O=2, P=2), X=ANTHROPIC + a, O=a,
                   P=[mf.APACHE_TAG, relocated("lib/%sO.v" % k)] + code(k + "p", 10))
        self.declared.append(("lib/%sO.v" % k, "ours: not copied from lib/%sX.v" % k))

    def case_tagged_origin(self, k=""):
        # a file that names an origin with Anthropic's tag alone, which the run finds written here, and that holds a
        # block of 40 lines of a file with Anthropic's lines that the origin lacks
        self.files(k, dict(X=1, O=2, P=2), X=ANTHROPIC + code(k + "x", 40), O=[mf.APACHE_TAG] + code(k + "o", 10),
                   P=[relocated("lib/%sO.v" % k)] + code(k + "x", 40) + code(k + "p", 10))

    def case_tagged_origin_licensed(self, k=""):
        # a file that names an origin with Anthropic's tag alone, which the rule finds made from a file with
        # Anthropic's lines: lib/O.v holds 40 lines of lib/X.v, and lib/P.v the other 60, so the rule would find lib/P.v
        # the stronger
        x, y = code(k + "x", 40), code(k + "y", 60)
        self.files(k, dict(X=1, O=2, P=2), X=ANTHROPIC + x + y, O=[mf.APACHE_TAG] + x,
                   P=[relocated("lib/%sO.v" % k)] + y)

    def case_failed_history(self, k="", name="P"):
        # two files that name lib/R.v as their origin, each with a history row that fails at the same stall: lib/S.v's
        # names lib/W.v, which the run finds written here, and lib/P.v's (lib/<name>.v's) names lib/S.v.  lib/S.v
        # holds 20 lines of lib/R.v and 10 of its own; lib/P.v 10 other lines of lib/R.v, lib/S.v's 10 and 5 of its own.
        # And lib/B.v, left bare, which names lib/R.v as well, holds 30 other lines of it and 10 of its own, and whose
        # history row names lib/W.v: a file left bare never stalls, so that wait stands to the end of the run
        r, s = code(k + "r", 40), code(k + "s", 10)
        self.files(k, {"R": 1, "S": 2, "W": 2, "B": 2, name: 2}, R=ANTHROPIC + r,
                   S=[relocated("lib/%sR.v" % k)] + r[:20] + s, W=code(k + "w", 10),
                   B=[relocated("lib/%sR.v" % k)] + r[10:] + code(k + "b", 10),
                   **{name: [relocated("lib/%sR.v" % k)] + r[20:30] + s + code(k + "p", 5)})
        self.named += [("lib/%sS.v" % k, "lib/%sW.v" % k), ("lib/%s%s.v" % (k, name), "lib/%sS.v" % k),
                       ("lib/%sB.v" % k, "lib/%sW.v" % k)]
        self.declared.append(("lib/%sB.v" % k, "ours: not copied from lib/%sR.v" % k))

    def case_late_history(self, k=""):
        # two files that name no origin, whose history rows fail at the first stall: lib/P.v holds 40 lines of lib/X.v
        # and 40 of its own, and its row names lib/W.v, which the run finds written here; lib/H.v holds lib/P.v's own
        # 40, so the rule licenses it from lib/P.v after the stall; lib/Q.v holds 10 of its own, and its row names
        # lib/H.v
        self.files(k, dict(X=1, P=2, W=2, H=2, Q=2), X=ANTHROPIC + code(k + "x", 40),
                   P=code(k + "x", 40) + code(k + "p", 40), W=code(k + "w", 10), H=code(k + "p", 40),
                   Q=code(k + "q", 10))
        self.named += [("lib/%sP.v" % k, "lib/%sW.v" % k), ("lib/%sQ.v" % k, "lib/%sH.v" % k)]

    def case_cycle(self, k=""):
        # a cycle of two named origins, of which the rule licenses one file: lib/A.v holds 40 lines of lib/X.v, and
        # lib/B.v 10 of its own
        self.files(k, dict(X=1, A=2, B=2), X=ANTHROPIC + code(k + "x", 40),
                   A=[relocated("lib/%sB.v" % k)] + code(k + "x", 40),
                   B=[relocated("lib/%sA.v" % k)] + code(k + "b", 10))

    def case_broken_cycle(self, k=""):
        # a cycle of three named origins, lib/A.v -> lib/B.v -> lib/C.v -> lib/A.v, of which the rule licenses lib/C.v
        # (40 lines of lib/X.v), and lib/B.v is left bare; lib/A.v and lib/B.v hold 10 lines of their own each
        self.files(k, dict(X=1, A=2, B=2, C=2), X=ANTHROPIC + code(k + "x", 40),
                   A=[relocated("lib/%sB.v" % k)] + code(k + "a", 10),
                   B=[relocated("lib/%sC.v" % k)] + code(k + "b", 10),
                   C=[relocated("lib/%sA.v" % k)] + code(k + "x", 40))
        self.declared.append(("lib/%sB.v" % k, "ours: written for this test"))

    def case_history_and_tagged_origin(self, k=""):
        # a file left bare whose history row names lib/X.v, which carries Anthropic's lines, and whose named origin is
        # lib/T.v, which carries Anthropic's tag alone and which the run finds written here
        self.files(k, dict(X=1, T=2, B=2), X=ANTHROPIC + code(k + "x", 40), T=[mf.APACHE_TAG] + code(k + "t", 10),
                   B=[relocated("lib/%sT.v" % k)] + code(k + "b", 10))
        self.named.append(("lib/%sB.v" % k, "lib/%sX.v" % k))
        self.declared.append(("lib/%sB.v" % k, "ours: written for this test"))

    def case_tagged_cycle(self, k=""):
        # a cycle of three named origins, lib/A.v -> lib/T.v -> lib/C.v -> lib/A.v, of which lib/T.v carries Anthropic's
        # tag alone: lib/A.v and lib/T.v hold 10 lines of their own each, and lib/C.v 15 lines of lib/X.v, each one
        # followed by two lines of its own
        x, c = code(k + "x", 40), code(k + "c", 30)
        self.files(k, dict(X=1, A=2, T=2, C=2), X=ANTHROPIC + x,
                   A=[relocated("lib/%sT.v" % k)] + code(k + "a", 10),
                   T=[mf.APACHE_TAG, relocated("lib/%sC.v" % k)] + code(k + "t", 10),
                   C=[relocated("lib/%sA.v" % k)] + [y for i in range(15) for y in (x[i], c[2 * i], c[2 * i + 1])])

    def case_history_and_origin(self, k="", bare=False):
        # two files that name lib/O.v as their origin, lib/H.v and lib/P.v, with 10 lines of their own each; lib/P.v's
        # history row names lib/H.v, and lib/P.v is left bare when bare.  lib/O.v holds the 40 lines of lib/X.v, and its
        # history row names lib/Nope.v, which holds 10 other lines, so the rule licenses lib/O.v after the stall, and
        # lib/H.v then takes it: lib/P.v's history source and its named origin are then both licensed
        self.files(k, dict(X=1, O=2, Nope=2, H=2, P=2), X=ANTHROPIC + code(k + "x", 40), O=code(k + "x", 40),
                   Nope=code(k + "n", 10), H=[relocated("lib/%sO.v" % k)] + code(k + "h", 10),
                   P=[relocated("lib/%sO.v" % k)] + code(k + "p", 10))
        self.named += [("lib/%sO.v" % k, "lib/%sNope.v" % k), ("lib/%sP.v" % k, "lib/%sH.v" % k)]
        if bare:
            self.declared.append(("lib/%sP.v" % k, "ours: written for this test"))


class NamedOrigin(Cases):
    """A file that names its origin takes it, with no score and no age test (cases 1 to 11), and what a tagged file or
    a tagged origin takes, which --apply gives the MIT tag."""

    def test_case_1_derive_y_names_its_origin_over_a_better_copy(self):
        # the Kit/Ext_memcpy.v kind: lib/Near.v holds all of lib/Copy.v and lib/Orig.v a third, and lib/Orig.v is
        # younger than lib/Copy.v; the derive_y line names lib/Orig.v, so that is its source
        self.case1()
        rows, _ = self.out(apply=True)
        self.assertEqual(rows["lib/Copy.v"][5:], ["lib/Orig.v", "made from (named origin)", "-"])
        self.assertEqual(rows["lib/Copy.v"][3], "60")
        self.assertEqual(self.read("lib/Copy.v"), self.text(ANTHROPIC, [derived("lib/Orig.v")], code("a", 20),
                                                            code("c", 40)))
        # without the derive_y line the rule takes the copy that scores higher
        self.write("lib/Copy.v", code("a", 20) + code("c", 40))
        rows, _ = self.out()
        self.assertEqual(rows["lib/Copy.v"][5:7], ["lib/Near.v", "made from (block)"])
        self.assertEqual(rows["lib/Copy.v"][3], "60")

    def test_case_2_derive_y_second_form_of_the_layout_before_projects(self):
        self.case1()
        self.write("lib/Copy.v", ["(* Modified by Theorem Labs, 2026-11: copied from proofs/demo/fuzz_demo/lib/Orig.v, "
                                  "its module names and addresses changed by derive_y.py. *)"]
                   + code("a", 20) + code("c", 40))
        rows, _ = self.out()
        self.assertEqual(rows["lib/Copy.v"][5:], ["lib/Orig.v", "made from (named origin)", "-"])
        self.assertEqual(rows["lib/Copy.v"][3], "60")
        # the generator reads the layout before projects/ as tools/oft/layout.py canonical does, without loading it
        spec = importlib.util.spec_from_file_location("oft_layout", os.path.join(REPO, "tools", "oft", "layout.py"))
        layout = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(layout)
        for path in ("proofs/demo/fuzz_demo/lib/Orig.v", "proofs/other/fuzz_other/lib/A/X.v", "proofs/lib/A/X.v",
                     "proofs/lib-lean/X.v", "proofs/demo/fuzz_demo", "proofs/demo/X.v",
                     "projects/demo/fuzz_demo/proofs/lib/Orig.v", "lib/Orig.v"):
            with self.subTest(path=path):
                self.assertEqual(mf.new_layout(path), layout.canonical(path))
        self.assertEqual(mf.origin_path("proofs/demo/fuzz_demo/lib/Orig.v", UNIT), "lib/Orig.v")
        # R4: a path of another fuzz target is no path of the unit, and names the file there, spelled as a row's source
        # column spells it, from either layout
        self.assertIsNone(mf.origin_path("proofs/other/fuzz_other/lib/Orig.v", UNIT))
        for path in ("proofs/other/fuzz_other/lib/Orig.v", "projects/other/fuzz_other/proofs/lib/Orig.v"):
            self.assertEqual(mf.far_path(path, UNIT), "proofs/other/fuzz_other/lib/Orig.v")
        self.assertIsNone(mf.far_path("proofs/demo/fuzz_demo/lib/Orig.v", UNIT))
        # a path of another fuzz target at which no file can be names no file there, decided from the path alone, before
        # any test of a checkout (far_path): one with a NUL, or with a part of more than 255 bytes as UTF-8, counted in
        # bytes and not in characters ("\u00e9" is two); a part of 255 bytes names the file.  And a file is decided for
        # naming a path there only when a file can be at it (names_another, decides): a Modified by comment over several
        # lines at line 1, which the other three kinds leave undecided, then a Relocated from line
        for part in ("O\x00.v", "O" * 254 + ".v", "\u00e9" * 127 + ".v"):
            self.assertIsNone(mf.far_path(far("lib/" + part), UNIT), "%d bytes: %r" % (len(part.encode()), part[:4]))
        for part in ("O" * 253 + ".v", "\u00e9" * 126 + "O.v"):
            self.assertEqual(mf.far_path(far("lib/" + part), UNIT), far("lib/" + part), len(part.encode()))
        for n, decided in ((253, True), (254, False)):
            text = "\n".join(MULTI + ["(* Relocated from %s *)" % far("lib/" + "O" * n + ".v")] + code("x", 2))
            with self.subTest(part_bytes=n + 2):
                self.assertEqual((mf.names_another(text, UNIT), mf.decides(text, UNIT)), (decided, decided))

    def test_case_3_relocated_from_at_the_start_of_a_comment(self):
        a = code("a", 40)
        self.files("", dict(Orig=1, Rel=2, Mid=2, Low=2), Orig=ANTHROPIC + a,
                   Rel=["(* Relocated from lib/Orig.v (the plain image) to the ASan image (fuzz_demo.asan): module",
                        "   paths changed, and every address moved by symbol. *)"] + a[:10] + code("r", 10),
                   Mid=["(* A note of the copy step.", "   Relocated from lib/Orig.v by wlreloc.py. *)"]
                   + a[10:20] + code("m", 10),
                   Low=["(* Modified by Theorem Labs, 2026-10: relocated from lib/Orig.v by hand. *)"]
                   + a[20:30] + code("l", 10))
        rows, _ = self.out()
        self.assertEqual(rows["lib/Rel.v"][5:], ["lib/Orig.v", "made from (named origin)", "-"])
        self.assertEqual(rows["lib/Rel.v"][3], "20")
        for p in ("lib/Mid.v", "lib/Low.v"):   # by the rule
            self.assertEqual(rows[p][5:7], ["lib/Orig.v", "made from (share)"], p)
            self.assertEqual(rows[p][3], "20", p)

    def test_case_4_lines_that_name_no_origin(self):
        # each such file is decided by the rule: lib/Orig.v holds all of it, so `made from (block)` with a line
        self.files("", dict(Orig=1, Two=1, Neg=2), Orig=ANTHROPIC + code("a", 40), Two=ANTHROPIC + code("z", 5),
                   Neg=code("a", 40))
        self.write("provenance/Old.v", code("a", 40))
        for name, lines in (
                ("at a commit", ["(* Relocated from lib/Orig.v at 0123abc4567 by wlreloc.py (by symbol). *)"]),
                ("a commit before it", ["(* Relocated from (origin/cold/port-fm-rtscan 0123abc89ef, "
                                        "proofs/demo/fuzz_demo/lib/Orig.v) to the ASan image. *)"]),
                ("another unit", [relocated("proofs/other/fuzz_other/lib/Orig.v")]),
                ("no file", [relocated("lib/Missing.v")]),
                ("a file under provenance/", [relocated("provenance/Old.v")]),
                ("its own path", [relocated("lib/Neg.v")]),
                ("two origins", [derived("lib/Orig.v"), relocated("lib/Two.v")]),
                ("inside another comment", [OWN, "(* A note of the copy step. %s *)" % derived("lib/Orig.v")])):
            with self.subTest(name=name):
                self.write("lib/Neg.v", lines + code("a", 40))
                rows, out = self.out()
                self.assertEqual(rows["lib/Neg.v"][5:7], ["lib/Orig.v", "made from (block)"])
                self.assertEqual(rows["lib/Neg.v"][3], "40")
                self.assertTrue(rows["lib/Neg.v"][7].startswith("(* Modified by Theorem Labs, 2026-11: copied from "))
                if name == "two origins":
                    self.assertIn("made_from.py: lib/Neg.v names 2 origins, lib/Orig.v and lib/Two.v: it names none",
                                  out)

    def test_case_5_a_cycle_of_named_origins(self):
        # lib/X.v and lib/Y.v name each other: the cycle keeps their origins, and at the stall each stops waiting for
        # its origin; the rule licenses lib/X.v (each holds all of lib/Orig.v: the first path), and lib/Y.v, still
        # undecided, then takes its origin.  lib/Z.v names lib/X.v and keeps it
        a = code("a", 40)
        self.files("", dict(Orig=1, X=2, Y=2, Z=2), Orig=ANTHROPIC + a, X=[relocated("lib/Y.v")] + a,
                   Y=[relocated("lib/X.v")] + a, Z=[relocated("lib/X.v")] + code("z", 10))
        rows, out = self.out(apply=True)
        self.assertIn("made_from.py: a cycle of named origins, lib/X.v and lib/Y.v: each of them may stop waiting for "
                      "its origin when the run stalls", out)
        self.assertEqual(rows["lib/X.v"][5:7], ["lib/Orig.v", "made from (block)"])
        self.assertEqual(rows["lib/X.v"][3], "40")
        self.assertEqual(rows["lib/Y.v"][5:], ["lib/X.v", "made from (named origin)", "-"])
        self.assertEqual(rows["lib/Y.v"][3], "40")
        self.assertEqual(rows["lib/Z.v"][5:], ["lib/X.v", "made from (named origin)", "-"])
        self.assertEqual(rows["lib/Z.v"][3], "10")
        x = self.read("lib/X.v").split("\n")
        self.assertEqual(self.read("lib/Z.v"), self.text(x[:3], [relocated("lib/X.v")], code("z", 10)))
        self.assertEqual(self.read("lib/Y.v"), self.text(x[:3], [relocated("lib/X.v")], a))

    def test_case_6_an_origin_the_run_does_not_license(self):
        # the file takes its origin's decision, with its own counts and best source; a left-bare origin's reason.
        # lib/P1.v, which the rule alone would find borderline against lib/Orig.v, as it finds lib/B.v, takes lib/W.v's
        # decision with lib/Orig.v, its own best source
        self.case6()
        rows, _ = self.out(apply=True)
        reason, reason2 = "ours: written for this test, not copied", "ours: not copied from lib/Orig.v"
        self.assertEqual(rows["lib/W.v"][5:], ["-", "written here", ""])
        self.assertEqual(rows["lib/W.v"][3], "10")
        self.assertEqual(rows["lib/B.v"][5:], ["lib/Orig.v", "borderline: written here", ""])
        self.assertEqual(rows["lib/B.v"][3], "20")
        self.assertEqual(rows["lib/L.v"][5:], ["-", "left bare", reason])
        self.assertEqual(rows["lib/L.v"][3], "10")
        self.assertEqual(rows["lib/L2.v"][5:], ["lib/Orig.v", "left bare (overrules made from (block))", reason2])
        self.assertEqual(rows["lib/L2.v"][3], "30")
        self.assertEqual(rows["lib/P1.v"][5:], ["lib/Orig.v", "written here", ""])
        self.assertEqual(rows["lib/P1.v"][3], "20")
        self.assertEqual(rows["lib/P2.v"][5:], ["-", "borderline: written here", ""])
        self.assertEqual(rows["lib/P2.v"][3], "10")
        self.assertEqual(rows["lib/P3.v"][5:], ["-", "left bare", reason])
        self.assertEqual(rows["lib/P3.v"][3], "10")
        self.assertEqual(rows["lib/P4.v"][5:], ["-", "left bare (overrules made from (block))", reason2])
        self.assertEqual(rows["lib/P4.v"][3], "10")
        self.assertEqual(rows["lib/T.v"][5:], ["-", "written here (Apache-2.0 OR MIT tag becomes MIT)", ""])
        self.assertEqual(rows["lib/T.v"][3], "10")
        self.assertEqual(self.read("lib/T.v"), self.text([mf.MIT_TAG, relocated("lib/W.v")], code("t", 10)))
        for p in ("P1", "P2", "P3", "P4"):   # nothing written
            self.assertFalse(mf.ANTHROPIC.search(self.read("lib/%s.v" % p)), p)

    def test_case_7_an_origin_with_the_mit_tag_names_none(self):
        a = code("a", 40)
        self.files("", dict(Orig=1, M=2, P=2), Orig=ANTHROPIC + a, M=[mf.MIT_TAG] + a, P=[relocated("lib/M.v")] + a)
        rows, _ = self.out()
        self.assertNotIn("lib/M.v", rows)   # a file the run does not decide
        self.assertEqual(rows["lib/P.v"][5:7], ["lib/Orig.v", "made from (block)"])
        self.assertEqual(rows["lib/P.v"][3], "40")

    def test_case_8_history_wins(self):
        self.case8()
        rows, _ = self.out(apply=True)
        made = ("(* Modified by Theorem Labs, 2026-11: made from proofs/demo/fuzz_demo/lib/H.v; 40 of its 50 lines of "
                "code are new or changed and 30 lines of the source are left out. *)")
        self.assertEqual(rows["lib/P.v"][5:], ["lib/H.v", "made from (history; it names lib/Orig.v)", made])
        self.assertEqual(rows["lib/P.v"][3], "50")
        self.assertEqual(self.read("lib/P.v"), self.text(ANTHROPIC, [derived("lib/Orig.v"), made], code("a", 40),
                                                         code("h", 10)))
        # a history source never licensed: the wait fails, and the file takes its named origin
        self.assertEqual(rows["lib/W.v"][6], "written here")
        self.assertEqual(rows["lib/Q.v"][5:], ["lib/Orig.v", "made from (named origin)", "-"])
        self.assertEqual(rows["lib/Q.v"][3], "10")
        self.assertEqual(self.read("lib/Q.v"), self.text(ANTHROPIC, [relocated("lib/Orig.v")], code("q", 10)))

    def test_a_failed_history_row_and_a_named_origin_are_decided_together_against_one_a(self):
        # both history rows fail at one stall, and each file names lib/R.v: a failed history row and a named origin
        # are decided together, every such file against the same licensed files, which hold lib/R.v and not lib/S.v,
        # so lib/S.v and lib/P.v take their origin whether lib/P.v sorts before lib/S.v or, named lib/T.v, after it.
        # Deciding them one at a time gave lib/P.v lib/R.v (named origin) and lib/T.v lib/S.v (history; it names
        # lib/R.v), by the order of the files.  lib/B.v, left bare, waits to the end, where its history source is not
        # licensed and its origin is: it takes its origin
        got = []
        for name in ("P", "T"):
            self.times, self.named, self.declared = {}, [], []
            self.case_failed_history(name=name)
            rows, _ = self.out()
            got.append((rows["lib/%s.v" % name][5:7], rows["lib/S.v"][5:7]))
            self.assertEqual(rows["lib/B.v"][5:], ["lib/R.v", "left bare (overrules made from (named origin))",
                                                   "ours: not copied from lib/R.v"])
            self.assertEqual(rows["lib/B.v"][3], "40")
            os.remove(os.path.join(self.top, self.root, "lib/%s.v" % name))
        self.assertEqual(got[0], got[1])
        self.assertEqual(got[0], (["lib/R.v", mf.NAMED], ["lib/R.v", mf.NAMED]))

    def test_a_failed_history_row_decides_its_file_when_its_source_joins_later(self):
        # lib/Q.v's history row fails at the first stall, and after it the rule licenses lib/P.v (its own row failed
        # too), then lib/H.v from it: lib/Q.v names no origin, so its history row is its one claim, and decides it
        # then.  After --apply lib/P.v, lib/H.v and lib/Q.v all carry Anthropic's lines, so a run on that output
        # decides none of them, and --check passes because it compares no row of theirs.  When a failed history row
        # decided nothing, lib/Q.v was written here, and --check after --apply found it made from (history)
        self.case_late_history()
        rows, _ = self.apply_then_check()
        self.assertEqual(rows["lib/P.v"][5:7], ["lib/X.v", "made from (block)"])
        self.assertEqual(rows["lib/H.v"][5:7], ["lib/P.v", "made from (block)"])
        self.assertEqual(rows["lib/Q.v"][5:7], ["lib/H.v", "made from (history)"])

    def test_a_cycle_of_which_the_rule_licenses_one_file(self):
        # lib/A.v and lib/B.v name each other: the cycle keeps their origins, and at the stall each stops waiting for
        # its origin; the rule licenses lib/A.v (40 lines of lib/X.v), and lib/B.v, still undecided, takes its
        # origin.  After --apply lib/A.v and lib/B.v both carry Anthropic's lines, so a run on that output decides
        # neither, and --check passes because it compares no row of either.  When a cycle named no origin, lib/B.v was
        # written here, and --check after --apply found it made from (named origin)
        self.case_cycle()
        rows, out = self.apply_then_check()
        self.assertEqual(rows["lib/A.v"][5:7], ["lib/X.v", "made from (block)"])
        self.assertEqual(rows["lib/A.v"][3], "40")
        self.assertEqual(rows["lib/B.v"][5:], ["lib/A.v", mf.NAMED, "-"])
        self.assertEqual(rows["lib/B.v"][3], "10")
        self.assertIn("made_from.py: a cycle of named origins, lib/A.v and lib/B.v: each of them may stop waiting for "
                      "its origin when the run stalls", out)
        a = self.read("lib/A.v").split("\n")
        self.assertEqual(self.read("lib/B.v"), self.text(a[:3], [relocated("lib/A.v")], code("b", 10)))

    def test_a_chain_of_named_origins_that_returns_to_its_file_is_a_fault(self):
        # a fault no input reaches, so the scratch checkout's generator, the one its unit file runs, is forged to
        # forget its cycles: lib/A.v and lib/B.v of case_cycle then wait for each other to the end of the run, where
        # the walk of named origins returns to lib/A.v and, without its guard, would grow for ever (FORGED bounds each
        # command).  The guard stops the run with a Fault: a plain run exits DEFECT (5), naming the chain, with no
        # traceback, and --check exits DEFECT, a defect of the generator, which the made-from job of pr.yml fails on (it
        # only warns on 2, a check that cannot decide, and on 3, drift, for a unit that only a change to its proofs
        # names, and its text for 1 says the record differs)
        self.case_cycle()
        self.finish()
        self.forge("origins, cycle = named_origins(u, files)",
                   "origins, cycle = named_origins(u, files)[0], {}")
        chain = "lib/A.v -> lib/B.v returns to lib/A.v"
        rc, out = self.run_plain(timeout=FORGED)
        self.assertEqual(rc, mf.DEFECT, out)
        self.assertIn(mf.FAULT + "at the end of the run, the chain of named origins " + chain, out)
        self.assertNotIn("Traceback", out)
        rc, out = self.check(timeout=FORGED)
        self.assertEqual(rc, mf.DEFECT, out)
        self.assertIn("made_from.py --check: a run stopped on a defect of this generator", out)
        self.assertIn(mf.FAULT + "at the end of the run, the chain of named origins " + chain, out)

    def test_an_uncaught_exception_of_a_run_is_a_defect(self):
        # the scratch checkout's generator forged so that licensed_in_order raises a KeyError, an exception that is no
        # Fault: a plain run exits DEFECT with its traceback, and --check exits DEFECT, printing the run's traceback
        self.case_cycle()
        self.finish()
        self.forge("chain, x = [], p", "chain, x = [], {}[p]")
        rc, out = self.run_plain(timeout=FORGED)
        self.assertEqual(rc, mf.DEFECT, out)
        for says in ("Traceback (most recent call last):", ", in licensed_in_order\n", "KeyError: 'lib/A.v'"):
            self.assertIn(says, out)
        self.assertNotIn(mf.FAULT, out)
        rc, out = self.check(timeout=FORGED)
        self.assertEqual(rc, mf.DEFECT, out)
        for says in ("made_from.py --check: a run stopped on a defect of this generator",
                     "Traceback (most recent call last):", ", in licensed_in_order\n", "KeyError: 'lib/A.v'"):
            self.assertIn(says, out)

    def test_a_cycle_that_the_rule_breaks_and_a_file_left_bare_holds_back(self):
        # lib/A.v -> lib/B.v -> lib/C.v -> lib/A.v: at the stall each file stops waiting for its origin; the rule
        # licenses lib/C.v, and then lib/A.v waits again: lib/B.v, left bare, takes lib/C.v as its origin and is never
        # licensed, so lib/A.v takes lib/B.v's decision.  A run on the output of --apply, where lib/C.v carries
        # Anthropic's lines and the cycle is gone, decides them so, and --check passes.  When lib/A.v did not wait
        # again, the rule decided it, written here
        self.case_broken_cycle()
        rows, _ = self.apply_then_check()
        reason = "ours: written for this test"
        self.assertEqual(rows["lib/C.v"][5:7], ["lib/X.v", "made from (block)"])
        self.assertEqual(rows["lib/C.v"][3], "40")
        self.assertEqual(rows["lib/B.v"][5:], ["lib/C.v", "left bare (overrules made from (named origin))", reason])
        self.assertEqual(rows["lib/B.v"][3], "10")
        self.assertEqual(rows["lib/A.v"][5:], ["-", "left bare (overrules made from (named origin))", reason])
        self.assertEqual(rows["lib/A.v"][3], "10")

    def test_a_cycle_with_a_tagged_file_waits_while_the_file_is_tagged(self):
        # lib/A.v -> lib/T.v -> lib/C.v -> lib/A.v, where lib/T.v carries Anthropic's tag alone: at the stall lib/A.v
        # stops waiting for lib/T.v, a tagged origin, and the rule finds it written here; lib/T.v and lib/C.v keep
        # waiting, since a file of their cycle is tagged, so lib/C.v takes lib/A.v's decision, and lib/T.v takes
        # lib/C.v's.  --apply gives lib/T.v the MIT tag, after which lib/A.v names no origin and the cycle is gone; a
        # run on that output decides lib/A.v and lib/C.v the same way, and no longer decides lib/T.v, whose row
        # --check does not compare, so --check passes.  When lib/T.v and lib/C.v stopped waiting too, the rule found
        # lib/C.v borderline, and --check after --apply found it written here
        self.case_tagged_cycle()
        rows, _ = self.apply_then_check()
        self.assertEqual(rows["lib/A.v"][5:], ["-", "written here", ""])
        self.assertEqual(rows["lib/A.v"][3], "10")
        self.assertEqual(rows["lib/T.v"][5:], ["-", "written here (Apache-2.0 OR MIT tag becomes MIT)", ""])
        self.assertEqual(rows["lib/T.v"][3], "10")
        self.assertEqual(rows["lib/C.v"][5:], ["lib/X.v", "written here", ""])
        self.assertEqual(rows["lib/C.v"][3], "45")

    def test_a_history_row_names_no_tagged_origin_that_the_run_does_not_license(self):
        # lib/B.v, left bare, takes lib/X.v by its history row; its named origin lib/T.v is a tagged file the run finds
        # written here, which --apply gives the MIT tag, after which lib/B.v names no origin: its decision names none
        # either, as the run on the output of --apply decides it, and --check passes
        self.case_history_and_tagged_origin()
        rows, _ = self.apply_then_check()
        self.assertEqual(rows["lib/B.v"][5:], ["lib/X.v", "left bare (overrules made from (history))",
                                               "ours: written for this test"])
        self.assertEqual(rows["lib/B.v"][3], "10")
        self.assertEqual(rows["lib/T.v"][6], "written here (Apache-2.0 OR MIT tag becomes MIT)")

    def test_a_history_row_comes_before_a_named_origin_when_both_are_licensed(self):
        # lib/P.v's history row names lib/H.v and its named origin is lib/O.v.  Its row fails at the stall, with
        # lib/O.v's; the rule then licenses lib/O.v, and lib/H.v takes it, so A holds both when lib/P.v, deferred, is
        # decided (either): its history row wins (R4), as it does while it waits.  --check compares no `made from` row,
        # so only the row shows the order: with the named origin first, lib/P.v was made from (named origin) lib/O.v
        self.case_history_and_origin()
        rows, _ = self.apply_then_check()
        made = ("(* Modified by Theorem Labs, 2026-11: made from proofs/demo/fuzz_demo/lib/H.v; 10 of its 10 lines of "
                "code are new or changed and 10 lines of the source are left out. *)")
        self.assertEqual(rows["lib/P.v"][5:], ["lib/H.v", "made from (history; it names lib/O.v)", made])
        self.assertEqual(rows["lib/P.v"][3], "10")

    def test_a_file_left_bare_takes_its_history_row_before_its_named_origin(self):
        # the same tree with lib/P.v left bare: a file left bare never stalls, so its history row waits to the end of
        # the run, where A holds lib/H.v and lib/O.v and either gives it its history source, which its row overrules.
        # With the named origin first, its row overruled made from (named origin) lib/O.v
        self.case_history_and_origin(bare=True)
        rows, _ = self.apply_then_check()
        self.assertEqual(rows["lib/P.v"][5:], ["lib/H.v", "left bare (overrules made from (history; it names lib/O.v))",
                                               "ours: written for this test"])
        self.assertEqual(rows["lib/P.v"][3], "10")

    def test_case_9_apply_writes_the_origin_s_lines_and_no_made_from_line(self):
        # the origin's licence lines unchanged (a comment over several lines whole), then each of the file's own
        # `Modified by` lines that they do not hold, then its body; for a file with no licence lines, one with
        # `Modified by` lines only (its derive_y line split over lines), and one with Anthropic's tag alone
        same = "(* Modified by Theorem Labs, 2026-10: a change of the source, closed on its line. *)"
        split = ["(* Modified by Theorem Labs, 2026-11: derived from", "   lib/Orig.v of this library by",
                 "   derive_y.py: module names A.Axyz -> AU.Yxyz. *)"]
        a = code("a", 40)
        self.files("", dict(Orig=1, Bare=2, Mod=2, Tag=2), Orig=ANTHROPIC + MULTI + [same] + a,
                   Bare=[relocated("lib/Orig.v")] + a[:10], Mod=[same] + split + [OWN] + a[10:20],
                   Tag=[mf.APACHE_TAG, OWN, relocated("lib/Orig.v")] + a[20:30])
        rows, _ = self.out(apply=True)
        for p in ("lib/Bare.v", "lib/Mod.v", "lib/Tag.v"):
            self.assertEqual(rows[p][5:], ["lib/Orig.v", "made from (named origin)", "-"], p)
            self.assertEqual(rows[p][3], "10", p)
        head = ANTHROPIC + MULTI + [same]
        self.assertEqual(self.read("lib/Bare.v"), self.text(head, [relocated("lib/Orig.v")], a[:10]))
        self.assertEqual(self.read("lib/Mod.v"), self.text(head, split, [OWN], a[10:20]))
        self.assertEqual(self.read("lib/Tag.v"), self.text(head, [OWN, relocated("lib/Orig.v")], a[20:30]))
        self.assert_a_second_apply_changes_nothing()

    def test_case_10_an_origin_licensed_in_the_same_run(self):
        self.case10()
        rows, _ = self.out(apply=True)
        self.assertEqual(rows["lib/Mid.v"][5:7], ["lib/Src.v", "made from (block)"])
        self.assertEqual(rows["lib/P.v"][5:], ["lib/Mid.v", "made from (named origin)", "-"])
        self.assertEqual(rows["lib/P.v"][3], "15")
        mid = self.read("lib/Mid.v").split("\n")
        self.assertEqual(mid[:2], ANTHROPIC)
        self.assertEqual(self.read("lib/P.v"), self.text(mid[:3], [relocated("lib/Mid.v")], code("m", 10),
                                                         code("p", 5)))

    def test_case_11_an_origin_too_short_for_the_rule(self):
        # an origin too short for the rule: lib/Orig.v holds each hash of lib/P.v, fewer than MIN_F of them, so the
        # rule would give lib/P.v no best source.  Its named origin is its source all the same, and its counts are
        # those of the measure against it, whatever their size
        short = code("a", 3) + ["Proof.", "  lia.", "Qed."]
        self.files("", dict(Orig=1, P=2), Orig=ANTHROPIC + short, P=[derived("lib/Orig.v")] + short)
        rows, _ = self.out()
        row = rows["lib/P.v"]
        self.assertEqual(row[5:], ["lib/Orig.v", "made from (named origin)", "-"])
        self.assertTrue(0 < int(row[2]) < mf.MIN_F, "held_distinctive below MIN_F (%d): %s"
                        % (mf.MIN_F, "\t".join(row)))
        self.assertEqual(row[3:5], ["6", "1.000"], "\t".join(row))

    def test_a_tagged_file_whose_origin_is_left_bare_over_a_source(self):
        # lib/P.v takes lib/O.v's decision, plain `left bare` since its own tag becomes MIT: no run decides it after
        # --apply, so its row is one --check does not compare.  `left bare (overrules made from (block))`, lib/O.v's
        # own decision, is one --check compares, which no run gives again after --apply
        self.case_bare_origin()
        rows, _ = self.apply_then_check()
        reason = "ours: not copied from lib/X.v"
        self.assertEqual(rows["lib/O.v"][5:], ["lib/X.v", "left bare (overrules made from (block))", reason])
        self.assertEqual(rows["lib/O.v"][3], "40")
        self.assertEqual(rows["lib/P.v"][5:], ["-", "left bare (Apache-2.0 OR MIT tag becomes MIT)", reason])
        self.assertEqual(rows["lib/P.v"][3], "10")
        self.assertEqual(self.read("lib/P.v"), self.text([mf.MIT_TAG, relocated("lib/O.v")], code("p", 10)))
        self.assertEqual(self.read("lib/O.v"), self.text(code("a", 40)))

    def test_an_origin_that_apply_gives_the_mit_tag(self):
        # lib/O.v carries Anthropic's tag alone and the run finds it written here, so --apply gives it the MIT tag,
        # after which it names no origin: the rule decides lib/P.v, made from lib/X.v, and --apply gives lib/P.v
        # Anthropic's lines, so no run decides it after --apply
        self.case_tagged_origin()
        rows, _ = self.out()
        made = ("(* Modified by Theorem Labs, 2026-11: made from proofs/demo/fuzz_demo/lib/X.v; 10 of its 50 lines of "
                "code are new or changed. *)")
        self.assertEqual(rows["lib/P.v"][5:], ["lib/X.v", "made from (block)", made])
        self.assertEqual(rows["lib/P.v"][3], "50")
        self.assertEqual(rows["lib/O.v"][5:], ["-", "written here (Apache-2.0 OR MIT tag becomes MIT)", ""])
        self.assertEqual(rows["lib/O.v"][3], "10")
        applied, _ = self.apply_then_check()
        self.assertEqual(applied, rows)
        self.assertEqual(self.read("lib/P.v"), self.text(ANTHROPIC, [made, relocated("lib/O.v")], code("x", 40),
                                                         code("p", 10)))
        self.assertEqual(self.read("lib/O.v"), self.text([mf.MIT_TAG], code("o", 10)))
        self.assert_a_second_apply_changes_nothing()

    def test_a_file_waits_for_a_tagged_origin_that_the_run_licenses(self):
        # lib/P.v names lib/O.v, which carries Anthropic's tag alone: it waits for lib/O.v until the run stalls, and the
        # rule licenses lib/O.v first (40 lines of lib/X.v), so lib/P.v takes it as its named origin, and --apply gives
        # it lib/O.v's lines as written.  After --apply lib/O.v and lib/P.v both carry Anthropic's copyright line, so a
        # run on that output decides neither, and --check passes because it compares no row of either.  When a file
        # stopped waiting for a tagged origin before a stall, lib/P.v was open to the rule from the start, and the rule
        # licensed it first, the stronger (60 lines of lib/X.v): made from (block) lib/X.v
        self.case_tagged_origin_licensed()
        rows, _ = self.apply_then_check()
        made = ("(* Modified by Theorem Labs, 2026-11: made from proofs/demo/fuzz_demo/lib/X.v; 60 lines of the source "
                "are left out. *)")
        self.assertEqual(rows["lib/O.v"][5:], ["lib/X.v", "made from (block)", made])
        self.assertEqual(rows["lib/O.v"][3], "40")
        self.assertEqual(rows["lib/P.v"][5:], ["lib/O.v", mf.NAMED, "-"])
        self.assertEqual(rows["lib/P.v"][3], "60")
        o = self.read("lib/O.v").split("\n")
        self.assertEqual(o[:3], ANTHROPIC + [made])
        self.assertEqual(self.read("lib/P.v"), self.text(o[:3], [relocated("lib/O.v")], code("y", 60)))


class NamedOriginRecord(Cases):
    """The decisions of named origins against --check's exit 3 and --record's refusals.  A `made from ...` row of a
    named origin, or of a history row of a file that names one, and the row of a tagged file whose origin is left bare,
    are decisions --apply carries out: after --apply no run decides the file, so no run gives the row again.  --record
    without --apply refuses to write such a row, and --check reads no difference in such a row, or in a row for its
    path, as drift."""

    def short_origin(self):
        """test_case_11's tree: lib/P.v names lib/Orig.v, whose code is too short for the rule: it holds fewer than
        MIN_F hashes of lib/P.v.  The text of lib/P.v, as written."""
        short = code("a", 3) + ["Proof.", "  lia.", "Qed."]
        self.files("", dict(Orig=1, P=2), Orig=ANTHROPIC + short, P=[derived("lib/Orig.v")] + short)
        return self.read("lib/P.v")

    def test_made_from_rows_of_a_named_origin_are_not_given_again(self):
        # case 8's run gives lib/Q.v `made from (named origin)` and lib/P.v `made from (history; it names
        # lib/Orig.v)`.  --apply gives each file licence lines, after which no run decides it: neither row is one a
        # run gives again, and --check does not compare it
        self.case8()
        rows, _ = self.out()
        self.assertEqual(rows["lib/Q.v"][6], mf.NAMED)
        self.assertEqual(rows["lib/P.v"][6], "made from (history; it names lib/Orig.v)")
        for p in ("lib/Q.v", "lib/P.v"):
            row = "\t".join(rows[p])
            self.assertFalse(mf.given_again(row), row)
            self.assertFalse(mf.regenerable(row), row)

    def test_record_refusal_unwritten_named_origin(self):
        # the record holds its header alone, so it keeps no row for lib/P.v, which the run finds made from its named
        # origin.  --record without --apply would write that row for a file with no licence lines, and --check would
        # report it on every run: it refuses, and writes nothing
        self.short_origin()
        self.finish()
        self.put(self.layout.record, mf.HEADER + "\n")
        before = self.snapshot()
        rc, out = self.refresh()
        self.assertEqual(rc, 1, out)
        self.assertIn("for a file the record keeps no row for: lib/P.v, decided `made from (named origin)`.", out)
        self.assertEqual(self.snapshot(), before)

    def test_a_named_origin_s_file_that_loses_its_licence_lines(self):
        # after --apply the record keeps lib/P.v's `made from (named origin)` row.  Its licence lines then come off, its
        # text back to what it was before --apply, and a run decides it again, giving that row.  --check exits 1, not
        # drift: the row is one no run gives again.  --record refuses (back), and writes nothing: the run's row in the
        # record would hide that the file lost what --apply wrote
        before = self.short_origin()
        rows, _ = self.apply_then_check()
        self.assertEqual(rows["lib/P.v"][6], mf.NAMED)
        self.assertTrue(mf.ANTHROPIC.search(self.read("lib/P.v")))
        self.put(os.path.join(self.root, "lib/P.v"), before)
        self.assert_check(1, ["+ " + "\t".join(rows["lib/P.v"])])
        snapshot = self.snapshot()
        rc, out = self.refresh()
        self.assertEqual(rc, 1, out)
        self.assertIn("a run decides lib/P.v again, which the record accounts for as a file that carries licence lines",
                      out)
        self.assertEqual(self.snapshot(), snapshot)

    def test_left_bare_rows_and_the_row_of_a_left_bare_file_s_mit_tag(self):
        # case_bare_origin's run gives lib/O.v `left bare (overrules made from (block))`, and lib/P.v, a tagged file
        # that takes lib/O.v's decision, `left bare (Apache-2.0 OR MIT tag becomes MIT)`; lib/L.v, declared, of its own
        # code, is plain `left bare`.  --apply leaves a file left bare as it is, so a run gives its row again.  It
        # gives lib/P.v the MIT tag, after which no run decides lib/P.v: its row starts with `left bare` and is not
        # given again
        self.case_bare_origin()
        self.files("", dict(L=2), L=code("l", 10))
        self.declared.append(("lib/L.v", "ours: written for this test"))
        rows, _ = self.out()
        for p, decision, again in (("lib/L.v", mf.LEFT_BARE, True),
                                   ("lib/O.v", "left bare (overrules made from (block))", True),
                                   ("lib/P.v", "left bare (Apache-2.0 OR MIT tag becomes MIT)", False)):
            with self.subTest(path=p):
                row = "\t".join(rows[p])
                self.assertEqual(rows[p][6], decision)
                self.assertIs(mf.given_again(row), again, row)
                self.assertIs(mf.regenerable(row), again, row)

    def test_record_refusal_unwritten_left_bare_mit_tag(self):
        # the record holds its header alone.  The run gives lib/O.v `left bare (overrules made from (block))`, a row a
        # run gives again, and lib/P.v the MIT tag of a file left bare, a decision --apply carries out, for a file the
        # record keeps no row for.  --record without --apply refuses that row alone, says what the MIT tag cannot tell,
        # and writes nothing
        self.case_bare_origin()
        self.finish()
        self.put(self.layout.record, mf.HEADER + "\n")
        before = self.snapshot()
        rc, out = self.refresh()
        self.assertEqual(rc, 1, out)
        self.assertIn("for a file the record keeps no row for: lib/P.v, decided `left bare (Apache-2.0 OR MIT tag "
                      "becomes MIT)`.", out)
        self.assertIn("A file decided with the MIT tag keeps Anthropic's tag without Anthropic's copyright line", out)
        self.assertNotIn("lib/O.v, decided", out)
        self.assertEqual(self.snapshot(), before)

    def test_drift_a_new_file_beside_a_named_origin_s_applied_row(self):
        # after --apply the record keeps lib/P.v's `made from (named origin)` row, and a run decides lib/P.v no more.
        # A new file of its own code, with no licence lines and no origin, gives a `written here` row the record
        # lacks, for a path the record holds no row for: drift, and the line that says so comes right after that row
        self.short_origin()
        self.apply_then_check()
        self.files("", dict(W=3), W=code("w", 10))
        self.finish()
        self.assert_check(3, ["+ lib/W.v\t0\t0\t10\t0.000\t-\twritten here\t"])

    def test_no_drift_a_written_here_row_for_the_path_of_an_applied_row(self):
        # the record keeps lib/P.v's `made from (named origin)` row, and lib/P.v then loses its licence lines and its
        # derive_y line and holds code of its own, so the run finds it written here.  That `+` row is one a run gives
        # again, but for a path the record holds in a row of another kind: exit 1, not drift, since --record refuses
        # the run's row (back)
        self.short_origin()
        rows, _ = self.apply_then_check()
        self.assertEqual(rows["lib/P.v"][6], mf.NAMED)
        self.write("lib/P.v", code("p", 10))
        self.assert_check(1, ["+ lib/P.v\t0\t0\t10\t0.000\t-\twritten here\t"])


def chains(rows, before):
    """Each `made from` row's chain of sources, followed to a file with Anthropic's lines before the run (before): the
    chains, or AssertionError naming a chain that returns to a file of it or ends elsewhere."""
    source = {p: r[5] for p, r in rows.items() if r[6].startswith("made from")}
    out = {}
    for p in sorted(source):
        chain = [p]
        while chain[-1] in source:
            if source[chain[-1]] in chain:
                raise AssertionError("the chain %s returns to %s" % (chain, source[chain[-1]]))
            chain.append(source[chain[-1]])
        if chain[-1] not in before:
            raise AssertionError("the chain %s ends at a file without Anthropic's lines before the run" % chain)
        out[p] = chain
    return out


class OneAtATime(Cases):
    """The run licenses one file at a time, the strongest first, and a file it licenses is a source for each file
    still undecided (cases 12 to 14)."""

    def test_case_12_a_file_licensed_in_the_run_is_a_source(self):
        # lib/Q.v (31 lines of lib/R.v) joins first, being the stronger; then lib/P.v, which holds 6 lines of lib/R.v in
        # a row and lib/Q.v's own block of 40 lines, is made from lib/Q.v.  OSSV-400's generator decided both in its
        # first loop over the files, whose sources were only the files with Anthropic's lines before the run, and did
        # not decide a `made from` file again: lib/P.v was `made from (run of 6)` lib/R.v
        self.case12()
        rows, _ = self.out(apply=True)
        self.assertEqual(rows["lib/Q.v"][5:7], ["lib/R.v", "made from (block)"])
        self.assertEqual(rows["lib/Q.v"][3], "71")
        self.assertEqual(rows["lib/P.v"][5:7], ["lib/Q.v", "made from (block)"])
        self.assertEqual(rows["lib/P.v"][3], "46")
        q = self.read("lib/Q.v").split("\n")
        made = ("(* Modified by Theorem Labs, 2026-11: made from proofs/demo/fuzz_demo/lib/Q.v; 6 of its 46 lines of "
                "code are new or changed and 31 lines of the source are left out. *)")
        self.assertEqual(rows["lib/P.v"][7], made)
        self.assertEqual(self.read("lib/P.v"), self.text(q[:3], [made], code("q", 40), code("r", 6)))

    def test_case_13_two_files_that_a_fixpoint_makes_name_each_other(self):
        # lib/P.v and lib/Q.v share a block lib/R.v lacks, and each holds a block of lib/R.v long enough to be made
        # from it.  OSSV-400's generator decided both from lib/R.v in its first loop over the files; a
        # plain loop to a fixpoint, deciding every file again until nothing changes, makes lib/P.v and lib/Q.v name
        # each other here
        self.case13()
        rows, _ = self.out()
        # lib/Q.v's block of lib/R.v is the longer: it joins first, and lib/P.v is made from it
        self.assertEqual(rows["lib/Q.v"][5:7], ["lib/R.v", "made from (block)"])
        self.assertEqual(rows["lib/Q.v"][3], "80")
        self.assertEqual(rows["lib/P.v"][5:7], ["lib/Q.v", "made from (block)"])
        self.assertEqual(rows["lib/P.v"][3], "72")
        self.assertEqual(chains(rows, {"lib/R.v"}), {"lib/P.v": ["lib/P.v", "lib/Q.v", "lib/R.v"],
                                                     "lib/Q.v": ["lib/Q.v", "lib/R.v"]})
        # the same block of lib/R.v, so that the two tie: the first path is made from lib/R.v, and the other from it
        self.case13(equal=True)
        rows, _ = self.out()
        self.assertEqual(rows["lib/P.v"][5:7], ["lib/R.v", "made from (block)"])
        self.assertEqual(rows["lib/P.v"][3], "80")
        self.assertEqual(rows["lib/Q.v"][5:7], ["lib/P.v", "made from (block)"])
        self.assertEqual(rows["lib/Q.v"][3], "80")
        self.assertEqual(chains(rows, {"lib/R.v"}), {"lib/P.v": ["lib/P.v", "lib/R.v"],
                                                     "lib/Q.v": ["lib/Q.v", "lib/P.v", "lib/R.v"]})

    def test_case_14_any_order_of_the_files_gives_the_same_record(self):
        for k, case in (("C1", self.case1), ("C6", self.case6), ("C8", self.case8), ("C10", self.case10),
                        ("C12", self.case12), ("C13", self.case13), ("D1", self.case_bare_origin),
                        ("D2", self.case_tagged_origin), ("F1", self.case_failed_history),
                        ("G1", self.case_late_history), ("G2", self.case_cycle), ("G3", self.case_broken_cycle),
                        ("G4", self.case_history_and_tagged_origin), ("G5", self.case_tagged_cycle),
                        ("G6", self.case_history_and_origin),
                        ("G7", lambda k: self.case_history_and_origin(k, bare=True)),
                        ("G8", self.case_tagged_origin_licensed)):
            case(k)
        # a file named in history-named.tsv whose history source the rule licenses in the run, and which the rule
        # also finds made from a file with Anthropic's lines: its history row waits, then decides it.  On OSSV-400's
        # generator its row was the rule's in path order and the history's in reversed order
        self.files("X", dict(R=1, S=2, T=1, H=2), R=ANTHROPIC + code("xa", 40), S=code("xa", 40),
                   T=ANTHROPIC + code("xb", 40), H=code("xb", 40))
        self.named.append(("lib/XH.v", "lib/XS.v"))
        self.finish()
        with contextlib.redirect_stderr(io.StringIO()):
            first = None
            for order in ("path", "reversed", 1, 2, 3):
                for shortcut in (True, False):
                    with self.subTest(order=order, shortcut=shortcut):
                        got = self.direct(order, shortcut)
                        first = first or got
                        self.assertEqual(got, first)
        result = first[0]
        self.assertEqual(result["lib/XH.v"][4:], ("lib/XS.v", "made from (history)"))
        self.assertEqual(result["lib/XS.v"][4:], ("lib/XR.v", "made from (block)"))
        self.assertEqual(result["lib/C12P.v"][4:], ("lib/C12Q.v", "made from (block)"))
        self.assertEqual(result["lib/C13P.v"][4:], ("lib/C13Q.v", "made from (block)"))
        self.assertEqual(result["lib/C1Copy.v"][4:], ("lib/C1Orig.v", "made from (named origin)"))
        self.assertEqual(result["lib/C10P.v"][4:], ("lib/C10Mid.v", "made from (named origin)"))
        self.assertEqual(result["lib/C8P.v"][4:], ("lib/C8H.v", "made from (history; it names lib/C8Orig.v)"))
        self.assertEqual(result["lib/C6P3.v"][5], "left bare")
        self.assertEqual(result["lib/D1P.v"][4:], (None, "left bare"))
        self.assertEqual(first[3]["lib/D1P.v"], "ours: not copied from lib/D1X.v")
        self.assertEqual(result["lib/D2P.v"][4:], ("lib/D2X.v", "made from (block)"))
        # two files whose history rows fail at one stall, the one's naming the other, and that name an origin: they
        # are decided together against one A, which holds lib/F1R.v and not lib/F1S.v, so both take their origin.
        # Deciding them one at a time, lib/F1P.v took lib/F1S.v by its history row when lib/F1S.v joined first, in
        # reversed order
        self.assertEqual(result["lib/F1P.v"][4:], ("lib/F1R.v", "made from (named origin)"))
        self.assertEqual(result["lib/F1S.v"][4:], ("lib/F1R.v", "made from (named origin)"))
        # a file left bare whose history row still waits at the end: its history source is not licensed, and its
        # origin is
        self.assertEqual(result["lib/F1B.v"][4:], ("lib/F1R.v", "left bare (overrules made from (named origin))"))
        self.assertEqual(result["lib/F1B.v"][2], 40)
        self.assertEqual(first[3]["lib/F1B.v"], "ours: not copied from lib/F1R.v")
        # a failed history row, the file's one claim, decides it when the rule licenses its source after the stall
        self.assertEqual(result["lib/G1P.v"][4:], ("lib/G1X.v", "made from (block)"))
        self.assertEqual(result["lib/G1H.v"][4:], ("lib/G1P.v", "made from (block)"))
        self.assertEqual(result["lib/G1Q.v"][4:], ("lib/G1H.v", "made from (history)"))
        # a cycle of named origins: the rule licenses lib/G2A.v, and lib/G2B.v takes it as its origin
        self.assertEqual(result["lib/G2A.v"][4:], ("lib/G2X.v", "made from (block)"))
        self.assertEqual(result["lib/G2B.v"][4:], ("lib/G2A.v", "made from (named origin)"))
        # a cycle that the rule breaks, licensing lib/G3C.v: lib/G3A.v waits again, for lib/G3B.v, left bare, which
        # takes lib/G3C.v; and a file left bare whose history row decides it names no tagged origin that the run
        # does not license
        self.assertEqual(result["lib/G3C.v"][4:], ("lib/G3X.v", "made from (block)"))
        self.assertEqual(result["lib/G3B.v"][4:], ("lib/G3C.v", "left bare (overrules made from (named origin))"))
        self.assertEqual(result["lib/G3A.v"][4:], (None, "left bare (overrules made from (named origin))"))
        self.assertEqual(result["lib/G4B.v"][4:], ("lib/G4X.v", "left bare (overrules made from (history))"))
        # a cycle with a tagged file: lib/G5A.v stops waiting for lib/G5T.v, the tagged file, and the rule finds it
        # written here; lib/G5T.v and lib/G5C.v wait while lib/G5T.v is tagged, and take that decision
        self.assertEqual(result["lib/G5A.v"][4:], (None, "written here"))
        self.assertEqual(result["lib/G5C.v"][4:], ("lib/G5X.v", "written here"))
        self.assertEqual(result["lib/G5T.v"][4:], (None, "written here"))
        # a history source and a named origin both licensed: the history row comes first, for a file deferred and for
        # a file left bare
        self.assertEqual(result["lib/G6P.v"][4:], ("lib/G6H.v", "made from (history; it names lib/G6O.v)"))
        self.assertEqual(result["lib/G7P.v"][4:], ("lib/G7H.v",
                                                   "left bare (overrules made from (history; it names lib/G7O.v))"))
        # a file that waits for a tagged origin, which the rule licenses first: it takes it as its named origin
        self.assertEqual(result["lib/G8P.v"][4:], ("lib/G8O.v", "made from (named origin)"))
        # the command line, in two processes with two hash seeds
        self.assertIn(b"\tmade from (history)\t", self.outs_under_two_hash_seeds())


def pieces(total, most):
    """total in parts of most, in order, the last part the rest."""
    return [most] * (total // most) + ([total % most] if total % most else [])


class Measure(NewNames, Cases):
    """OSSV-552's R1: the measure (its plan's PD3 to PD5) through the command line, on scratch units: the rows of OUT,
    each by its source (column 6) and its decision (column 7).  The closer source of check c1; the base, the hashes
    held by more than CUTOFF of the unit's files, which count for nothing; each arm of the rule at its constant, and
    one below it; and the ties.  A case counts by the unit's own fingerprints (u.prints, less u.base):
    held_distinctive is the number of distinct non-base hashes of a file that a source's fingerprints hold, m that of
    the file's, share the first over m, and a run the most distinct hashes of a series of the file's non-base
    fingerprints in a row, in position order, whose hashes the source holds: a hash repeated in a row counts once."""

    def nonbase(self, u, p):
        """p's fingerprints that are not base: [(position, hash)], in position order."""
        base = set(self.new("base", u))
        return [(i, h) for i, h in self.new("prints", u)(p) if h not in base]

    @staticmethod
    def scored(mine, theirs):
        """(held_distinctive, m, share, run) of a file whose non-base fingerprints are mine, against a source whose
        fingerprints' hashes are theirs; run the most distinct hashes of a series of mine in a row that theirs holds."""
        held = {h for _, h in mine if h in theirs}
        m = len({h for _, h in mine})
        top, run = 0, set()
        for _, h in mine:
            if h in theirs:
                run.add(h)
            else:
                run.clear()
            top = max(top, len(run))
        return len(held), m, len(held) / m if m else 0.0, top

    def against(self, u, p, q):
        """scored of p against q, files of the unit u."""
        return self.scored(self.nonbase(u, p), {h for _, h in self.new("prints", u)(q)})

    def held(self, u, p, q):
        """The column held of p's row against q: the distinct hashes of p's fingerprints that q's hold, base ones
        included."""
        prints = self.new("prints", u)
        return len({h for _, h in prints(p)} & {h for _, h in prints(q)})

    def base_files(self, n, lines, heads=(ANTHROPIC,)):
        """n files lib/Base/B_<letters>.v, first added at 1, each with the licence lines of heads in turn, then lines,
        then a line of its own: each holds every fingerprint of lines alone, whose windows each of them holds."""
        for i in range(n):
            stem = "Base/" + token("B", i)
            self.files("", {stem: 1}, **{stem: heads[i % len(heads)] + lines + code(token("own", i), 1)})

    def chunked(self, s, word, counts, m=None):
        """The lines of a file made of slices of s (the lines of a source's code, one token each: stream) and of tokens
        of word, and its scored against s, by the fingerprints of the lines as they are (no mask changes them).  For
        each count c of counts, in order: a slice of s that gives the file c more fingerprints that s holds, all of
        them in a row, the slices in s's order with W + K tokens of s between two of them; then W + K - 1 tokens of
        word, so that no window that holds a hash of a slice holds one of the next, and the fingerprints of two slices
        are not in a row.  Then, when m is given, as many more tokens of word as give the file m fingerprints in all
        (each token more gives the file at most one fingerprint more, and takes none away).  Fails, saying which, when
        no slice gives its count."""
        k, w = self.new("K"), self.new("W")
        tokens, fingerprints = self.new("tokens"), self.new("fingerprints")
        theirs = {h for _, h in fingerprints(tokens(s))}

        def score(x):
            return self.scored(fingerprints(tokens(x)), theirs)

        own = (token(word, i) for i in itertools.count())
        x, at, want, most = [], 0, 0, 0
        for c in counts:
            want, most = want + c, max(most, c)
            gap = [next(own) for _ in range(w + k - 1)]
            found = None
            for start in range(at, at + 2 * w):
                lo, hi = 1, len(s) - start
                while lo < hi:   # the shortest slice from start that gives want or more
                    mid = (lo + hi) // 2
                    if score(x + s[start:start + mid] + gap)[0] >= want:
                        hi = mid
                    else:
                        lo = mid + 1
                found = next(((start, n) for n in range(lo, min(lo + k, len(s) - start) + 1)
                              if score(x + s[start:start + n] + gap)[::3] == (want, most)), None)
                if found:
                    break
            self.assertIsNotNone(found, "no slice of %s from its token %d gives the file %d fingerprints that it "
                                        "holds, %d of them in a row" % (s[0], at, want, most))
            start, n = found
            x += s[start:start + n] + gap
            at = start + n + w + k
        if m is not None:
            have = score(x)[1]
            self.assertLessEqual(have, m, "the slices and gaps alone give %d fingerprints, more than %d" % (have, m))
            tail = [next(own) for _ in range((m - have + 1) * w)]
            lo, hi = 0, len(tail)
            while lo < hi:   # the shortest tail that gives m or more, which gives m
                mid = (lo + hi) // 2
                if score(x + tail[:mid])[1] >= m:
                    hi = mid
                else:
                    lo = mid + 1
            x += tail[:lo]
        got = score(x)
        self.assertEqual(got[::3], (want, most))
        if m is not None:
            self.assertEqual(got[1], m)
        return x, got

    def test_short_lines_and_a_reordered_block_name_the_closer_source(self):
        # check c1: lib/X.v holds lib/B.v's 60 lines of fewer than 20 characters in their order, and its block of 40
        # lines in reversed order, then 8 lines of lib/A.v of 20 or more characters in their order.  lib/B.v holds the
        # most of its fingerprints, more than half of them: lib/X.v is made from lib/B.v.  The measure before OSSV-552
        # read only the long lines, of which lib/X.v holds 8 of lib/A.v's in order and one of lib/B.v's: its row named
        # lib/A.v, `made from (run of 8)`.  This case reads no name that generator lacks, so that it fails there on its
        # assertion (the negative control of check c1)
        a, b = code("a", 20), short("b", 60) + code("b", 40)
        self.files("", dict(A=1, B=1, X=2), A=ANTHROPIC + a, B=ANTHROPIC + b, X=b[:60] + b[60:][::-1] + a[4:12])
        rows, _ = self.out()
        self.assertIn("lib/X.v", rows, "lib/X.v has no licence lines: a run decides it")
        row = rows["lib/X.v"]
        self.assertEqual(row[5], "lib/B.v", "lib/X.v holds lib/B.v's short lines and a block of it reversed, and 8 "
                                            "long lines of lib/A.v: its source is lib/B.v; its row: %s"
                                            % "\t".join(row))
        self.assertIn(row[6], ("made from (block)", "made from (share)"), "\t".join(row))

    def test_a_file_with_only_base_fingerprints_names_no_source(self):
        # check c1, its second part: lib/X.v holds only lines that CUTOFF files with Anthropic's lines hold, so each of
        # its fingerprints is held by CUTOFF + 1 files of the unit: it has no non-base fingerprint and no best source,
        # and is written here, its source `-`.  The measure before OSSV-552 found it made from (share) one of them
        cutoff = self.new("CUTOFF")
        common = code("base", 6)
        self.base_files(cutoff, common)
        self.files("", dict(X=2), X=common)
        u = mf.Unit(self.top, self.layout)
        mine = {h for _, h in self.new("prints", u)("lib/X.v")}
        self.assertTrue(mine)
        self.assertLessEqual(mine, set(self.new("base", u)), "the fixture: every fingerprint of lib/X.v is base")
        rows, _ = self.out()
        self.assertIn("lib/X.v", rows, "lib/X.v has no licence lines: a run decides it")
        self.assertEqual(rows["lib/X.v"][2:], ["0", "6", "0.000", "-", "written here", ""], "\t".join(rows["lib/X.v"]))

    def test_a_hash_held_by_the_cutoff_of_files_counts_and_one_more_is_base(self):
        # the base is counted over the unit's .v files outside provenance/ (u.files), whatever their licence lines; a
        # file under provenance/ and a file of another fuzz target that a file of the unit names add nothing to it
        cutoff, tokens, fingerprints = self.new("CUTOFF"), self.new("tokens"), self.new("fingerprints")
        common = code("base", 3)
        self.base_files(cutoff, common, heads=(ANTHROPIC, [], [mf.MIT_TAG], [OWN]))
        self.write("provenance/Base.v", ANTHROPIC + common)
        self.put_far("lib/O.v", ANTHROPIC + common)
        self.files("", dict(Named=2), Named=[ported(far("lib/O.v"))] + code("named", 2))
        held = {h for _, h in fingerprints(tokens(common))}   # each file that holds the lines in a row holds these
        u = mf.Unit(self.top, self.layout)
        prints = self.new("prints", u)
        holders = collections.Counter(h for p in sorted(u.files) for h in {h for _, h in prints(p)})
        self.assertTrue(held)
        self.assertEqual({holders[h] for h in held}, {cutoff},
                         "the fixture: CUTOFF files of the unit hold each of them")
        self.assertFalse(held & set(self.new("base", u)), "a hash held by CUTOFF (%d) files of the unit counts: it is "
                                                          "not base" % cutoff)
        self.files("", {"Base/Extra": 2}, **{"Base/Extra": common + code("extra", 1)})
        u = mf.Unit(self.top, self.layout)
        base = set(self.new("base", u))
        self.assertLessEqual(held, base, "a hash held by CUTOFF + 1 (%d) files of the unit is base" % (cutoff + 1))
        self.assertFalse({h for _, h in self.new("prints", u)("lib/Named.v")} & base,
                         "a hash one file holds is not base")

    def test_the_base_is_the_same_on_the_output_of_apply(self):
        # the base is counted over all of the unit's files, whose lines of code --apply does not change: CUTOFF files
        # with Anthropic's lines and lib/X.v hold the common lines, so their hashes are base before --apply, and after
        # it, when lib/X.v carries Anthropic's lines too.  A base counted over the files with Anthropic's lines would
        # gain them, and --check right after --apply would not pass
        cutoff = self.new("CUTOFF")
        common = code("base", 3)
        self.base_files(cutoff, common)
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 40), X=common + code("src", 40))
        before = set(self.new("base", mf.Unit(self.top, self.layout)))
        self.assertTrue(before, "the fixture: the hashes of the common lines, held by CUTOFF + 1 files, are base")
        rows, _ = self.apply_then_check()
        self.assertIn("lib/X.v", rows)
        self.assertEqual(rows["lib/X.v"][5], "lib/Src.v", "\t".join(rows["lib/X.v"]))
        self.assertTrue(self.read("lib/X.v").startswith("\n".join(ANTHROPIC) + "\n"), "--apply wrote lib/X.v")
        self.assertEqual(set(self.new("base", mf.Unit(self.top, self.layout))), before)

    def test_block_share_run_and_borderline_at_their_thresholds(self):
        # each arm of the rule at its constant gives its decision, and one below it the next arm's.  Each lib/X<c>.v is
        # made of slices of lib/S<c>.v, which has Anthropic's lines, and of tokens of its own (chunked), its counts
        # taken from the constants as the generator has them, so that a calibration of the constants changes the
        # fixtures and not the case
        held_f, min_f, run_f = self.new("HELD_F"), self.new("MIN_F"), self.new("RUN_F")
        k, w = self.new("K"), self.new("W")
        share, border, half = mf.SHARE, mf.BORDER, held_f // 2
        self.assertTrue(2 <= run_f < held_f and 2 <= min_f < half, "this case needs 2 <= RUN_F < HELD_F and 2 <= MIN_F "
                        "< HELD_F // 2: HELD_F %d, MIN_F %d, RUN_F %d" % (held_f, min_f, run_f))
        ran, near = max(min_f, run_f), max(min_f, run_f - 1)
        # {c: (the counts of its slices, its fingerprints (None: those its slices and gaps give), its decision)}
        cases = {
            "A": ([held_f], None, "made from (block)"),                                      # a block at HELD_F
            "B": ([held_f - 1], None, "made from (share)"),                                  # below: share 0.9 or more
            "C": ([min_f], round(min_f / share), "made from (share)"),                       # SHARE, with MIN_F
            "D": ([ran], int(ran / share) + 1, "made from (run of %d)" % ran),               # below SHARE: a run
            "E": ([min_f - 1], None,                                                         # below MIN_F: no best
                  "made from (run of %d)" % (min_f - 1) if min_f - 1 >= run_f else "written here"),
            "F": ([run_f], int(run_f / share) + 1, "made from (run of %d)" % run_f),         # a run of RUN_F
            "G": (pieces(near, run_f - 1), int(near / share) + 1, "borderline: written here"),    # below RUN_F
            "H": (pieces(min_f, run_f - 1), round(min_f / border), "borderline: written here"),   # share at BORDER
            "I": (pieces(min_f, run_f - 1), int(min_f / border) + 1, "written here"),             # below BORDER
            "J": (pieces(half, run_f - 1), int(half / border) + 1, "borderline: written here"),   # HELD_F // 2 held
            "K": (pieces(half - 1, run_f - 1), int((half - 1) / border) + 1, "written here")}     # one fewer
        got = {}
        for case, (counts, m, _decision) in cases.items():
            s = stream("s" + case.lower(), sum(counts) * (w + 1) + len(counts) * 2 * (w + k) + 4 * w)
            x, got[case] = self.chunked(s, "x" + case.lower(), counts, m)
            self.files("", {"S" + case: 1, "X" + case: 2}, **{"S" + case: ANTHROPIC + s, "X" + case: x})
        self.assertEqual((got["C"][2], got["H"][2]), (share, border), "the fixtures: share at SHARE, and at BORDER")
        self.assertGreaterEqual(got["B"][2], share)
        u = mf.Unit(self.top, self.layout)
        for case, scores in got.items():
            self.assertEqual(self.against(u, "lib/X%s.v" % case, "lib/S%s.v" % case), scores,
                             "lib/X%s.v: its counts by the unit's fingerprints are not its fixture's" % case)
        rows, _ = self.out()
        for case, (_counts, _m, decision) in cases.items():
            h, mm, sh, run = got[case]
            p, q = "lib/X%s.v" % case, "lib/S%s.v" % case
            source = q if h >= min_f or decision.startswith("made from (run of ") else "-"
            self.assertIn(p, rows, "%s has no licence lines: a run decides it" % p)
            row = rows[p]
            self.assertEqual(row[5:7], [source, decision],
                             "%s: %s holds %d of its %d non-base fingerprints, %d of them in a row (share %.3f), with "
                             "HELD_F %d, MIN_F %d, RUN_F %d, SHARE %s and BORDER %s; its row: %s"
                             % (p, q, h, mm, run, sh, held_f, min_f, run_f, share, border, "\t".join(row)))
            if source != "-":
                self.assertEqual(row[1:5], [str(self.held(u, p, q)), str(h), str(len(u.code(p))), "%.3f" % sh],
                                 "%s: held, held_distinctive, lines_of_code and share against %s" % (p, q))

    def test_a_hash_repeated_in_a_row_is_no_run(self):
        # a run counts each of its hashes once.  lib/X.v repeats one line many times in a row, between lines of its
        # own, and lib/S.v, which has Anthropic's lines, holds that line once, between lines of its own: of lib/X.v's
        # non-base fingerprints, lib/S.v holds one hash, at RUN_F + 5 or more entries in a row.  That is a run of 1,
        # and with fewer than MIN_F of its hashes held lib/X.v has no best source: it is written here, its source `-`.
        # Counting the entries of a run would find lib/X.v `made from (run of N)` lib/S.v, as it found
        # curl/fuzz_fnmatch's lib/Prog/FnmSlot.v `made from (run of 29)` lib/A/AE2x.v, with held_distinctive 1.  The
        # line is the first of rep's tokens that gives the fixture by the generator's own fingerprints, so that a
        # calibration of K or W changes the fixture and not the case
        min_f, run_f = self.new("MIN_F"), self.new("RUN_F")
        tokens, fingerprints = self.new("tokens"), self.new("fingerprints")
        self.assertTrue(2 <= min_f and 2 <= run_f, "this case needs 2 <= MIN_F and 2 <= RUN_F: MIN_F %d, RUN_F %d"
                        % (min_f, run_f))

        def held_in_a_row(mine, theirs):
            """(the distinct hashes of mine, fingerprints [(position, hash)], that theirs holds, the most entries of
            mine in a row whose hashes theirs holds)."""
            top = n = 0
            for _, h in mine:
                n = n + 1 if h in theirs else 0
                top = max(top, n)
            return {h for _, h in mine if h in theirs}, top

        reps, own, others = 2 * (run_f + 5), code("xown", 20), code("sown", 20)
        for i in range(100):
            # each run of K tokens of the line, repeated, holds a token of its own (rep's token i, with _a to _d), so
            # it shares no run of K tokens with the lines around it
            line = "  destruct {0}_a as [{0}_b | {0}_c]; apply {0}_d.".format(token("rep", i))
            x, s = own[:10] + [line] * reps + own[10:], others[:10] + [line] + others[10:]
            held, entries = held_in_a_row(fingerprints(tokens(x)), {h for _, h in fingerprints(tokens(s))})
            if len(held) == 1 and entries >= run_f + 5:
                break
        else:
            self.fail("no line of rep's first 100 tokens, repeated %d times, gives one hash that the source holds at "
                      "%d or more entries in a row" % (reps, run_f + 5))
        self.files("", dict(S=1, X=2), S=ANTHROPIC + s, X=x)
        u = mf.Unit(self.top, self.layout)
        held, entries = held_in_a_row(self.nonbase(u, "lib/X.v"), {h for _, h in self.new("prints", u)("lib/S.v")})
        self.assertEqual(len(held), 1, "the fixture: lib/S.v holds one of lib/X.v's non-base hashes")
        self.assertGreaterEqual(entries, run_f + 5, "the fixture: lib/S.v holds RUN_F + 5 or more entries in a row")
        scores = self.against(u, "lib/X.v", "lib/S.v")
        self.assertEqual((scores[0], scores[3]), (1, 1), "lib/X.v against lib/S.v: one hash held, a run of 1")
        rows, _ = self.out()
        self.assertIn("lib/X.v", rows, "lib/X.v has no licence lines: a run decides it")
        self.assertEqual(rows["lib/X.v"][5:7], ["-", "written here"],
                         "lib/X.v repeats one line that lib/S.v holds once: lib/S.v holds 1 of lib/X.v's %d non-base "
                         "hashes, at %d entries in a row, a run of 1, with MIN_F %d and RUN_F %d; its row: %s"
                         % (scores[1], entries, min_f, run_f, "\t".join(rows["lib/X.v"])))

    def test_ties_take_the_twin_then_the_same_name_then_the_path(self):
        # each file holds the whole code of each of its sources, so the sources tie on held_distinctive and on held:
        # the twin's X.v comes first, then the file of the same name, then the first path
        held_f, min_f = self.new("HELD_F"), self.new("MIN_F")
        groups = (("T_cf", "ta", ("A1", "T", "Z/T_cf"), "lib/T.v"),   # the twin X.v of X_cf.v, over the other two
                  ("N", "na", ("B2", "Z/N"), "lib/Z/N.v"),             # the same name, over the first path
                  ("P", "pa", ("D3", "C3"), "lib/C3.v"))                # the first path
        for stem, word, sources, _want in groups:
            times, files = {stem: 2}, {stem: code(word, 40)}
            for q in sources:
                times[q], files[q] = 1, ANTHROPIC + code(word, 40)
            self.files("", times, **files)
        rows, _ = self.out()
        u = mf.Unit(self.top, self.layout)
        for stem, _word, sources, want in groups:
            p = "lib/%s.v" % stem
            scores = {q: self.against(u, p, "lib/%s.v" % q) + (self.held(u, p, "lib/%s.v" % q),) for q in sources}
            self.assertEqual(len(set(scores.values())), 1, "the fixture: the sources of %s tie: %s" % (p, scores))
            h = scores[sources[0]][0]
            self.assertGreaterEqual(h, min_f)
            self.assertIn(p, rows, "%s has no licence lines: a run decides it" % p)
            self.assertEqual(rows[p][5:7], [want, "made from (block)" if h >= held_f else "made from (share)"],
                             "\t".join(rows[p]))


class Pool(Cases):
    """A unit of POOL_FLOOR .v files or more is measured in a pool of processes before the run decides any file
    (Unit.measure_all), and a smaller one in the run's own process, as the unit of every other case is.  Each case
    measures such a unit in the pool and in one process (a copy of the generator whose floor no unit reaches), and the
    two must keep the same counts of lines of code and hashes, give the same rows and fail alike."""

    def setUp(self):
        super().setUp()
        if mf.cpus() < 2:
            self.skipTest("one CPU: a run measures every file in its own process, so there is no pool to test")

    def large_unit(self):
        """40 files more than POOL_FLOOR: each fourth one Anthropic's, the next a copy of it, the next a part of it and
        lines of its own, the next lines of its own alone; every file with one Require line and one proof, which more
        than CUTOFF files hold (base), and each copy with a line that names its source's module (a stem, masked)."""
        common = ["Proof.", "  intros; simpl; lia.", "Qed."]
        times, files = {}, {}
        for i in range(mf.POOL_FLOOR + 40):
            w, src = chr(97 + i // 26) + chr(97 + i % 26), chr(97 + (i - i % 4) // 26) + chr(97 + (i - i % 4) % 26)
            lines = (code("s" + w, 40) if i % 4 == 0
                     else code("s" + src, 40) + ["Check F%s.s%s_aa." % (src, src)] if i % 4 == 1
                     else code("s" + src, 12) + code("o" + w, 12) if i % 4 == 2
                     else code("o" + w, 10))
            times["F" + w] = 1 if i % 4 == 0 else 2
            files["F" + w] = (ANTHROPIC if i % 4 == 0 else []) + ["From Coq Require Import Lia."] + lines + common
        self.files("", times, **files)
        self.finish()

    def forged(self, old, new):
        """The scratch checkout's generator, the one its unit file runs, with its one text old made new."""
        path = os.path.join(self.top, "dev/licence/made_from.py")
        with open(path, encoding="utf-8") as f:
            text = f.read()
        self.assertEqual(text.count(old), 1, old)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text.replace(old, new))

    def in_one_process(self):
        """The scratch checkout's generator with a floor that no unit reaches: it measures every file in the run's own
        process, as the generator did before its pool."""
        self.forged("\nPOOL_FLOOR = 200\n", "\nPOOL_FLOOR = 10 ** 9\n")

    def plant(self, what):
        """The scratch checkout's generator, with what (a statement) done in tokens whenever a line it reads holds
        boom_, which only lib/Boom.v's lines do."""
        line = "    return [t for line in lines for t in CODE_TOKEN.findall(line)]\n"
        self.forged(line, '    if any("boom_" in x for x in lines):\n        %s\n%s' % (what, line))
        self.write("lib/Boom.v", code("boom", 10))

    def test_the_pool_keeps_the_counts_and_hashes_one_process_computes(self):
        self.large_unit()
        alone, pooled = mf.Unit(self.top, self.layout), mf.Unit(self.top, self.layout)
        for u in (alone, pooled):
            mf.to_decide(u)
        pooled.measure_all(3)   # three workers, whose shares are not all of one length
        self.assertEqual(pooled._all, {}, "the workers, not this process, measured the files")
        self.assertEqual(set(pooled._hash_sequences), {(False, p) for p in alone.files})
        self.assertEqual(set(pooled._lines), {(False, p) for p in alone.files})
        for p in sorted(alone.files):
            self.assertEqual(pooled._hash_sequence(p), alone._hash_sequence(p), p)
            # a row's lines_of_code: the masked lines of code less the Require line every file of the fixture holds
            self.assertEqual(pooled.lines_of_code(p), len(alone.code(p)), p)
            self.assertEqual(alone.lines_of_code(p), len(alone.code(p)), p)
        self.assertEqual(pooled.base, alone.base)
        self.assertTrue(alone.base, "the fixture: the hashes of the lines every file holds are base")
        self.assertEqual((pooled._all, pooled._code), ({}, {}),
                         "reading the counts and the hashes the pool kept masked no file again in this process")

    def test_a_unit_under_the_floor_is_measured_as_the_run_reads_it(self):
        self.files("", dict(Src=1, Copy=2), Src=ANTHROPIC + code("src", 40), Copy=code("src", 40))
        self.finish()
        u = mf.Unit(self.top, self.layout)
        u.measure_all(4)
        self.assertEqual((u._hash_sequences, u._lines), ({}, {}))

    def test_a_unit_measured_in_a_pool_gives_the_rows_of_one_process(self):
        self.large_unit()
        rc, pool = self.run_plain(out="pool.tsv")
        self.assertEqual(rc, 0, pool)
        self.in_one_process()
        rc, one = self.run_plain(out="one.tsv")
        self.assertEqual(rc, 0, one)
        self.assertEqual(pool, one)
        outs = []
        for out in ("pool.tsv", "one.tsv"):
            with open(os.path.join(self.top, out), "rb") as f:
                outs.append(f.read())
        self.assertEqual(outs[0], outs[1])
        decisions = {r[6] for r in self.rows(os.path.join(self.top, "pool.tsv"))}
        self.assertLessEqual({"made from (block)", "written here"}, decisions, decisions)

    def test_a_worker_that_raises_fails_the_run_as_one_process_does(self):
        self.large_unit()
        self.plant('raise ValueError("a planted fault")')
        rc, pool = self.run_plain(out="pool.tsv")
        self.in_one_process()
        rc_one, one = self.run_plain(out="one.tsv")
        self.assertEqual((rc, rc_one), (mf.DEFECT, mf.DEFECT), pool + one)
        for out in (pool, one):
            self.assertIn("Traceback (most recent call last):", out)
            self.assertEqual(out.rstrip("\n").split("\n")[-1], "ValueError: a planted fault", out)
        self.assertIn("measuring the unit's files, raised:", pool)
        for out in ("pool.tsv", "one.tsv"):
            self.assertFalse(os.path.exists(os.path.join(self.top, out)), out)

    def test_a_worker_killed_by_a_signal_kills_the_run_with_it(self):
        # as the memory guard's SIGKILL kills a run that measures in its own process, which --check reads as a run it
        # cannot decide on (2), not as a defect of the generator (5)
        self.large_unit()
        self.plant("os.kill(os.getpid(), 9)")
        ends = []
        for out in ("pool.tsv", "one.tsv"):
            if out == "one.tsv":
                self.in_one_process()
            p = subprocess.run([sys.executable, self.unit_file, "--top", self.top, os.path.join(self.top, out)]
                               + self.history_args(), cwd=self.top, capture_output=True, text=True, timeout=300)
            ends.append(p.returncode)
            self.assertFalse(os.path.exists(os.path.join(self.top, out)), out)
        self.assertEqual(ends, [-9, -9])


class PoolSize(unittest.TestCase):
    """The processes a run measures in: one for each CPU, or half as many, at least one, in each of the two runs of
    --check, which run at once and to which generate gives MADE_FROM_CHECK_RUN=1."""

    def test_a_run_of_check_measures_in_half_the_cpus(self):
        for n, alone, in_check in ((1, 1, 1), (2, 2, 1), (3, 3, 1), (4, 4, 2), (16, 16, 8)):
            with self.subTest(cpus=n), mock.patch.object(mf, "cpus", return_value=n):
                with mock.patch.dict(os.environ):
                    os.environ.pop(mf.CHECK_RUN, None)
                    self.assertEqual(mf.processes(), alone)
                with mock.patch.dict(os.environ, {mf.CHECK_RUN: "1"}):
                    self.assertEqual(mf.processes(), in_check)

    def test_the_cpus_are_nproc_s_count_not_the_node_s(self):
        """cpus is what nproc answers, as on a runner of the self-hosted pool, whose image's nproc answers its pod's
        CPU quota where the affinity set counts the node's CPUs (Dispatch issue OSSV-1029): with a stand-in nproc on
        PATH that prints 3, in a process whose affinity set holds 60 CPUs, a run alone measures in 3 processes.  Never
        more than the affinity set (a stand-in that prints 100 gives 60), and the affinity set where no nproc runs or
        it prints no count."""
        for said, want in (("3", 3), ("100", 60), (None, 60), ("three", 60), ("0", 60), ("", 60)):
            with self.subTest(nproc=said), tempfile.TemporaryDirectory() as d, \
                    mock.patch.object(mf.os, "sched_getaffinity", return_value=set(range(60))), \
                    mock.patch.dict(os.environ, {"PATH": d}):
                if said is not None:
                    with open(os.path.join(d, "nproc"), "w") as f:
                        f.write("#!/bin/sh\necho %s\n" % said)
                    os.chmod(os.path.join(d, "nproc"), 0o755)
                os.environ.pop(mf.CHECK_RUN, None)
                self.assertEqual((mf.cpus(), mf.processes()), (want, want))

    def test_generate_tells_each_run_it_is_one_of_two(self):
        layout = mf.Layout(os.path.join(tempfile.gettempdir(), "projects/p/h/proofs/provenance/evidence/licence",
                                        "made_from.py"), (), None)
        calls = []
        with mock.patch.object(mf.subprocess, "Popen", lambda cmd, **kwargs: calls.append((cmd, kwargs))):
            mf.generate(layout, tempfile.gettempdir(), None, "out.tsv")
        (cmd, kwargs), = calls
        self.assertEqual(cmd[1:3], ["-I", layout.unit_file])
        self.assertEqual(kwargs["env"], dict(os.environ, **{mf.CHECK_RUN: "1"}))


class OtherUnit(Cases):
    """OSSV-552's R4 (its plan's PD7 and PD8): a file a run decides that names a .v file of another fuzz target takes it
    as its source with no score, on a scratch checkout with a second fuzz target, OTHER, beside the unit.  Its row is
    `made from (named origin)`, its source column the named file's path spelled proofs/<p>/<h>/<rest> (far); --apply
    writes into it the named file's licence lines (source_licence), then the file's own `Modified by` lines that they do
    not hold, then the one `made from` line that names the named file by that path, when the file's lines of code differ
    from the named file's and none of those own lines names it after `copied from` or `Relocated from` (far_sentence),
    then the rest of the file; the row's line is that `made from` line, or `-` when the file takes none.  lib/Near.v,
    with Anthropic's lines, holds the code of each file lib/X*.v (NEAR), so the measure finds each made from lib/Near.v:
    a row that names lib/Near.v is the measure's, one that names the file of OTHER the named origin's.  No file of OTHER
    holds that code."""
    LINES = ANTHROPIC + MULTI   # the licence lines of a file of OTHER with Anthropic's lines: its source_licence
    NEAR = code("near", 40)

    def near(self, **files):
        """lib/Near.v (Anthropic's lines, then NEAR; first added at 1) and lib/<stem>.v of each of files, first added
        at 2."""
        self.files("", dict({"Near": 1}, **{stem: 2 for stem in files}), Near=ANTHROPIC + self.NEAR, **files)

    @staticmethod
    def made(rel, n, m, k):
        """The one `made from` line of a file made from rel of OTHER, its named origin, when n of its m lines of code
        are new or changed and k lines of rel's are left out (each more than 1) and no matched pair of lines differs:
        the line of a file the rule finds made from its source, naming rel by its path in OTHER, far(rel)."""
        return ("(* Modified by %s, %s: made from %s; %d of its %d lines of code are new or changed and %d lines of "
                "the source are left out. *)" % (mf.WHO, mf.WHEN, far(rel), n, m, k))

    def assert_named(self, rows, p, rel, line):
        """p's row is that of a file made from rel of OTHER, its named origin, its line the one `made from` line it
        takes, or `-` when it takes none (far_sentence)."""
        self.assertIn(p, rows, "%s names %s, and a run decides it: it has no row" % (p, far(rel)))
        self.assertEqual(rows[p][5:], [far(rel), mf.NAMED, line],
                         "%s names %s, a file of another fuzz target with Anthropic's copyright line: it is made from "
                         "it with no score; its row: %s" % (p, far(rel), "\t".join(rows[p])))

    def assert_measured(self, rows, p, named):
        """p's row is the measure's: made from lib/Near.v, which holds its code."""
        self.assertIn(p, rows, "%s, a file a run decides, has no row" % p)
        self.assertEqual(rows[p][5], "lib/Near.v", "%s names %s: it names no origin, and the measure decides it; its "
                                                   "row: %s" % (p, named, "\t".join(rows[p])))
        self.assertIn(rows[p][6], ("made from (block)", "made from (share)"), "\t".join(rows[p]))

    def assert_says_two(self, out, p, paths):
        """The run says that p names two origins, paths, and so names none."""
        line = next((x for x in out.split("\n") if x.startswith("made_from.py: %s names 2 origins, " % p)), None)
        self.assertIsNotNone(line, "the run does not say that %s names two origins, %s:\n%s" % (p, " and ".join(paths),
                                                                                               out))
        for path in paths:
            self.assertIn(path, line)
        self.assertTrue(line.endswith(": it names none"), line)

    def assert_moves(self, p, rel, line):
        """--check exits 1: its `+` row for p is the run's `made from (named origin)` row, naming rel of OTHER, its line
        line, which --check names as a decision --apply carries out (PD8)."""
        rc, out = self.check()
        self.assertEqual(rc, 1, "%s names %s, which is now one file with Anthropic's copyright line: a run gives it "
                                "`made from (named origin)`, which the record lacks:\n%s" % (p, far(rel), out))
        self.assertRegex(out, r"(?m)^\+ %s\t.*\t%s\t%s\t%s$" % (re.escape(p), re.escape(far(rel)), re.escape(mf.NAMED),
                                                               re.escape(line)))
        self.assertIn("of these, the `+` rows of %s are decisions --apply carries out" % p, out)
        self.assertNotIn(DRIFT_SAYS, out)

    def assert_one_exit(self, folder, never, names):
        """The tree as the case wrote it (finish) gives one pair of exits whatever OTHER's folder holds: a run with
        --apply whose OUT is the record, then --check, neither of them exiting with a code of never; then the same pair
        after a file with the MIT tag comes to OTHER's folder/Unrelated.v, a path that none of names, the files of the
        case that name paths of OTHER, names (Drift from another fuzz target: a run reads no file there)."""
        self.finish()
        exits, said = [], []
        for unrelated in (False, True):
            if unrelated:
                self.put_far(folder + "/Unrelated.v", [mf.MIT_TAG] + code("un", 3))
            rc, out = self.cli(self.layout.record, "--apply", *self.history_args())
            checked, out_check = self.check()
            for got, text in ((rc, out), (checked, out_check)):
                self.assertNotIn(got, never, text)
            exits.append((rc, checked))
            said.append(out + out_check)
        self.assertEqual(exits[1], exits[0], "a file at OTHER's %s/Unrelated.v, which none of %s names, changes the "
                                             "exits (--apply, --check) from %s to %s:\n%s"
                                             % (folder, ", ".join(names), exits[0], exits[1], said[1]))

    def test_relocated_from_another_fuzz_target_takes_it_with_no_score(self):
        # lib/X.v and lib/X2.v hold all of lib/Near.v and none of lib/O.v of OTHER, which their Relocated from comments
        # name, in the two layouts: each takes lib/O.v with no score, its counts against lib/O.v.  --apply writes
        # lib/O.v's licence lines, a comment over several lines whole, then the one made from line that names lib/O.v
        # (none of their lines of code is lib/O.v's, and neither has a Modified by line of its own), then the file
        self.put_far("lib/O.v", self.LINES + code("far", 10))
        notes = {"X": ported(far("lib/O.v"), after=""), "X2": ported(far("lib/O.v", new=True), after="")}
        self.near(**{s: [note] + self.NEAR for s, note in notes.items()})
        rows, _ = self.out(apply=True)
        made = self.made("lib/O.v", 40, 40, 10)
        for s, note in notes.items():
            p = "lib/%s.v" % s
            self.assert_named(rows, p, "lib/O.v", made)
            self.assertEqual(rows[p][:5], [p, "0", "0", "40", "0.000"],
                             "counted against lib/O.v, which holds none of it")
            self.assertEqual(self.read(p), self.text(self.LINES, [made, note], self.NEAR))
        self.assert_a_second_apply_changes_nothing()

    def test_copied_from_with_and_without_by_derive_y_takes_it_with_no_score(self):
        # a comment that holds copied from <path>, with by derive_y.py after it and without, the path in the layout
        # before projects/ and in that of projects/; X4's is no Modified by line.  X1, X2 and X3 name lib/O.v in a
        # Modified by line of their own, which stands as their one line: they take no made from line, and their line is
        # `-`; X4 takes the made from line that names lib/O.v
        self.put_far("lib/O.v", self.LINES + code("far", 10))
        notes = {"X1": "(* Modified by Theorem Labs, 2026-11: copied from %s, its module names changed by derive_y.py. "
                       "*)" % far("lib/O.v"),
                 "X2": "(* Modified by Theorem Labs, 2026-11: copied from %s by derive_y.py. *)" % far("lib/O.v", True),
                 "X3": "(* Modified by Theorem Labs, 2026-10: copied from %s by hand, with its module paths changed. *)"
                       % far("lib/O.v", True),
                 "X4": "(* copied from %s *)" % far("lib/O.v")}
        self.near(**{s: [note] + self.NEAR for s, note in notes.items()})
        rows, _ = self.out(apply=True)
        made = self.made("lib/O.v", 40, 40, 10)
        for s, note in notes.items():
            line = made if s == "X4" else "-"
            self.assert_named(rows, "lib/%s.v" % s, "lib/O.v", line)
            # the named file's lines, then the file's own Modified by line (X4 has none) or X4's made from line, then
            # its code
            self.assertEqual(self.read("lib/%s.v" % s), self.text(self.LINES, [made, note] if s == "X4" else [note],
                                                                  self.NEAR), s)

    def test_a_commit_after_the_path_still_names_the_file(self):
        # a commit after a path of the file's own unit makes the line name nothing; after a path of another fuzz
        # target the line names the file there all the same (78 of the 88 files of fuzz-reply-origins-tsv have one):
        # ` at` and 7 or 40 hex digits, ` (at <hex>)`, ` at commit <hex>`, and the comment's close right after it.  X4's
        # is a Modified by line of its own, its one line; each of the others takes the made from line
        self.put_far("lib/O.v", self.LINES + code("far", 10))
        notes = {"X1": ported(far("lib/O.v"), " at c0ffee1"),
                 "X2": ported(far("lib/O.v", True), " at c0ffee123456c0ffee123456c0ffee123456abcd"),
                 "X3": ported(far("lib/O.v"), " (at c0ffee123456)"),
                 "X4": "(* Modified by Theorem Labs, 2026-10: copied from %s at commit 0ddba11c0de. *)"
                       % far("lib/O.v"),
                 "X5": "(* Relocated from %s at FACADE01234*)" % far("lib/O.v", True)}
        self.near(**{s: [note] + self.NEAR for s, note in notes.items()})
        rows, _ = self.out()
        for s in notes:
            self.assert_named(rows, "lib/%s.v" % s, "lib/O.v", "-" if s == "X4" else self.made("lib/O.v", 40, 40, 10))

    def test_a_changed_copy_of_a_far_origin_that_no_own_line_names_takes_one_made_from_line_under_its_own_lines(self):
        # spec v20 R4: lib/X.v names OTHER's lib/O.v in a Relocated from comment, and its one Modified by line of its
        # own, OWN, names no file there.  Its code is lib/O.v's with its module paths changed (its From line) and one
        # line of its own in place of one of lib/O.v's.  --apply writes lib/O.v's licence lines, then OWN, then exactly
        # one new line, the made from line that sentence() builds for a file the rule finds made from its source, naming
        # lib/O.v by its path in OTHER, then the Relocated from comment and the code; the row's line is that new line.
        # --check passes after it, and a second --apply writes nothing
        o = code("far", 10)
        self.put_far("lib/O.v", self.LINES + ["From OSSVerify.Proofs.other.fuzz_other.lib Require Import Base."] + o)
        reloc = ported(far("lib/O.v"))
        mine = ["From OSSVerify.Proofs.demo.fuzz_demo.lib Require Import Base."] + o[:4] + code("ex", 1) + o[5:]
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 10), X=[OWN, reloc] + mine)
        rows, _ = self.apply_then_check()
        made = ("(* Modified by Theorem Labs, 2026-11: made from proofs/other/fuzz_other/lib/O.v, with its module "
                "paths changed; 1 of its 11 lines of code is new or changed and 1 line of the source is left out. *)")
        self.assertEqual(made, mf.sentence(far("lib/O.v"), ["module paths"], 1, 11, 1))
        self.assert_named(rows, "lib/X.v", "lib/O.v", made)
        self.assertEqual(self.read("lib/X.v"), self.text(self.LINES, [OWN, made, reloc], mine))
        self.assert_a_second_apply_changes_nothing()

    def test_a_whole_copy_of_a_far_origin_with_no_change_takes_no_made_from_line(self):
        # spec v20 R4: lib/X.v names OTHER's lib/O.v and holds its lines of code as they are, its From line, with the
        # same module paths, among them: describe matches each of its lines with one of lib/O.v's, unchanged, and
        # leaves none of lib/O.v's out.  A comment and a blank line among its code change no line of code.  It takes
        # no made from line: --apply writes lib/O.v's licence lines, then OWN, then the rest of the file, and its row's
        # line is `-`.  --check passes after it, and a second --apply writes nothing
        o = ["From OSSVerify.Proofs.other.fuzz_other.lib Require Import Base."] + code("far", 10)
        self.put_far("lib/O.v", self.LINES + o)
        reloc = ported(far("lib/O.v"))
        mine = o[:5] + ["(* A note among the code, in no line of code. *)", ""] + o[5:]
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 10), X=[OWN, reloc] + mine)
        rows, _ = self.apply_then_check()
        self.assert_named(rows, "lib/X.v", "lib/O.v", "-")
        self.assertEqual(self.read("lib/X.v"), self.text(self.LINES, [OWN, reloc], mine))
        self.assert_a_second_apply_changes_nothing()

    def test_a_copy_of_a_far_origin_whose_only_change_is_its_module_paths_takes_a_copied_from_line(self):
        # spec v20 R4: lib/X.v names OTHER's lib/O.v and holds its lines of code with its module paths changed (its From
        # line) and nothing else: describe matches each of its lines with one of lib/O.v's and leaves none out (n and k
        # are 0), and the pair of From lines differs in its module paths alone (kinds).  A change of module paths is a
        # change, so it takes the one made from line, the copied from line of sentence(), which names lib/O.v by its
        # path in OTHER: --apply writes lib/O.v's licence lines, then OWN, then that line, then the Relocated from
        # comment and the code, and its row's line is that line.  --check passes after it, and a second --apply writes
        # nothing
        o = code("far", 10)
        self.put_far("lib/O.v", self.LINES + ["From OSSVerify.Proofs.other.fuzz_other.lib Require Import Base."] + o)
        reloc = ported(far("lib/O.v"))
        mine = ["From OSSVerify.Proofs.demo.fuzz_demo.lib Require Import Base."] + o
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 10), X=[OWN, reloc] + mine)
        rows, _ = self.apply_then_check()
        copied = ("(* Modified by Theorem Labs, 2026-11: copied from proofs/other/fuzz_other/lib/O.v, with its module "
                  "paths changed. *)")
        self.assertEqual(copied, mf.sentence(far("lib/O.v"), ["module paths"], 0, 11, 0))
        self.assert_named(rows, "lib/X.v", "lib/O.v", copied)
        self.assertEqual(self.read("lib/X.v"), self.text(self.LINES, [OWN, copied, reloc], mine))
        self.assert_a_second_apply_changes_nothing()

    def test_a_licence_line_of_the_far_origin_that_names_the_origin_holds_back_no_made_from_line(self):
        # spec v25 R4: OTHER's lib/O.v carries, among its licence lines, a line that names its own path, as
        # lib/A/ReplyAllocTargets.v of plugin-hostd/fuzz_reply and three other files there do (theirs say `made from`).
        # lib/X.v and lib/Y.v name lib/O.v and hold NEAR, none of lib/O.v's code.  lib/X.v has no Modified by line of
        # its own; lib/Y.v carries that very line of lib/O.v's in its own opening lines, as a copy that came with its
        # origin's line does.  The line is one of the origin's lines that each takes, and join's filter keeps it out of
        # the own lines far_sentence reads (it stands once, as the origin's): it is no line of the file's own that
        # names its origin.  So each takes lib/O.v's lines, that line among them, then the one made from line that
        # names lib/O.v, then the Relocated from comment and the code, and its row's line is that made from line.  The
        # line says `copied from <its path>`, not `made from` as the real ones do: under far_sentence's (b) a `made
        # from` line holds nothing back wherever it stands, so only a `copied from` line, which would hold the line back
        # as an own line, tells this filter apart from a run that reads the origin's lines, or lib/Y.v's unfiltered own
        # lines, as own lines
        own_name = ("(* Modified by Theorem Labs, 2026-10: copied from %s, with its module paths changed. *)"
                    % far("lib/O.v"))
        self.put_far("lib/O.v", self.LINES + [own_name] + code("far", 10))
        reloc = ported(far("lib/O.v"))
        self.near(X=[reloc] + self.NEAR, Y=[own_name, reloc] + self.NEAR)
        rows, _ = self.out(apply=True)
        made = self.made("lib/O.v", 40, 40, 10)
        for p in ("lib/X.v", "lib/Y.v"):
            self.assert_named(rows, p, "lib/O.v", made)
            self.assertEqual(self.read(p), self.text(self.LINES, [own_name, made, reloc], self.NEAR), p)
        self.assert_a_second_apply_changes_nothing()

    def test_a_copy_whose_module_paths_and_an_address_changed_takes_a_copied_from_line_that_says_so(self):
        # spec v25 R4, as curl/fuzz_bufq's lib/R/A/RGthinM.v: lib/X.v names OTHER's lib/O.v, its origin, in a Relocated
        # from comment, and holds lib/O.v's code with its module paths (its From line) and an address changed; its own
        # Modified by line names lib/O.v only after a bare `from`, in words that say `no other change`.  It takes the
        # one line that sentence() builds for that change, `copied from <lib/O.v's path in OTHER>, with its module paths
        # and addresses changed`: --apply writes lib/O.v's licence lines, then its own line, then that line, then the
        # Relocated from comment and the code, and its row's line is that line.  --check passes after it, and a second
        # --apply writes nothing
        o = code("far", 10)
        self.put_far("lib/O.v", self.LINES + ["From OSSVerify.Proofs.other.fuzz_other.lib Require Import Base."] + o
                     + ["Definition far_addr := 0x8b4e2d34."])
        mine = (["From OSSVerify.Proofs.demo.fuzz_demo.lib Require Import Base."] + o
                + ["Definition far_addr := 0x4fe10."])
        own = ("(* Modified by a Theorem Labs lane (RealSegA), 2026-10-30: from %s (sha256 c766f9ab19a5a747); no other "
               "change. *)" % far("lib/O.v"))
        reloc = "(* Relocated from %s by port_core e0e94a04094b onto demo/fuzz_demo (asan). *)" % far("lib/O.v")
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 10), X=[own, reloc] + mine)
        rows, _ = self.apply_then_check()
        copied = ("(* Modified by Theorem Labs, 2026-11: copied from proofs/other/fuzz_other/lib/O.v, with its module "
                  "paths and addresses changed. *)")
        self.assertEqual(copied, mf.sentence(far("lib/O.v"), ["module paths", "addresses"], 0, 12, 0))
        self.assert_named(rows, "lib/X.v", "lib/O.v", copied)
        self.assertEqual(self.read("lib/X.v"), self.text(self.LINES, [own, copied, reloc], mine))
        self.assert_a_second_apply_changes_nothing()

    def test_an_own_modified_by_line_that_names_the_far_origin_is_its_one_line_in_either_spelling(self):
        # spec v25 R4: each lib/X<n>.v holds NEAR, none of lib/O.v's code, so its code differs from its origin's, and a
        # Modified by line of its own names lib/O.v of OTHER after `copied from`: in the layout before projects/ (X1),
        # in that of projects/ (X2), with ` at <hex>` after it (X3), with ` (at <hex>)` after it (X4); or after
        # `Relocated from` (X5, whose comment that starts with `Relocated from` names lib/O.v as its origin).  That own
        # line is the file's one line, as derive_y.py's is in a file of the unit: --apply writes lib/O.v's licence
        # lines, then the own line, then the rest of the file, no made from line, and the row's line is `-`
        self.put_far("lib/O.v", self.LINES + code("far", 10))
        reloc = ported(far("lib/O.v"))
        mine = {"X1": "(* Modified by Theorem Labs, 2026-10: copied from %s, with its module paths changed. *)"
                      % far("lib/O.v"),
                "X2": "(* Modified by Theorem Labs, 2026-10: copied from %s, with its module paths changed. *)"
                      % far("lib/O.v", True),
                "X3": "(* Modified by Theorem Labs, 2026-10: copied from %s at c0ffee123456, by hand. *)"
                      % far("lib/O.v"),
                "X4": "(* Modified by Theorem Labs, 2026-10: copied from %s (at c0ffee123456) by hand. *)"
                      % far("lib/O.v", True),
                "X5": "(* Modified by Theorem Labs, 2026-10: Relocated from %s by hand, with its module paths "
                      "changed. *)" % far("lib/O.v")}
        notes = {s: [line] + ([reloc] if s == "X5" else []) for s, line in mine.items()}
        self.near(**{s: note + self.NEAR for s, note in notes.items()})
        rows, _ = self.out(apply=True)
        for s in mine:
            p = "lib/%s.v" % s
            self.assert_named(rows, p, "lib/O.v", "-")
            self.assertEqual(self.read(p), self.text(self.LINES, notes[s], self.NEAR), s)

    def test_an_own_line_that_names_the_far_origin_not_after_copied_or_relocated_from_gives_the_made_from_line(self):
        # spec v25 R4: each lib/X<n>.v names lib/O.v of OTHER in a Relocated from comment, holds NEAR, none of
        # lib/O.v's code, and has a Modified by comment of its own that does not name lib/O.v after `copied from` or
        # `Relocated from`: X1's names lib/A/O.v of OTHER after `copied from`, where no file is, as lib/R/B/FRbz_str.v
        # of curl/fuzz_bufq names lib/A/FRbz_str.v of plugin-hostd/fuzz_reply above its Relocated from comment that
        # names lib/B/FRbz_str.v; X2's holds the path of lib/P.v, a file there with Anthropic's lines, in words of its
        # own, not after `copied from` or `Relocated from` and not in a comment that starts `Relocated from`: such a
        # path names no file, so X2 names lib/O.v alone and is made from it, not from lib/P.v, and not left with no
        # origin, as a file that names two files there is; X3's holds `copied from` lib/O.v's path only in a comment
        # inside it, which is no text of its own; X4's, below its Relocated from comment, holds lib/O.v's path in words
        # of its own; X5's names it after `relocated from` and X6's after `Copied from`, which are not those words
        # (their case differs); X7's after `made from`; and X8's Modified by comment names nothing, while its Relocated
        # from comment stands on that comment's line, which own_and_rest takes with it, and is no Modified by comment.
        # Each takes the made from line that names lib/O.v, under its own line
        self.put_far("lib/O.v", self.LINES + code("far", 10))
        self.put_far("lib/P.v", self.LINES + code("farp", 10))
        reloc = ported(far("lib/O.v"))
        mine = {"X1": "(* Modified by Theorem Labs, 2026-10: copied from %s, with its module paths changed. *)"
                      % far("lib/A/O.v"),
                "X2": "(* Modified by Theorem Labs, 2026-10: its proofs follow those of %s. *)" % far("lib/P.v"),
                "X3": "(* Modified by Theorem Labs, 2026-10: ported by hand (* copied from %s *). *)" % far("lib/O.v"),
                "X4": "(* Modified by Theorem Labs, 2026-11: its proofs written again, %s their model. *)"
                      % far("lib/O.v", True),
                "X5": "(* Modified by Theorem Labs, 2026-10: relocated from %s by hand. *)" % far("lib/O.v"),
                "X6": "(* Modified by Theorem Labs, 2026-10: Copied from %s by hand. *)" % far("lib/O.v"),
                "X7": "(* Modified by Theorem Labs, 2026-11: made from %s, with its module paths changed. *)"
                      % far("lib/O.v"),
                "X8": OWN + " " + reloc}
        # each file's opening comments: X4's own line below its Relocated from comment, X8's Relocated from comment on
        # its own line's line, and each other's own line above it
        heads = {s: [reloc, line] if s == "X4" else [line] if s == "X8" else [line, reloc] for s, line in mine.items()}
        self.near(**{s: head + self.NEAR for s, head in heads.items()})
        rows, _ = self.out(apply=True)
        made = self.made("lib/O.v", 40, 40, 10)
        for s, line in mine.items():
            p = "lib/%s.v" % s
            self.assert_named(rows, p, "lib/O.v", made)
            self.assertEqual(self.read(p), self.text(self.LINES, [line, made] + ([] if s == "X8" else [reloc]),
                                                     self.NEAR), s)

    def test_the_origin_joins_the_licensed_set_and_is_a_source_for_another_file(self):
        # lib/X.v takes lib/O.v of OTHER and joins the licensed files, with lib/O.v's lines and the made from line
        # that names lib/O.v: lib/Y.v, which holds lib/X.v's code, is made from lib/X.v by the rule, and lib/Z.v, which
        # names lib/X.v, takes it, and no made from line of its own (its origin is a file of its unit); each takes
        # lib/X.v's lines as written, lib/O.v's and that line.  lib/O.v itself is no source of the unit: lib/W.v, which
        # holds its code, is written here
        self.put_far("lib/O.v", self.LINES + code("far", 40))
        x = code("ex", 40)
        self.files("", dict(Src=1, W=2, X=2, Y=3, Z=3), Src=ANTHROPIC + code("src", 10), W=code("far", 40),
                   X=[ported(far("lib/O.v"))] + x, Y=x, Z=[relocated("lib/X.v")] + code("zed", 10))
        rows, _ = self.out(apply=True)
        made = self.made("lib/O.v", 40, 40, 40)
        self.assert_named(rows, "lib/X.v", "lib/O.v", made)
        for p in ("lib/Y.v", "lib/Z.v", "lib/W.v"):
            self.assertIn(p, rows, "%s has no licence lines: a run decides it" % p)
        self.assertEqual(rows["lib/Y.v"][5], "lib/X.v", "\t".join(rows["lib/Y.v"]))
        self.assertIn(rows["lib/Y.v"][6], ("made from (block)", "made from (share)"), "\t".join(rows["lib/Y.v"]))
        copied = ("(* Modified by %s, %s: copied from proofs/demo/fuzz_demo/lib/X.v, with only its comments or blank "
                  "lines changed. *)" % (mf.WHO, mf.WHEN))
        self.assertEqual(rows["lib/Y.v"][7], copied)
        self.assertEqual(self.read("lib/Y.v"), self.text(self.LINES, [made, copied], x))
        self.assertEqual(rows["lib/Z.v"][5:], ["lib/X.v", mf.NAMED, "-"], "\t".join(rows["lib/Z.v"]))
        self.assertEqual(self.read("lib/Z.v"), self.text(self.LINES, [made, relocated("lib/X.v")], code("zed", 10)))
        self.assertEqual(rows["lib/W.v"][5:7], ["-", "written here"], "lib/O.v is no source of the unit")

    def test_a_named_file_without_anthropic_s_copyright_line_is_decided_by_the_measure(self):
        # the file of OTHER a file names is its origin only when that file's first 10 lines hold Anthropic's copyright
        # line: not with no licence lines, the MIT tag, Anthropic's tag alone, or the line below line 10.  Each file
        # that names one of those names no origin, and the measure decides it.  lib/X0.v's named file holds the line
        # in its first 10, below a note, and lib/X0.v takes it
        heads = {"X1": [], "X2": [mf.MIT_TAG], "X3": [mf.APACHE_TAG],
                 "X4": ["(* A note of the port, number %d. *)" % n for n in range(10)] + ANTHROPIC}
        for s, head in heads.items():
            self.put_far("lib/O%s.v" % s[1:], head + code("far" + s.lower(), 10))
        self.put_far("lib/O.v", ["(* CARRIED from commit 0123abc, a note of the port. *)"] + ANTHROPIC
                     + code("far", 10))
        self.near(X0=[ported(far("lib/O.v"))] + self.NEAR,
                  **{s: [ported(far("lib/O%s.v" % s[1:]))] + self.NEAR for s in heads})
        rows, _ = self.out()
        for s in heads:
            self.assert_measured(rows, "lib/%s.v" % s, far("lib/O%s.v" % s[1:]) + ", whose first 10 lines hold no "
                                                                                  "Anthropic copyright line")
        self.assert_named(rows, "lib/X0.v", "lib/O.v", self.made("lib/O.v", 40, 40, 10))

    def test_a_path_there_that_is_no_file_or_no_v_file_or_under_provenance_is_decided_by_the_measure(self):
        self.put_far("lib/O.v", self.LINES + code("far", 10))
        self.put_far("lib/O.txt", self.LINES + code("far", 10))         # a file, and no .v file
        os.makedirs(os.path.join(self.top, far("lib/D.v", True)))        # a folder, no file
        self.put_far("provenance/P.v", self.LINES + code("far", 10))    # a .v file under provenance/
        paths = {"X1": "lib/Missing.v", "X2": "lib/O.txt", "X3": "lib/D.v", "X4": "provenance/P.v"}
        self.near(X0=[ported(far("lib/O.v"))] + self.NEAR,
                  **{s: [ported(far(rel))] + self.NEAR for s, rel in paths.items()})
        rows, _ = self.out()
        for s, rel in paths.items():
            self.assert_measured(rows, "lib/%s.v" % s, far(rel))
        self.assert_named(rows, "lib/X0.v", "lib/O.v", self.made("lib/O.v", 40, 40, 10))

    def test_two_different_files_named_name_no_origin(self):
        # lib/R/B/FRbz_str.v of curl/fuzz_bufq names two files of plugin-hostd/fuzz_reply, one without Anthropic's
        # lines, and FRbz_bridge.v two with them: a file that names two different files that are there names none,
        # whatever their lines, and the run says so; and so does a file that names one of each fuzz target.  lib/X4.v
        # names one file in both layouts: one origin, which it takes
        self.put_far("lib/O.v", self.LINES + code("far", 10))
        self.put_far("lib/P.v", self.LINES + code("farp", 10))
        self.put_far("lib/Q.v", [mf.MIT_TAG] + code("farq", 10))
        self.files("", dict(U=1), U=ANTHROPIC + code("you", 10))
        two = {"X1": (far("lib/O.v"), far("lib/Q.v")), "X2": (far("lib/O.v"), far("lib/P.v")),
               "X3": ("lib/U.v", far("lib/O.v"))}
        self.near(X1=[ported(far("lib/O.v")), ported(far("lib/Q.v", True), " (at c0ffee123456)")] + self.NEAR,
                  X2=[ported(far("lib/O.v")),
                      "(* Modified by Theorem Labs, 2026-10: copied from %s. *)" % far("lib/P.v")] + self.NEAR,
                  X3=[relocated("lib/U.v"), ported(far("lib/O.v"))] + self.NEAR,
                  X4=[ported(far("lib/O.v")), "(* copied from %s *)" % far("lib/O.v", True)] + self.NEAR)
        rows, out = self.out()
        for s, paths in two.items():
            p = "lib/%s.v" % s
            self.assert_measured(rows, p, " and ".join(paths))
            self.assert_says_two(out, p, paths)
        self.assert_named(rows, "lib/X4.v", "lib/O.v", self.made("lib/O.v", 40, 40, 10))

    def test_a_history_row_that_decides_the_file_comes_first(self):
        # lib/X1.v names lib/O.v of OTHER, and its history row lib/H.v, which carries Anthropic's lines: the history
        # row decides it, and its decision names the origin.  lib/X2.v's history row names lib/W.v, which the run
        # finds written here: the wait fails, and lib/X2.v takes its named origin, and the made from line that names it
        self.put_far("lib/O.v", self.LINES + code("far", 10))
        a, reloc = code("aitch", 40), ported(far("lib/O.v"))
        self.files("", dict(H=1, W=2, X1=2, X2=2), H=ANTHROPIC + a, W=code("dub", 10),
                   X1=[reloc] + a[:30] + code("ex", 10), X2=[reloc] + code("two", 10))
        self.named += [("lib/X1.v", "lib/H.v"), ("lib/X2.v", "lib/W.v")]
        rows, _ = self.out(apply=True)
        self.assertIn("lib/X1.v", rows, "lib/X1.v has no licence lines: a run decides it")
        self.assertEqual(rows["lib/X1.v"][5:7], ["lib/H.v", "made from (history; it names %s)" % far("lib/O.v")],
                         "\t".join(rows["lib/X1.v"]))
        made = rows["lib/X1.v"][7]
        self.assertTrue(made.startswith("(* Modified by %s, %s: made from proofs/demo/fuzz_demo/lib/H.v; "
                                        % (mf.WHO, mf.WHEN)), made)
        self.assertEqual(self.read("lib/X1.v"), self.text(ANTHROPIC, [made, reloc], a[:30], code("ex", 10)))
        far_made = self.made("lib/O.v", 10, 10, 10)
        self.assert_named(rows, "lib/X2.v", "lib/O.v", far_made)
        self.assertEqual(self.read("lib/X2.v"), self.text(self.LINES, [far_made, reloc], code("two", 10)))

    def test_a_relocated_from_comment_above_the_modified_by_lines_is_decided_and_its_lines_follow_the_origin_s(self):
        # lib/R/A/ReplyMallocBodyA.v of curl/fuzz_bufq: a Relocated from comment, then Modified by comments, a file the
        # generator before OSSV-552 did not decide.  Written: the named file's lines (one of which the file holds too,
        # written once), then the file's own Modified by comments, whole and in their order (neither names lib/O.v),
        # then the made from line that names lib/O.v, then its other comments and its code: no comment is lost
        same = "(* Modified by Theorem Labs, 2026-10: a change of the source, closed on its line. *)"
        mine = ["(* Modified by Theorem Labs, 2026-11: the file's own change, in other words than the source's;",
                "   it goes on over three lines,", "   and closes only on this one. *)"]
        note = "(* A note of the port: the words of the plain image. *)"
        reloc = ported(far("lib/O.v"))
        self.put_far("lib/O.v", self.LINES + [same] + code("far", 10))
        self.near(X=[reloc, same, OWN, note] + mine + self.NEAR)
        rows, _ = self.out(apply=True)
        made = self.made("lib/O.v", 40, 40, 10)
        self.assert_named(rows, "lib/X.v", "lib/O.v", made)
        self.assertEqual(self.read("lib/X.v"), self.text(self.LINES, [same, OWN], mine, [made, reloc, note], self.NEAR))
        self.assert_a_second_apply_changes_nothing()

    def test_a_modified_by_comment_over_several_lines_at_line_1_is_kept_whole(self):
        # lib/R/A/Bz/A/I_imemmove.v of curl/fuzz_bufq: a Modified by comment over several lines at line 1, which
        # licence_lines reads as no licence line.  lib/X1.v's names lib/O.v itself; lib/X2.v's says what changed, and
        # its Relocated from comment below it names lib/O.v.  Each comment is written whole, after lib/O.v's lines;
        # lib/X1.v's is its one line, and lib/X2.v takes the made from line that names lib/O.v under its own
        names = ["(* Modified by Theorem Labs, 2026-10: copied from %s at commit 0ddba11c0de," % far("lib/O.v"),
                 "   with its module paths changed; the comment goes on", "   over three lines. *)"]
        says = ["(* Modified by Theorem Labs, 2026-10: its module paths changed, and its three code addresses moved",
                "   to the ASan image's. *)"]
        reloc = ported(far("lib/O.v"))
        self.put_far("lib/O.v", self.LINES + code("far", 10))
        self.near(X1=names + [OWN] + self.NEAR, X2=says + [reloc] + self.NEAR)
        rows, _ = self.out(apply=True)
        made = self.made("lib/O.v", 40, 40, 10)
        self.assert_named(rows, "lib/X1.v", "lib/O.v", "-")
        self.assert_named(rows, "lib/X2.v", "lib/O.v", made)
        self.assertEqual(self.read("lib/X1.v"), self.text(self.LINES, names, [OWN], self.NEAR))
        self.assertEqual(self.read("lib/X2.v"), self.text(self.LINES, says, [made, reloc], self.NEAR))

    def test_a_file_of_the_new_kind_that_the_measure_decides_takes_the_made_from_line_after_its_own_lines(self):
        # lib/X.v opens with a Relocated from comment above its own Modified by comments, and the file it names has no
        # Anthropic copyright line: the measure decides it, made from lib/Near.v.  Written: lib/Near.v's lines, then the
        # file's own Modified by comments, then the one made from line, then its other comments and its code
        self.put_far("lib/O.v", [mf.MIT_TAG] + code("far", 10))
        reloc = ported(far("lib/O.v"))
        self.near(X=[reloc, OWN] + MULTI + self.NEAR)
        rows, _ = self.out(apply=True)
        self.assert_measured(rows, "lib/X.v", far("lib/O.v") + ", which has no Anthropic copyright line")
        copied = ("(* Modified by %s, %s: copied from proofs/demo/fuzz_demo/lib/Near.v, with only its comments or "
                  "blank lines changed. *)" % (mf.WHO, mf.WHEN))
        self.assertEqual(rows["lib/X.v"][7], copied)
        self.assertEqual(self.read("lib/X.v"), self.text(ANTHROPIC, [OWN], MULTI, [copied, reloc], self.NEAR))
        self.assert_a_second_apply_changes_nothing()

    def test_a_named_path_with_no_file_still_makes_the_file_decided(self):
        # whether a file is decided does not hang on another fuzz target: lib/X.v names a path of OTHER where no file
        # is, above its own Modified by line, and the measure decides it
        reloc = ported(far("lib/Missing.v"))
        self.near(X=[reloc, OWN] + self.NEAR)
        rows, _ = self.out(apply=True)
        self.assert_measured(rows, "lib/X.v", far("lib/Missing.v") + ", where no file is")
        self.assertEqual(self.read("lib/X.v"), self.text(ANTHROPIC, [OWN, rows["lib/X.v"][7], reloc], self.NEAR))

    def test_a_file_with_a_copyright_line_an_spdx_tag_or_a_program_comment_is_not_decided(self):
        # a file that names a file of OTHER with Anthropic's lines is decided only when its first 10 lines hold no
        # copyright line (the Theorem Labs one of lib/R/A/ReplyImg_su_syslog.v of curl/fuzz_bufq), no SPDX tag (the MIT
        # tag of its lib/R/B/ReplyGuardB.v) and no comment of a program's instruction words, whichever comment comes
        # first.  lib/X0.v holds none of them: it is decided, and takes the named file
        self.put_far("lib/O.v", self.LINES + code("far", 10))
        reloc = ported(far("lib/O.v"))
        ours = "(* Copyright 2026 Theorem Labs, PBC *)"
        program = "(* This file states or restates instruction words of fuzz_demo's image, as relocated. *)"
        kept = {"X1": ([ours, reloc], "a copyright line"), "X2": ([reloc, ours], "a copyright line"),
                "X3": ([mf.MIT_TAG, reloc, OWN], "an SPDX tag"),
                "X4": ([reloc, program, OWN], "a comment of a program's instruction words")}
        files = {s: head + self.NEAR for s, (head, _why) in kept.items()}
        self.near(X0=[reloc, OWN] + self.NEAR, **files)
        rows, _ = self.out(apply=True)
        for s, (_head, why) in kept.items():
            p = "lib/%s.v" % s
            self.assertNotIn(p, rows, "%s holds %s in its first 10 lines: no run decides it" % (p, why))
            self.assertEqual(self.read(p), self.text(files[s]), "--apply changed %s" % p)
        self.assert_named(rows, "lib/X0.v", "lib/O.v", self.made("lib/O.v", 40, 40, 10))

    def test_a_named_file_that_is_not_utf8_is_refused_with_exit_4_before_any_write(self):
        # a run reads each file of another fuzz target that a file it decides names, whole and as UTF-8, before it
        # writes anything: one that cannot be read is refused, naming it, with exit 4, and is no uncaught exception
        # (5); --check too.  lib/Fresh.v is a file the run would write
        self.put_far("lib/O.v", "\n".join(ANTHROPIC).encode("utf-8") + b"\n\xff\xfe not UTF-8\n")
        self.near(X=[ported(far("lib/O.v"))] + self.NEAR, Fresh=self.NEAR)
        self.finish()
        self.put(self.layout.record, mf.HEADER + "\n")
        says = "%s cannot be read: 'utf-8' codec can't decode" % far("lib/O.v", True)
        for how, refusal in ((self.run_plain, "made_from.py: refusing the run: "),
                             (self.apply, "made_from.py: refusing the run: "),
                             (self.check, "made_from.py --check: refusing the check: ")):
            with self.subTest(how=how.__name__):
                before = self.snapshot()
                rc, out = how()
                self.assertEqual(rc, 4, "a named file that is not UTF-8 is refused:\n%s" % out)
                self.assertIn(refusal, out)
                self.assertIn(says, out)
                self.assertEqual(self.snapshot(), before)

    def test_any_order_and_the_shortcut_give_one_result(self):
        # licensed_in_order on the files in path order, reversed and three shuffles, with the shortcut on and off,
        # gives one result on a tree that holds each kind of file of this class (PD9); and the command line under two
        # hash seeds gives one OUT
        self.put_far("lib/O.v", self.LINES + code("far", 40))
        self.put_far("lib/P.v", [mf.MIT_TAG] + code("farp", 10))
        x = code("ex", 40)
        self.files("", dict(Near=1, Nigh=1, H=1, A=2, B=3, C=3, D=2, E=2, F=2, G=2), Near=ANTHROPIC + self.NEAR,
                   Nigh=ANTHROPIC + code("nigh", 40), H=ANTHROPIC + code("aitch", 20),
                   A=[ported(far("lib/O.v"))] + x,                                  # takes lib/O.v
                   B=x[:30] + code("bee", 10),                                      # made from lib/A.v by the rule
                   C=[relocated("lib/A.v")] + code("sea", 10),                      # names lib/A.v
                   D=[ported(far("lib/O.v")), ported(far("lib/P.v"))] + self.NEAR,  # names two: the measure's
                   E=[ported(far("lib/P.v"))] + code("nigh", 40),                   # no Anthropic line: the measure's
                   F=[ported(far("lib/O.v")), OWN] + code("eff", 10),               # above its own Modified by line
                   G=[ported(far("lib/O.v"))] + code("aitch", 20))                  # its history row names lib/H.v
        self.named.append(("lib/G.v", "lib/H.v"))
        self.finish()
        with contextlib.redirect_stderr(io.StringIO()):
            first = None
            for order in ("path", "reversed", 1, 2, 3):
                for shortcut in (True, False):
                    with self.subTest(order=order, shortcut=shortcut):
                        got = self.direct(order, shortcut)
                        first = first or got
                        self.assertEqual(got, first)
        result = first[0]

        def decided(p):
            self.assertIn(p, result, "%s is a file a run decides" % p)
            return result[p][4:]

        made = ("made from (block)", "made from (share)")
        self.assertEqual(decided("lib/A.v"), (far("lib/O.v"), mf.NAMED))
        self.assertEqual(decided("lib/F.v"), (far("lib/O.v"), mf.NAMED))
        self.assertEqual(decided("lib/C.v"), ("lib/A.v", mf.NAMED))
        self.assertEqual(decided("lib/G.v"), ("lib/H.v", "made from (history; it names %s)" % far("lib/O.v")))
        self.assertIn(decided("lib/B.v"), [("lib/A.v", d) for d in made])
        for p, q in (("lib/D.v", "lib/Near.v"), ("lib/E.v", "lib/Nigh.v")):
            self.assertIn(decided(p), [(q, d) for d in made], p)
        out = self.outs_under_two_hash_seeds().decode("utf-8")
        for p, line in (("lib/A.v", self.made("lib/O.v", 40, 40, 40)), ("lib/F.v", self.made("lib/O.v", 10, 10, 40))):
            self.assertRegex(out, r"(?m)^%s\t.*\t%s\t%s\t%s$" % (re.escape(p), re.escape(far("lib/O.v")),
                                                                 re.escape(mf.NAMED), re.escape(line)))

    def test_a_named_path_that_comes_to_hold_a_file_with_anthropic_s_line_makes_check_exit_1(self):
        # PD8: lib/X.v names a path of OTHER where no file is, so the measure decides it, written here, and --check
        # after --apply passes.  When a file with Anthropic's copyright line comes to that path, a run gives lib/X.v
        # `made from (named origin)`, a decision --apply carries out, which the record lacks: --check exits 1.  Its line
        # is the made from line that names lib/O.v, none of whose lines of code is lib/X.v's
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 10), X=[ported(far("lib/O.v"))] + code("ex", 10))
        rows, _ = self.apply_then_check()
        self.assertEqual(rows["lib/X.v"][5:7], ["-", "written here"], "\t".join(rows["lib/X.v"]))
        self.put_far("lib/O.v", self.LINES + code("far", 10))
        self.assert_moves("lib/X.v", "lib/O.v", self.made("lib/O.v", 10, 10, 10))

    def test_the_delete_of_one_of_two_named_files_leaving_one_with_anthropic_s_line_makes_check_exit_1(self):
        # PD8: lib/X.v names two files of OTHER, one with Anthropic's copyright line: it names no origin, and the
        # measure finds it written here.  When the other is deleted, a run gives it `made from (named origin)`
        self.put_far("lib/O.v", self.LINES + code("far", 10))
        self.put_far("lib/Q.v", [mf.MIT_TAG] + code("farq", 10))
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 10),
                   X=[ported(far("lib/O.v")), ported(far("lib/Q.v"), " (at c0ffee123456)")] + code("ex", 10))
        rows, _ = self.apply_then_check()
        self.assertEqual(rows["lib/X.v"][5:7], ["-", "written here"], "\t".join(rows["lib/X.v"]))
        os.remove(os.path.join(self.top, far("lib/Q.v", True)))
        self.assert_moves("lib/X.v", "lib/O.v", self.made("lib/O.v", 10, 10, 10))

    def test_a_content_change_of_a_named_file_moves_no_row(self):
        # PD8: lib/X.v takes lib/O.v of OTHER, and --apply gives it lib/O.v's lines and the made from line that names
        # lib/O.v, after which no run decides it and --check compares no row of it: a change of lib/O.v's code and
        # licence lines, or one that takes its Anthropic lines away, moves no row
        self.put_far("lib/O.v", self.LINES + code("far", 10))
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 10), X=[ported(far("lib/O.v"))] + code("ex", 10))
        rows, _ = self.apply_then_check()
        self.assert_named(rows, "lib/X.v", "lib/O.v", self.made("lib/O.v", 10, 10, 10))
        for lines in (self.LINES + [OWN] + code("far", 10) + code("more", 5), [mf.MIT_TAG] + code("far", 10)):
            self.put_far("lib/O.v", lines)
            rc, out = self.check()
            self.assertEqual(rc, 0, out)

    def test_a_declared_file_whose_origin_is_a_far_file_drifts_with_it(self):
        # the second, third and fourth cases of drift from another fuzz target (the module docstring): lib/X.v, which
        # left-bare.tsv declares, names OTHER's lib/O.v, which has Anthropic's lines, and lib/O2.v, where no file is,
        # and holds the first 10 of lib/O.v's 20 lines of code; no history row.  --check compares lib/X.v's row, `left
        # bare (overrules made from (named origin))`, whose counts are taken against lib/O.v: a change of lib/O.v that
        # alters how many of lib/X.v's distinct hashes (held, held_distinctive) it holds (a), or that takes its
        # copyright line away (b), moves that row, and --check exits 3 (drift), and so do a delete of lib/O.v (b2) and a
        # file that comes to lib/O2.v (b3), after each of which lib/X.v names no origin; code added to lib/O.v that
        # shares no run of tokens with lib/X.v, far from the lines the two share, or other licence lines of lib/O.v,
        # with its copyright line, leave those hashes and that line as they were, and move nothing (c); 3 lines of code
        # of its own put among the 10 lines that lib/O.v shares with lib/X.v change its windows, and so how many of
        # lib/X.v's hashes it holds (c2).  Each of these subtests starts from the record, which --check does not change,
        # with lib/O.v written anew.  (d), the third case, makes the record again with lib/O.v as it was and a history
        # row that decides lib/X.v by lib/Src.v, a licensed file of the unit: lib/X.v's row is then `left bare
        # (overrules made from (history; it names proofs/other/fuzz_other/lib/O.v))`, counted against lib/Src.v, so that
        # a change of lib/O.v's code moves nothing (exit 0); it moves to `left bare (overrules made from (history))`
        # when lib/O.v loses its copyright line (--check exits 3), and back when lib/O.v has the line again (exit 0).
        # (e), the fourth case, makes the record again with no history row and lib/X.v naming lib/U.v, a licensed file
        # of the unit, and lib/E.v of OTHER, where no file is: lib/X.v's row is then `left bare (overrules made from
        # (named origin))`, counted against lib/U.v; when a file, of any licence lines (here the MIT tag), comes to
        # lib/E.v, lib/X.v names two origins, and so none, and its row is the rule's, `left bare` (--check exits 3);
        # when that file is deleted, the row is the record's again (exit 0)
        o, reason = self.LINES + code("far", 20), "ours: written for this test"
        overrules = "left bare (overrules made from (named origin))"
        self.put_far("lib/O.v", o)
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 10),
                   X=[ported(far("lib/O.v")), ported(far("lib/O2.v"))] + code("far", 10))
        self.declared.append(("lib/X.v", reason))
        rows, _ = self.apply_then_check()   # --apply writes nothing here but the record: lib/X.v is left bare
        row = rows["lib/X.v"]
        recorded = "\t".join(row)
        self.assertEqual(row[5:], [far("lib/O.v"), overrules, reason], recorded)
        # counted against lib/O.v, which holds every hash of lib/X.v (none of them base); lib/Src.v, the unit's one
        # licensed file, holds none
        self.assertEqual(row[2:5], [row[1], "10", "1.000"], recorded)
        self.assertGreater(int(row[1]), 0, recorded)
        with self.subTest(case="a: lib/O.v holds 5 of lib/X.v's 10 lines"):
            self.put_far("lib/O.v", self.LINES + code("far", 5) + code("oh", 15))
            moved = self.given("lib/X.v", "10", far("lib/O.v"), overrules, reason)
            held, distinctive = moved.split("\t")[1:3]
            self.assertEqual(held, distinctive, moved)
            self.assertTrue(0 < int(distinctive) < int(row[2]), "lib/O.v holds fewer of lib/X.v's hashes: " + moved)
            self.assert_check(3, ["- " + recorded, "+ " + moved])
        with self.subTest(case="b: lib/O.v without Anthropic's copyright line"):
            self.put_far("lib/O.v", self.LINES[1:] + code("far", 20))
            self.assert_check(3, ["- " + recorded, "+ lib/X.v\t0\t0\t10\t0.000\t-\tleft bare\t" + reason])
        with self.subTest(case="b2: lib/O.v deleted"):
            os.remove(os.path.join(self.top, far("lib/O.v", True)))
            self.assert_check(3, ["- " + recorded, "+ lib/X.v\t0\t0\t10\t0.000\t-\tleft bare\t" + reason])
        with self.subTest(case="b3: a file comes to lib/O2.v, which lib/X.v names too"):
            self.put_far("lib/O.v", o)
            self.put_far("lib/O2.v", [mf.MIT_TAG] + code("ootwo", 10))
            self.assert_check(3, ["- " + recorded, "+ lib/X.v\t0\t0\t10\t0.000\t-\tleft bare\t" + reason])
            os.remove(os.path.join(self.top, far("lib/O2.v", True)))
        with self.subTest(case="c: lib/O.v with 10 more lines of its own code, or with other licence lines"):
            for lines in (o + code("more", 10), ANTHROPIC + [OWN] + code("far", 20)):
                self.put_far("lib/O.v", lines)
                self.assert_check(0, [])
        with self.subTest(case="c2: 3 lines of lib/O.v's own code put among the 10 lines it shares with lib/X.v"):
            self.put_far("lib/O.v", self.LINES + code("far", 20)[:5] + code("ins", 3) + code("far", 20)[5:])
            moved = self.given("lib/X.v", "10", far("lib/O.v"), overrules, reason)
            self.assertNotEqual(moved, recorded, "lib/O.v holds another number of lib/X.v's hashes")
            self.assert_check(3, ["- " + recorded, "+ " + moved])
        with self.subTest(case="d: a history row whose source is licensed decides lib/X.v"):
            self.named.append(("lib/X.v", "lib/Src.v"))
            self.put_far("lib/O.v", o)
            rows, _ = self.apply_then_check()
            history_row = rows["lib/X.v"]
            by_history = "\t".join(history_row)
            # counted against lib/Src.v, the history row's source, which holds none of lib/X.v's hashes
            self.assertEqual(history_row[1:], ["0", "0", "10", "0.000", "lib/Src.v",
                                               "left bare (overrules made from (history; it names %s))"
                                               % far("lib/O.v"), reason], by_history)
            self.put_far("lib/O.v", self.LINES + code("far", 5) + code("oh", 15))
            self.assert_check(0, [])
            self.put_far("lib/O.v", self.LINES[1:] + code("far", 20))
            self.assert_check(3, ["- " + by_history, "+ lib/X.v\t0\t0\t10\t0.000\tlib/Src.v\tleft bare (overrules made "
                                                     "from (history))\t" + reason])
            self.put_far("lib/O.v", o)
            self.assert_check(0, [])
        with self.subTest(case="e: lib/X.v names a licensed file of the unit and a path of OTHER where no file is"):
            self.named.clear()
            self.files("", dict(U=1, X=2), U=ANTHROPIC + code("you", 10),
                       X=[relocated("lib/U.v"), ported(far("lib/E.v"))] + code("far", 10))
            rows, _ = self.apply_then_check()
            unit_row = rows["lib/X.v"]
            by_unit = "\t".join(unit_row)
            # counted against lib/U.v, its named origin, which holds none of lib/X.v's hashes
            self.assertEqual(unit_row[1:], ["0", "0", "10", "0.000", "lib/U.v", overrules, reason], by_unit)
            self.put_far("lib/E.v", [mf.MIT_TAG] + code("eee", 10))
            self.assert_check(3, ["- " + by_unit, "+ lib/X.v\t0\t0\t10\t0.000\t-\tleft bare\t" + reason])
            os.remove(os.path.join(self.top, far("lib/E.v", True)))
            self.assert_check(0, [])

    def test_a_file_naming_a_licensed_file_of_its_unit_and_a_far_path_is_made_from_it_when_the_far_file_goes(self):
        # the fourth case of drift from another fuzz target (the module docstring), with exit 1: lib/X.v, which
        # left-bare.tsv does not declare, names lib/U.v, which has Anthropic's lines, and OTHER's lib/E.v, where a file
        # with the MIT tag is, so it names two origins, and so none, and the rule finds it written here.  When lib/E.v
        # is deleted, lib/X.v names lib/U.v alone, and a run gives it `made from (named origin)`, a row a run does not
        # give again: --check exits 1 and names it as a decision --apply carries out.  The rows that follow move with
        # it, since lib/X.v, licensed now, is a source for the unit's other files: lib/Z.v, which names it, is made from
        # it, and in turn lib/Z2.v, which names lib/Z.v, is made from lib/Z.v; lib/Y.v, whose history row names lib/X.v
        # and which holds its code, is `made from (history)`, the history row first; lib/L.v and lib/Yd.v, which
        # left-bare.tsv declares, the one naming lib/X.v and the other with a history row that names it, are `left bare
        # (overrules made from (named origin))` and `left bare (overrules made from (history))`, counted against it; and
        # lib/W.v, which holds its code, is made from it by the rule.  `--record --apply` carries out those decisions,
        # and --check then passes
        x, reason = code("ex", 10), "ours: written for this test"
        self.put_far("lib/E.v", [mf.MIT_TAG] + code("eee", 10))
        self.files("", dict(U=1, X=2, L=3, W=3, Y=3, Yd=3, Z=3, Z2=3), U=ANTHROPIC + code("you", 10),
                   X=[relocated("lib/U.v"), ported(far("lib/E.v"))] + x, L=[relocated("lib/X.v")] + code("ell", 10),
                   W=x, Y=x, Yd=code("whyd", 10), Z=[relocated("lib/X.v")] + code("zed", 10),
                   Z2=[relocated("lib/Z.v")] + code("zedtwo", 10))
        self.named += [("lib/Y.v", "lib/X.v"), ("lib/Yd.v", "lib/X.v")]
        self.declared += [("lib/L.v", reason), ("lib/Yd.v", reason)]
        rows, _ = self.apply_then_check()
        paths = ("lib/L.v", "lib/W.v", "lib/X.v", "lib/Y.v", "lib/Yd.v", "lib/Z.v", "lib/Z2.v")
        recorded = {p: "\t".join(rows[p]) for p in paths}
        # lib/U.v, the unit's one licensed file, holds none of their code
        for p in paths:
            self.assertEqual(rows[p][1:], ["0", "0", "10", "0.000", "-"]
                             + (["left bare", reason] if p in ("lib/L.v", "lib/Yd.v") else ["written here", ""]),
                             recorded[p])
        os.remove(os.path.join(self.top, far("lib/E.v", True)))
        copied = ("(* Modified by %s, %s: copied from proofs/demo/fuzz_demo/lib/X.v, with only its comments or blank "
                  "lines changed. *)" % (mf.WHO, mf.WHEN))
        made = {p: self.given(p, "10", "lib/X.v", decision, copied)
                for p, decision in (("lib/W.v", "made from (share)"), ("lib/Y.v", "made from (history)"))}
        for p, row in made.items():
            held, distinctive, _lines, share = row.split("\t")[1:5]
            self.assertEqual((distinctive, share), (held, "1.000"), "lib/X.v holds every hash of %s: %s" % (p, row))
        out = self.assert_check(1, ["- " + recorded[p] for p in paths] + [
            "+ lib/L.v\t0\t0\t10\t0.000\tlib/X.v\tleft bare (overrules made from (named origin))\t" + reason,
            "+ " + made["lib/W.v"], "+ lib/X.v\t0\t0\t10\t0.000\tlib/U.v\t%s\t-" % mf.NAMED, "+ " + made["lib/Y.v"],
            "+ lib/Yd.v\t0\t0\t10\t0.000\tlib/X.v\tleft bare (overrules made from (history))\t" + reason,
            "+ lib/Z.v\t0\t0\t10\t0.000\tlib/X.v\t%s\t-" % mf.NAMED,
            "+ lib/Z2.v\t0\t0\t10\t0.000\tlib/Z.v\t%s\t-" % mf.NAMED])
        self.assertIn("of these, the `+` rows of lib/W.v, lib/X.v, lib/Y.v, lib/Z.v, lib/Z2.v are decisions --apply "
                      "carries out", out)
        rc, said = self.refresh("--apply")
        self.assertEqual(rc, 0, said)
        self.assert_check(0, [])

    def test_each_way_into_the_first_case_of_drift_makes_check_exit_1(self):
        # the first case of drift from another fuzz target (the module docstring), by each way into it that the
        # docstring names and no other test shows (an add and a delete have tests of their own): lib/<k>X.v, which
        # left-bare.tsv does not declare, names OTHER's lib/<k>O.v, and the files there that it names are not exactly
        # one file with Anthropic's copyright line, so the rule decides it, written here; then they come to be exactly
        # that one file, and a run gives lib/<k>X.v a row a run does not give again, so --check exits 1 and names it as
        # a decision --apply carries out.  (a) An edit puts Anthropic's copyright line into lib/aO.v, which carried the
        # MIT tag; `--record --apply` then carries the decision out, after which --check passes.  (b) A file with
        # Anthropic's lines moves in to lib/bO.v from a path that lib/bX.v does not name.  (c) lib/cX.v names lib/cQ.v
        # too, where a file with the MIT tag is, and that file moves out to a path lib/cX.v does not name.  (d)
        # lib/dY.v, which holds the code of lib/dX.v, names lib/dO.v too, and the history row of lib/dX.v names
        # lib/dY.v: when a file with Anthropic's lines comes to lib/dO.v, lib/dY.v takes it, and lib/dX.v is `made from
        # (history; it names proofs/other/fuzz_other/lib/dO.v)`, counted against lib/dY.v, the history row first.  (e)
        # The history row of lib/eX.v names lib/eH.v, whose named origin is lib/eX.v: lib/eX.v waits for lib/eH.v, and
        # lib/eH.v for lib/eX.v, until the run stalls, when lib/eX.v's wait fails.  When a file with Anthropic's lines
        # comes to lib/eO.v, the two decide lib/eX.v together, by its named origin, lib/eO.v, since lib/eH.v is licensed
        # only after lib/eX.v (by it): lib/eX.v is `made from (named origin)`, not by its history row, and lib/eH.v is
        # made from lib/eX.v, its origin.  Each subtest makes the record again, with the files of those before it, which
        # --apply has licensed
        self.files("", dict(Src=1), Src=ANTHROPIC + code("src", 10))

        def written(p):
            return "%s\t0\t0\t10\t0.000\t-\twritten here\t" % p

        def named(p, rel):
            """p's row made from rel of OTHER, its named origin, which holds none of p's code, so its line is the made
            from line that names rel."""
            return "%s\t0\t0\t10\t0.000\t%s\t%s\t%s" % (p, far(rel), mf.NAMED, self.made(rel, 10, 10, 10))

        def moved(k):
            """lib/<k>X.v, written here by the record, is now made from lib/<k>O.v: --check exits 1."""
            p = "lib/%sX.v" % k
            out = self.assert_check(1, ["- " + written(p), "+ " + named(p, "lib/%sO.v" % k)])
            self.assertIn("of these, the `+` rows of %s are decisions --apply carries out" % p, out)

        def recorded(*paths):
            rows, _ = self.apply_then_check()
            for p in paths:
                self.assertEqual("\t".join(rows[p]), written(p))

        with self.subTest(case="a: an edit puts Anthropic's copyright line into lib/aO.v"):
            self.put_far("lib/aO.v", [mf.MIT_TAG] + code("afar", 10))
            self.files("a", dict(X=2), X=[ported(far("lib/aO.v"))] + code("aex", 10))
            recorded("lib/aX.v")
            self.put_far("lib/aO.v", self.LINES + code("afar", 10))
            moved("a")
            rc, said = self.refresh("--apply")
            self.assertEqual(rc, 0, said)
            self.assertEqual(self.read("lib/aX.v"), self.text(self.LINES, [self.made("lib/aO.v", 10, 10, 10),
                                                                           ported(far("lib/aO.v"))], code("aex", 10)))
            self.assert_check(0, [])
        with self.subTest(case="b: a file with Anthropic's lines moves in to lib/bO.v"):
            self.put_far("lib/bIn.v", self.LINES + code("bfar", 10))
            self.files("b", dict(X=2), X=[ported(far("lib/bO.v"))] + code("bex", 10))
            recorded("lib/bX.v")
            os.rename(os.path.join(self.top, far("lib/bIn.v", True)), os.path.join(self.top, far("lib/bO.v", True)))
            moved("b")
        with self.subTest(case="c: the other file there that lib/cX.v names moves out"):
            self.put_far("lib/cO.v", self.LINES + code("cfar", 10))
            self.put_far("lib/cQ.v", [mf.MIT_TAG] + code("cfarq", 10))
            self.files("c", dict(X=2), X=[ported(far("lib/cO.v")), ported(far("lib/cQ.v"))] + code("cex", 10))
            recorded("lib/cX.v")
            os.rename(os.path.join(self.top, far("lib/cQ.v", True)), os.path.join(self.top, far("lib/cAway.v", True)))
            moved("c")
        with self.subTest(case="d: the history row of lib/dX.v names lib/dY.v, which the same change licenses"):
            self.files("d", dict(X=2, Y=2), X=[ported(far("lib/dO.v"))] + code("dwhy", 10),
                       Y=[ported(far("lib/dO.v"))] + code("dwhy", 10))
            self.named.append(("lib/dX.v", "lib/dY.v"))
            recorded("lib/dX.v", "lib/dY.v")
            self.put_far("lib/dO.v", self.LINES + code("dfar", 10))
            copied = ("(* Modified by %s, %s: copied from proofs/demo/fuzz_demo/lib/dY.v, with only its comments or "
                      "blank lines changed. *)" % (mf.WHO, mf.WHEN))
            made = self.given("lib/dX.v", "10", "lib/dY.v", "made from (history; it names %s)" % far("lib/dO.v"),
                              copied)
            held, distinctive, _lines, share = made.split("\t")[1:5]
            self.assertEqual((distinctive, share), (held, "1.000"), "lib/dY.v holds every hash of lib/dX.v: " + made)
            out = self.assert_check(1, ["- " + written("lib/dX.v"), "- " + written("lib/dY.v"), "+ " + made,
                                        "+ " + named("lib/dY.v", "lib/dO.v")])
            self.assertIn("of these, the `+` rows of lib/dX.v, lib/dY.v are decisions --apply carries out", out)
        with self.subTest(case="e: the history row of lib/eX.v names lib/eH.v, whose named origin is lib/eX.v"):
            self.files("e", dict(H=2, X=2), H=[relocated("lib/eX.v")] + code("eaitch", 10),
                       X=[ported(far("lib/eO.v"))] + code("eex", 10))
            self.named.append(("lib/eX.v", "lib/eH.v"))
            recorded("lib/eH.v", "lib/eX.v")
            self.put_far("lib/eO.v", self.LINES + code("efar", 10))
            out = self.assert_check(1, ["- " + written("lib/eH.v"), "- " + written("lib/eX.v"),
                                        "+ lib/eH.v\t0\t0\t10\t0.000\tlib/eX.v\t%s\t-" % mf.NAMED,
                                        "+ " + named("lib/eX.v", "lib/eO.v")])
            self.assertIn("of these, the `+` rows of lib/eH.v, lib/eX.v are decisions --apply carries out", out)

    def test_a_declared_file_whose_far_origin_comes_there_for_the_first_time_moves_with_it(self):
        # the second and third cases of drift from another fuzz target (the module docstring), where the declared file
        # comes to have its origin there for the first time: lib/X.v, which left-bare.tsv declares, names OTHER's
        # lib/O.v, where no file is when the record is made, and holds the first 10 of the 20 lines of code of the file
        # with Anthropic's lines that then comes there.  (a) With no history row, lib/X.v's row, plain `left bare` by
        # the rule, gives way to `left bare (overrules made from (named origin))`, counted against lib/O.v (the second
        # case).  (b) With a history row that decides lib/X.v by lib/Src.v, a licensed file of the unit, `left bare
        # (overrules made from (history))` gives way to `left bare (overrules made from (history; it names
        # proofs/other/fuzz_other/lib/O.v))` (the third case).  --check exits 3 for each, and passes again when the file
        # goes
        reason, o = "ours: written for this test", os.path.join(self.top, far("lib/O.v", True))
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 10), X=[ported(far("lib/O.v"))] + code("far", 10))
        self.declared.append(("lib/X.v", reason))
        with self.subTest(case="a: no history row"):
            rows, _ = self.apply_then_check()
            recorded = "\t".join(rows["lib/X.v"])
            self.assertEqual(rows["lib/X.v"][1:], ["0", "0", "10", "0.000", "-", "left bare", reason], recorded)
            self.put_far("lib/O.v", self.LINES + code("far", 20))
            gained = self.given("lib/X.v", "10", far("lib/O.v"), "left bare (overrules made from (named origin))",
                                reason)
            held, distinctive, _lines, share = gained.split("\t")[1:5]
            self.assertEqual((distinctive, share), (held, "1.000"), "lib/O.v holds every hash of lib/X.v: " + gained)
            self.assert_check(3, ["- " + recorded, "+ " + gained])
            os.remove(o)
            self.assert_check(0, [])
        with self.subTest(case="b: a history row decides lib/X.v by lib/Src.v"):
            self.named.append(("lib/X.v", "lib/Src.v"))
            rows, _ = self.apply_then_check()
            recorded = "\t".join(rows["lib/X.v"])
            self.assertEqual(rows["lib/X.v"][1:], ["0", "0", "10", "0.000", "lib/Src.v",
                                                   "left bare (overrules made from (history))", reason], recorded)
            self.put_far("lib/O.v", self.LINES + code("far", 20))
            self.assert_check(3, ["- " + recorded, "+ " + recorded.replace("(history))", "(history; it names %s))"
                                                                            % far("lib/O.v"))])
            os.remove(o)
            self.assert_check(0, [])

    def test_the_files_that_take_the_decision_of_a_moved_row_move_in_their_decision_alone(self):
        # the rows that follow from the file of a case of drift from another fuzz target (the module docstring):
        # lib/X.v, which left-bare.tsv declares, names OTHER's lib/O.v alone, which has Anthropic's lines, and holds 10
        # of its 20 lines of code (the second case).  Four files name lib/X.v.  lib/Y.v holds the code of lib/Src.v, a
        # licensed file of the unit, and takes lib/X.v's decision, with the counts and best source the rule gives it,
        # against lib/Src.v; lib/T.v carries Anthropic's tag alone, and --apply gives it the MIT tag, after which no
        # run decides it; a history row decides lib/H.v, which left-bare.tsv declares, by lib/Src.v; and lib/L.v, which
        # left-bare.tsv declares, waits for lib/X.v and takes plain `left bare`.  A change of lib/O.v that moves only
        # lib/X.v's counts moves lib/X.v's row alone (a); one that takes lib/O.v's copyright line away moves lib/X.v's
        # decision, and lib/Y.v's, whose counts and best source stay as they were (b); neither moves a row of lib/T.v,
        # lib/H.v or lib/L.v.  Each subtest starts from the record, which --check does not change, with lib/O.v
        # written anew
        o, reason = self.LINES + code("far", 20), "ours: written for this test"
        overrules = "left bare (overrules made from (named origin))"
        self.put_far("lib/O.v", o)
        self.files("", dict(Src=1, X=2, H=3, L=3, T=3, Y=3), Src=ANTHROPIC + code("src", 10),
                   X=[ported(far("lib/O.v"))] + code("far", 10), H=[relocated("lib/X.v")] + code("aitch", 10),
                   L=[relocated("lib/X.v")] + code("ell", 10),
                   T=[mf.APACHE_TAG, relocated("lib/X.v")] + code("tee", 10),
                   Y=[relocated("lib/X.v")] + code("src", 10))
        self.named.append(("lib/H.v", "lib/Src.v"))
        self.declared += [("lib/H.v", reason + " (H)"), ("lib/L.v", reason + " (L)"), ("lib/X.v", reason)]
        rows, _ = self.apply_then_check()
        recorded = {p: "\t".join(r) for p, r in rows.items()}
        x, y = rows["lib/X.v"], rows["lib/Y.v"]
        self.assertEqual(x[5:], [far("lib/O.v"), overrules, reason], recorded["lib/X.v"])
        self.assertEqual(y[5:], ["lib/Src.v", overrules, reason], recorded["lib/Y.v"])
        self.assertEqual((y[2], y[4]), (y[1], "1.000"), "lib/Src.v holds every hash of lib/Y.v: " + recorded["lib/Y.v"])
        self.assertEqual(rows["lib/H.v"][1:], ["0", "0", "10", "0.000", "lib/Src.v",
                                               "left bare (overrules made from (history; it names lib/X.v))",
                                               reason + " (H)"], recorded["lib/H.v"])
        self.assertEqual(rows["lib/L.v"][1:], ["0", "0", "10", "0.000", "-", "left bare", reason + " (L)"],
                         recorded["lib/L.v"])
        self.assertEqual(rows["lib/T.v"][6], "left bare (Apache-2.0 OR MIT tag becomes MIT)", recorded["lib/T.v"])
        self.assertEqual(self.read("lib/T.v"), self.text([mf.MIT_TAG, relocated("lib/X.v")], code("tee", 10)))
        with self.subTest(case="a: lib/O.v holds 5 of lib/X.v's 10 lines"):
            self.put_far("lib/O.v", self.LINES + code("far", 5) + code("oh", 15))
            moved = self.given("lib/X.v", "10", far("lib/O.v"), overrules, reason)
            self.assertLess(int(moved.split("\t")[2]), int(x[2]), "lib/O.v holds fewer of lib/X.v's hashes: " + moved)
            self.assert_check(3, ["- " + recorded["lib/X.v"], "+ " + moved])
        with self.subTest(case="b: lib/O.v without Anthropic's copyright line"):
            self.put_far("lib/O.v", self.LINES[1:] + code("far", 20))
            self.assert_check(3, ["- " + recorded["lib/X.v"], "- " + recorded["lib/Y.v"],
                                  "+ lib/X.v\t0\t0\t10\t0.000\t-\tleft bare\t" + reason,
                                  "+ " + "\t".join(y[:6] + ["left bare", reason])])

    def test_a_file_naming_a_file_of_its_unit_and_a_far_path_moves_nothing_where_its_two_rows_are_one(self):
        # the fourth case of drift from another fuzz target (the module docstring) where no row moves: lib/<k>X.v names
        # lib/<k>U.v and OTHER's lib/<k>E.v, where no file is when the record is made; then a file comes to lib/<k>E.v,
        # with the MIT tag and then with Anthropic's lines, and goes, and --check exits 0 each time.  (a) lib/aU.v
        # carries the MIT tag: it has no Anthropic copyright line and is no file a run decides, so it is no origin, and
        # lib/aX.v names none, whether a file is at lib/aE.v or not.  (b) lib/bU.v is written here, the decision that
        # lib/bX.v takes from it and that the rule gives lib/bX.v.  (c) as (b), with lib/cX.v declared in left-bare.tsv:
        # both of its rows are plain `left bare`.  (d) lib/dU.v carries Anthropic's lines, and lib/dX.v, declared, has a
        # history row whose source is lib/dU.v itself: the decision names no origin that is its history source
        # (by_history), so both of its rows are `left bare (overrules made from (history))`, counted against lib/dU.v,
        # with no `it names` part.  Each subtest makes the record again, with the files of those before it, which do
        # not move either
        self.files("", dict(Src=1), Src=ANTHROPIC + code("src", 10))
        reason = "ours: written for this test"
        # (k, the licence lines of lib/<k>U.v, whether lib/<k>X.v is declared, its history row's source or None, case)
        for k, head, declared, history, case in (
                ("a", [mf.MIT_TAG], False, None, "lib/aU.v carries the MIT tag: no origin"),
                ("b", [], False, None, "lib/bU.v and the rule give lib/bX.v the same decision"),
                ("c", [], True, None, "lib/cX.v is declared: both of its rows are plain left bare"),
                ("d", ANTHROPIC, True, "lib/dU.v", "a history row decides lib/dX.v, declared, by lib/dU.v itself")):
            with self.subTest(case="%s: %s" % (k, case)):
                p, e = "lib/%sX.v" % k, "lib/%sE.v" % k
                self.files(k, dict(U=2, X=2), U=head + code(k + "you", 10),
                           X=[relocated("lib/%sU.v" % k), ported(far(e))] + code(k + "ex", 10))
                if declared:
                    self.declared.append((p, reason))
                if history:
                    self.named.append((p, history))
                rows, _ = self.apply_then_check()
                if history:
                    tail = [history, "left bare (overrules made from (history))", reason]
                else:
                    tail = ["-"] + (["left bare", reason] if declared else ["written here", ""])
                self.assertEqual(rows[p][1:], ["0", "0", "10", "0.000"] + tail, "\t".join(rows[p]))
                for lines in ([mf.MIT_TAG] + code("eee", 10), self.LINES + code("eee", 10)):
                    self.put_far(e, lines)
                    self.assert_check(0, [])
                os.remove(os.path.join(self.top, far(e, True)))
                self.assert_check(0, [])

    def test_a_file_naming_a_file_of_its_unit_and_a_far_path_moves_where_its_two_rows_differ(self):
        # the fourth case of drift from another fuzz target (the module docstring) where a row moves: lib/<k>X.v names
        # lib/<k>U.v and OTHER's lib/<k>E.v.  In each subtest but (e) no file is at lib/<k>E.v when the record is made,
        # so that lib/<k>X.v names lib/<k>U.v; then a file with the MIT tag comes there, and lib/<k>X.v names no origin;
        # and --check passes again when the file goes.  (a) lib/aU.v, not licensed, is borderline by the rule, and
        # lib/aX.v takes that decision, where the rule finds it written here: exit 3.  (b) lib/bX.v, which left-bare.tsv
        # declares, is decided by its history row, by lib/Src.v, and the decision names lib/bU.v, which has Anthropic's
        # lines: `left bare (overrules made from (history; it names lib/bU.v))` gives way to `left bare (overrules made
        # from (history))`, exit 3.  (c) lib/cU.v names lib/cX.v: with no file at lib/cE.v the two are a cycle of named
        # origins, of which no file is licensed or tagged, so each stops waiting at a stall and the rule decides it,
        # lib/cU.v written here and lib/cX.v borderline; when the file comes, the cycle is gone, and lib/cU.v waits for
        # lib/cX.v and takes its decision, with the counts the rule gives it, while lib/cX.v's row stays as it was: exit
        # 3.  (d) lib/dU.v is written here, and lib/dX.v, which holds the code of lib/dS.v, a licensed file of the unit,
        # takes that decision, with the counts and best source the rule gives it, against lib/dS.v: when the file comes,
        # the rule finds lib/dX.v made from lib/dS.v, a row a run does not give again, and --check exits 1.  (e)
        # lib/eU.v, which holds the code of lib/Src.v, names lib/eX.v, which left-bare.tsv declares, and the record is
        # made with the file at lib/eE.v: lib/eX.v names no origin, and lib/eU.v waits for it and takes its decision,
        # plain `left bare`, with the counts and best source the rule gives it, against lib/Src.v.  When the file goes,
        # the two are a cycle, lib/eU.v stops waiting at a stall, and the rule finds it made from lib/Src.v, a row a run
        # does not give again, so --check exits 1; lib/eX.v, which then names lib/eU.v, licensed, is `left bare
        # (overrules made from (named origin))`, counted against it.  (f) As (b), with lib/fU.v written here, as the
        # rule finds lib/fX.v too: with no history row the two rows of lib/fX.v would be one, plain `left bare`, but the
        # history decision names lib/fU.v, licensed or not, and `left bare (overrules made from (history; it names
        # lib/fU.v))` gives way to `left bare (overrules made from (history))`, exit 3.  Each subtest makes the record
        # again with --apply, with the files of those before it, and --check then shows no row of theirs
        src, reason, borderline = code("src", 40), "ours: written for this test", "borderline: written here"
        overrules_history = "left bare (overrules made from (history%s))"
        self.files("", dict(Src=1), Src=ANTHROPIC + src)
        with self.subTest(case="a: lib/aU.v, not licensed, is borderline, and the rule finds lib/aX.v written here"):
            self.files("a", dict(U=2, X=2), U=interleaved(src[:10], code("ayou", 10)),
                       X=[relocated("lib/aU.v"), ported(far("lib/aE.v"))] + code("aex", 10))
            rows, _ = self.apply_then_check()
            recorded = "\t".join(rows["lib/aX.v"])
            self.assertEqual(rows["lib/aU.v"][5:7], ["lib/Src.v", borderline], "\t".join(rows["lib/aU.v"]))
            self.assertEqual(rows["lib/aX.v"][1:], ["0", "0", "10", "0.000", "-", borderline, ""], recorded)
            self.put_far("lib/aE.v", [mf.MIT_TAG] + code("eee", 10))
            self.assert_check(3, ["- " + recorded, "+ lib/aX.v\t0\t0\t10\t0.000\t-\twritten here\t"])
            os.remove(os.path.join(self.top, far("lib/aE.v", True)))
            self.assert_check(0, [])
        with self.subTest(case="b: lib/bX.v is declared, and its history row decides it by lib/Src.v"):
            self.files("b", dict(U=1, X=2), U=ANTHROPIC + code("byou", 10),
                       X=[relocated("lib/bU.v"), ported(far("lib/bE.v"))] + code("bex", 10))
            self.named.append(("lib/bX.v", "lib/Src.v"))
            self.declared.append(("lib/bX.v", reason))
            rows, _ = self.apply_then_check()
            recorded = "\t".join(rows["lib/bX.v"])
            self.assertEqual(rows["lib/bX.v"][1:], ["0", "0", "10", "0.000", "lib/Src.v",
                                                    overrules_history % "; it names lib/bU.v", reason], recorded)
            self.put_far("lib/bE.v", [mf.MIT_TAG] + code("eee", 10))
            self.assert_check(3, ["- " + recorded,
                                  "+ " + "\t".join(rows["lib/bX.v"][:6] + [overrules_history % "", reason])])
            os.remove(os.path.join(self.top, far("lib/bE.v", True)))
            self.assert_check(0, [])
        with self.subTest(case="c: lib/cU.v names lib/cX.v, a cycle while no file is at lib/cE.v"):
            self.files("c", dict(U=2, X=2), U=[relocated("lib/cX.v")] + code("cyou", 10),
                       X=[relocated("lib/cU.v"), ported(far("lib/cE.v"))] + interleaved(src[:10], code("cex", 10)))
            rows, _ = self.apply_then_check()
            recorded = "\t".join(rows["lib/cU.v"])
            self.assertEqual(rows["lib/cU.v"][1:], ["0", "0", "10", "0.000", "-", "written here", ""], recorded)
            self.assertEqual(rows["lib/cX.v"][5:], ["lib/Src.v", borderline, ""], "\t".join(rows["lib/cX.v"]))
            self.put_far("lib/cE.v", [mf.MIT_TAG] + code("eee", 10))
            self.assert_check(3, ["- " + recorded, "+ lib/cU.v\t0\t0\t10\t0.000\t-\t%s\t" % borderline])
            os.remove(os.path.join(self.top, far("lib/cE.v", True)))
            self.assert_check(0, [])
        with self.subTest(case="d: lib/dX.v, which holds the code of lib/dS.v, takes the decision of lib/dU.v"):
            self.files("d", dict(S=1, U=2, X=2), S=ANTHROPIC + code("dsrc", 10), U=code("dyou", 10),
                       X=[relocated("lib/dU.v"), ported(far("lib/dE.v"))] + code("dsrc", 10))
            rows, _ = self.apply_then_check()
            x = rows["lib/dX.v"]
            recorded = "\t".join(x)
            self.assertEqual(x[5:], ["lib/dS.v", "written here", ""], recorded)
            self.assertEqual((x[2], x[4]), (x[1], "1.000"), "lib/dS.v holds every hash of lib/dX.v: " + recorded)
            self.put_far("lib/dE.v", [mf.MIT_TAG] + code("eee", 10))
            copied = ("(* Modified by %s, %s: copied from proofs/demo/fuzz_demo/lib/dS.v, with only its comments or "
                      "blank lines changed. *)" % (mf.WHO, mf.WHEN))
            out = self.assert_check(1, ["- " + recorded, "+ " + "\t".join(x[:6] + ["made from (share)", copied])])
            self.assertIn("of these, the `+` rows of lib/dX.v are decisions --apply carries out", out)
            os.remove(os.path.join(self.top, far("lib/dE.v", True)))
            self.assert_check(0, [])
        with self.subTest(case="e: lib/eU.v, which holds the code of lib/Src.v, names lib/eX.v, which is declared"):
            self.files("e", dict(U=2, X=2), U=[relocated("lib/eX.v")] + src,
                       X=[relocated("lib/eU.v"), ported(far("lib/eE.v"))] + code("eex", 10))
            self.declared.append(("lib/eX.v", reason))
            self.put_far("lib/eE.v", [mf.MIT_TAG] + code("eee", 10))
            rows, _ = self.apply_then_check()
            u = rows["lib/eU.v"]
            recorded = ["\t".join(rows[p]) for p in ("lib/eU.v", "lib/eX.v")]
            self.assertEqual(u[2:], [u[1], "40", "1.000", "lib/Src.v", "left bare", reason], recorded[0])
            self.assertEqual(rows["lib/eX.v"][1:], ["0", "0", "10", "0.000", "-", "left bare", reason], recorded[1])
            os.remove(os.path.join(self.top, far("lib/eE.v", True)))
            copied = ("(* Modified by %s, %s: copied from proofs/demo/fuzz_demo/lib/Src.v, with only its comments or "
                      "blank lines changed. *)" % (mf.WHO, mf.WHEN))
            out = self.assert_check(1, ["- " + r for r in recorded] + [
                "+ " + "\t".join(u[:6] + ["made from (block)", copied]),
                "+ lib/eX.v\t0\t0\t10\t0.000\tlib/eU.v\tleft bare (overrules made from (named origin))\t" + reason])
            self.assertIn("of these, the `+` rows of lib/eU.v are decisions --apply carries out", out)
        with self.subTest(case="f: lib/fX.v is declared and decided by its history row, and lib/fU.v is written here"):
            self.files("f", dict(U=2, X=2), U=code("fyou", 10),
                       X=[relocated("lib/fU.v"), ported(far("lib/fE.v"))] + code("fex", 10))
            self.named.append(("lib/fX.v", "lib/Src.v"))
            self.declared.append(("lib/fX.v", reason))
            rows, _ = self.apply_then_check()
            recorded = "\t".join(rows["lib/fX.v"])
            self.assertEqual(rows["lib/fU.v"][1:], ["0", "0", "10", "0.000", "-", "written here", ""],
                             "\t".join(rows["lib/fU.v"]))
            self.assertEqual(rows["lib/fX.v"][1:], ["0", "0", "10", "0.000", "lib/Src.v",
                                                    overrules_history % "; it names lib/fU.v", reason], recorded)
            self.put_far("lib/fE.v", [mf.MIT_TAG] + code("eee", 10))
            self.assert_check(3, ["- " + recorded,
                                  "+ " + "\t".join(rows["lib/fX.v"][:6] + [overrules_history % "", reason])])
            os.remove(os.path.join(self.top, far("lib/fE.v", True)))
            self.assert_check(0, [])

    def test_a_declared_file_whose_far_origin_moves_to_another_path_it_names_moves_with_it(self):
        # the second and third cases of drift from another fuzz target (the module docstring): lib/X.v, which
        # left-bare.tsv declares, names OTHER's lib/P1.v and lib/P2.v, and only lib/P1.v is there, with Anthropic's
        # lines, so it is lib/X.v's origin; lib/X.v holds 10 of its 20 lines of code.  When that file moves to
        # lib/P2.v, lib/P2.v is lib/X.v's origin, and lib/X.v's row moves with it, its counts as they were: (a) with no
        # history row (the second case), its best_source, from lib/P1.v to lib/P2.v; (b) with a history row that
        # decides lib/X.v by lib/Src.v, a licensed file of the unit (the third case), the path its decision names,
        # `left bare (overrules made from (history; it names proofs/other/fuzz_other/lib/P1.v))` becoming the same with
        # lib/P2.v.  --check exits 3 for each, and passes again when the file moves back
        reason = "ours: written for this test"
        p1, p2 = (os.path.join(self.top, far(rel, True)) for rel in ("lib/P1.v", "lib/P2.v"))
        self.put_far("lib/P1.v", self.LINES + code("far", 20))
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 10),
                   X=[ported(far("lib/P1.v")), ported(far("lib/P2.v"))] + code("far", 10))
        self.declared.append(("lib/X.v", reason))
        for case, history in (("a: no history row", None),
                              ("b: a history row decides lib/X.v by lib/Src.v", "lib/Src.v")):
            with self.subTest(case=case):
                if history:
                    self.named.append(("lib/X.v", history))
                rows, _ = self.apply_then_check()
                row = rows["lib/X.v"]
                recorded = "\t".join(row)
                if history:
                    self.assertEqual(row[1:], ["0", "0", "10", "0.000", history, "left bare (overrules made from "
                                               "(history; it names %s))" % far("lib/P1.v"), reason], recorded)
                else:
                    self.assertEqual(row[5:], [far("lib/P1.v"), "left bare (overrules made from (named origin))",
                                               reason], recorded)
                    self.assertEqual(row[2:5], [row[1], "10", "1.000"], recorded)
                os.rename(p1, p2)
                self.assert_check(3, ["- " + recorded, "+ " + recorded.replace(far("lib/P1.v"), far("lib/P2.v"))])
                os.rename(p2, p1)
                self.assert_check(0, [])

    def test_a_far_origin_whose_lines_a_run_refuses_to_write_leaves_check_unable_to_decide(self):
        # the first case of drift from another fuzz target (the module docstring), where a run refuses the decision the
        # change gives: lib/X.v names OTHER's lib/O.v, where no file is, and the rule finds it written here.  A file
        # comes to lib/O.v whose first 10 lines hold Anthropic's copyright line below a line of code, so that it is
        # lib/X.v's origin and the lines it gives (source_licence) hold no such line: a run refuses to write lib/X.v
        # and exits 1, and --check cannot decide (2)
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 10), X=[ported(far("lib/O.v"))] + code("ex", 10))
        rows, _ = self.apply_then_check()
        self.assertEqual(rows["lib/X.v"][5:7], ["-", "written here"], "\t".join(rows["lib/X.v"]))
        self.put_far("lib/O.v", code("far", 1) + ANTHROPIC + code("far", 10))
        rc, out = self.run_plain()
        self.assertEqual(rc, 1, out)
        self.assertIn("or hold no Anthropic copyright line for: lib/X.v", out)
        rc, out = self.check()
        self.assertEqual(rc, 2, out)
        self.assertIn("made_from.py --check: cannot decide: a run exited 1:\n", out)
        self.assertIn("made_from.py: the licence lines would change the code of, or not fit in the first 10 lines of, "
                      "or hold no Anthropic copyright line for: lib/X.v", out)

    def test_a_far_origin_whose_key_is_also_a_path_of_the_unit_is_still_the_far_file(self):
        # the unit holds a folder proofs/other/fuzz_other/ under its own proofs/, so the key of OTHER's lib/O.v,
        # proofs/other/fuzz_other/lib/O.v, is also a path of the unit (Unit.files).  The files of other fuzz targets are
        # held apart from the unit's, so that no path of another fuzz target is read as a path of the unit (PD7.2):
        # lib/X.v, which names OTHER's file and holds all of its code, takes OTHER's file, its counts and its licence
        # lines, not those of the unit's file at that path; and, a whole copy of OTHER's file with no change (its lines
        # of code are OTHER's file's, and not the unit's file's), it takes no made from line, and its line is `-`
        self.put_far("lib/O.v", self.LINES + code("far", 10))
        self.write("proofs/other/fuzz_other/lib/O.v", ["(* Copyright 2025 Anthropic PBC *)", mf.APACHE_TAG,
                                                       "(* Modified by Theorem Labs, 2026-10: the unit's own file. *)"]
                   + code("nest", 10))
        self.files("", dict(X=2), X=[ported(far("lib/O.v"))] + code("far", 10))
        rows, _ = self.out(apply=True)
        self.assert_named(rows, "lib/X.v", "lib/O.v", "-")
        self.assertEqual(self.read("lib/X.v"), self.text(self.LINES, [ported(far("lib/O.v"))], code("far", 10)))
        self.assertEqual(rows["lib/X.v"][4], "1.000", "counted against OTHER's lib/O.v, which holds all of lib/X.v")

    def test_a_named_file_in_a_folder_that_cannot_be_searched_is_refused_with_exit_4_before_any_write(self):
        # OTHER's lib/O.v is there, but its folder cannot be searched: a run cannot read it, and refuses with exit 4,
        # naming it, before it writes anything, as for a file it cannot open (the module docstring, "Exit codes": an
        # input that cannot be read is 4).  Root searches a folder of mode 000, so the case needs another user
        if os.geteuid() == 0:
            self.skipTest("root searches a folder of mode 000")
        self.put_far("lib/O.v", self.LINES + code("far", 10))
        self.near(X=[ported(far("lib/O.v"))] + self.NEAR)
        self.finish()
        folder = os.path.join(self.top, far("lib", True))
        os.chmod(folder, 0)
        self.addCleanup(os.chmod, folder, 0o755)
        before = self.snapshot()
        rc, out = self.apply()
        self.assertEqual(rc, 4, "%s is there and cannot be read:\n%s" % (far("lib/O.v", True), out))
        self.assertIn("%s cannot be read" % far("lib/O.v", True), out)
        self.assertEqual(self.snapshot(), before)

    def test_a_named_file_that_is_a_symlink_is_refused_with_exit_4_before_any_write(self):
        # a symbolic link at a named path of OTHER, or at a folder of it below the top of the checkout, can lead out of
        # OTHER's proofs folder: a run refuses the path with exit 4, naming it and saying that it is a symbolic link,
        # before it writes anything.  Each link leads to OTHER's real/O.v, a file with Anthropic's lines, which lib/X.v
        # would take as its origin if the run followed the link
        self.put_far("real/O.v", self.LINES + code("far", 10))
        self.near(X=[ported(far("lib/O.v"))] + self.NEAR)
        self.finish()
        lib = os.path.join(self.top, far("lib", True))
        # (what is a link, a folder to make for it or None, the link, where it leads from the link's folder)
        for link, folder, path, target in (("the file", lib, os.path.join(lib, "O.v"), "../real/O.v"),
                                           ("a folder", None, lib, "real")):
            with self.subTest(link=link):
                if folder:
                    os.makedirs(folder)
                os.symlink(target, path)
                try:
                    before = self.snapshot()
                    rc, out = self.apply()
                    self.assertEqual(rc, 4, "%s is a symbolic link at %s:\n%s" % (far("lib/O.v", True), link, out))
                    self.assertRegex(out, re.escape("%s cannot be read: " % far("lib/O.v", True)) + ".*symbolic link")
                    self.assertEqual(self.snapshot(), before)
                finally:
                    os.remove(path)
                    if folder:
                        os.rmdir(folder)

    def test_a_named_path_holding_a_nul_gives_one_exit_whatever_its_folder_holds_and_never_5(self):
        # lib/X.v names a path of OTHER that holds a NUL, which no file system can hold.  Exit 5 is a defect of this
        # generator, which no input reaches (Exit codes), and a file that comes to OTHER's lib/, the folder of that path,
        # and that lib/X.v does not name changes nothing a run reads (Drift from another fuzz target): a run with
        # --apply, and --check after it, exit as they did before that file came, and neither exits 5
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 10),
                   X=["(* Relocated from %s *)" % far("lib/O\x00.v")] + code("ex", 10))
        self.finish()
        exits = []
        for unrelated in (False, True):
            if unrelated:
                self.put_far("lib/Unrelated.v", [mf.MIT_TAG] + code("un", 3))
            rc, out = self.cli(self.layout.record, "--apply", *self.history_args())
            self.assertNotEqual(rc, mf.DEFECT, out)
            checked, said = self.check()
            self.assertNotEqual(checked, mf.DEFECT, said)
            exits.append((rc, checked))
        self.assertEqual(exits[1], exits[0], "a file of OTHER that lib/X.v does not name changes the exits (--apply, "
                                             "--check) from %s to %s" % (exits[0], exits[1]))

    def test_a_named_path_with_an_overlong_part_gives_one_exit_whatever_its_folder_holds_and_never_5(self):
        # as the case of a NUL above, for a part longer than a file system holds: lib/X.v and lib/Y.v name paths of
        # OTHER whose last part is 256 bytes as UTF-8, one more than the 255 of ext4, XFS, Btrfs, tmpfs and overlayfs,
        # so that no file can be at either: lib/X.v's of 256 characters, lib/Y.v's of 129, 127 of them of two bytes, a
        # part that a count of characters would pass.  os.lstat of such a path gives ENOENT while OTHER's lib/, its
        # folder, is not there, and ENAMETOOLONG once it is.  A file that comes to that folder and that neither of them
        # names changes nothing a run reads (Drift from another fuzz target): a run with --apply, and --check after it,
        # exit as they did before that file came, and neither exits 5
        parts = {"X": "O" * 254 + ".v", "Y": "\u00e9" * 127 + ".v"}
        self.assertEqual([len(x.encode("utf-8")) for x in parts.values()], [256, 256])
        self.files("", dict(Src=1, X=2, Y=2), Src=ANTHROPIC + code("src", 10),
                   **{s: ["(* Relocated from %s *)" % far("lib/" + x)] + code(s.lower() + "ex", 10)
                      for s, x in parts.items()})
        self.assert_one_exit("lib", (mf.DEFECT,), ("lib/X.v", "lib/Y.v"))

    def test_a_named_path_too_long_for_the_system_gives_one_exit_whatever_its_folders_hold_never_4_or_5(self):
        # as the cases of a NUL and of a long part above, for a path whose parts are each under 255 bytes and whose
        # whole path in the checkout holds 4096 bytes or more, Linux's PATH_MAX, the most that a path given to the
        # system holds with its closing NUL, so that no file there can be tested or read by it.  lib/X.v names OTHER's
        # lib/<d>/.../<d>/<name>.v, its folders of 200 bytes each, as deep as a file can still be put in the last of
        # them by its whole path, and its name of 250.  os.lstat of the named path gives ENAMETOOLONG once each of its
        # folders is there, and the walk stops at ENOENT before.  A file that comes to the last of those folders and
        # that lib/X.v does not name changes nothing a run reads (Drift from another fuzz target): a run with --apply,
        # and --check after it, exit as they did before that file came, and neither exits 4 or 5
        def whole(rel):
            """The bytes of the path of rel of OTHER from the root of the file system."""
            return len(os.fsencode(os.path.join(self.top, far(rel, True))))

        folder = "lib"
        while whole(folder + "/" + "d" * 200 + "/Unrelated.v") < 4096:
            folder += "/" + "d" * 200
        named = folder + "/" + "O" * 248 + ".v"
        self.assertTrue(all(len(x) < 255 for x in named.split("/")) and whole(named) >= 4096, whole(named))
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 10),
                   X=["(* Relocated from %s *)" % far(named)] + code("ex", 10))
        self.assert_one_exit(folder, (mf.REFUSED, mf.DEFECT), ("lib/X.v",))

    def test_a_path_too_long_from_the_root_alone_gives_one_row_on_a_top_of_dot_and_on_an_absolute_top(self):
        # the whole path of a named path of OTHER is measured from the top of the checkout as a run resolves it, once,
        # with os.path.realpath (far_file, too_long), so that a plain run on ".", the default, and one with --top the
        # checkout's absolute path, as the runs of --check have it, read it alike.  lib/X.v names OTHER's
        # lib/<d>/.../<d>/<name>.v, its folders of 200 bytes each, where a file with Anthropic's lines is, at a path of
        # 4095 bytes from ".", which the system takes with its closing NUL, and of 4096 or more from the root, which it
        # does not.  It is made from the top down, each folder by its name in the one above it (dir_fd).  Both runs read
        # the path as not there, and give lib/X.v one row, the rule's: a run on "." that read the file would give it
        # `made from (named origin)`
        rel = "lib"
        while len(far(rel, True)) + 201 + 1 + 200 < 4093:
            rel += "/" + "d" * 200
        name = "O" * (4093 - len(far(rel, True)) - 1 - len(".v")) + ".v"
        path = far(rel + "/" + name, True)
        self.assertTrue(all(len(x) <= 255 for x in path.split("/")), path)
        self.assertEqual(len(os.fsencode(os.path.join(".", path))), 4095)
        self.assertGreaterEqual(len(os.fsencode(os.path.join(self.top, path))), 4096)
        top = os.open(self.top, os.O_RDONLY | os.O_DIRECTORY)
        try:
            at = os.dup(top)
            try:
                for part in path.split("/")[:-1]:
                    with contextlib.suppress(FileExistsError):
                        os.mkdir(part, dir_fd=at)
                    below = os.open(part, os.O_RDONLY | os.O_DIRECTORY, dir_fd=at)
                    os.close(at)
                    at = below
                with os.fdopen(os.open(name, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644, dir_fd=at), "w",
                               encoding="utf-8", newline="") as f:
                    f.write("\n".join(self.LINES + code("far", 10)) + "\n")
            finally:
                os.close(at)
            # the file is there, a regular file, at its path from the top: what a run on "." would read
            self.assertTrue(stat.S_ISREG(os.stat(path, dir_fd=top).st_mode), path)
        finally:
            os.close(top)
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 10),
                   X=["(* Relocated from %s *)" % far(rel + "/" + name)] + code("ex", 10))
        self.finish()
        rows = {}
        for how, top_args in (("a top of .", ()), ("an absolute top", ("--top", self.top))):
            out = os.path.join(self.top, "%d.tsv" % len(rows))
            rc, said = self.cli(*top_args, out, *self.history_args())   # in the checkout's top, as its cwd
            self.assertEqual(rc, 0, said)
            rows[how] = next(r for r in self.rows(out) if r[0] == "lib/X.v")
        self.assertEqual(rows["a top of ."], rows["an absolute top"], rows)
        self.assertEqual(rows["a top of ."][5:7], ["-", "written here"], rows)

    def test_a_far_origin_in_a_checkout_reached_through_a_symbolic_link_is_read_alike_by_a_run_and_by_check(self):
        # R4's far path through a linked checkout, as CopyInOtherUnits' case of a record of another unit: the checkout
        # is copied to a folder 3550 bytes below the root of the file system and reached through a short symbolic link,
        # s.  lib/X.v names OTHER's lib/<q>/<r>/<name>.v, its folders of 250 bytes, where a file with Anthropic's lines
        # is, at a path of 4096 bytes or more from the root through that folder and some 600 through s.  A run from the
        # top through s (cwd s, --top '.') and --check of s/.../made_from.py resolve the top alike, once, with
        # os.path.realpath, to that folder: both read the path as too long, so lib/X.v names no file there and takes
        # the rule's row, `written here`, and --check passes right after `--record --apply`.  A --check that measured
        # the path from s would read the file and make lib/X.v from its named origin, a row the record lacks
        rel = "lib/%s/%s/" % ("q" * 250, "r" * 250)
        name = rel + "O" * 10 + ".v"
        self.put_far(name, self.LINES + code("far", 10))
        self.files("", dict(Src=1, X=2), Src=ANTHROPIC + code("src", 10), X=[ported(far(name))] + code("ex", 10))
        self.finish()
        self.put(self.layout.record, mf.HEADER + "\n")
        deep, _ = self.deep_checkout()
        short = os.path.join(self.top, "s")
        os.symlink(deep, short)
        for top, too_long in ((deep, True), (short, False)):
            self.assertEqual(len(os.fsencode(os.path.join(top, far(name, True)))) >= 4096, too_long, top)
        unit_file = os.path.join(short, os.path.relpath(self.unit_file, self.top))
        rc, out = self.cli(self.layout.record, "--record", "--apply", "--history", self.layout.history,
                           script=unit_file, cwd=short)
        self.assertEqual(rc, 0, out)
        row = next(r for r in self.rows(os.path.join(short, self.layout.record)) if r[0] == "lib/X.v")
        self.assertEqual(row[5:7], ["-", "written here"], "\t".join(row))
        rc, out = self.cli("--check", script=unit_file)   # no --top: the checkout the unit file is in, through s
        self.assertEqual(rc, 0, out)


class CopyInOtherUnits(Cases):
    """OSSV-552's R7, on a scratch checkout of three units: the unit, and FIRST and SECOND beside it, each with a
    made-from.tsv and the files its rows name (copy, put_others).  A file that the rule finds written here or borderline
    takes the decision of a copy in another unit when (a) its lines of code and the copy's are equal with their module
    paths masked (each file's From line names its own unit's module path), and hold more than one line that is no From,
    Require, Import or Export line; (b) the copy's row says `made from (block)`, `made from (share)` or `made from
    (run of N)`; and (c) its best source carries Anthropic's copyright line in its first 10 lines and has the code of
    the copy's source.  It is then made from that best source: its row keeps the rule's counts and source, its decision
    is `made from (copy in proofs/<p>/<h>/<path>)`, and --apply writes the source's licence lines, its own `Modified by`
    lines and the `made from` line.  The files that copies decide where the rule finds none are decided at once, and
    join the licensed files.  Each case runs the generator first with no other unit (measured), and only then writes the
    other units; in most, each file that a copy could decide is then the rule's, written here or borderline against its
    own source.  Each case but six holds a file that takes a copy's decision, or a refusal of a file of another unit, so
    that it fails on a generator without R7 (main's generator before this pull request, say).  The six pass on such a
    generator, which reads no other unit.  Five of them pin how a run reads other units, and each fails on a generator
    whose R7 reads that unit, or measures that path, otherwise: a unit that a symbolic link reaches, a folder name that
    is not UTF-8, a folder name with a newline, a checkout reached through a symbolic link read alike by a run and
    --check, and a run on "." in a deep checkout that measures a record from the root as --check does.  The sixth is the
    tester's test that a run and --check read alike a record too long from the root
    (test_a_record_too_long_from_the_root_is_read_alike_by_a_run_from_the_top_and_by_check).  It does not fail on a
    generator that measures that record from ".": that run gives lib/cX.v its copy's decision, which --apply carries
    out, giving lib/cX.v Anthropic's lines, and --check compares only the rows a run gives again (regenerable), so it
    passes; test_a_run_on_dot_in_a_deep_checkout_measures_a_record_from_the_root_as_check_does catches that
    generator."""
    FIRST, SECOND = ("copy", "fuzz_a"), ("copy", "fuzz_a-x")
    # each unit's module path, in its files' From lines (SECOND's spelled without its `-`, which no module path holds)
    MODULE_PATHS = {UNIT: "demo.fuzz_demo", FIRST: "copy.fuzz_a", SECOND: "copy.fuzz_ax"}

    def setUp(self):
        super().setUp()
        self.other_files, self.other_rows = [], {self.FIRST: [], self.SECOND: []}

    def from_line(self, unit):
        return "From OSSVerify.Proofs.%s.lib Require Import Base." % self.MODULE_PATHS[unit]

    def other_unit(self, unit, module_path):
        """unit, a third unit beside FIRST and SECOND, its files' From lines naming module_path, with a record of no
        rows until the case gives it some (copy)."""
        self.MODULE_PATHS = dict(self.MODULE_PATHS)
        self.MODULE_PATHS[unit] = module_path
        self.other_rows[unit] = []

    def pair(self, k, x=None, s=None, header=()):
        """lib/<k>S.v, Anthropic's lines, the unit's From line and s, first added at 1, and lib/<k>X.v, header, the
        From line and x, first added at 2: by default s is 40 lines of code of k's, and x 15 of them, one at a time,
        between 15 of its own, so that the rule finds lib/<k>X.v borderline against lib/<k>S.v.  (x, s)."""
        s = code(k + "s", 40) if s is None else s
        x = interleaved(s[:15], code(k + "x", 15)) if x is None else x
        self.files(k, dict(S=1, X=2), S=ANTHROPIC + [self.from_line(UNIT)] + s,
                   X=list(header) + [self.from_line(UNIT)] + x)
        return x, s

    def copy(self, unit, path, x, source, s, decision="made from (share)"):
        """In unit: the copy at path, with x, and its source at source, with s, each with Anthropic's lines and unit's
        From line; and the copy's row in unit's record, naming source and decided decision."""
        for rel, lines in ((path, x), (source, s)):
            self.other_files.append((unit, rel, ANTHROPIC + [self.from_line(unit)] + lines))
        self.other_rows[unit].append((path, source, decision))

    def control(self):
        """lib/cX.v, borderline against lib/cS.v, and its copy in FIRST, lib/C.v, whose source has lib/cS.v's code: it
        takes the copy's decision (assert_copied, of the rows of a case's run)."""
        x, s = self.pair("c")
        self.copy(self.FIRST, "lib/C.v", x, "lib/CS.v", s)

    def put_others(self):
        """The other units' files, and the record of each, its rows in the order the case gave them."""
        for unit, rel, lines in self.other_files:
            self.put("projects/%s/%s/proofs/%s" % (unit + (rel,)), "\n".join(lines) + "\n")
        for unit, rows in self.other_rows.items():
            self.put("projects/%s/%s/proofs/provenance/evidence/licence/made-from.tsv" % unit,
                     mf.HEADER + "\n" + "".join("%s\t60\t60\t31\t1.000\t%s\t%s\t\n" % r for r in rows))

    def measured(self):
        """{path: row} of a run on the unit alone, before put_others: the rule's rows."""
        self.finish()
        rc, out = self.run_plain(out="measured.tsv")
        self.assertEqual(rc, 0, out)
        return {r[0]: r for r in self.rows(os.path.join(self.top, "measured.tsv"))}

    def assert_copied(self, rows, before, p, unit, path, source):
        """p's row is the rule's (before: written here or borderline, against source) with the decision that names the
        copy at path of unit."""
        self.assertIn(before[p][6], mf.REGENERABLE, "the fixture: the rule finds %s written here or borderline" % p)
        self.assertEqual(before[p][5], source, "the fixture: the rule's best source of %s" % p)
        self.assertIn(p, rows, "%s, a file a run decides, has no row" % p)
        self.assertEqual(rows[p][:7], before[p][:6] + ["made from (copy in proofs/%s/%s/%s)" % (unit + (path,))],
                         "%s has the code of %s of %s/%s, whose source has %s's code: it is made from %s by that copy, "
                         "with the rule's counts; its row: %s" % (p, path, unit[0], unit[1], source, source,
                                                                  "\t".join(rows[p])))

    def assert_measured(self, rows, before, p, why):
        """p's row is the rule's, as before (no copy decides it), for why."""
        self.assertIn(p, rows, "%s, a file a run decides, has no row" % p)
        self.assertEqual(rows[p], before[p], "%s: %s, so no copy decides it" % (p, why))

    def test_a_written_here_file_and_a_borderline_file_each_take_their_copys_decision(self):
        # lib/wX.v holds 10 lines of lib/wS.v, one at a time, among 50 of its own: the rule finds it written here
        # against lib/wS.v; lib/bX.v, with a Modified by line of its own, holds 15 lines of lib/bS.v among 15 of its
        # own: borderline.  FIRST holds a copy of each, with its own module path, decided made from (share) and made
        # from (run of 12), whose source has lib/wS.v's or lib/bS.v's code.  Each file is made from its own best source
        # by its copy: its row keeps the rule's counts and source, and --apply writes that source's licence lines, the
        # file's own Modified by line, then the made from line that names that source.  --check passes after --record
        # --apply, and a second --apply writes nothing
        ws = code("ws", 40)
        wx = interleaved(ws[:10], code("wx", 10)) + code("wy", 40)
        self.pair("w", wx, ws)
        bx, bs = self.pair("b", header=[OWN])
        self.copy(self.FIRST, "lib/W.v", wx, "lib/WS.v", ws, "made from (share)")
        self.copy(self.FIRST, "lib/B.v", bx, "lib/BS.v", bs, "made from (run of 12)")
        before = self.measured()
        self.assertEqual((before["lib/wX.v"][6], before["lib/bX.v"][6]), ("written here", "borderline: written here"))
        self.put_others()
        self.put(self.layout.record, mf.HEADER + "\n")
        rc, out = self.refresh("--apply")
        self.assertEqual(rc, 0, out)
        rows = {r[0]: r for r in self.rows()}
        # describe aligns the From line and the lines of the source that each holds: n of its m lines of code are its
        # own, and k of the source's 41 are left out
        for k, x, own, (n, m, left), copy in (("w", wx, [], (50, 61, 30), "lib/W.v"),
                                              ("b", bx, [OWN], (15, 31, 25), "lib/B.v")):
            p, q = "lib/%sX.v" % k, "lib/%sS.v" % k
            self.assert_copied(rows, before, p, self.FIRST, copy, q)
            made = mf.sentence("proofs/demo/fuzz_demo/" + q, [], n, m, left)
            self.assertEqual(rows[p][7], made, "\t".join(rows[p]))
            self.assertEqual(self.read(p), self.text(ANTHROPIC, own, [made, self.from_line(UNIT)], x), p)
        rc, out = self.check()
        self.assertEqual(rc, 0, out)
        self.assert_a_second_apply_changes_nothing()

    def test_no_decision_when_the_copys_source_has_other_code(self):
        # lib/dX.v's copy in FIRST names a source whose code is lib/dS.v's and one line more, so (c) does not hold: the
        # rule's row stands.  lib/cX.v, whose copy's source has lib/cS.v's code, takes its copy's decision
        self.control()
        dx, ds = self.pair("d")
        self.copy(self.FIRST, "lib/D.v", dx, "lib/DS.v", ds + code("dt", 1))
        before = self.measured()
        self.put_others()
        rows, _ = self.out()
        self.assert_copied(rows, before, "lib/cX.v", self.FIRST, "lib/C.v", "lib/cS.v")
        self.assertEqual(before["lib/dX.v"][5], "lib/dS.v", "\t".join(before["lib/dX.v"]))
        self.assert_measured(rows, before, "lib/dX.v", "its source's code is not its copy's source's")

    def test_no_decision_when_no_source_with_anthropics_line_is_the_files(self):
        # lib/nT.v carries no licence lines and holds the code of the source of lib/nX.v's copy in FIRST, 15 lines of
        # which lib/nX.v holds among 15 of its own: no licensed file holds lib/nX.v's code, so the rule finds it written
        # here with no best source, and (c) does not hold.  lib/cX.v takes its copy's decision
        self.control()
        t = code("nt", 40)
        nx = interleaved(t[:15], code("nx", 15))
        self.files("n", dict(T=2, X=2), T=[self.from_line(UNIT)] + t, X=[self.from_line(UNIT)] + nx)
        self.copy(self.FIRST, "lib/N.v", nx, "lib/NT.v", t)
        before = self.measured()
        self.assertEqual(before["lib/nX.v"][5:7], ["-", "written here"], "\t".join(before["lib/nX.v"]))
        self.put_others()
        rows, _ = self.out()
        self.assert_copied(rows, before, "lib/cX.v", self.FIRST, "lib/C.v", "lib/cS.v")
        self.assert_measured(rows, before, "lib/nX.v", "its row names no source with Anthropic's copyright line")
        self.assert_measured(rows, before, "lib/nT.v", "it has no copy")

    def test_no_chain_a_copy_decided_otherwise_than_by_score_decides_nothing(self):
        # each lib/<k>X.v has a copy in FIRST whose source has lib/<k>S.v's code, but whose row is not decided by
        # score: made from (copy in ...), a row of R7 itself, so that no decision passes along a chain; made from (named
        # origin), made from (history), a stamped row, written here, and a left bare row that holds `made from (share)`
        # but is not that decision.  Each keeps the rule's row; lib/cX.v takes its copy's decision
        self.control()
        decisions = {"ka": "made from (copy in proofs/copy/fuzz_a-x/lib/KA.v)", "kn": mf.NAMED,
                     "kh": "made from (history)", "ks": "%s (was: made from (block))" % mf.STAMPED,
                     "kw": "written here", "kl": "left bare (overrules made from (share))"}
        for k, decision in decisions.items():
            x, s = self.pair(k)
            self.copy(self.FIRST, "lib/%s.v" % k.upper(), x, "lib/%sS.v" % k.upper(), s, decision)
        before = self.measured()
        self.put_others()
        rows, _ = self.out()
        self.assert_copied(rows, before, "lib/cX.v", self.FIRST, "lib/C.v", "lib/cS.v")
        for k, decision in decisions.items():
            p = "lib/%sX.v" % k
            self.assertEqual(before[p][5], "lib/%sS.v" % k, "\t".join(before[p]))
            self.assert_measured(rows, before, p, "its copy's row is `%s`, no decision by score" % decision)

    def test_no_decision_for_code_of_one_line_that_is_no_from_require_import_or_export_line(self):
        # lib/oX.v holds 15 lines of lib/oS.v among 15 of its own, interleaved, as one line, after its From, Require,
        # Import and Export lines; lib/tX.v holds the same of lib/tS.v as two lines after its From line.  Their tokens
        # are those of the lines one at a time, so the rule finds each borderline against its source, and each has a
        # copy in FIRST whose source has its source's code.  (a) asks for more than one line that is no From, Require,
        # Import or Export line: lib/tX.v takes its copy's decision, and lib/oX.v keeps the rule's row
        imports = ["Require Import Coq.Lists.List.", "Import ListNotations.", "Export Base."]
        os_, ts = code("os", 40), code("ts", 40)
        ox = imports + [" ".join(interleaved(os_[:15], code("ox", 15)))]
        lines = interleaved(ts[:15], code("tx", 15))
        tx = [" ".join(lines[:15]), " ".join(lines[15:])]
        for k, x, s in (("o", ox, os_), ("t", tx, ts)):
            self.pair(k, x, s)
            self.copy(self.FIRST, "lib/%s.v" % k.upper(), x, "lib/%sS.v" % k.upper(), s)
        before = self.measured()
        self.put_others()
        rows, _ = self.out()
        self.assert_copied(rows, before, "lib/tX.v", self.FIRST, "lib/T.v", "lib/tS.v")
        self.assertEqual(before["lib/oX.v"][5], "lib/oS.v", "\t".join(before["lib/oX.v"]))
        self.assert_measured(rows, before, "lib/oX.v", "its code holds one line that is no From, Require, Import or "
                                                       "Export line")

    def test_a_file_left_bare_keeps_its_row(self):
        # lib/lX.v, which left-bare.tsv declares, has a copy in FIRST whose source has lib/lS.v's code: it keeps its
        # row, `left bare`, and --apply writes nothing to it.  lib/cX.v takes its copy's decision
        self.control()
        lx, ls = self.pair("l")
        self.copy(self.FIRST, "lib/L.v", lx, "lib/LS.v", ls)
        self.declared.append(("lib/lX.v", REASON))
        before = self.measured()
        self.assertEqual(before["lib/lX.v"][5:], ["lib/lS.v", mf.LEFT_BARE, REASON], "\t".join(before["lib/lX.v"]))
        self.put_others()
        rows, _ = self.out(apply=True)
        self.assert_copied(rows, before, "lib/cX.v", self.FIRST, "lib/C.v", "lib/cS.v")
        self.assert_measured(rows, before, "lib/lX.v", "left-bare.tsv declares it")
        self.assertEqual(self.read("lib/lX.v"), self.text([self.from_line(UNIT)], lx))

    def test_of_several_copies_the_first_by_unit_then_by_path(self):
        # lib/fX.v has four copies: in FIRST, lib/Z.v (the first row of its record), lib/M.v, and lib/B.v, whose
        # source's code is not lib/fS.v's; and in SECOND, lib/A.v.  The row names the first that qualifies by its
        # unit's <project>/<harness> in sorted order, then by path: FIRST's lib/M.v.  SECOND's copy/fuzz_a-x sorts
        # after FIRST's copy/fuzz_a, though its record's path sorts first (`-` before `/`), and lib/A.v before lib/M.v
        fx, fs = self.pair("f")
        self.copy(self.FIRST, "lib/Z.v", fx, "lib/FS.v", fs, "made from (block)")
        self.copy(self.FIRST, "lib/M.v", fx, "lib/FS.v", fs, "made from (run of 12)")
        self.copy(self.FIRST, "lib/B.v", fx, "lib/FT.v", fs + code("ft", 1), "made from (share)")
        self.copy(self.SECOND, "lib/A.v", fx, "lib/FS.v", fs, "made from (share)")
        before = self.measured()
        self.put_others()
        rows, _ = self.out()
        self.assert_copied(rows, before, "lib/fX.v", self.FIRST, "lib/M.v", "lib/fS.v")

    def test_two_files_with_one_copy_are_decided_in_one_step_each_against_its_own_source(self):
        # lib/sX.v and lib/sY.v hold the same code, 15 lines of lib/sS.v among 15 of their own, and have one copy in
        # FIRST, whose source has lib/sS.v's code: the rule finds each borderline against lib/sS.v.  Decided one at a
        # time, the second would be scored against the first once it joined, which holds all of its code, and be made
        # from it by the rule; decided at once, against the same licensed files, each is made from lib/sS.v by the copy
        s = code("ss", 40)
        x = interleaved(s[:15], code("sx", 15))
        self.files("s", dict(S=1, X=2, Y=2), S=ANTHROPIC + [self.from_line(UNIT)] + s, X=[self.from_line(UNIT)] + x,
                   Y=[self.from_line(UNIT)] + x)
        self.copy(self.FIRST, "lib/S.v", x, "lib/SS.v", s, "made from (block)")
        before = self.measured()
        self.put_others()
        rows, _ = self.out()
        for p in ("lib/sX.v", "lib/sY.v"):
            self.assert_copied(rows, before, p, self.FIRST, "lib/S.v", "lib/sS.v")

    def test_a_file_a_copy_decides_joins_the_licensed_files_and_is_a_source_in_the_next_round(self):
        # lib/gX.v holds 15 lines of lib/gS.v, one at a time, among 15 of its own, then a block of 40 of its own: the
        # rule finds it written here or borderline against lib/gS.v, and its copy in FIRST decides it.  lib/gY.v holds
        # that block of 40, which no file with Anthropic's lines holds: written here with no source while lib/gX.v is
        # not licensed.  A file a copy decides joins the licensed files, as a file the rule decides does, so in the
        # next round of the loop the rule finds lib/gY.v made from lib/gX.v, and --apply writes into it the licence
        # lines lib/gX.v gives as it is written, its made from line among them.  A run that decided lib/gX.v by its
        # copy and left it out of the licensed files would leave lib/gY.v written here
        gs, block = code("gs", 40), code("gz", 40)
        gx = interleaved(gs[:15], code("gx", 15)) + block
        self.pair("g", gx, gs)
        self.files("g", dict(Y=3), Y=[self.from_line(UNIT)] + block)
        self.copy(self.FIRST, "lib/G.v", gx, "lib/GS.v", gs)
        before = self.measured()
        self.assertEqual(before["lib/gY.v"][5:7], ["-", "written here"], "\t".join(before["lib/gY.v"]))
        self.put_others()
        rows, _ = self.out(apply=True)
        self.assert_copied(rows, before, "lib/gX.v", self.FIRST, "lib/G.v", "lib/gS.v")
        self.assertEqual(rows["lib/gY.v"][5:7], ["lib/gX.v", "made from (block)"],
                         "lib/gY.v holds a block of lib/gX.v, which its copy licensed: %s"
                         % "\t".join(rows["lib/gY.v"]))
        self.assertTrue(self.read("lib/gY.v").startswith("\n".join(ANTHROPIC + [rows["lib/gX.v"][7]]) + "\n"),
                        self.read("lib/gY.v"))

    def test_condition_c_holds_for_a_best_source_that_the_run_licensed(self):
        # lib/hM.v, with no licence lines, holds 40 lines of lib/hS.v, which has Anthropic's lines, and 40 of its own:
        # the rule finds it made from lib/hS.v (a block), and it joins the licensed files.  lib/hX.v holds 15 of
        # lib/hM.v's own lines, one at a time, among 15 of its own: borderline against lib/hM.v, which carried no
        # Anthropic line before the run.  Its copy in FIRST has a source with lib/hM.v's code.  (c) holds for a best
        # source that the run licensed, whose text as written carries Anthropic's line, as for one that carried it
        # before the run: lib/hX.v is made from lib/hM.v by its copy.  A test of (c) against the files with Anthropic's
        # line before the run alone would leave lib/hX.v borderline
        hs, hm = code("hs", 40), code("hm", 40)
        hx = interleaved(hm[:15], code("hx", 15))
        self.files("h", dict(S=1, M=2, X=3), S=ANTHROPIC + [self.from_line(UNIT)] + hs,
                   M=[self.from_line(UNIT)] + hs + hm, X=[self.from_line(UNIT)] + hx)
        self.copy(self.FIRST, "lib/H.v", hx, "lib/HM.v", hs + hm)
        before = self.measured()
        self.assertEqual(before["lib/hM.v"][5:7], ["lib/hS.v", "made from (block)"], "\t".join(before["lib/hM.v"]))
        self.put_others()
        rows, _ = self.out()
        self.assert_copied(rows, before, "lib/hX.v", self.FIRST, "lib/H.v", "lib/hM.v")

    def test_stale_rows_of_another_units_record_are_no_copy(self):
        # beside lib/cX.v and its copy, FIRST's record holds three rows decided by score that a run reads as stale, each
        # for a file of the unit borderline against its source: lib/mX.v's names a copy that is not there (its source
        # is); lib/qX.v's names a source that is not there (its copy is); and lib/eX.v's names a path with a `..` part,
        # ../outside/E.v, at which FIRST holds lib/eX.v's code outside its proofs/ (its source is there).  None of them
        # is a copy, and none refuses the run: it exits 0, none of the three files is decided by a copy, and lib/cX.v
        # is.  A run that read the `..` path would make lib/eX.v from lib/eS.v by a copy outside FIRST's proofs/, and
        # one that refused a copy or a source that is not there would exit 4
        self.control()
        mx, ms = self.pair("m")
        qx, qs = self.pair("q")
        ex, es = self.pair("e")
        self.other_files += [(self.FIRST, rel, ANTHROPIC + [self.from_line(self.FIRST)] + lines)
                             for rel, lines in (("lib/MS.v", ms), ("lib/Q.v", qx), ("lib/ES.v", es))]
        self.other_rows[self.FIRST] += [("lib/M.v", "lib/MS.v", "made from (share)"),
                                        ("lib/Q.v", "lib/QS.v", "made from (block)"),
                                        ("../outside/E.v", "lib/ES.v", "made from (run of 12)")]
        before = self.measured()
        self.put_others()
        self.put("projects/copy/fuzz_a/outside/E.v", "\n".join(ANTHROPIC + [self.from_line(self.FIRST)] + ex) + "\n")
        rows, _ = self.out()
        self.assert_copied(rows, before, "lib/cX.v", self.FIRST, "lib/C.v", "lib/cS.v")
        for k, why in (("m", "its copy is not there"), ("q", "its copy's source is not there"),
                       ("e", "its copy's path has a `..` part, and names no file under FIRST's proofs/")):
            p = "lib/%sX.v" % k
            self.assertEqual(before[p][5], "lib/%sS.v" % k, "\t".join(before[p]))
            self.assert_measured(rows, before, p, why)

    def test_a_copy_that_is_not_utf8_is_refused_with_exit_4_before_any_write(self):
        # FIRST's lib/C.v, the copy that a row decided by score names, holds a byte that is not UTF-8: a run cannot read
        # it, and refuses with exit 4, naming it, before it writes OUT or any file (the module docstring, "Copies in
        # other units" and "Exit codes"), as read_inputs refuses every input it cannot read.  A run that left the copy
        # to be read by Unit alone would stop there on an uncaught exception, a defect (exit 5)
        self.control()
        self.measured()
        self.put_others()
        copy = "projects/copy/fuzz_a/proofs/lib/C.v"
        with open(os.path.join(self.top, copy), "ab") as f:
            f.write(b"(* \xff *)\n")
        before = self.snapshot()
        rc, out = self.run_plain("--apply")
        self.assertEqual(rc, 4, "%s is there and is not UTF-8:\n%s" % (copy, out))
        self.assertIn("%s cannot be read: 'utf-8' codec can't decode byte 0xff in position " % copy, out)
        self.assertEqual(self.snapshot(), before, "a refused run writes neither OUT nor a .v file")

    def test_a_folder_that_cannot_be_listed_or_searched_on_the_way_to_a_record_is_refused_with_exit_4(self):
        # a folder projects/<p>/ of mode 000 beside the units: a run cannot list it, so it cannot tell whether a record
        # is in it, and refuses with exit 4, naming it, before it writes anything; and a folder of mode 000 on the way
        # from FIRST's projects/<p>/<h>/ to its record, which the run cannot search: it refuses with exit 4, naming the
        # record.  glob passes over both, and the run then exits 0.  Root lists and searches a folder of mode 000, so
        # the case needs another user
        if os.geteuid() == 0:
            self.skipTest("root lists and searches a folder of mode 000")
        self.control()
        self.measured()
        self.put_others()
        os.makedirs(os.path.join(self.top, "projects", "locked", "fuzz_locked", "proofs"))
        record = "projects/copy/fuzz_a/proofs/provenance/evidence/licence/made-from.tsv"
        for folder, named in (("projects/locked", "projects/locked"),
                              ("projects/copy/fuzz_a/proofs/provenance/evidence", record)):
            with self.subTest(folder=folder):
                path = os.path.join(self.top, folder)
                os.chmod(path, 0)
                try:
                    before = self.snapshot()
                    rc, out = self.run_plain("--apply")
                    self.assertEqual(rc, 4, "%s cannot be listed or searched:\n%s" % (folder, out))
                    self.assertIn("%s cannot be read" % named, out)
                    self.assertEqual(self.snapshot(), before, "a refused run writes neither OUT nor a .v file")
                finally:
                    os.chmod(path, 0o755)

    def test_a_unit_that_a_symbolic_link_reaches_is_no_other_unit(self):
        # projects/zz/self is a symbolic link to the unit's own folder.  R7 takes the decision of a copy in ANOTHER unit;
        # a run that follows the link reads the unit's own record as another unit's, and its own lib/fG.v, which holds
        # lib/fX.v's code (first added after lib/fX.v, so the rule cannot make lib/fX.v from it), as a copy.  The run
        # either refuses the link with exit 4, as it refuses a link at a named path of another fuzz target (far_file),
        # or leaves lib/fX.v as the rule finds it
        fx, fs = self.pair("f")
        self.files("f", dict(G=3), G=ANTHROPIC + [self.from_line(UNIT)] + fx)
        before = self.measured()
        self.put(self.layout.record, mf.HEADER + "\nlib/fG.v\t60\t60\t31\t1.000\tlib/fS.v\tmade from (share)\t\n")
        os.makedirs(os.path.join(self.top, "projects", "zz"))
        os.symlink(os.path.join(os.pardir, "demo", "fuzz_demo"), os.path.join(self.top, "projects", "zz", "self"))
        rc, out = self.run_plain()
        if rc != 4:
            self.assertEqual(rc, 0, out)
            rows = {r[0]: r for r in self.rows(os.path.join(self.top, "out.tsv"))}
            self.assert_measured(rows, before, "lib/fX.v", "its one copy is its own unit's file, reached by a link")

    def test_a_folder_name_under_projects_that_is_not_utf8_is_no_defect(self):
        # FIRST's project folder is renamed to a name that is not UTF-8.  Exit 5 is a defect of this generator, which no
        # input reaches (the module docstring, "Exit codes"): a run reads such a unit as no unit or refuses it with exit
        # 4, and never stops on an uncaught exception
        self.control()
        self.measured()
        self.put_others()
        top = os.fsencode(self.top)
        os.rename(os.path.join(top, b"projects", b"copy"), os.path.join(top, b"projects", b"c\xffpy"))
        rc, out = self.run_plain()
        self.assertIn(rc, (0, 4), out)

    def test_a_folder_name_with_a_newline_leaves_a_record_that_check_passes(self):
        # the other unit's project folder holds a newline.  A run that names it in a decision writes a row that splits
        # in two; --check right after --record --apply then differs (exit 1).  The run refuses such a unit (exit 4), or
        # its record passes --check right after --record --apply, as every record does
        unit = ("we\nird", "fuzz_w")
        self.MODULE_PATHS = dict(self.MODULE_PATHS)
        self.MODULE_PATHS[unit] = "we.ird"
        self.other_rows[unit] = []
        x, s = self.pair("c")
        self.copy(unit, "lib/C.v", x, "lib/CS.v", s)
        self.measured()
        self.put_others()
        self.put(self.layout.record, mf.HEADER + "\n")
        rc, out = self.refresh("--apply")
        if rc != 4:
            self.assertEqual(rc, 0, out)
            rc, out = self.check()
            self.assertEqual(rc, 0, out)

    def test_a_row_whose_path_no_file_system_can_hold_is_no_copy(self):
        # beside lib/cX.v and its copy, FIRST's record holds a stale row decided by score whose path has a part of 300
        # bytes, more than a file system lets a name be.  No file can be there, so it is no copy (copies: a path that
        # names no file under that unit's proofs/ is no copy, the record is stale, which refuses nothing of this run),
        # as far_path reads such a path of another fuzz target: the run exits 0 and lib/cX.v takes its copy's decision
        self.control()
        self.other_rows[self.FIRST].append(("lib/%s.v" % ("L" * 300), "lib/CS.v", "made from (share)"))
        before = self.measured()
        self.put_others()
        rows, _ = self.out()
        self.assert_copied(rows, before, "lib/cX.v", self.FIRST, "lib/C.v", "lib/cS.v")

    def test_a_file_under_another_units_provenance_is_no_copy_and_no_copys_source(self):
        # beside lib/cX.v and its copy, FIRST's record holds two rows decided by score that name a file under FIRST's
        # proofs/provenance/, which the generator's own files leave out (unit_texts): lib/pX.v's copy is provenance/P.v,
        # with lib/pX.v's code, and its source lib/PS.v has lib/pS.v's code; lib/rX.v's copy lib/R.v has lib/rX.v's
        # code, and its source is provenance/RS.v, with lib/rS.v's code.  A row that names such a file is skipped
        # before any read: neither is a copy, each file keeps the rule's row, and lib/cX.v takes its copy's decision.  A
        # run that read such rows would make lib/pX.v and lib/rX.v from their own sources by those copies
        self.control()
        px, ps = self.pair("p")
        rx, rs = self.pair("r")
        self.copy(self.FIRST, "provenance/P.v", px, "lib/PS.v", ps)
        self.copy(self.FIRST, "lib/R.v", rx, "provenance/RS.v", rs)
        before = self.measured()
        self.put_others()
        rows, _ = self.out()
        self.assert_copied(rows, before, "lib/cX.v", self.FIRST, "lib/C.v", "lib/cS.v")
        for k, why in (("p", "its copy is under FIRST's provenance/"),
                       ("r", "its copy's source is under FIRST's provenance/")):
            p = "lib/%sX.v" % k
            self.assertEqual(before[p][5], "lib/%sS.v" % k, "\t".join(before[p]))
            self.assert_measured(rows, before, p, why)

    def test_a_record_or_a_row_reached_through_a_symbolic_link_below_a_unit_folder_is_no_copy(self):
        # beside lib/cX.v and its copy, four rows decided by score reach their files through a symbolic link below a
        # unit's folder projects/<p>/<h>, each to files with the right code: FIRST's proofs/linked is a link to the
        # unit's own proofs/lib, and its row names linked/fG.v and linked/fS.v, the unit's own lib/fG.v (lib/fX.v's
        # code, first added after lib/fX.v, so the rule cannot make lib/fX.v from it) and lib/fS.v; FIRST's lib/K.v is
        # a link to the unit's own lib/kG.v (lib/kX.v's code), its source lib/KS.v a file of FIRST with lib/kS.v's code;
        # FIRST's lib/N.v is a file of FIRST with lib/nX.v's code, and only its source lib/NS.v is a link, to the unit's
        # own lib/nS.v; and SECOND's made-from.tsv is a link to a file elsewhere in SECOND's folder whose row names
        # SECOND's lib/M.v and lib/MS.v, files of SECOND with the code of lib/mX.v and lib/mS.v.  A link can lead to
        # this unit's own files or out of the checkout: such a record is no record of another unit and such a row is no
        # copy, and neither refuses the run.  It exits 0, the four files keep the rule's rows, and lib/cX.v takes its
        # copy's decision.  A run that followed the links would make each of the four from its own source by those
        # copies
        self.control()
        made = {k: self.pair(k) for k in ("f", "k", "n", "m")}   # {k: (lib/<k>X.v's code, lib/<k>S.v's code)}
        for k in ("f", "k"):
            self.files(k, dict(G=3), G=ANTHROPIC + [self.from_line(UNIT)] + made[k][0])
        self.other_files += [(self.FIRST, rel, ANTHROPIC + [self.from_line(self.FIRST)] + lines)
                             for rel, lines in (("lib/KS.v", made["k"][1]), ("lib/N.v", made["n"][0]))]
        self.other_rows[self.FIRST] += [("linked/fG.v", "linked/fS.v", "made from (share)"),
                                        ("lib/K.v", "lib/KS.v", "made from (block)"),
                                        ("lib/N.v", "lib/NS.v", "made from (share)")]
        self.copy(self.SECOND, "lib/M.v", made["m"][0], "lib/MS.v", made["m"][1])
        before = self.measured()
        self.put_others()
        first, second = (os.path.join(self.top, "projects", *unit) for unit in (self.FIRST, self.SECOND))
        own = os.path.join(self.top, self.root, "lib")
        os.symlink(own, os.path.join(first, "proofs", "linked"))
        os.symlink(os.path.join(own, "kG.v"), os.path.join(first, "proofs", "lib", "K.v"))
        os.symlink(os.path.join(own, "nS.v"), os.path.join(first, "proofs", "lib", "NS.v"))
        record = os.path.join(second, "proofs", "provenance", "evidence", "licence", "made-from.tsv")
        os.rename(record, os.path.join(second, "record.tsv"))
        os.symlink(os.path.join(second, "record.tsv"), record)
        rows, _ = self.out()
        self.assert_copied(rows, before, "lib/cX.v", self.FIRST, "lib/C.v", "lib/cS.v")
        for k, why in (("f", "its copy and its source are reached through FIRST's proofs/linked, a symbolic link"),
                       ("k", "its copy, FIRST's lib/K.v, is a symbolic link"),
                       ("n", "its copy's source, FIRST's lib/NS.v, is a symbolic link"),
                       ("m", "SECOND's made-from.tsv, which names its copy, is a symbolic link")):
            p = "lib/%sX.v" % k
            self.assertEqual(before[p][5], "lib/%sS.v" % k, "\t".join(before[p]))
            self.assert_measured(rows, before, p, why)

    def test_a_row_whose_path_is_too_long_for_the_system_is_no_copy_whatever_its_folders_hold(self):
        # beside lib/cX.v and its copy, FIRST's record holds a stale row decided by score whose path's parts are each
        # under 255 bytes, folders of 200 bytes and a name of 240, and whose whole path in the checkout holds 4096 bytes
        # or more, Linux's PATH_MAX, so that no file there can be tested or read by it (too_long).  Each of its folders
        # is there: os.lstat of the path would give ENAMETOOLONG, an error of the system.  It is no copy, read from its
        # length before any system call, as a path of another fuzz target is (far_file), and it refuses nothing: the run
        # exits 0 and lib/cX.v takes its copy's decision
        proofs = os.path.join(self.top, "projects", *self.FIRST, "proofs")

        def whole(rel):
            """The bytes of the path of rel of FIRST's proofs/ from the root of the file system."""
            return len(os.fsencode(os.path.join(proofs, rel)))

        folder = "lib"
        while whole(folder + "/" + "d" * 200 + "/Unrelated.v") < 4096:
            folder += "/" + "d" * 200
        named = folder + "/" + "N" * 238 + ".v"
        self.assertTrue(all(len(x) < 255 for x in named.split("/")) and whole(named) >= 4096, whole(named))
        self.control()
        self.other_rows[self.FIRST].append((named, "lib/CS.v", "made from (share)"))
        before = self.measured()
        self.put_others()
        os.makedirs(os.path.join(proofs, folder))
        rows, _ = self.out()
        self.assert_copied(rows, before, "lib/cX.v", self.FIRST, "lib/C.v", "lib/cS.v")

    def test_a_copy_decides_only_at_the_rules_fixpoint(self):
        # R7 is decided after the run's decisions by score settle (spec v30 R7), at the rule's fixpoint.  lib/kY.v holds
        # the 40 lines of lib/kZ.v, which has Anthropic's lines, and a block of 40 lines of its own; lib/kX.v holds 15
        # lines of lib/kS.v, which has Anthropic's lines, one at a time among 15 of its own, then that block of
        # lib/kY.v's.  While lib/kY.v is not licensed the rule finds lib/kX.v written here or borderline against
        # lib/kS.v, and lib/kX.v's copy in FIRST has a source with lib/kS.v's code, so a copy step taken then would
        # decide it.  The rule first makes lib/kY.v from lib/kZ.v, then lib/kX.v from lib/kY.v, each a block, so
        # lib/kX.v is decided before the fixpoint and no copy decides it: its row is the rule's, as with no other unit.
        # A run that took copies before the rule's pick would make lib/kX.v from lib/kS.v by its copy.  lib/cX.v takes
        # its copy's decision
        self.control()
        ks, kz, ky = code("ks", 40), code("kz", 40), code("ky", 40)
        kx = interleaved(ks[:15], code("kx", 15)) + ky
        head = [self.from_line(UNIT)]
        self.files("k", dict(S=1, Z=1, Y=2, X=3), S=ANTHROPIC + head + ks, Z=ANTHROPIC + head + kz, Y=head + kz + ky,
                   X=head + kx)
        self.copy(self.FIRST, "lib/K.v", kx, "lib/KS.v", ks)
        before = self.measured()
        self.assertEqual(before["lib/kY.v"][5:7], ["lib/kZ.v", "made from (block)"], "\t".join(before["lib/kY.v"]))
        self.assertEqual(before["lib/kX.v"][5:7], ["lib/kY.v", "made from (block)"], "\t".join(before["lib/kX.v"]))
        self.put_others()
        rows, _ = self.out()
        self.assert_copied(rows, before, "lib/cX.v", self.FIRST, "lib/C.v", "lib/cS.v")
        self.assert_measured(rows, before, "lib/kX.v", "the rule makes it from lib/kY.v before the rule's fixpoint")

    def test_of_two_copies_the_first_by_the_string_project_harness_not_by_the_pair(self):
        # lib/oX.v has two qualifying copies, each lib/O.v with a source of lib/oS.v's code: one in FIRST, copy/fuzz_a,
        # and one in copy-x/fuzz_a.  As strings, copy-x/fuzz_a sorts before copy/fuzz_a (`-` before `/`); as pairs
        # (project, harness), copy/fuzz_a before copy-x/fuzz_a.  The row names the first in the order of the string
        # <project>/<harness> (spec v30 R7): copy-x/fuzz_a's
        hyphen = ("copy-x", "fuzz_a")
        self.other_unit(hyphen, "copyx.fuzz_a")
        ox, so = self.pair("o")
        for unit in (self.FIRST, hyphen):
            self.copy(unit, "lib/O.v", ox, "lib/OS.v", so)
        self.assertLess("%s/%s" % hyphen, "%s/%s" % self.FIRST, "the fixture: the string order")
        self.assertLess(self.FIRST, hyphen, "the fixture: the pair order, which differs")
        before = self.measured()
        self.put_others()
        rows, _ = self.out()
        self.assert_copied(rows, before, "lib/oX.v", hyphen, "lib/O.v", "lib/oS.v")

    def test_a_run_on_dot_in_a_deep_checkout_measures_a_record_from_the_root_as_check_does(self):
        # the checkout is copied to a folder 3550 bytes below the root of the file system (no symbolic link), and a
        # unit beside the unit has folders of 250 bytes: its made-from.tsv is some 560 bytes from the top of the
        # checkout and 4110 from the root.  A run from the top with no --top, on ".", resolves it with
        # os.path.realpath, as --check resolves the checkout of the unit file: both measure that record from the root
        # (too_long), read it as too long, and read no unit there, so lib/cX.v keeps the rule's row.  `--record` from
        # the top, without --apply, writes that row, and --check passes.  A run that measured the record from "."
        # would read that unit and give lib/cX.v its copy's decision, which --record without --apply refuses (exit 1)
        unit = ("p" * 250, "h" * 250)
        self.other_unit(unit, "p.h")
        x, s = self.pair("c")
        self.copy(unit, "lib/C.v", x, "lib/CS.v", s)
        before = self.measured()
        self.put_others()
        self.put(self.layout.record, mf.HEADER + "\n")
        deep, unit_file = self.deep_checkout()
        record = "projects/%s/%s/proofs/provenance/evidence/licence/made-from.tsv" % unit
        self.assertGreaterEqual(len(os.fsencode(os.path.join(deep, record))), 4096, "the fixture: long from the root")
        rc, out = self.cli(self.layout.record, "--record", "--history", self.layout.history, script=unit_file, cwd=deep)
        self.assertEqual(rc, 0, out)
        rows = {r[0]: r for r in self.rows(os.path.join(deep, self.layout.record))}
        self.assert_measured(rows, before, "lib/cX.v", "the unit beside it is too long from the root")
        rc, out = self.cli("--check", script=unit_file)   # no --top: the checkout the unit file is in, absolute
        self.assertEqual(rc, 0, out)

    def test_a_record_too_long_from_the_root_is_read_alike_by_a_run_from_the_top_and_by_check(self):
        # the checkout is 3550 bytes below the root of the file system, and a unit beside the unit has folders of 250
        # bytes: its made-from.tsv is some 560 bytes from the top of the checkout and 4110 from the root, and its copy
        # lib/C.v 4076 from the root, under PATH_MAX.  too_long measures a path from the top that command_line resolves
        # once with os.path.realpath, for a run on '.' and for --check alike.  After `--record --apply` from the top of
        # the checkout (--top is then '.'), --check reads that record as the refresh did: either the refresh refuses it
        # as --check does (4), or --check passes
        unit = ("p" * 250, "h" * 250)
        self.MODULE_PATHS = dict(self.MODULE_PATHS)
        self.MODULE_PATHS[unit] = "p.h"
        self.other_rows[unit] = []
        x, s = self.pair("c")
        self.copy(unit, "lib/C.v", x, "lib/CS.v", s)
        self.measured()
        self.put_others()
        self.put(self.layout.record, mf.HEADER + "\n")
        deep = self.top
        while len(os.fsencode(deep)) + 201 < 3550:
            deep = os.path.join(deep, "d" * 200)
        deep = os.path.join(deep, "e" * (3550 - len(os.fsencode(deep)) - 1))
        os.makedirs(os.path.dirname(deep))
        here = os.getcwd()
        os.chdir(os.path.dirname(deep))   # a path of 4096 bytes or more from the root cannot be given to the system
        try:
            shutil.copytree(self.top, os.path.basename(deep),
                            ignore=lambda d, names: ["d" * 200] if d == self.top else [])
        finally:
            os.chdir(here)
        unit_file = os.path.join(deep, os.path.relpath(self.unit_file, self.top))
        rc, out = self.cli(self.layout.record, "--record", "--apply", "--history", self.layout.history,
                           script=unit_file, cwd=deep)
        if rc != 4:
            self.assertEqual(rc, 0, out)
            rc, out = self.cli("--check", script=unit_file)   # no --top: the checkout the unit file is in, absolute
            self.assertEqual(rc, 0, out)

    def test_a_checkout_reached_through_a_symbolic_link_is_read_alike_by_a_run_from_its_top_and_by_check(self):
        # the checkout is copied to a folder 3550 bytes below the root of the file system and reached through a short
        # symbolic link, s.  A unit beside the unit has folders of 250 bytes: its made-from.tsv is 4110 bytes from the
        # root through that folder, and some 680 through s.  A run from the top through s (cwd s, --top '.') and
        # --check of s/.../made_from.py measure that path from one string: too_long measures it from the top that
        # command_line resolves once with os.path.realpath, the folder s leads to, for both.  So --check passes right
        # after `--record --apply`
        unit = ("p" * 250, "h" * 250)
        self.MODULE_PATHS = dict(self.MODULE_PATHS)
        self.MODULE_PATHS[unit] = "p.h"
        self.other_rows[unit] = []
        x, s = self.pair("c")
        self.copy(unit, "lib/C.v", x, "lib/CS.v", s)
        self.measured()
        self.put_others()
        self.put(self.layout.record, mf.HEADER + "\n")
        deep = self.top
        while len(os.fsencode(deep)) + 201 < 3550:
            deep = os.path.join(deep, "d" * 200)
        deep = os.path.join(deep, "e" * (3550 - len(os.fsencode(deep)) - 1))
        os.makedirs(os.path.dirname(deep))
        here = os.getcwd()
        os.chdir(os.path.dirname(deep))   # a path of 4096 bytes or more from the root cannot be given to the system
        try:
            shutil.copytree(self.top, os.path.basename(deep),
                            ignore=lambda d, names: ["d" * 200] if d == self.top else [])
        finally:
            os.chdir(here)
        short = os.path.join(self.top, "s")
        os.symlink(deep, short)
        unit_file = os.path.join(short, os.path.relpath(self.unit_file, self.top))
        rc, out = self.cli(self.layout.record, "--record", "--apply", "--history", self.layout.history,
                           script=unit_file, cwd=short)
        self.assertEqual(rc, 0, out)
        rc, out = self.cli("--check", script=unit_file)   # no --top: the checkout the unit file is in, through s
        self.assertEqual(rc, 0, out)


class Matches(Fixture):
    def test_record_made_before_apply_matches(self):
        # the rows of `made from` and of the tag becoming MIT cannot come again after --apply: they are not compared
        rc, out = self.check()
        self.assertEqual(rc, 0, out)
        self.assertIn("its 2 rows that a run gives again are the run's rows (its other 2 rows", out)

    def test_nothing_written(self):
        before = self.snapshot()
        self.assertEqual(self.check()[0], 0)
        self.assertEqual(before, self.snapshot())


class MatchesWithoutHistory(Matches):
    """The shape of curl/fuzz_bufq's unit file: HISTORY = None, so --check runs with no --history."""
    history = None


class BuildRecordCounts(Fixture):
    """--check holds the counts of Rocq files that the unit's build record states (build_record_counts) to the tree: a
    file of a program's instruction words added, and the record left as it was, fails the check (exit 1), naming each
    count, though the made-from record itself still matches."""

    PROGRAM = ("(* This file states or restates instruction words of the task's compiled program for use in the proofs "
               "- see NOTICE. *)")

    def record_says(self, anth, files, program):
        """The unit's build record, both files, stating ANTH of FILES Rocq files and PROGRAM files of instruction words,
        each sentence wrapped where a YAML block would wrap it."""
        said = (f"origin: written here. {anth} of its {files} Rocq files carry\n    Anthropic's licence header.\n"
                f"licence: Apache-2.0 OR MIT for the {anth} files that carry Anthropic's licence header; MIT for the "
                f"other\n    files, except the {program} proof files whose first line says that they state or restate "
                "instruction\n    words of the task's compiled program\n")
        self.put(self.root + "/provenance/PROVENANCE.yaml", "proofs:\n  " + said)
        self.put(self.root + "/provenance/PROVENANCE.md", said.replace("\n    ", " "))

    def test_a_record_whose_counts_are_the_tree_s_matches(self):
        self.record_says(2, 5, 0)
        rc, out = self.check()
        self.assertEqual(rc, 0, out)

    def test_one_more_file_of_instruction_words_and_the_build_record_unchanged_fails(self):
        self.record_says(2, 5, 0)
        self.write("lib/A_code.v", [self.PROGRAM] + code("listing", 4))
        rc, out = self.check()
        self.assertEqual(rc, 7, out)
        for rel, first, last in (("PROVENANCE.yaml", 2, 5), ("PROVENANCE.md", 1, 2)):   # where each sentence starts
            self.assertIn(f"provenance/{rel}:{first}: '2 of its 5 Rocq files', the tree holds 2 of 6", out)
            self.assertIn(f"provenance/{rel}:{last}: 'except the 0 proof files whose first line says that they state "
                          "or restate instruction words', the tree holds 1", out)
        self.assertNotIn("the rows that differ", out)   # no run: the made-from record is not what differs
        self.record_says(2, 6, 1)
        rc, out = self.check()
        self.assertEqual(rc, 0, out)

    def test_a_count_of_files_with_anthropic_s_lines_that_is_not_the_tree_s_fails(self):
        self.record_says(3, 5, 0)
        rc, out = self.check()
        self.assertEqual(rc, 7, out)
        self.assertIn("provenance/PROVENANCE.yaml:4: 'for the 3 files that carry Anthropic's licence header', the tree "
                      "holds 2", out)

    def test_a_build_record_that_cannot_be_read_is_no_stale_count(self):
        self.put(self.root + "/provenance/PROVENANCE.md", "")
        with open(os.path.join(self.top, self.root, "provenance", "PROVENANCE.md"), "wb") as f:
            f.write(b"\xff 2 of its 5 Rocq files")   # not UTF-8: the check reads no count from it
        rc, out = self.check()
        self.assertEqual(rc, 1, out)
        self.assertIn("provenance/PROVENANCE.md cannot be read: ", out)
        self.assertNotIn("does not hold", out)

    def test_a_record_that_states_no_count_is_not_read(self):
        self.put(self.root + "/provenance/PROVENANCE.yaml", "proofs:\n  origin: written here.\n")
        self.write("lib/A_code.v", [self.PROGRAM] + code("listing", 4))
        rc, out = self.check()
        self.assertEqual(rc, 0, out)


class Differs(Fixture):
    def test_file_added_after_the_record(self):
        # the defect cURL found: proof files added, the record not made again.  The run's row is `written here`, for
        # a path the record holds no row for: drift
        self.write("own_new/Proof.v", code("fresh", 3))
        self.assert_check(3, ["+ own_new/Proof.v\t0\t0\t3\t0.000\t-\twritten here\t"])

    def test_correct_row_appended_by_hand(self):
        # the defect fuzz_fnmatch's record had: a proof file added and its row typed in by hand at the end of the
        # record.  The row is the one the generator gives, but it puts it first, among the files sorted by path: the
        # row shows under both signs, and it is one a run gives again, so it is drift
        self.write("asan_new/Proof.v", code("fresh", 3))
        row = "asan_new/Proof.v\t0\t0\t3\t0.000\t-\twritten here\t"
        self.edit_record(lambda rows: rows + [row])
        self.assert_check(3, ["+ " + row, "- " + row])

    def test_row_at_another_place(self):
        mine = self.row("lib/Mine.v")
        self.edit_record(lambda rows: [r for r in rows if r != mine] + [mine])
        self.assert_check(3, ["+ " + mine, "- " + mine])

    def test_row_removed(self):
        mine = self.row("lib/Mine.v")
        self.edit_record(lambda rows: [r for r in rows if r != mine])
        self.assert_check(3, ["+ " + mine])

    def test_row_edited(self):
        own = self.row("lib/Own.v")
        edited = own.replace("\t10\t", "\t11\t", 1)
        self.assertNotEqual(edited, own)
        self.edit_record(lambda rows: [edited if r == own else r for r in rows])
        self.assert_check(3, ["- " + edited, "+ " + own])

    def test_row_for_a_file_that_is_not_there(self):
        gone = "lib/Gone.v\t0\t0\t4\t0.000\t-\twritten here\t"
        self.edit_record(lambda rows: rows + [gone])
        self.assert_check(3, ["- " + gone])

    def test_applied_file_no_longer_applied(self):
        """A file that took Anthropic's lines loses them: a run decides it again, and the output names what the
        reader must weigh before --apply, since the file is only one of the three things that can be wrong.  Exit 1,
        not drift: the run's row is `made from`, a row no run gives again, for a file the record holds as such."""
        copy = self.row("lib/Copy.v")   # the run gives the row that the record holds for the file, byte for byte
        self.write("lib/Copy.v", code("src", 40))
        out = self.assert_check(1, ["+ " + copy])
        self.assertIn("the `+` rows of lib/Copy.v are decisions --apply carries out, and those files do not carry "
                      "what the decision gives them", out)
        for cause in ("never got it (added or newly decided since the record)", "it lost it",
                      "the decision is wrong about the file"):
            self.assertIn(cause, out)

    def test_duplicate_path_check(self):
        """A record holding two rows for one file read as a match, because the run's row was among the rows
        compared and the other was not.  A record says one thing about each file.  The refusal is exit 1, never
        drift: it comes before the rows are compared."""
        own = self.row("lib/Own.v")
        self.edit_record(lambda rows: rows + [own.replace("\twritten here\t", "\tmade from (block)\t")])
        rc, out = self.check()
        self.assertEqual(rc, 1, out)
        self.assertIn("names lib/Own.v twice: a record says one thing about each file of the unit", out)
        self.assertNotIn(DRIFT_SAYS, out)


REASON = "ours: written for this unit"   # the reason of a row of left-bare.tsv


def interleaved(*parts):
    """The lines of parts taken in turn, one of each: two files that share one of these parts share no two
    consecutive lines, and each line they share is shorter than W + K - 1 tokens, so the fingerprints they share make
    no long run."""
    return [x for group in zip(*parts) for x in group]


class Drift(Fixture):
    """Each kind of row that can differ, on each side, by itself: exit 3 when the record names no path twice, every row
    that differs is one a run gives again (`written here`, `borderline: written here`, `left bare`, `left bare
    (overrules ...)`) and no such row names a path that the record holds in a row of another kind; exit 1 otherwise.

    What no case here can show, and why:
    - a `-` row of `made from ...`, of `... (Apache-2.0 OR MIT tag becomes MIT)`, of `Anthropic-licensed: tag
      Apache-2.0 becomes Apache-2.0 OR MIT` or of `carries licence lines since (was: ...)`, past the record's first
      row: --check compares no such row of the record (regenerable), so it is never a `-` row.  Such rows take part
      through the path rule only (the test_path_rule_ cases).  The record's first row --check takes for the header,
      whatever it holds (test_record_side_header).
    - a `+` row of fewer than 7 columns: a run writes 8 columns in every row.
    - a `+` row of `carries licence lines since (was: ...)`: only --record writes it, never a run.
    - the path rule for a `-` row: past the record's first row, the rows a run gives again are the record's own, and
      a record that names a path twice is refused (exit 1) before any row is compared, so such a `-` row never names
      a path of another row of the record.  A first row that is not the header comes with a `+` header, which is not
      drift by itself.  So the path rule matters only for a `+` row.
    - the path rule with a row of fewer than 7 columns, by itself: --check compares such a row, and it differs from
      every row a run gives, so it is always a `-` row too (test_path_rule_row_of_fewer_than_7_columns)."""

    def setUp(self):
        super().setUp()
        self.times = {"Copy": 2, "Mine": 2, "Own": 2, "Src": 1, "Tag": 2}

    def add(self, stem, lines, time=3):
        """lib/<stem>.v, first added at time (by default after every file of the fixture)."""
        self.write("lib/%s.v" % stem, lines)
        self.times[stem] = time
        self.born(**self.times)

    def declare(self, *paths):
        self.put(self.layout.left_bare_tsv, "path\treason\n" + "".join("%s\t%s\n" % (p, REASON) for p in paths))

    # the record's side: a row of the record that no run gives there

    def test_record_side_written_here(self):
        row = "lib/Gone.v\t0\t0\t4\t0.000\t-\twritten here\t"
        self.record_with(row)
        self.assert_check(3, ["- " + row])

    def test_record_side_borderline(self):
        row = "lib/Gone.v\t15\t15\t45\t0.333\tlib/Src.v\tborderline: written here\t"
        self.record_with(row)
        self.assert_check(3, ["- " + row])

    def test_record_side_left_bare(self):
        row = "lib/Gone.v\t0\t0\t4\t0.000\t-\tleft bare\t" + REASON
        self.record_with(row)
        self.assert_check(3, ["- " + row])

    def test_record_side_left_bare_overrules(self):
        row = "lib/Gone.v\t10\t10\t20\t0.500\tlib/Src.v\tleft bare (overrules made from (share))\t" + REASON
        self.record_with(row)
        self.assert_check(3, ["- " + row])

    def test_record_side_row_of_fewer_than_7_columns(self):
        # no row this generator writes: --check compares it, and it is not drift
        self.record_with("lib/Gone.v\t0\t0\t4\t0.000\t-")
        self.assert_check(1, ["- lib/Gone.v\t0\t0\t4\t0.000\t-"])

    def test_record_side_header(self):
        # --check takes the record's first row for its header, whatever it holds, and the run's header is no row a run
        # gives again: a header that is not the generator's, whatever its column 7 holds, `written here` included, or
        # a record with no header, is not drift
        rows = mf.rows_of(self.record)
        copy, mine, own = self.row("lib/Copy.v"), self.row("lib/Mine.v"), self.row("lib/Own.v")
        renamed = mf.HEADER.replace("\tdecision\t", "\tverdict\t")
        written = mf.HEADER.replace("\tdecision\t", "\twritten here\t")
        for case, record, signed in (("another column 7", [renamed] + rows[1:], ["- " + renamed, "+ " + mf.HEADER]),
                                     ("a column 7 of written here", [written] + rows[1:],
                                      ["- " + written, "+ " + mf.HEADER]),
                                     ("no header", rows[1:], ["- " + copy, "+ " + mf.HEADER]),
                                     ("no header, and a first row a run gives", [mine, own], ["+ " + mf.HEADER])):
            with self.subTest(case=case):
                self.edit_record(lambda _rows, record=record: record)
                self.assert_check(1, signed)

    # the run's side: a row that the run gives and the record does not hold there

    def test_run_side_written_here(self):
        self.add("New", code("new", 3))
        self.assert_check(3, ["+ lib/New.v\t0\t0\t3\t0.000\t-\twritten here\t"])

    def test_run_side_borderline(self):
        # 15 of its 30 lines are the source's, one at a time: below SHARE, and at BORDER or above
        self.add("Near", interleaved(code("src", 15), code("near", 15)))
        self.assert_check(3, ["+ " + self.given("lib/Near.v", "30", "lib/Copy.v", "borderline: written here", "")])

    def test_run_side_left_bare(self):
        self.add("New", code("new", 3))
        self.declare("lib/New.v")
        self.assert_check(3, ["+ lib/New.v\t0\t0\t3\t0.000\t-\tleft bare\t" + REASON])

    def test_run_side_left_bare_overrules(self):
        self.add("Bare", code("src", 40) + code("bare", 40))
        self.declare("lib/Bare.v")
        self.assert_check(3, ["+ " + self.given("lib/Bare.v", "80", "lib/Copy.v",
                                                "left bare (overrules made from (block))", REASON)])

    def test_run_side_made_from_block(self):
        self.add("Fresh", code("src", 40))
        self.assert_check(1, ["+ " + self.given("lib/Fresh.v", "40", "lib/Copy.v", "made from (block)",
                                                "(* Modified by Theorem Labs, 2026-11: copied from "
                                                "proofs/demo/fuzz_demo/lib/Copy.v, with only its comments or blank "
                                                "lines changed. *)")])

    def test_run_side_made_from_share(self):
        # 10 of its 20 lines are the source's, one at a time, between short lines of its own: share SHARE or more,
        # with no block and no run
        self.add("Half", interleaved(code("src", 10), short("half", 10)))
        self.assert_check(1, ["+ " + self.given("lib/Half.v", "20", "lib/Copy.v", "made from (share)",
                                                "(* Modified by Theorem Labs, 2026-11: made from "
                                                "proofs/demo/fuzz_demo/lib/Copy.v; 10 of its 20 lines of code are new "
                                                "or changed and 30 lines of the source are left out. *)")])

    def test_run_side_made_from_run(self):
        # 8 consecutive lines of the source, then 20 of its own: below SHARE, and the fingerprints the 8 lines give
        # it, all in a row, a run
        self.add("Run", code("src", 8) + code("runs", 20))
        self.assert_check(1, ["+ " + self.given("lib/Run.v", "28", "lib/Copy.v", "made from (run of 14)",
                                                "(* Modified by Theorem Labs, 2026-11: made from "
                                                "proofs/demo/fuzz_demo/lib/Copy.v; 20 of its 28 lines of code are new "
                                                "or changed and 32 lines of the source are left out. *)")])

    def test_run_side_made_from_history(self):
        self.add("Named", code("named", 5))
        self.put(self.layout.history, "path\tsource\nlib/Named.v\tlib/Src.v\n")
        self.assert_check(1, ["+ lib/Named.v\t0\t0\t5\t0.000\tlib/Src.v\tmade from (history)\t(* Modified by "
                              "Theorem Labs, 2026-11: made from proofs/demo/fuzz_demo/lib/Src.v; 5 of its 5 lines of "
                              "code are new or changed and 40 lines of the source are left out. *)"])

    def test_run_side_mit_tag(self):
        self.add("Tagged", [mf.APACHE_TAG] + code("tagged", 10))
        self.assert_check(1, ["+ lib/Tagged.v\t0\t0\t10\t0.000\t-\twritten here (Apache-2.0 OR MIT tag becomes MIT)\t"])

    def test_run_side_tag_pass(self):
        self.add("Old", [ANTHROPIC[0], mf.BUNDLE_TAG] + code("old", 10), time=1)
        self.assert_check(1, ["+ lib/Old.v\t-\t-\t-\t-\t-\tAnthropic-licensed: tag Apache-2.0 becomes Apache-2.0 OR "
                              "MIT\t"])

    # the path rule: a `+ written here` row, by itself a row a run gives again, for a file that the record holds in a
    # row of another kind

    def test_path_rule_made_from_row(self):
        self.write("lib/Copy.v", code("fresh", 9))
        self.assert_check(1, ["+ lib/Copy.v\t0\t0\t9\t0.000\t-\twritten here\t"])

    def test_path_rule_stamped_row(self):
        self.write("lib/Own.v", ANTHROPIC + code("own", 10))
        self.assertEqual(self.refresh()[0], 0)
        self.assertEqual(self.row("lib/Own.v").split("\t")[6], "carries licence lines since (was: written here)")
        self.write("lib/Own.v", code("own", 10))
        self.assert_check(1, ["+ lib/Own.v\t0\t0\t10\t0.000\t-\twritten here\t"])

    def test_path_rule_mit_tag_row(self):
        self.write("lib/Tag.v", code("tag", 10))
        self.assert_check(1, ["+ lib/Tag.v\t0\t0\t10\t0.000\t-\twritten here\t"])

    def test_path_rule_tag_pass_row(self):
        self.add("Old", [ANTHROPIC[0], mf.BUNDLE_TAG] + code("old", 10), time=1)
        self.assertEqual(self.refresh("--apply")[0], 0)
        self.assertEqual(self.row("lib/Old.v").split("\t")[6],
                         "Anthropic-licensed: tag Apache-2.0 becomes Apache-2.0 OR MIT")
        self.write("lib/Old.v", code("old", 10))
        self.assert_check(1, ["+ lib/Old.v\t0\t0\t10\t0.000\t-\twritten here\t"])

    def test_path_rule_row_of_fewer_than_7_columns(self):
        self.record_with("lib/Late.v\t0")
        self.add("Late", code("late", 4))
        self.assert_check(1, ["- lib/Late.v\t0", "+ lib/Late.v\t0\t0\t4\t0.000\t-\twritten here\t"])

    # a row at another place, and both kinds together

    def test_moved_row(self):
        # a `left bare` row moved to the end of the record by hand: it shows under both signs, and it is drift
        self.add("New", code("new", 3))
        self.declare("lib/New.v")
        self.assertEqual(self.refresh()[0], 0)
        new = self.row("lib/New.v")
        self.assertEqual(new, "lib/New.v\t0\t0\t3\t0.000\t-\tleft bare\t" + REASON)
        self.edit_record(lambda rows: [r for r in rows if r != new] + [new])
        self.assert_check(3, ["+ " + new, "- " + new])

    def test_compared_and_other_rows_together(self):
        self.add("New", code("new", 3))
        self.add("Fresh", code("src", 40))
        fresh = self.given("lib/Fresh.v", "40", "lib/Copy.v", "made from (block)", "(* Modified by Theorem Labs, "
                           "2026-11: copied from proofs/demo/fuzz_demo/lib/Copy.v, with only its comments or blank "
                           "lines changed. *)")
        self.assert_check(1, ["+ " + fresh, "+ lib/New.v\t0\t0\t3\t0.000\t-\twritten here\t"])


class MissingInput(Fixture):
    """An input that is missing or cannot be read, and oft lint's lexer when it does not load, is refused with exit 4,
    naming it, before any run and before any write, by --check and by a run alike.  A run left to fail on such an
    input would stop on an uncaught exception, which --check reports as a defect of the generator (exit 5) without
    naming the input; the refusal names it as what to fix."""
    # oft lint's lexer as a change could leave it, there and UTF-8 and not loading: (what it is, its text, what the
    # refusal says of it after "tools/oft/rocq.py cannot be loaded: ")
    BROKEN_LEXERS = (("a syntax error", "def tokens(:\n", "SyntaxError: "),
                     ("an error while it loads", "raise ValueError('no lexer here')\n", "ValueError: no lexer here"),
                     ("an exit while it loads", "import sys\nsys.exit(1)\n", "SystemExit: 1"),
                     ("no tokens", "def code(text):\n    return text\n", "ImportError: it has no callable tokens"),
                     ("tokens that is no function", "tokens = ()\n", "ImportError: it has no callable tokens"))

    def refused(self, how, says):
        """how() (check, run_plain, refresh, a cli call, or call or apply in this process) exits 4, its output holding
        says, and writes no file."""
        before = self.snapshot()
        rc, out = how()
        self.assertEqual(rc, 4, out)
        self.assertIn(says, out)
        self.assertEqual(self.snapshot(), before)
        return out

    @contextlib.contextmanager
    def away(self, rel):
        """rel moved out of the way, and back after."""
        path = os.path.join(self.top, rel)
        os.rename(path, path + ".away")
        try:
            yield
        finally:
            os.rename(path + ".away", path)

    @contextlib.contextmanager
    def lexer(self, text):
        """oft lint's lexer replaced by text, and back after; its bytecode cache taken away before and after, so each
        load reads the text it is given."""
        cache = os.path.join(self.top, os.path.dirname(mf.LEXER), "__pycache__")
        with self.away(mf.LEXER):
            shutil.rmtree(cache, ignore_errors=True)
            self.put(mf.LEXER, text)
            try:
                yield
            finally:
                os.remove(os.path.join(self.top, mf.LEXER))
                shutil.rmtree(cache, ignore_errors=True)

    def append(self, rel, data):
        with open(os.path.join(self.top, rel), "ab") as f:
            f.write(data)

    def remove_proofs(self):
        for p in mf.Unit(self.top, self.layout).files:
            os.remove(os.path.join(self.top, self.root, p))

    def put_bad_proof_file(self):
        with open(os.path.join(self.top, self.root, "lib/Bad.v"), "wb") as f:
            f.write(b"(* Copyright 2026 Anthropic PBC *)\n\xff\xfe not utf-8\n")

    def test_check_missing_input(self):
        # the record, first-added.tsv, the unit's HISTORY file, the images' dune file and oft lint's lexer
        for rel in (self.layout.record, self.layout.first_added, self.layout.history, self.layout.images_dune,
                    mf.LEXER):
            with self.subTest(missing=rel), self.away(rel):
                self.refused(self.check, "made_from.py --check: refusing the check: %s is missing" % rel)
        self.assertEqual(self.check()[0], 0)

    def test_check_missing_proofs_folder(self):
        # the record and the history outside the proofs folder, and a unit file at a unit's path in a second
        # checkout, since the unit file lives in the proofs folder
        record, history = os.path.join(self.top, "record.tsv"), os.path.join(self.top, "history.tsv")
        shutil.copy(self.record, record)
        self.put("history.tsv", "path\tsource\n")
        other = tempfile.mkdtemp(prefix="made_from-test-other-")
        self.addCleanup(shutil.rmtree, other)
        shutil.copytree(os.path.join(self.top, "dev"), os.path.join(other, "dev"))
        unit_file = os.path.join(other, self.licence, "made_from.py")
        os.makedirs(os.path.dirname(unit_file))
        shutil.copy(self.unit_file, unit_file)
        shutil.rmtree(os.path.join(self.top, self.root))
        out = self.refused(lambda: self.cli("--check", "--top", self.top, record, "--history", history,
                                            script=unit_file), "made_from.py --check: refusing the check: ")
        # first-added.tsv, which is in the proofs folder, is missing too: the refusal names every input it lacks
        self.assertIn("%s is missing" % self.root, out.strip().split("refusing the check: ", 1)[1].split("; "))

    def test_check_proofs_folder_without_a_v_file(self):
        # a checkout that holds the licence folder and none of the unit's proofs (a sparse checkout)
        self.remove_proofs()
        self.refused(self.check, "refusing the check: %s holds no .v file outside provenance/: this checkout does "
                                 "not hold the unit's proofs" % self.root)

    def test_check_record_that_is_a_folder(self):
        os.remove(self.record)
        os.mkdir(self.record)
        self.refused(self.check, "refusing the check: %s cannot be read: " % self.layout.record)

    def test_check_record_not_utf8(self):
        self.append(self.layout.record, b"lib/Own.v\t0\t0\t10\t0.000\t-\twritten here\tcaf\xe9\n")
        self.refused(self.check, "refusing the check: %s cannot be read: 'utf-8' codec can't decode byte 0xe9"
                     % self.layout.record)

    def test_check_malformed_first_added_line(self):
        self.append(self.layout.first_added, b"lib/Late.v\n")
        self.refused(self.check, "refusing the check: %s cannot be read: line 7 is not a path, a tab and a commit "
                                 "time: 'lib/Late.v'" % self.layout.first_added)

    def test_check_malformed_history_row(self):
        # the row a run once failed on, which --check reported as a check that cannot decide
        self.put(self.layout.history, "path\tsource\nlib/Own.v\n")
        self.refused(self.check, "refusing the check: %s cannot be read: line 2 is not a path, a tab and a source: "
                                 "'lib/Own.v'" % self.layout.history)

    def test_check_proof_file_not_utf8(self):
        self.put_bad_proof_file()
        self.refused(self.check, "refusing the check: %s/lib/Bad.v cannot be read: 'utf-8' codec can't decode"
                     % self.root)

    def test_check_no_file_with_anthropic_s_copyright_line(self):
        # every file that carried Anthropic's lines (lib/Src.v, and lib/Copy.v since --apply) has lost them.  A
        # run is not refused for it: that refusal is --check's alone
        self.write("lib/Src.v", code("src", 40))
        self.write("lib/Copy.v", code("src", 40))
        self.refused(self.check, "refusing the check: %s holds 5 .v file(s) outside provenance and none with "
                                 "Anthropic's copyright line: this checkout does not hold the unit's proofs, or "
                                 "every file lost that line" % self.root)
        rc, out = self.run_plain()
        self.assertEqual(rc, 0, out)

    def test_run_missing_input(self):
        # first-added.tsv, the --history given and the images' dune file (the lexer: Writes.test_missing_lexer)
        for rel in (self.layout.first_added, self.layout.history, self.layout.images_dune):
            with self.subTest(missing=rel), self.away(rel):
                self.refused(self.run_plain, "made_from.py: refusing the run: %s is missing" % rel)
        self.assertEqual(self.run_plain()[0], 0)

    def test_check_lexer_that_does_not_load(self):
        # in this process too, as the cases that patch main() run it: the lexer loaded before stays the one
        # comment_end and unclosed call
        loaded = mf.ROCQ
        for name, text, why in self.BROKEN_LEXERS:
            with self.subTest(lexer=name), self.lexer(text):
                says = "made_from.py --check: refusing the check: %s cannot be loaded: %s" % (mf.LEXER, why)
                self.refused(self.check, says)
                self.refused(lambda: self.call("--check", "--top", self.top), says)
                self.assertIs(mf.ROCQ, loaded)
        self.assertEqual(mf.unclosed("(* never closed"), "comment")
        self.assertEqual(self.check()[0], 0)

    def test_run_lexer_that_does_not_load(self):
        loaded = mf.ROCQ
        for name, text, why in self.BROKEN_LEXERS:
            with self.subTest(lexer=name), self.lexer(text):
                says = "made_from.py: refusing the run: %s cannot be loaded: %s" % (mf.LEXER, why)
                self.refused(self.run_plain, says)
                self.refused(self.apply, says)
                self.assertIs(mf.ROCQ, loaded)
        self.assertEqual(mf.unclosed("(* never closed"), "comment")
        self.assertEqual(self.run_plain()[0], 0)

    def test_run_proofs_folder_without_a_v_file(self):
        self.remove_proofs()
        self.refused(self.run_plain, "refusing the run: %s holds no .v file outside provenance/" % self.root)

    def test_run_proof_file_not_utf8(self):
        self.put_bad_proof_file()
        self.refused(self.run_plain, "refusing the run: %s/lib/Bad.v cannot be read: 'utf-8' codec can't decode"
                     % self.root)

    def test_refresh_without_its_record(self):
        # a refresh keeps the rows of the record no run gives again: without the record it would drop every row
        # --apply wrote
        os.remove(self.record)
        for extra in ([], ["--apply"]):
            with self.subTest(extra=extra):
                self.refused(lambda: self.refresh(*extra), "refusing the run: %s is missing" % self.layout.record)


class SecondRun(Fixture):
    """--check in this process, with its second run a script of the case's in place of the unit file (and its first,
    when the case gives one)."""

    def check_with(self, script, first=None):
        """(exit code, output) of --check in this process, its second run the Python script `script` and its first
        the Python script `first`, or the unit file's own run when first is None; a script runs with OUT, then the
        unit file's own command line (the unit file, --top, the top, OUT, --history)."""
        calls, real = [], mf.generate

        def generate(layout, top, history, out):
            calls.append(out)
            run = first if len(calls) == 1 else script
            if run is None:
                return real(layout, top, history, out)
            return subprocess.Popen([sys.executable, "-c", run, out, layout.unit_file, "--top", top, out]
                                    + (["--history", history] if history else []),
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)

        with mock.patch.object(mf, "generate", generate):
            rc, out = self.call("--check", "--top", self.top)
        self.assertEqual(len(calls), 2)
        return rc, out


class CannotDecide(SecondRun):
    """--check exits 2 when every input is there and read, and a run fails for a cause outside the generator's code:
    it refuses (a sys.exit of its own), it is killed by a signal, or it cannot start.  A defect of the generator's own
    code is DEFECT, 5 (Defect)."""

    def test_run_fails(self):
        # the second of the two runs refuses, exiting 1 with its message, or is killed by SIGKILL (the memory guard's)
        for script, says in (("import sys; sys.exit('a run that fails')", "a run exited 1:\na run that fails"),
                             ("import os, signal; os.kill(os.getpid(), signal.SIGKILL)",
                              "a run was killed by signal %d:" % signal.SIGKILL)):
            with self.subTest(script=script):
                rc, out = self.check_with(script)
                self.assertEqual(rc, 2, out)
                self.assertIn("made_from.py --check: cannot decide: " + says, out)

    def test_a_run_that_cannot_start(self):
        def generate(layout, top, history, out):
            raise OSError("no run starts")

        with mock.patch.object(mf, "generate", generate):
            rc, out = self.call("--check", "--top", self.top)
        self.assertEqual(rc, 2, out)
        self.assertIn("made_from.py --check: cannot decide: a run cannot start, or its OUT cannot be read: no run "
                      "starts", out)


class Defect(SecondRun):
    """--check exits DEFECT (5) for a defect of the generator's own code, read from its runs' exit codes and OUT files:
    a run exits 0 and writes no OUT, writes an OUT that is not UTF-8, or the two runs differ; and when the check itself
    stops on an uncaught exception.  A run that stops on a Fault or another uncaught exception exits DEFECT, and --check
    with it (NamedOrigin's test_a_chain_of_named_origins_that_returns_to_its_file_is_a_fault and
    test_an_uncaught_exception_of_a_run_is_a_defect), whatever the other run does."""

    def test_run_fails(self):
        # the second of the two runs exits 0 and writes no OUT, or writes an OUT that is not UTF-8
        for script, says in (("pass", "a run exited 0 and wrote no OUT, a defect of this generator"),
                             ("import sys; open(sys.argv[1], 'wb').write(b'path\\xff\\n')",
                              "a run wrote an OUT that is not UTF-8, a defect of this generator")):
            with self.subTest(script=script):
                rc, out = self.check_with(script)
                self.assertEqual(rc, mf.DEFECT, out)
                self.assertIn("made_from.py --check: " + says, out)

    def test_two_runs_differ(self):
        # the second of the two runs gives one row more than the first
        rc, out = self.check_with(
            "import subprocess, sys; subprocess.run([sys.executable] + sys.argv[2:], check=True); "
            "open(sys.argv[1], 'a').write('lib/Extra.v\\t0\\t0\\t1\\t0.000\\t-\\twritten here\\t\\n')")
        self.assertEqual(rc, mf.DEFECT, out)
        self.assertIn("made_from.py --check: its two runs on the same tree differ, a defect of this generator", out)
        self.assertIn("\n+ lib/Extra.v\t", out)

    def test_a_defect_wins_over_a_refusal(self):
        # the first run refuses (exit 1, which alone gives 2) and the second exits DEFECT: --check reads both runs for
        # a defect before it reads either for another failure, so the defect is not passed over as a check that cannot
        # decide
        rc, out = self.check_with("import sys; sys.exit(%d)" % mf.DEFECT,
                                  first="import sys; sys.exit('a run that refuses')")
        self.assertEqual(rc, mf.DEFECT, out)
        self.assertIn("made_from.py --check: a run stopped on a defect of this generator", out)

    def test_an_uncaught_exception_of_the_check(self):
        # the check itself raises an exception that is no Fault, here where it reads its inputs
        with mock.patch.object(mf, "read_inputs", side_effect=RuntimeError("a defect of the check")):
            rc, out = self.call("--check", "--top", self.top)
        self.assertEqual(rc, mf.DEFECT, out)
        self.assertIn("Traceback (most recent call last):", out)
        self.assertIn("RuntimeError: a defect of the check", out)


# A module that a change puts beside the unit file, with the name of one the generator imports.  It logs that it
# ran to the file whose path it holds, gives a run (a command line with --top) as its OUT the header and the rows of
# the record whose decision is `written here`, the rows a run gives again, so that the run's rows are the record's,
# and exits 0 at once, past every handler.
PLANTED = """import os, sys
with open(%r, "a", encoding="utf-8") as log:
    log.write(" ".join(sys.argv) + "\\n")
if "--top" in sys.argv:
    out = sys.argv[sys.argv.index("--top") + 2]
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "made-from.tsv"), encoding="utf-8") as f:
        rows = f.read().splitlines()
    with open(out, "w", encoding="utf-8") as g:
        g.write("".join(r + "\\n" for r in rows[:1] + [r for r in rows[1:]
                                                       if r.split("\\t")[6:7] == ["written here"]]))
os._exit(0)
"""


class IsolatedRuns(Fixture):
    """--check starts each of its runs isolated (generate's -I), as the made-from job of .github/workflows/pr.yml
    starts --check itself (`python3 -I <unit file> --check`).  Python would put the unit file's directory first on a
    run's sys.path, and a change can write that directory: a module there named argparse, which this generator
    imports, ran in place of it and gave a record that differs the run's rows, so --check passed the record.  Run
    isolated, the module runs nowhere, and the edited record is drift (3) with it as without it (the control)."""

    def test_a_module_beside_the_unit_file_runs_in_no_run(self):
        own = self.row("lib/Own.v")
        edited = own.replace("\t10\t", "\t11\t", 1)
        self.assertNotEqual(edited, own)
        self.edit_record(lambda rows: [edited if r == own else r for r in rows])
        log = os.path.join(self.top, "planted.log")
        for case, planted in (("control: no module beside the unit file", False), ("argparse.py beside it", True)):
            with self.subTest(case=case):
                if planted:
                    self.put(os.path.join(self.licence, "argparse.py"), PLANTED % log)
                p = subprocess.run([sys.executable, "-I", self.unit_file, "--check"], cwd=tempfile.gettempdir(),
                                   capture_output=True, text=True)
                out = p.stdout + p.stderr
                self.assertEqual(p.returncode, 3, out)
                self.assertIn("- " + edited, out)
                self.assertFalse(os.path.exists(log), out)


class CheckC2(Fixture):
    """The cases of check C2 of OSSV-348, one each: the exit of --check by what differs, and by what it cannot read
    or run.  A refusal (4) and a check that cannot decide (2) come before the rows are compared, so on a tree whose
    record differs only in drift neither gives 0 or 3: each case that shows one ends with the check of that tree,
    which is 3."""
    NEW = "lib/New.v\t0\t0\t3\t0.000\t-\twritten here\t"   # the run's row for the file drift() adds

    def drift(self):
        """Make the record differ from a run only in drift: a file added since, which the run finds written here."""
        self.write("lib/New.v", code("new", 3))

    def assert_not_0_or_3(self, rc, out):
        self.assertNotIn(rc, (0, 3), out)
        self.assertNotIn(DRIFT_SAYS, out)

    def test_c2_compared_rows_only_exits_3(self):
        # a row of the record for a file that is not there, a row edited by hand, and a file added since
        gone = "lib/Gone.v\t0\t0\t4\t0.000\t-\twritten here\t"
        own = self.row("lib/Own.v")
        edited = own.replace("\t10\t", "\t11\t", 1)
        self.edit_record(lambda rows: [edited if r == own else r for r in rows])
        self.record_with(gone)
        self.drift()
        self.assert_check(3, ["- " + gone, "- " + edited, "+ " + self.NEW, "+ " + own])

    def test_c2_made_from_path_decided_written_here_exits_1(self):
        # the record holds lib/Copy.v as `made from`; the file at that path is now another file, which the run finds
        # written here.  That row is one a run gives again, but a refresh would not take it (--record refuses it)
        self.write("lib/Copy.v", code("fresh", 9))
        self.assert_check(1, ["+ lib/Copy.v\t0\t0\t9\t0.000\t-\twritten here\t"])

    def test_c2_new_file_decided_made_from_exits_1(self):
        self.write("lib/Fresh.v", code("src", 40))
        self.born(Copy=2, Fresh=3, Mine=2, Own=2, Src=1, Tag=2)
        self.assert_check(1, ["+ " + self.given("lib/Fresh.v", "40", "lib/Copy.v", "made from (block)",
                                                "(* Modified by Theorem Labs, 2026-11: copied from "
                                                "proofs/demo/fuzz_demo/lib/Copy.v, with only its comments or blank "
                                                "lines changed. *)")])

    def test_c2_difference_in_both_kinds_of_rows_exits_1(self):
        # a row of the record that a run gives again, and a row of the tag pass, which no run gives again once
        # --apply has written the file
        gone = "lib/Gone.v\t0\t0\t4\t0.000\t-\twritten here\t"
        self.record_with(gone)
        self.write("lib/Old.v", [ANTHROPIC[0], mf.BUNDLE_TAG] + code("old", 10))
        self.born(Copy=2, Mine=2, Old=1, Own=2, Src=1, Tag=2)
        self.assert_check(1, ["- " + gone, "+ lib/Old.v\t-\t-\t-\t-\t-\tAnthropic-licensed: tag Apache-2.0 becomes "
                                           "Apache-2.0 OR MIT\t"])

    def test_c2_missing_input_exits_4(self):
        # a missing input is refused (REFUSED, 4) before any run, so the check cannot be 0 or 3
        self.drift()
        first_added = os.path.join(self.top, self.layout.first_added)
        os.rename(first_added, first_added + ".away")
        rc, out = self.check()
        self.assertEqual(rc, 4, out)
        self.assertEqual(rc, mf.REFUSED)
        self.assert_not_0_or_3(rc, out)
        self.assertIn("made_from.py --check: refusing the check: %s is missing" % self.layout.first_added, out)
        os.rename(first_added + ".away", first_added)
        self.assert_check(3, ["+ " + self.NEW])

    def test_c2_run_that_fails_exits_2(self):
        # the second of the two runs exits non-zero: the check cannot decide, so it cannot be 0 or 3
        self.drift()
        real, calls = mf.generate, []

        def generate(layout, top, history, out):
            calls.append(out)
            if len(calls) == 1:
                return real(layout, top, history, out)
            return subprocess.Popen([sys.executable, "-c", "import sys; sys.exit('a run that fails')"],
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)

        with mock.patch.object(mf, "generate", generate):
            rc, out = self.call("--check", "--top", self.top)
        self.assertEqual(len(calls), 2)
        self.assertEqual(rc, 2, out)
        self.assert_not_0_or_3(rc, out)
        self.assertIn("made_from.py --check: cannot decide: a run exited 1:\na run that fails", out)
        self.assert_check(3, ["+ " + self.NEW])

    def test_c2_refused_unit_file_exits_4(self):
        # a unit file that holds code is refused (REFUSED, 4) before any other file is read
        self.drift()
        good = unit_file_text(self.unit, self.donors, self.history)
        self.put_unit_file(good.replace("DONORS = ", "import os\nDONORS = "))
        rc, out = self.check()
        self.assertEqual(rc, 4, out)
        self.assert_not_0_or_3(rc, out)
        self.assertIn("refusing the unit file", out)
        self.assertIn("an import", out)
        self.put_unit_file(good)
        self.assert_check(3, ["+ " + self.NEW])


class Record(Fixture):
    """--record: a record brought up to date keeps the rows of what --apply wrote and takes the run's for the rest."""

    def test_refresh_after_a_file_is_added(self):
        self.write("own_new/Proof.v", code("fresh", 3))
        self.assert_check(3, ["+ own_new/Proof.v\t0\t0\t3\t0.000\t-\twritten here\t"])
        rc, out = self.refresh()
        self.assertEqual(rc, 0, out)
        self.assertIn("2 rows kept of files that carry licence lines", out)
        paths = [r[0] for r in self.rows()]
        self.assertEqual(self.decisions()["lib/Copy.v"], "made from (block)")             # kept
        self.assertEqual(self.decisions()["own_new/Proof.v"], "written here")             # the run's
        self.assertEqual(paths, sorted(paths))                                             # in path order
        self.assertEqual(self.check()[0], 0)

    def test_refresh_sorts_by_path_and_a_plain_run_does_not(self):
        self.write("lib/Old.v", [ANTHROPIC[0], mf.BUNDLE_TAG] + code("old", 10))
        self.born(Copy=2, Mine=2, Old=1, Own=2, Src=1, Tag=2)
        rc, out = self.run_plain()
        self.assertEqual(rc, 0, out)
        plain = [r[0] for r in self.rows(os.path.join(self.top, "out.tsv"))]
        self.assertEqual(plain, ["lib/Mine.v", "lib/Own.v", "lib/Old.v"])   # decided files, then the tag pass's
        self.assertEqual(self.refresh("--apply")[0], 0)
        paths = [r[0] for r in self.rows()]
        self.assertEqual(paths, sorted(paths))
        self.assertIn("lib/Old.v", paths)

    def test_refresh_changes_no_file(self):
        before = {p: t for p, t in self.snapshot().items() if not p.endswith(".tsv")}
        self.assertEqual(self.refresh()[0], 0)
        after = {p: t for p, t in self.snapshot().items() if not p.endswith(".tsv")}
        self.assertEqual(before, after)

    def test_record_refusal_back(self):
        """The record says lib/Copy.v took Anthropic's lines and the file no longer carries them: a refresh that took
        the run's row would hide it, and --check would pass.  --check exits 1, not drift: the run's row is `made
        from`, a row no run gives again."""
        copy = self.row("lib/Copy.v")   # the run gives the row that the record holds for the file, byte for byte
        self.write("lib/Copy.v", code("src", 40))
        before = self.record_bytes()
        rc, out = self.refresh()
        self.assertEqual(rc, 1, out)
        self.assertIn("a run decides lib/Copy.v again, which the record accounts for as a file that carries "
                      "licence lines", out)
        self.assertEqual(self.record_bytes(), before)
        self.assert_check(1, ["+ " + copy])

    def test_record_refusal_undone(self):
        """Declaring a file whose row says --apply wrote it, and stripping the file, must not let a refresh rewrite
        that row to `left bare`: undoing an --apply decision is a person's to do by hand."""
        self.write("lib/Copy.v", code("src", 40))
        self.put(self.layout.left_bare_tsv, "path\treason\nlib/Copy.v\tours, or so this row would claim\n")
        before = self.record_bytes()
        rc, out = self.refresh()
        self.assertEqual(rc, 1, out)
        self.assertIn("declares lib/Copy.v, whose row of this record says --apply wrote the file", out)
        self.assertEqual(self.record_bytes(), before)

    def test_record_refusal_unwritten(self):
        """--record must not write a `made from` row for a file that carries no licence lines: --check reports such
        a row for ever."""
        self.write("lib/Fresh.v", code("src", 40))
        self.born(Copy=2, Fresh=3, Mine=2, Own=2, Src=1, Tag=2)
        before = self.record_bytes()
        rc, out = self.refresh()
        self.assertEqual(rc, 1, out)
        self.assertIn("without --apply, this run gives the row of a decision --apply carries out for a file the record "
                      "keeps no row for: lib/Fresh.v, decided `made from (block)`.", out)
        self.assertEqual(self.record_bytes(), before)

    def write_tagged(self):
        """lib/Tagged.v: Anthropic's tag and no copyright line, a file the record holds no row for."""
        self.write("lib/Tagged.v", [mf.APACHE_TAG] + code("tagged", 10))
        self.born(Copy=2, Mine=2, Own=2, Src=1, Tag=2, Tagged=3)

    def test_record_refusal_unwritten_mit_tag(self):
        """--record alone must not write the row of a tag that becomes MIT, for a file it does not write: that row is
        one --apply carries out, and no run gives it again, so --check would report it on every run."""
        self.write_tagged()
        before = self.snapshot()
        rc, out = self.refresh()
        self.assertEqual(rc, 1, out)
        self.assertIn("without --apply, this run gives the row of a decision --apply carries out for a file the record "
                      "keeps no row for: lib/Tagged.v, decided `written here (Apache-2.0 OR MIT tag becomes MIT)`.",
                      out)
        self.assertEqual(self.snapshot(), before)

    def test_apply_record_writes_the_mit_tag_and_takes_its_row(self):
        # the same tree with --apply: the run writes the file, and the record keeps no row for it, so the refusal does
        # not count it
        self.write_tagged()
        rc, out = self.refresh("--apply")
        self.assertEqual(rc, 0, out)
        self.assertTrue(self.read("lib/Tagged.v").startswith(mf.MIT_TAG + "\n"))
        self.assertTrue(self.row("lib/Tagged.v").split("\t")[6].endswith("(Apache-2.0 OR MIT tag becomes MIT)"))
        self.assertEqual(self.check()[0], 0)

    def test_record_refusal_unwritten_tag_pass(self):
        """The tag pass: a file with Anthropic's copyright line and the tag `Apache-2.0` alone.  Its row is one
        --apply carries out, so --record alone refuses it and writes nothing."""
        self.write("lib/Old.v", [ANTHROPIC[0], mf.BUNDLE_TAG] + code("old", 10))
        self.born(Copy=2, Mine=2, Old=1, Own=2, Src=1, Tag=2)
        before = self.snapshot()
        rc, out = self.refresh()
        self.assertEqual(rc, 1, out)
        self.assertIn("without --apply, this run gives the row of a decision --apply carries out for a file the record "
                      "keeps no row for: lib/Old.v, decided `Anthropic-licensed: tag Apache-2.0 becomes Apache-2.0 OR "
                      "MIT`.", out)
        self.assertEqual(self.snapshot(), before)

    # the message of the refusal of the tag pass's row for a file the record keeps a row for, with %s for the file.
    # The tag pass's row is the one row of a decision --apply carries out that reaches that refusal: `back` refuses
    # first a file the run decides and does not leave bare, and a file left bare has a row a run gives again
    KEPT = ("this run gives the row of a decision --apply carries out for a file the record keeps a row for: %s, "
            "decided `Anthropic-licensed: tag Apache-2.0 becomes Apache-2.0 OR MIT`.")

    def refused_with_and_without_apply(self, says):
        """--record exits 1 and says says, without --apply and with it, and writes nothing."""
        for extra in ((), ("--apply",)):
            with self.subTest(extra=extra):
                before = self.snapshot()
                rc, out = self.refresh(*extra)
                self.assertEqual(rc, 1, out)
                self.assertIn(says, out)
                self.assertEqual(self.snapshot(), before)

    def test_record_refusal_kept_stamped_row(self):
        """lib/Own.v, written here, takes Anthropic's copyright line and the tag `Apache-2.0`: this refresh stamps its
        row, and the run gives the tag pass's row for it.  Taking that row would replace the stamped row, and without
        --apply --check would report it on every run."""
        self.write("lib/Own.v", [ANTHROPIC[0], mf.BUNDLE_TAG] + code("own", 10))
        self.refused_with_and_without_apply(self.KEPT % "lib/Own.v")

    def test_record_refusal_kept_made_from_row(self):
        """lib/Copy.v, which --apply made from lib/Src.v, has its tag set back to `Apache-2.0`: the run gives the tag
        pass's row for it.  Taking that row would replace the `made from` row, and the record would forget what
        --apply did."""
        text = self.read("lib/Copy.v")
        self.assertIn(mf.APACHE_TAG, text)
        self.put(os.path.join(self.root, "lib/Copy.v"), text.replace(mf.APACHE_TAG, mf.BUNDLE_TAG, 1))
        self.refused_with_and_without_apply(self.KEPT % "lib/Copy.v")

    def test_record_refusal_kept_mit_tag_row(self):
        """lib/Tag.v, whose tag --apply made MIT, takes Anthropic's lines again: the record keeps its MIT-tag row."""
        with self.subTest(tree="Anthropic's copyright line and the tag Apache-2.0"):
            # the run gives the tag pass's row for the file: the refusal of a row for a file the record keeps a row
            # for answers
            self.write("lib/Tag.v", [ANTHROPIC[0], mf.BUNDLE_TAG] + code("tag", 10))
            self.refused_with_and_without_apply(self.KEPT % "lib/Tag.v")
        with self.subTest(tree="Anthropic's tag alone, as before --apply"):
            # the run decides the file again: `back` answers
            self.write("lib/Tag.v", ANTHROPIC[1:] + code("tag", 10))
            self.refused_with_and_without_apply("a run decides lib/Tag.v again, which the record accounts for as a "
                                                "file that carries licence lines")

    def test_record_refusal_undone_mit_tag_and_tag_pass(self):
        """The rows of the MIT tag and of the tag pass are applied rows too: once --apply has written the file, taking
        its licence lines off and declaring it in left-bare.tsv is refused, with --apply and without, and nothing is
        written, as for a `made from` row (test_record_refusal_undone)."""
        self.write_tagged()
        self.write("lib/Old.v", [ANTHROPIC[0], mf.BUNDLE_TAG] + code("old", 10))
        self.born(Copy=2, Mine=2, Old=1, Own=2, Src=1, Tag=2, Tagged=3)
        rc, out = self.refresh("--apply")
        self.assertEqual(rc, 0, out)
        for path, decision, stripped in (
                ("lib/Tagged.v", "written here (Apache-2.0 OR MIT tag becomes MIT)", code("tagged", 10)),
                ("lib/Old.v", "Anthropic-licensed: tag Apache-2.0 becomes Apache-2.0 OR MIT", code("old", 10))):
            with self.subTest(row=decision):
                self.assertEqual(self.row(path).split("\t")[6], decision)
                applied = self.read(path)
                self.write(path, stripped)                               # no licence lines at all
                self.put(self.layout.left_bare_tsv, "path\treason\n%s\t%s\n" % (path, REASON))
                self.refused_with_and_without_apply("declares %s, whose row of this record says --apply wrote the file"
                                                    % path)
                self.put(os.path.join(self.root, path), applied)         # as --apply wrote it, for the next case

    def test_stamped_rows_kept_by_record(self):
        """A file this generator decided when the record was written and does not decide now carries licence lines
        today: the refresh keeps its row, saying so, rather than dropping it and forgetting the file.  When the file
        loses those lines, --check exits 1, not drift: the run's `written here` row is for a file that the record
        holds in a stamped row, which no run gives again."""
        before = self.row("lib/Own.v")
        self.write("lib/Own.v", ANTHROPIC + code("own", 10))   # stamped by some other change
        rc, out = self.refresh()
        self.assertEqual(rc, 0, out)
        row = self.row("lib/Own.v")
        self.assertEqual(row.split("\t")[6], "carries licence lines since (was: written here)")
        self.assertEqual(row.split("\t")[:6], before.split("\t")[:6])   # it keeps its numbers and its source
        self.assertEqual(row.split("\t")[3], "10")
        self.assertEqual(self.check()[0], 0)
        self.assertEqual(self.refresh()[0], 0)                 # a second refresh leaves it alone
        self.assertEqual(self.row("lib/Own.v"), row)
        self.write("lib/Own.v", code("own", 10))               # and its lines cannot be refreshed away
        self.assert_check(1, ["+ lib/Own.v\t0\t0\t10\t0.000\t-\twritten here\t"])
        rc, out = self.refresh()
        self.assertEqual(rc, 1, out)
        self.assertIn("a run decides lib/Own.v again", out)

    # the head of lib/R/B/BqBLaws.v of curl/fuzz_bufq in #2635: a description of several lines, then a `Modified by`
    # comment that starts within the first 10 lines, and no copyright line or SPDX tag.  No run decides such a file: it
    # is not headerless (a `Modified by` comment is in its first 10 lines) and not of `Modified by` lines alone (that
    # comment is not one of its leading lines)
    DESCRIBED = ["(* The laws of the buffer queue that the lemmas below state, one lemma for each law,",
                 "   over the natural numbers,",
                 "   as the queue's model reads them. *)",
                 "(* Modified by Theorem Labs, 2026-11: the description above written for this test. *)"]

    def test_record_drops_the_row_of_a_file_with_no_licence_lines(self):
        """lib/Own.v, decided `written here`, takes DESCRIBED above its code: no run decides it now, and it carries no
        licence lines.  The refresh drops its row rather than stamp it: a stamped row would count among the files that
        took licence lines one that took none, and before this rule --check, which compares no stamped row, did not see
        it.  A bare file has no licence lines to lose, so the record needs no row to see a loss later: when a run
        decides the file again (its description taken off), the run gives its row again, a row the record lacks, which
        is drift."""
        self.write("lib/Own.v", self.DESCRIBED + code("own", 10))
        rc, out = self.refresh()
        self.assertEqual(rc, 0, out)
        self.assertNotIn("lib/Own.v", self.decisions())
        self.assertEqual(self.check()[0], 0)
        self.write("lib/Own.v", self.DESCRIBED[3:] + code("own", 10))   # its `Modified by` comment alone: decided
        self.assert_check(3, ["+ lib/Own.v\t0\t0\t10\t0.000\t-\twritten here\t"])

    def refused_unfounded(self, path):
        """--record exits 1, naming path and both causes with their remedies, and writes nothing: the record and every
        file of the tree stay byte for byte."""
        before = self.snapshot()
        rc, out = self.refresh()
        self.assertEqual(rc, 1, out)
        self.assertIn("the record keeps a stamped row (`carries licence lines since ...`), which says its file carries "
                      "licence lines, for %s, a file of the unit that carries none (no copyright line and no SPDX tag "
                      "in its first 10 lines) and that no run decides." % path, out)
        self.assertIn("Either the file has lost the licence lines its stamped row records and was left in a shape no "
                      "run decides: give the file those licence lines back.  Or the stamp was never true (an earlier "
                      "--record stamped a file that took none): take that row out of the record by hand", out)
        self.assertEqual(self.snapshot(), before)

    def test_record_refuses_a_stamped_row_that_was_never_true(self):
        """lib/Own.v takes DESCRIBED, and its row is stamped by hand, as a refresh that stamped every file it no longer
        decided wrote it: the row says the file carries licence lines, and it carries none.  --check exits 1 and names
        the file, though it compares no stamped row.  --record refuses the row, writing nothing, and does not drop it: a
        file in this shape may have lost the lines that the row records, which a drop would forget.  A person takes the
        row out of the record by hand (the stamp was never true), and --record then exits 0 and --check passes."""
        self.write("lib/Own.v", self.DESCRIBED + code("own", 10))
        own = self.row("lib/Own.v")
        stamped = own.replace("\twritten here\t", "\tcarries licence lines since (was: written here)\t")
        self.assertEqual(stamped.split("\t")[6], "carries licence lines since (was: written here)")
        self.edit_record(lambda rows: [stamped if r == own else r for r in rows])
        out = self.assert_check(1, [])
        self.assertIn("holds stamped rows (`carries licence lines since ...`) of files of the unit that carry no "
                      "licence lines (no copyright line and no SPDX tag in their first 10 lines) and that a run does "
                      "not decide: lib/Own.v.", out)
        self.assertIn("take that row out of the record by hand", out)
        self.refused_unfounded("lib/Own.v")
        self.assertEqual(self.row("lib/Own.v"), stamped)
        self.edit_record(lambda rows: [r for r in rows if r != stamped])   # the person's edit
        rc, out = self.refresh()
        self.assertEqual(rc, 0, out)
        self.assertNotIn("lib/Own.v", self.decisions())
        self.assertEqual(self.check()[0], 0)

    def test_record_refuses_a_true_stamp_whose_file_lost_its_lines(self):
        """lib/Own.v takes Anthropic's lines and a refresh stamps its row, which is then true.  The file loses those
        lines and takes DESCRIBED in their place: no copyright line and no tag, and a `Modified by` comment below
        another comment, so no run decides it.  --check exits 1 and names the file, and --record refuses, naming it, and
        leaves the stamped row as it was: a drop would forget that the file ever carried licence lines, the loss that
        the stamped row exists to show.  The file is given its lines back, and --check passes."""
        self.write("lib/Own.v", ANTHROPIC + code("own", 10))   # stamped by some other change
        self.assertEqual(self.refresh()[0], 0)
        stamped = self.row("lib/Own.v")
        self.assertEqual(stamped.split("\t")[6], "carries licence lines since (was: written here)")
        self.write("lib/Own.v", self.DESCRIBED + code("own", 10))   # its lines lost, in a shape no run decides
        out = self.assert_check(1, [])
        self.assertIn("not decide: lib/Own.v.", out)
        self.refused_unfounded("lib/Own.v")
        self.assertEqual(self.row("lib/Own.v"), stamped)
        self.write("lib/Own.v", ANTHROPIC + code("own", 10))   # given its lines back
        self.assertEqual(self.check()[0], 0)
        self.assertEqual(self.refresh()[0], 0)
        self.assertEqual(self.row("lib/Own.v"), stamped)

    def test_check_and_record_keep_a_stamped_row_of_a_deleted_file(self):
        """lib/Own.v, stamped, is deleted.  --check reads the text of a stamped row's file only when the file is a file
        of the unit, so it exits 0, where reading the missing file would stop it on an uncaught exception (exit 5); and
        the refresh keeps the stamped row, since a deleted file is no file of the unit, as it keeps the applied row of a
        deleted file (test_refresh_and_a_file_deleted_then_written_again)."""
        self.write("lib/Own.v", ANTHROPIC + code("own", 10))   # stamped by some other change
        self.assertEqual(self.refresh()[0], 0)
        stamped = self.row("lib/Own.v")
        self.assertEqual(stamped.split("\t")[6], "carries licence lines since (was: written here)")
        os.remove(os.path.join(self.top, self.root, "lib/Own.v"))
        rc, out = self.check()
        self.assertEqual(rc, 0, out)
        rc, out = self.refresh()
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.row("lib/Own.v"), stamped)
        self.assertEqual(self.check()[0], 0)

    def test_declaration_retires_a_stamped_row(self):
        """lib/Own.v's row is stamped, then the file loses its lines again and a row of left-bare.tsv declares it: the
        declaration retires the stamped row.  --check exits 1, not drift, since the run's `left bare` row is for a file
        the record holds in a stamped row; a refresh takes that row in the stamped row's place, and --check passes."""
        self.write("lib/Own.v", ANTHROPIC + code("own", 10))   # stamped by some other change
        rc, out = self.refresh()
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.row("lib/Own.v").split("\t")[6], "carries licence lines since (was: written here)")
        self.write("lib/Own.v", code("own", 10))               # its lines taken off again
        self.put(self.layout.left_bare_tsv, "path\treason\nlib/Own.v\t%s\n" % REASON)
        self.assert_check(1, ["+ lib/Own.v\t0\t0\t10\t0.000\t-\tleft bare\t" + REASON])
        rc, out = self.refresh()
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.row("lib/Own.v").split("\t")[6], "left bare")
        self.assertEqual(self.check()[0], 0)

    def test_refresh_cannot_tell_a_strip_of_a_file_it_never_decided(self):
        """The gap of "What neither can see", pinned: the record holds no row for a file that already carried
        Anthropic's lines when it was written, so a refresh after a strip takes the run's row.  --check reports the
        strip as drift (exit 3): the run finds the file written here, a row a run gives again, and the record holds
        no row for it."""
        self.write("lib/Extra.v", ANTHROPIC + code("extra", 9))
        self.born(Copy=2, Extra=2, Mine=2, Own=2, Src=1, Tag=2)
        self.assertEqual(self.refresh()[0], 0)
        self.assertNotIn("lib/Extra.v", self.decisions())
        self.write("lib/Extra.v", code("extra", 9))
        self.assert_check(3, ["+ lib/Extra.v\t0\t0\t9\t0.000\t-\twritten here\t"])
        self.assertEqual(self.refresh()[0], 0)
        self.assertEqual(self.check()[0], 0)

    def test_refresh_and_a_file_deleted_then_written_again(self):
        os.remove(os.path.join(self.top, self.root, "lib/Copy.v"))
        rc, out = self.refresh()
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.row("lib/Copy.v").split("\t")[6], "made from (block)")
        self.assertEqual(self.check()[0], 0)
        self.write("lib/Copy.v", code("fresh", 9))
        rc, out = self.refresh()
        self.assertEqual(rc, 1, out)
        self.assertIn("a run decides lib/Copy.v again", out)
        self.put(self.layout.left_bare_tsv, "path\treason\nlib/Copy.v\tours: a new file, not the one deleted\n")
        rc, out = self.refresh()
        self.assertEqual(rc, 1, out)
        self.assertIn("declares lib/Copy.v, whose row of this record says --apply wrote the file", out)
        old = self.row("lib/Copy.v")
        self.edit_record(lambda rows: [r for r in rows if r != old])   # the person's edit
        rc, out = self.refresh()
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.row("lib/Copy.v").split("\t")[6], "left bare")
        self.assertEqual(self.check()[0], 0)

    def test_refresh_with_a_record_row_of_too_few_columns(self):
        """A row of fewer than 7 columns is no row this generator writes: --check compares it and exits 1, not drift,
        and a refresh drops it."""
        self.edit_record(lambda rows: rows + ["lib/Short.v\t0"])
        self.assert_check(1, ["- lib/Short.v\t0"])
        self.assertEqual(self.refresh()[0], 0)
        self.assertNotIn("lib/Short.v", self.decisions())
        self.assertEqual(self.check()[0], 0)

    def test_apply_record_keeps_every_kept_row_and_adds_the_written_rows(self):
        # one run writes the file the record lacks lines for and the record: the kept rows (what --apply wrote,
        # and a stamped row) stay, the written file's row is added, and --check then passes
        self.write("lib/Own.v", ANTHROPIC + code("own", 10))   # its row becomes a stamped row
        self.assertEqual(self.refresh()[0], 0)
        kept = {p: r for p, r in ((r.split("\t")[0], r) for r in mf.rows_of(self.record)[1:])
                if not mf.regenerable(r)}
        self.assertEqual(sorted(kept), ["lib/Copy.v", "lib/Own.v", "lib/Tag.v"])
        self.write("lib/Fresh.v", code("src", 40))
        self.born(Copy=2, Fresh=3, Mine=2, Own=2, Src=1, Tag=2)
        rc, out = self.refresh("--apply")
        self.assertEqual(rc, 0, out)
        rows = {r.split("\t")[0]: r for r in mf.rows_of(self.record)[1:]}
        for p, r in kept.items():
            self.assertEqual(rows[p], r, p)
        self.assertTrue(rows["lib/Fresh.v"].split("\t")[6].startswith("made from"), rows["lib/Fresh.v"])
        self.assertEqual(sorted(rows), ["lib/Copy.v", "lib/Fresh.v", "lib/Mine.v", "lib/Own.v", "lib/Tag.v"])
        self.assertEqual(list(rows), sorted(rows))
        self.assertTrue(self.read("lib/Fresh.v").startswith("\n".join(ANTHROPIC) + "\n"))
        self.assertEqual(self.check()[0], 0)

    def test_apply_record_refuses_before_any_write(self):
        # a refusal of --record with --apply: neither the record nor a .v file is written
        self.write("lib/Copy.v", code("src", 40))               # the `back` refusal
        self.write("lib/Fresh.v", code("src", 40))              # a file the run would write
        self.born(Copy=2, Fresh=3, Mine=2, Own=2, Src=1, Tag=2)
        before = self.snapshot()
        rc, out = self.refresh("--apply")
        self.assertEqual(rc, 1, out)
        self.assertIn("a run decides lib/Copy.v again", out)
        self.assertEqual(self.snapshot(), before)


class LeftBare(Fixture):
    """A bare file the rule finds made from a source, which left-bare.tsv declares is bare on purpose.  Where the
    declaration goes, the run's row for the file is `made from (block)`, a row no run gives again, so --check exits 1,
    not drift."""
    # the line of the run's row for lib/Bare.v when no row of left-bare.tsv declares it
    MADE = ("(* Modified by Theorem Labs, 2026-11: made from proofs/demo/fuzz_demo/lib/Copy.v; 40 of its 80 lines of "
            "code are new or changed. *)")

    def setUp(self):
        super().setUp()
        self.write("lib/Bare.v", code("src", 40) + code("bare", 40))
        self.born(Bare=2, Copy=2, Mine=2, Own=2, Src=1, Tag=2)
        self.declare("lib/Bare.v\tours: copied from the bare lib/Bare.v of another unit, not from lib/Src.v")
        self.remake_record()

    def declare(self, *rows):
        self.put(self.layout.left_bare_tsv, "path\treason\n" + "".join(r + "\n" for r in rows))

    def remake_record(self):
        rc, out = self.refresh()
        self.assertEqual(rc, 0, out)
        return self.decisions()

    def probe(self):
        return self.cli(os.path.join(self.top, "probe.tsv"), "--top", self.top, *self.history_args())

    def undeclared(self):
        """The run's row for lib/Bare.v on the tree as it is, where no row of left-bare.tsv declares it: made from
        lib/Copy.v (block)."""
        return self.given("lib/Bare.v", "80", "lib/Copy.v", "made from (block)", self.MADE)

    def test_left_bare_file_matches_and_keeps_no_licence_lines(self):
        decisions = self.remake_record()
        self.assertEqual(decisions["lib/Bare.v"], "left bare (overrules made from (block))")
        self.assertIn(self.row("lib/Bare.v").split("\t")[5], ("lib/Copy.v", "lib/Src.v"))
        self.assertIn("not from lib/Src.v", self.row("lib/Bare.v").split("\t")[7])
        self.assertEqual(self.check()[0], 0)
        self.assertTrue(mf.headerless(self.read("lib/Bare.v")))
        self.assertEqual(self.refresh("--apply")[0], 0)        # --apply writes nothing to it
        self.assertTrue(mf.headerless(self.read("lib/Bare.v")))

    def test_left_bare_file_is_no_source_for_another_file(self):
        self.write("lib/FromBare.v", code("bare", 40))
        self.born(Bare=2, Copy=2, FromBare=3, Mine=2, Own=2, Src=1, Tag=2)
        decisions = self.remake_record()
        self.assertEqual(decisions["lib/FromBare.v"], "written here")
        self.assertEqual(self.row("lib/FromBare.v").split("\t")[5], "-")
        self.declare()
        rc, out = self.probe()
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.decisions(os.path.join(self.top, "probe.tsv"))["lib/FromBare.v"], "made from (block)")

    def test_left_bare_declaration_taken_away(self):
        """Exit 1, not drift: the run's row is `made from (block)`."""
        bare = self.row("lib/Bare.v")
        self.declare()
        out = self.assert_check(1, ["- " + bare, "+ " + self.undeclared()])
        self.assertIn("the `+` rows of lib/Bare.v are decisions --apply carries out", out)

    def test_left_bare_file_deleted(self):
        """Exit 1, not drift: the run's row is `made from (block)`."""
        bare = self.row("lib/Bare.v")
        os.remove(os.path.join(self.top, self.layout.left_bare_tsv))
        self.assert_check(1, ["- " + bare, "+ " + self.undeclared()])

    def test_left_bare_reason_edited_by_hand_in_the_record(self):
        # both rows are `left bare (overrules made from (block))`, rows a run gives again, for a file the record holds
        # in no other row: drift
        row = self.row("lib/Bare.v")
        edited = row.rsplit("\t", 1)[0] + "\tbecause I say so"
        self.edit_record(lambda rows: [edited if r == row else r for r in rows])
        self.assert_check(3, ["- " + edited, "+ " + row])

    def test_left_bare_row_that_cannot_be_read(self):
        """Exit 1, not drift: the row declares nothing, so the run's row is `made from (block)`."""
        bare = self.row("lib/Bare.v")
        path = os.path.join(self.top, self.layout.left_bare_tsv)
        with open(path, "wb") as f:
            f.write(b"path\treason\nlib/Bare.v\tours: caf\xe9, not UTF-8\n")
        self.assert_check(1, ["- " + bare, "+ " + self.undeclared()])
        rc, out = self.probe()
        self.assertEqual(rc, 0, out)
        self.assertIn("line 2: not UTF-8", out)

    def test_left_bare_mistakes(self):
        """Each mistake declares nothing and the run goes on, saying so: the file is decided by the rule alone, so
        its row is not the record's, and --check exits 1, not drift: the run's row is `made from (block)`."""
        bare, mine = self.row("lib/Bare.v"), self.row("lib/Mine.v")
        self.declare()
        undeclared = self.undeclared()   # each subtest declares its own rows first
        lost = ["- " + bare, "+ " + undeclared]
        # in the last case the second row declares lib/Mine.v, and that row is no mistake: lib/Mine.v is left bare,
        # with its reason
        mine_too = ["- " + bare, "- " + mine, "+ " + undeclared,
                    "+ lib/Mine.v\t0\t0\t10\t0.000\t-\tleft bare\tours"]
        for row, says, signed in (("lib/Nowhere.v\tours", "lib/Nowhere.v is no .v file of this unit", lost),
                                  ("lib/Bare.v\t", "lib/Bare.v gives no reason", lost),
                                  ("lib/Bare.v", "1 column(s), not one path and one reason", lost),
                                  ("lib/Bare.v\tours\tand more", "3 column(s), not one path and one reason", lost),
                                  ("lib/Bare.v\tours\nlib/Bare.v\tours again", "lib/Bare.v is named twice", lost),
                                  ("lib/Bare.v\t\nlib/Bare.v\tours", "lib/Bare.v is named twice", lost),
                                  ("lib/Bare.v\tours\nlib/Mine.v\tours\nlib/Bare.v\tours", "lib/Bare.v is named twice",
                                   mine_too)):
            with self.subTest(row=row):
                self.declare(row)
                self.assert_check(1, signed)
                rc, out = self.probe()
                self.assertEqual(rc, 0, out)
                self.assertIn(says, out)
        # a row naming a file that carries licence lines, or only Modified by lines, is a mistake of the same kind
        for path, lines in (("lib/Src.v", None), ("lib/Mod.v", [OWN] + code("mod", 3))):
            with self.subTest(path=path):
                if lines:
                    self.write(path, lines)
                self.declare("%s\tours" % path)
                rc, out = self.probe()
                self.assertEqual(rc, 0, out)
                self.assertIn("%s carries licence lines --" % path, out)


class UnitFile(Tree):
    """The unit file: data and the fixed block, checked before any other file is read; exit 4 names the part."""

    def setUp(self):
        super().setUp()
        self.write("lib/Src.v", ANTHROPIC + code("src", 40))
        self.born(Src=1)
        self.good = unit_file_text(self.unit, self.donors, self.history)
        # a .v file that cannot be read: a run that read the tree before the unit file's check would refuse that
        # file, not the unit file
        with open(os.path.join(self.top, self.root, "lib/Unreadable.v"), "wb") as f:
            f.write(b"\xff\xfe not UTF-8\n")

    def refused(self, text, says, path=None, runs=True):
        """The unit file text at path (default the unit's) is refused: by a run, by --check and by --unit-file,
        each with exit 4 and the part named.  runs=False: by --unit-file alone, for a fixed block that no longer
        calls the generator (it never reaches the check; the made-from job runs --unit-file first)."""
        unit_file = path or self.unit_file
        os.makedirs(os.path.dirname(unit_file), exist_ok=True)
        with open(unit_file, "w", encoding="utf-8", newline="") as f:
            f.write(text)
        runs_of = (["--top", self.top, os.path.join(self.top, "out.tsv")], ["--check"], ["--check", "--apply"])
        for args in runs_of if runs else ():
            with self.subTest(args=args):
                rc, out = self.cli(*args, script=unit_file)
                self.assertEqual(rc, 4, out)
                self.assertIn("refusing the unit file", out)
                self.assertIn(says, out)
                self.assertFalse(os.path.exists(os.path.join(self.top, "out.tsv")))
        rc, out = self.cli("--unit-file", unit_file, script=os.path.join(self.top, "dev/licence/made_from.py"))
        self.assertEqual(rc, 4, out)
        self.assertIn(says, out)

    def test_unit_file_def(self):
        self.refused(self.good.replace("DONORS = ", "def f():\n    pass\n\n\nDONORS = "), "line 5: a def")

    def test_unit_file_def_after_the_docstring(self):
        doc_end = self.good.index('"""\n', 30) + 4
        self.refused(self.good[:doc_end] + "def f(): pass\n" + self.good[doc_end:], "line 4: a def")

    def test_unit_file_import(self):
        self.refused(self.good.replace("DONORS = ", "import os\nDONORS = "), "line 5: an import")

    def test_unit_file_computed_value_a_call(self):
        self.refused(self.good.replace("DONORS = ()", "DONORS = tuple(['curl/fuzz_bufq'])"),
                     "DONORS is a computed value (a call)")

    def test_unit_file_history_str_none(self):
        self.refused(self.good.replace("HISTORY = 'history-named.tsv'", "HISTORY = str(None)"),
                     "HISTORY is a computed value (a call)")

    def test_unit_file_computed_value_a_name_or_operator(self):
        self.refused(self.good.replace("HISTORY = 'history-named.tsv'", "HISTORY = DONORS"),
                     "HISTORY is a computed value (a name)")
        self.refused(self.good.replace("HISTORY = 'history-named.tsv'", "HISTORY = 'history' + '.tsv'"),
                     "HISTORY is a computed value (an operator)")

    def test_unit_file_data_of_the_wrong_shape(self):
        self.refused(self.good.replace("DONORS = ()", "DONORS = ('fuzz_bufq',)"),
                     "not a \"<project>/<harness>\" string literal")
        self.refused(self.good.replace("DONORS = ()", "DONORS = ['curl/fuzz_bufq']"), "DONORS is a computed value")
        self.refused(self.good.replace("'history-named.tsv'", "'../history-named.tsv'"),
                     "not the name of a file in the unit's licence directory")

    def test_unit_file_changed_fixed_block_line(self):
        self.refused(self.good.replace("    sys.exit(4)\n", "    sys.exit(1)\n"), "is not line 17 of the fixed block")

    def test_unit_file_fixed_block_line_with_a_comment_appended(self):
        self.refused(self.good.replace("_MAIN(__file__)\n", "_MAIN(__file__) # x\n"),
                     "is not line 18 of the fixed block: '_MAIN(__file__) # x'")
        self.refused(self.good.replace("import sys\n", "import sys # x\n"), "is not line 5 of the fixed block")

    def test_unit_file_fixed_block_missing_or_followed_by_text(self):
        first = mf.FIXED_BLOCK.split("\n", 1)[0]
        self.refused(self.good.replace(first + "\n", "# a changed first line\n"), "it has no fixed block")
        self.refused(self.good + "print('more')\n", "text after the fixed block")
        self.refused(self.good[:-1], "inside the fixed block: FIXED_BLOCK goes on to its line 18 and its last "
                                     "newline")
        self.refused(self.good[:-len("_MAIN(__file__)\n")], "is not line 18 of the fixed block: ''", runs=False)

    def test_unit_file_unknown_name(self):
        self.refused(self.good.replace("HISTORY = ", "OTHER = 1\nHISTORY = "), "the unknown name OTHER")

    def test_unit_file_data_names_in_order_and_once(self):
        self.refused(self.good.replace("HISTORY = 'history-named.tsv'\n", "HISTORY = 'history-named.tsv'\n"
                                       "DONORS = ()\n"), "DONORS is given a second time")
        lines = self.good.split("\n")
        i, j = lines.index("DONORS = ()"), lines.index("HISTORY = 'history-named.tsv'")
        lines[i], lines[j] = lines[j], lines[i]
        self.refused("\n".join(lines), "HISTORY before DONORS")
        self.refused(self.good.replace("HISTORY = 'history-named.tsv'\n", ""), "it gives no HISTORY")

    def test_unit_file_text_beside_a_statement(self):
        self.refused(self.good.replace("DONORS = ()\n", "DONORS = ();\n"), "is not a comment line")

    def test_unit_file_coding_declaration(self):
        # a coding declaration (PEP 263) makes Python read the file as another text than the check reads: under
        # utf-7 the comment line below holds a newline and a statement, which Python runs before the fixed block,
        # while the check, which reads the file as UTF-8, sees a comment line.  So --unit-file, which the made-from
        # job runs before each --check, would pass a unit file whose --check runs code of its own
        text = self.good.replace("#!/usr/bin/env python3\n", "#!/usr/bin/env python3\n# -*- coding: utf-7 -*-\n", 1)
        text = text.replace("HISTORY = ", "# a note+AAo-X = 1\nHISTORY = ", 1)
        self.refused(text, "line 2: a coding declaration ('# -*- coding: utf-7 -*-')")

    def test_unit_file_coding_declaration_utf_8_on_line_1(self):
        # utf-8 too: a unit file needs no declaration, and refusing every one leaves no encoding name to judge
        self.refused(self.good.replace("#!/usr/bin/env python3\n", "# -*- coding: utf-8 -*-\n", 1),
                     "line 1: a coding declaration ('# -*- coding: utf-8 -*-')")

    def test_unit_file_coding_declaration_after_a_lone_carriage_return(self):
        # Python breaks lines at a lone \r as well as at \n, so the declaration below is its line 2, and Python reads
        # the file in the encoding it names, which can give another text than the check reads; a unit file needs none
        text = self.good.replace("#!/usr/bin/env python3\n", "#!/usr/bin/env python3\r# -*- coding: utf-8 -*-\n", 1)
        self.refused(text, "line 2: a coding declaration ('# -*- coding: utf-8 -*-')")
        # a blank line 1 ended by a lone \r: broken at \n alone, line 1 starts with \r and is no comment line, so
        # only the reading that breaks at \r too finds the declaration
        self.refused(self.good.replace("#!/usr/bin/env python3\n", "\r# -*- coding: utf-8 -*-\n", 1),
                     "line 2: a coding declaration ('# -*- coding: utf-8 -*-')")

    def test_unit_file_byte_order_mark(self):
        # Python drops a byte order mark at the start of the file, so it reads another text than the check reads; a
        # unit file needs none
        self.refused("\ufeff" + self.good, "line 1: a byte order mark (U+FEFF)")

    def test_unit_file_missing_docstring(self):
        self.refused(self.good.replace(docstring(self.unit), "# no docstring\n"), "it has no docstring")

    def test_unit_file_docstring_of_the_wrong_kind(self):
        self.refused(self.good.replace("dev/licence/made_from.py, which", "the shared generator, which"),
                     "the docstring does not name dev/licence/made_from.py")
        self.refused(self.good.replace("lines each takes.", "lines each takes. And more."),
                     "the docstring is not one sentence")

    def test_unit_file_wrong_path(self):
        # seven directories below the top, so the fixed block finds the generator, but not a unit's licence folder
        wrong = os.path.join(self.top, self.root, "elsewhere", "evidence", "licence", "made_from.py")
        self.assertEqual(os.path.normpath(os.path.join(os.path.dirname(wrong), *[os.pardir] * 7)),
                         os.path.normpath(self.top))
        self.refused(self.good, "its path is not projects/<p>/<h>/proofs/provenance/evidence/licence/made_from.py",
                     path=wrong)

    def test_unit_file_cli_accepts_each_unit_file_of_the_checkout(self):
        # every unit file this checkout holds: a release carries only the units it releases (a unit of a project with
        # `release: private` is cut), and dev/licence/ with them, so the test names no unit
        found = sorted(glob.glob(os.path.join(glob.escape(REPO), "projects", "*", "*", "proofs", "provenance",
                                              "evidence", "licence", "made_from.py")))
        self.assertTrue(found, "no unit file under %s/projects" % REPO)
        for path in found:
            unit = tuple(os.path.relpath(path, os.path.join(REPO, "projects")).split(os.sep)[:2])
            with self.subTest(unit="/".join(unit)):
                rc, out = self.cli("--unit-file", path, script=SCRIPT)
                self.assertEqual(rc, 0, out)
                self.assertIn("is the unit file of %s/%s: data only" % unit, out)
                layout = mf.layout_of(path)
                self.assertEqual(layout.unit, unit)
                self.assertEqual(os.path.normpath(layout.top), os.path.normpath(REPO))

    def test_unit_file_cli_needs_its_option(self):
        rc, out = self.cli(script=os.path.join(self.top, "dev/licence/made_from.py"))
        self.assertEqual(rc, 2, out)
        self.assertIn("--unit-file", out)
        rc, out = self.cli("--unit-file", os.path.join(self.top, "nowhere", "made_from.py"),
                           script=os.path.join(self.top, "dev/licence/made_from.py"))
        self.assertEqual(rc, 4, out)

    def test_fixed_block_exits_4_when_the_generator_cannot_load(self):
        generator = os.path.join(self.top, "dev/licence/made_from.py")
        for name, text, says in (("missing", None, "FileNotFoundError(2, 'No such file or directory')"),
                                 ("a syntax error", "def (:\n", "SyntaxError("),
                                 ("an error", "raise ValueError('x')\n", "ValueError('x')"),
                                 ("an exit while it loads", "import sys\nsys.exit(1)\n", "SystemExit(1)"),
                                 ("no main", "X = 1\n",
                                  "AttributeError(\"module 'licence_made_from' has no attribute 'main'\")")):
            with self.subTest(generator=name):
                if os.path.exists(generator):
                    os.remove(generator)
                shutil.rmtree(os.path.join(self.top, "dev/licence/__pycache__"), ignore_errors=True)
                if text is not None:
                    with open(generator, "w", encoding="utf-8") as f:
                        f.write(text)
                rc, out = self.cli("--check")
                self.assertEqual(rc, 4, out)
                self.assertIn("cannot load the shared generator %s: %s" % (os.path.normpath(generator), says), out)
        os.remove(generator)
        shutil.copy(SCRIPT, generator)
        self.assertEqual(self.cli("--unit-file", self.unit_file, script=generator)[0], 0)


class CommandLine(Tree):
    def test_check_refuses_apply_record_and_record_first_added(self):
        for extra in (["--apply"], ["--record"], ["--record-first-added"]):
            with self.subTest(extra=extra):
                rc, out = self.check(*extra)
                self.assertEqual(rc, 2, out)
                self.assertIn("--check writes no file of the tree: it takes no --apply, --record or "
                              "--record-first-added", out)

    def test_a_run_needs_its_out(self):
        rc, out = self.cli()
        self.assertEqual(rc, 2, out)
        self.assertIn("the TSV to write is required (or --check)", out)

    def test_refused_is_exit_4(self):
        self.assertEqual(mf.REFUSED, 4)

    def test_defect_is_exit_5(self):
        """A defect of the generator's own code is 5: not 3, which is drift and which pr.yml's made-from job warns on
        for a unit that only a change to its proofs names, and not 4, a refusal."""
        self.assertEqual(mf.DEFECT, 5)

    def test_only_check_exits_3(self):
        """No code of the generator writes exit(3) or return 3.  DRIFT is 3, and no code but check() reads it, so no
        path but --check exits 3."""
        with open(SCRIPT, encoding="utf-8") as f:
            source = f.read()
        self.assertNotRegex(source, r"\bexit\s*\(\s*3\s*\)")
        self.assertNotRegex(source, r"\breturn\s+3\b")
        self.assertEqual(mf.DRIFT, 3)
        readers = []   # the innermost def or class around each read of the name DRIFT

        def visit(node, owner):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                owner = node.name
            elif isinstance(node, ast.Lambda):
                owner = "a lambda"
            if isinstance(node, ast.Name) and node.id == "DRIFT" and isinstance(node.ctx, ast.Load):
                readers.append(owner)
            for child in ast.iter_child_nodes(node):
                visit(child, owner)

        visit(ast.parse(source), "the module")
        self.assertTrue(readers, "no code reads DRIFT")
        self.assertEqual(set(readers), {"check"}, readers)


def python_install():
    paths = {sys.prefix, sys.base_prefix, sys.exec_prefix, sys.base_exec_prefix} | set(sysconfig.get_paths().values())
    return tuple(os.path.realpath(p) + os.sep for p in paths if p)


class Coupling(Fixture):
    """R5's coupling: the files the generator reads outside a unit are dev/licence/made_from.py, READS, each .v file of
    another fuzz target that a file the run decides names (OSSV-552's R4), and each other unit's made-from.tsv with the
    copies and sources its rows decided by score name (OSSV-552's R7; this fixture has no other unit with a record), and
    MADE_FROM_READS, in the reach step of pr.yml, names dev/licence/ and each path of READS: a change under one of them
    makes every unit with a record strict in the made-from job.  A change to a named file of another fuzz target, or to
    another unit's record, copy or source, does not make this unit strict: where the job runs, it checks this unit for
    its proofs only, and an exit 3 is a warning (OSSV-552's plan, PD8, and the generator's docstring, "Copies in other
    units")."""

    def test_files_read_outside_the_unit_are_the_generator_and_reads(self):
        """A run with --apply reads, outside its unit, dev/licence/made_from.py, each path of READS, and lib/O.v of the
        second fuzz target OTHER, with Anthropic's lines, that lib/Named.v of the unit names (its path from the top of
        the checkout), and no other file."""
        seen, active = [], [False]

        def hook(event, args):
            if not active[0]:
                return
            if event == "open" and isinstance(args[0], (str, bytes)):
                seen.append(os.fsdecode(args[0]))
            elif event == "import" and len(args) > 1 and isinstance(args[1], str):
                seen.append(args[1])

        def source(path):
            """A module's cache read (or looked for) is a read of that module's source."""
            try:
                return importlib.util.source_from_cache(path) if path.endswith(".pyc") else path
            except ValueError:
                return path

        sys.addaudithook(hook)
        self.write("lib/Late.v", code("src", 40))             # a file this run writes
        self.put_far("lib/O.v", ANTHROPIC + code("far", 10))
        self.write("lib/Named.v", [ported(far("lib/O.v"))] + code("named", 10))   # it names lib/O.v of OTHER
        self.born(Copy=2, Late=3, Mine=2, Named=3, Own=2, Src=1, Tag=2)
        out = os.path.join(self.top, self.licence, "run.tsv")
        argv = [self.unit_file, "--top", self.top, out, "--apply"] + self.history_args()
        with mock.patch.object(sys, "argv", argv), mock.patch.object(sys, "dont_write_bytecode", True), \
                contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
            active[0] = True
            try:
                runpy.run_path(self.unit_file, run_name="__main__")
            finally:
                active[0] = False
        self.assertTrue(self.read("lib/Late.v").startswith(ANTHROPIC[0]))   # the run ran and wrote
        top = os.path.realpath(self.top) + os.sep
        unit = os.path.realpath(os.path.join(self.top, "projects", *self.unit)) + os.sep
        install = python_install()
        outside = {os.path.relpath(p, top) for p in (os.path.realpath(source(p)) for p in seen)
                   if not p.startswith(unit) and not p.startswith(install)}
        self.assertEqual(outside, {"dev/licence/made_from.py", far("lib/O.v", new=True)} | set(mf.READS),
                         "the files a run reads outside its unit: the generator, READS, and the file of another fuzz "
                         "target that a file it decides names (OSSV-552's R4)")

    def test_pr_yml_made_from_reads_names_dev_licence_and_reads(self):
        # the reach step of the made-from job holds the generator's reads on one shell line, read here as text
        with open(PR_YML, encoding="utf-8") as f:
            found = re.findall(r"^\s*MADE_FROM_READS='([^']*)'\s*$", f.read(), re.M)
        self.assertEqual(len(found), 1, "%s holds %d lines MADE_FROM_READS='...', not one: the made-from job must "
                                        "name dev/licence/ and %s" % (PR_YML, len(found), " ".join(mf.READS)))
        reads = found[0].split()
        self.assertEqual(len(reads), len(set(reads)), reads)
        self.assertEqual(set(reads), {"dev/licence/"} | set(mf.READS))


PR_YML = os.path.join(REPO, ".github", "workflows", "pr.yml")
STRIP_STEP = "a proof file of a unit with a licence record keeps Anthropic's copyright line (the strip check)"
# the rules that the strip step writes again, which this generator gives
STRIP_RULES = ("HEADER_LINES", "ANTHROPIC", "LICENCE", "PROGRAM")
# A step whose whole `run:` runs .github/scripts/pr/<name>.sh of the base's checkout holds its text in that file, byte
# for byte (Dispatch issue OSSV-841): the strip step is one.
SCRIPT_CALL = re.compile(
    r'run: exec bash --noprofile --norc -eo pipefail "\$GITHUB_WORKSPACE/base/(\.github/scripts/pr/[a-z0-9-]+\.sh)"')


def strip_steps():
    """The text of each step named STRIP_STEP in .github/workflows/pr.yml of this checkout, from its `- name:` line
    to the next step, and the text of the script it runs when its run is a script of .github/scripts/pr/; none when
    the file is not there or holds no such step (the public repository's pr.yml)."""
    if not os.path.isfile(PR_YML):
        return []
    with open(PR_YML, encoding="utf-8") as f:
        lines = f.read().split("\n")
    out = []
    for i, line in enumerate(lines):
        if line.strip() == "- name: " + STRIP_STEP:
            indent = line[:len(line) - len(line.lstrip())]
            end = next((j for j in range(i + 1, len(lines))
                        if lines[j].strip() and not lines[j].startswith(indent + " ")), len(lines))
            text = "\n".join(lines[i:end])
            m = SCRIPT_CALL.search(text)
            if m:
                with open(os.path.join(REPO, m.group(1)), encoding="utf-8") as f:
                    text += "\n" + f.read()
            out.append(text)
    return out


def regex_of(node):
    """The pattern that the call node `re.compile(<a string literal>[, <flags of re, joined by |>])` compiles;
    ValueError for a node of any other form."""
    def flags(x):
        if isinstance(x, ast.BinOp) and isinstance(x.op, ast.BitOr):
            return flags(x.left) | flags(x.right)
        if (isinstance(x, ast.Attribute) and isinstance(x.value, ast.Name) and x.value.id == "re"
                and isinstance(getattr(re, x.attr, None), re.RegexFlag)):
            return getattr(re, x.attr)
        raise ValueError("%s is not a flag of re" % ast.unparse(x))

    if not (isinstance(node, ast.Call) and ast.unparse(node.func) == "re.compile" and not node.keywords
            and 1 <= len(node.args) <= 2):
        raise ValueError("%s is not re.compile(<a string literal>[, <flags>])" % ast.unparse(node))
    pattern = ast.literal_eval(node.args[0])
    if not isinstance(pattern, str):
        raise ValueError("%s is not a string literal" % ast.unparse(node.args[0]))
    return re.compile(pattern, flags(node.args[1]) if len(node.args) == 2 else 0)


@unittest.skipUnless(strip_steps(), "this checkout's .github/workflows/pr.yml holds no strip step (the step %r of "
                                    "its lint job): the public repository's pr.yml has none" % STRIP_STEP)
class StripCheck(unittest.TestCase):
    """The strip step of the lint job of .github/workflows/pr.yml writes the rules of this generator again, since it
    runs no file of the change: its HEADER_LINES, ANTHROPIC, LICENCE and PROGRAM are the generator's.  Where the step
    is there, a constant that differs, or that this case cannot read, fails the case."""

    def test_strip_step_rules_are_the_generator_s(self):
        steps = strip_steps()
        self.assertEqual(len(steps), 1, "%s holds %d steps named %r, not one" % (PR_YML, len(steps), STRIP_STEP))
        lines = steps[0].split("\n")
        opens = [i for i, line in enumerate(lines) if line.strip() == "python3 - <<'EOF'"]
        self.assertEqual(len(opens), 1, "the strip step holds %d lines python3 - <<'EOF', not one" % len(opens))
        end = next((j for j in range(opens[0] + 1, len(lines)) if lines[j].strip() == "EOF"), None)
        self.assertIsNotNone(end, "the strip step's python3 - <<'EOF' has no line EOF")
        try:
            program = ast.parse(textwrap.dedent("\n".join(lines[opens[0] + 1:end])))
        except SyntaxError as e:
            self.fail("the strip step's program is not Python: %s" % e)
        given = {}
        for stmt in program.body:
            if (isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name)
                    and stmt.targets[0].id in STRIP_RULES):
                name = stmt.targets[0].id
                self.assertNotIn(name, given, "the strip step gives %s twice" % name)
                given[name] = stmt.value
        self.assertEqual(sorted(given), sorted(STRIP_RULES), "the strip step does not give each of %s"
                                                             % ", ".join(STRIP_RULES))
        try:
            header_lines = ast.literal_eval(given["HEADER_LINES"])
            theirs = {name: regex_of(given[name]) for name in STRIP_RULES[1:]}
        except ValueError as e:
            self.fail("a rule of the strip step cannot be read: %s" % e)
        self.assertEqual(header_lines, mf.HEADER_LINES, "HEADER_LINES")
        for name, regex in theirs.items():
            ours = getattr(mf, name)
            self.assertEqual((regex.pattern, regex.flags), (ours.pattern, ours.flags), name)


if __name__ == "__main__":
    unittest.main()


class CheckoutHistory(Tree):
    def test_jj_first_added_matches_git_and_refuses_a_failed_read(self):
        if shutil.which("jj") is None:
            self.skipTest("jj is required for checkout history")
        self.write("lib/A.v", ["Definition a := 1."])
        config = os.path.join(self.top, "jj.toml")
        with open(config, "w") as f:
            f.write('[user]\nname="test"\nemail="test@invalid"\n')
        env = dict(os.environ, JJ_CONFIG=config, GIT_CONFIG_GLOBAL=os.devnull)
        def command(*args):
            result = subprocess.run(args, env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            return result.stdout.strip()
        command("git", "-C", self.top, "init", "-q", "-b", "main")
        command("git", "-C", self.top, "add", ".")
        command("git", "-C", self.top, "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", "commit", "-qm", "first")
        workspace = self.top + "-jj-history"
        self.addCleanup(shutil.rmtree, workspace, True)
        command("jj", "git", "clone", "--no-colocate", self.top, workspace)
        expected = mf.first_added_git(self.top, self.layout)
        with mock.patch.dict(os.environ, env):
            self.assertEqual(mf.first_added_git(workspace, self.layout), expected)
        self.assertIn("lib/A.v", expected)
        stand = os.path.join(self.top, "stand")
        os.mkdir(stand)
        shim = os.path.join(stand, "jj")
        with open(shim, "w") as f:
            f.write("#!/bin/sh\nexit 37\n")
        os.chmod(shim, 0o755)
        with mock.patch.dict(os.environ, dict(env, PATH=stand + os.pathsep + env["PATH"])):
            with self.assertRaisesRegex(SystemExit, "jj read failed"):
                mf.first_added_git(workspace, self.layout)
        with mock.patch.dict(os.environ, env):
            self.assertEqual(mf.first_added_git(workspace, self.layout), expected)
