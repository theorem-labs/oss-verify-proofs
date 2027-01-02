#!/usr/bin/env python3
"""Tests of dev/licence/made_from.py, the one generator of every unit's made-from record.

Run: python3 -B -m unittest discover -s dev/licence -t dev/licence -v   (from the top of the checkout)

Every case builds a scratch checkout under tempfile.mkdtemp(), with the repository's layout: dev/licence/made_from.py
copied from the file beside this one (so an edit of it is what runs), tools/oft/rocq.py copied from the repository,
one unit with a unit file of the shape the generator accepts, images/dune, first-added.tsv and the .v files the case
needs.  The Fixture cases start from one file with Anthropic's lines, one copied from it with none (`made from`), one
with Anthropic's tag alone (its tag becomes MIT) and two written here, and a record made as each real record was, by one
run with --apply.  No case reads a real unit's record or proofs: the made-from job of pr.yml runs each unit's --check.
Each case that runs the command line holds its exit code to one of the codes of the generator's docstring.  Only --check
exits 3 (drift): when the record names no path twice, every row that differs is one a run gives again, and no such row
names a path that the record holds in a row a run does not give again (the cases of CheckC2).
"""
import contextlib
import importlib.util
import io
import itertools
import os
import random
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock

TEST_DATA = ("made_from.py", "/tools/oft/rocq.py")
TEST_NAMED = (".", "/dev", "/oft", "/projects", "/tools")

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))   # the checkout this file is in: it lives in dev/licence
SCRIPT = os.path.join(HERE, "made_from.py")
_spec = importlib.util.spec_from_file_location("licence_made_from", SCRIPT)
mf = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(mf)
mf.load_lexer(REPO)   # for the cases that call licence_comments, own_and_rest and unclosed directly

EXITS = {0, 1, 2, 3, 4, 5, 7}   # the exit codes of the generator's docstring; --check alone exits 3 (drift), 5 and 7
# the line --check prints after the rows that differ when the difference is drift (exit 3), and only then
DRIFT_SAYS = ("made_from.py --check: every row that differs is one a run gives again, for a file that the record "
              "holds in no row of another kind: `made_from.py --record` brings the record up to date")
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

    def test_code_check_on_an_mit_tag_write(self):
        # a write of the MIT tag is checked too: one that changed the file's code is refused, and nothing written
        self.files["Tag"] = [mf.APACHE_TAG] + code("tag", 10)
        self.tree()
        with mock.patch.object(mf, "MIT_TAG", mf.MIT_TAG + " Definition leak := tt."):
            rc, out = self.apply()
        self.assert_refused_before_any_write(rc, out, "the licence lines would change the code of")
        self.assertIn("lib/Tag.v", out)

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

    EXITS = ("import sys\n\n\nclass Exits(Exception):\n    def __str__(self):\n        sys.exit(0)\n\n\n"
             "class ExitingWord(str):\n    def __str__(self):\n        sys.exit(0)\n\n\n"
             "class ExitingText(Exception):\n    def __str__(self):\n        return ExitingWord('x')\n\n\n")


def derived(path):
    """derive_y.py's note of its first form, in a `Modified by` line, as curl/fuzz_fnmatch's copies carry it."""
    return ("(* Modified by Theorem Labs, 2026-11: derived from %s of this library by derive_y.py: module names "
            "A.Axyz -> AU.Yxyz. *)" % path)


def relocated(path):
    """A relocation's comment, as curl/fuzz_fnmatch's lib/A/Prog/ files open with it."""
    return "(* Relocated from %s (the plain image) to the ASan image (fuzz_demo.asan): module paths changed. *)" % path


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

    def case1(self, k=""):
        # a derive_y copy whose origin is younger than it by first-added.tsv, and a second Anthropic copy that holds
        # all of it, where the origin holds a third
        self.files(k, dict(Orig=3, Near=1, Copy=2),
                   Orig=ANTHROPIC + code(k + "a", 20), Near=ANTHROPIC + code(k + "a", 20) + code(k + "c", 40),
                   Copy=[derived("lib/%sOrig.v" % k)] + code(k + "a", 20) + code(k + "c", 40))


class NamedOrigin(Cases):
    """A file that names its origin takes it, with no score and no age test, and what a tagged file or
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

    def test_case_7_an_origin_with_the_mit_tag_names_none(self):
        a = code("a", 40)
        self.files("", dict(Orig=1, M=2, P=2), Orig=ANTHROPIC + a, M=[mf.MIT_TAG] + a, P=[relocated("lib/M.v")] + a)
        rows, _ = self.out()
        self.assertNotIn("lib/M.v", rows)   # a file the run does not decide
        self.assertEqual(rows["lib/P.v"][5:7], ["lib/Orig.v", "made from (block)"])
        self.assertEqual(rows["lib/P.v"][3], "40")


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


class BuildRecordCounts(Fixture):
    """--check holds the counts of Rocq files that the unit's build record states (build_record_counts) to the tree: a
    file of a program's instruction words added, and the record left as it was, fails the check (exit 1), naming each
    count, though the made-from record itself still matches."""

    def record_says(self, anth, files, program):
        """The unit's build record, both files, stating ANTH of FILES Rocq files and PROGRAM files of instruction words,
        each sentence wrapped where a YAML block would wrap it."""
        said = (f"origin: written here. {anth} of its {files} Rocq files carry\n    Anthropic's licence header.\n"
                f"licence: Apache-2.0 OR MIT for the {anth} files that carry Anthropic's licence header; MIT for the "
                f"other\n    files, except the {program} proof files whose first line says that they state or restate "
                "instruction\n    words of the task's compiled program\n")
        self.put(self.root + "/provenance/PROVENANCE.yaml", "proofs:\n  " + said)
        self.put(self.root + "/provenance/PROVENANCE.md", said.replace("\n    ", " "))

    def test_a_count_of_files_with_anthropic_s_lines_that_is_not_the_tree_s_fails(self):
        self.record_says(3, 5, 0)
        rc, out = self.check()
        self.assertEqual(rc, 7, out)
        self.assertIn("provenance/PROVENANCE.yaml:4: 'for the 3 files that carry Anthropic's licence header', the tree "
                      "holds 2", out)


class Differs(Fixture):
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

    def test_left_bare_declaration_taken_away(self):
        """Exit 1, not drift: the run's row is `made from (block)`."""
        bare = self.row("lib/Bare.v")
        self.declare()
        out = self.assert_check(1, ["- " + bare, "+ " + self.undeclared()])
        self.assertIn("the `+` rows of lib/Bare.v are decisions --apply carries out", out)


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

    def test_unit_file_changed_fixed_block_line(self):
        self.refused(self.good.replace("    sys.exit(4)\n", "    sys.exit(1)\n"), "is not line 17 of the fixed block")


if __name__ == "__main__":
    unittest.main()
