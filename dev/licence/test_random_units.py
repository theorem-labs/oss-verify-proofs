#!/usr/bin/env python3
"""Random units through dev/licence/made_from.py: one unit's record is the same in any order of its files, with the
index shortcut on or off and under two hash seeds, and `--check` passes right after `--apply`.

Run: python3 -B -m unittest discover -s dev/licence -t dev/licence -v   (from the top of the checkout: the first 35
cases).  The long form, 3,000 cases, from the top of the checkout:
    MADE_FROM_RANDOM_UNITS=3000 python3 -B -m unittest discover -s dev/licence -t dev/licence -p test_random_units.py -v

Each case writes, in a scratch checkout as test_made_from.Tree makes it, a unit of 6 to 11 files: blocks of code
shared between files (whole or a slice), headers of every kind (Anthropic's lines, none, Anthropic's tag alone,
Modified by alone, the MIT tag), named origins (a Relocated from line or a derive_y line, to any file, cycles
included), history rows (to any file, some never licensed), a left-bare row, and random first-added times; and in
about half the cases a second fuzz target beside the unit (test_made_from.OTHER) of 2 to 4 files, some with
Anthropic's lines and some without, which notes of some of the unit's files name (a Relocated from line, or a line
that holds copied from with or without by derive_y.py; the path in either layout, with or without a commit after
it), one or two each, some of them a path where no file is, and a file of it named by more than one.  Each case holds:
- licensed_in_order on the files in path order, reversed and three shuffles, each with the shortcut on and off, gives
  one result;
- every `made from` chain of sources ends at a file with Anthropic's lines before the run, of the unit or of the
  second fuzz target, and returns to no file of it (test_made_from.chains);
- a `made from (named origin)` row's source is the file's named origin, and a `made from (history...)` row's source is
  its history row's source;
- a file that names exactly one file that is there, of its unit or of the second fuzz target, when that is a file of
  the second fuzz target with Anthropic's copyright line, has a `made from (named origin)` row whose source is that
  file, spelled proofs/<p>/<h>/<rest>, unless a history row decides it (OSSV-552's R4);
- `made_from.py <record> --apply` exits 0, and `--check` right after it exits 0: each row that a run on --apply's own
  output gives again is --apply's row (a file --apply gave Anthropic's lines is decided by no run after it);
- every fifth case, the command line run twice, with PYTHONHASHSEED 1 and 2, writes two OUT files equal byte for byte;
- the case ends within HANG seconds, where the platform has SIGALRM, and each command line run of it within HANG
  seconds, the two runs a --check starts among them: a case over it is a run that does not end.
And of the first 35 cases, when a run reaches each of them, at least 10 hold a row `made from (block)`, `made from
(share)` or `made from (run of N)`: the measure (OSSV-552's R1) finds files made from a source, and one too strict to
find any fails.

The cases are deterministic: case n's unit and its three shuffles come from random.Random(n) alone, and no case reads
what the one before it left.  So on one Python a run of N cases is the first N of every longer run, and a failure's
subtest names the case, which fails the same way in every run that reaches it.
"""
import contextlib
import io
import os
import random
import shutil
import signal
import unittest

import test_made_from as t
from test_made_from import ANTHROPIC, MULTI, OWN, code, derived, far, mf, relocated

TEST_DATA = ("made_from.py", "/tools/oft/rocq.py")
TEST_NAMED = (".", "/projects")

CASES = int(os.environ.get("MADE_FROM_RANDOM_UNITS", "35"))
# seconds per case: well over the slowest of the first 3,000 (1.1 s where they were measured), and short, since a run
# that does not end is stopped only by this limit: a case over it fails (its SIGALRM).  Each command line run of a case
# is given timeout=HANG too.  The case's alarm comes before that limit, so what the argument does is put the command in
# a session of its own (test_made_from.Tree.cli starts one only for a timed command): the alarm, or an outer timeout's
# SIGTERM, unwinding through Tree.cli, then kills the command's whole process group, the two runs a --check starts
# among them, where an untimed command would be killed alone; and where the platform has no SIGALRM, the argument is
# the limit of each command.
# (Before its guard, the walk of named origins that never ended grew a list by some 37 MiB/s, near 1.1 GiB in 30 s;
# now it stops with a Fault.)
HANG = 30
HEADERS = ("anthropic", "none", "tag", "own", "mit")
FAR_HEADS = ("anthropic", "anthropic", "none", "mit")   # the licence lines of a file of the second fuzz target
# of the first MEASURED_CASES cases, at least MEASURED_MIN hold a row of the measure that is `made from`
MEASURED_MIN = 10
MEASURED_CASES = 35


class RandomUnits(t.Cases):
    """The cases of the module docstring, one unit after another in one scratch checkout."""

    def build(self, rnd, n):
        stems = ["F%d" % i for i in range(n)]
        blocks = [code("b%d" % i, rnd.choice((6, 7, 12, 20, 31, 45))) for i in range(rnd.randint(2, 5))]
        heads, origins, texts = {}, {}, {}
        for s in stems:
            heads[s] = rnd.choices(HEADERS, weights=(3, 4, 1, 1, 1))[0]
        if "anthropic" not in heads.values():   # --check refuses a unit with no file with Anthropic's lines (exit 4)
            heads[rnd.choice(stems)] = "anthropic"
        for s in stems:
            body = []
            for b in rnd.sample(blocks, rnd.randint(0, min(3, len(blocks)))):
                if rnd.random() < 0.6:
                    body += b
                else:
                    i = rnd.randint(0, max(0, len(b) - 6))
                    body += b[i:i + rnd.randint(6, len(b))]
            body += code("own" + s, rnd.randint(0, 12))
            header = {"anthropic": ANTHROPIC, "none": [], "tag": [mf.APACHE_TAG], "own": [OWN],
                      "mit": [mf.MIT_TAG]}[heads[s]]
            note = []
            if heads[s] in ("none", "tag", "own") and rnd.random() < 0.5:
                o = rnd.choice([x for x in stems if x != s] + ["Gone"])
                origins[s] = o
                note = [relocated("lib/%s.v" % o) if rnd.random() < 0.5 else derived("lib/%s.v" % o)]
            texts[s] = header + note + body + ["Definition %s_end := 0." % s.lower()]
        times = {s: rnd.randint(1, 4) for s in stems}
        decided = [s for s in stems if heads[s] in ("none", "tag", "own")]
        for s in decided:
            if rnd.random() < 0.3:
                self.named.append(("lib/%s.v" % s, "lib/%s.v" % rnd.choice([x for x in stems if x != s])))
        bare = [s for s in decided if heads[s] == "none" and s not in origins]
        if bare and rnd.random() < 0.3:
            self.declared.append(("lib/%s.v" % rnd.choice(bare), "ours: written here"))
        # last, so that the draws above give the unit they gave before there was a second fuzz target
        self.stems, self.unit_origins = stems, origins
        self.far_named, self.far_heads = {}, {}
        if rnd.random() < 0.5:
            self.far_named, self.far_heads = self.second_target(rnd, stems, heads, texts)
        self.files("", times, **texts)

    def second_target(self, rnd, stems, heads, texts):
        """A second fuzz target, test_made_from.OTHER, of 2 to 4 files, some with Anthropic's lines and some without,
        and notes that name them in some of the files a run decides (texts, changed in place; none in a file left
        bare): ({stem: the files of OTHER that its notes name and that are there, as a row spells them}, {file of OTHER:
        its kind of licence lines, of FAR_HEADS})."""
        far_heads = {"O%d" % i: rnd.choice(FAR_HEADS) for i in range(rnd.randint(2, 4))}
        for o, head in sorted(far_heads.items()):
            lines = {"anthropic": ANTHROPIC + (MULTI if rnd.random() < 0.3 else []), "none": [], "mit": [mf.MIT_TAG]}
            self.put_far("lib/%s.v" % o, lines[head] + code("far" + o, rnd.randint(3, 12)))
        declared = {p for p, _reason in self.declared}
        named = {}
        for s in stems:
            if heads[s] not in ("none", "tag", "own") or "lib/%s.v" % s in declared or rnd.random() < 0.5:
                continue
            picks = rnd.sample(sorted(far_heads) + ["Gone"], rnd.choice((1, 1, 2)))
            notes = [self.note(rnd, far("lib/%s.v" % o, new=rnd.random() < 0.3)) for o in picks]
            # a tagged file's tag stays its first line; a file of Modified by lines alone takes the notes below them or
            # above them (a file the generator before OSSV-552 did not decide)
            at = 1 if heads[s] == "tag" or (heads[s] == "own" and rnd.random() < 0.5) else 0
            texts[s][at:at] = notes
            named[s] = sorted(far("lib/%s.v" % o) for o in picks if o != "Gone")
        return named, far_heads

    @staticmethod
    def note(rnd, path):
        """A note that names path: a Relocated from comment, or a Modified by line that holds copied from, with by
        derive_y.py after it or without; with or without a commit after the path."""
        after = rnd.choice(("", "", " at c0ffee1", " at c0ffee123456", " (at c0ffee123456)", " at commit deadbeef012"))
        return rnd.choice(("(* Relocated from %s%s by port_core onto demo/fuzz_demo (asan). *)",
                           "(* Modified by Theorem Labs, 2026-10: copied from %s%s by hand. *)",
                           "(* Modified by Theorem Labs, 2026-11: copied from %s%s, its module names changed by "
                           "derive_y.py. *)")) % (path, after)

    def one(self, case):
        """Case case, held to the module docstring's assertions: whether a row of it is the measure's and `made from`
        (block, share or a run)."""
        rnd = random.Random(case)
        for tree in (os.path.join(self.top, self.root, "lib"), os.path.join(self.top, "projects", t.OTHER[0])):
            if os.path.isdir(tree):
                shutil.rmtree(tree)   # the case before's unit and second fuzz target, as its --apply left them
        self.times, self.named, self.declared = {}, [], []
        self.build(rnd, rnd.randint(6, 11))
        self.finish()
        # the progress lines licensed_in_order and named_origins print: the test prints nothing when it passes
        with contextlib.redirect_stderr(io.StringIO()):
            first = None
            # shuffles of the case's own: three fixed seeds would give every unit of n files the same three orders
            for order in ("path", "reversed") + tuple(rnd.randrange(1 << 30) for _ in range(3)):
                for shortcut in (True, False):
                    got = self.direct(order, shortcut)
                    if first is None:
                        first = got
                    elif got != first:
                        diff = sorted(p for p in set(got[0]) | set(first[0]) if got[0].get(p) != first[0].get(p))
                        self.fail("order %r shortcut %r differs from path order in %s: %s vs %s"
                                  % (order, shortcut, diff, [first[0].get(p) for p in diff],
                                     [got[0].get(p) for p in diff]))
            u = mf.Unit(self.top, self.layout)
            # the files with Anthropic's lines before the run: the unit's, and those of the second fuzz target, which a
            # chain of named origins can end at (OSSV-552's R4)
            before = set(u.anthropic) | {far("lib/%s.v" % o) for o, head in self.far_heads.items()
                                         if head == "anthropic"}
            origins = mf.named_origins(u, mf.to_decide(u)[1])[0]
        history = dict(self.named)
        t.chains({p: [p, r[0], r[1], r[2], r[3], r[4] or "-", r[5]] for p, r in first[0].items()}, before)
        for p, r in first[0].items():
            if r[5] == mf.NAMED:
                self.assertEqual(r[4], origins.get(p), "%s: a `made from (named origin)` row's source" % p)
            elif r[5].startswith("made from (history"):
                self.assertEqual(r[4], history.get(p), "%s: a `made from (history...)` row's source" % p)
        for s, names in sorted(self.far_named.items()):
            # computed from what the case built: the files the notes of lib/<s>.v name that are there
            p = "lib/%s.v" % s
            there = set(names) | ({"lib/%s.v" % self.unit_origins[s]} if self.unit_origins.get(s) in self.stems
                                  else set())
            if len(there) != 1 or len(names) != 1 or self.far_heads[names[0].rsplit("/", 1)[1][:-2]] != "anthropic":
                continue
            self.assertIn(p, first[0], "%s names %s alone, a file of another fuzz target with Anthropic's copyright "
                                       "line: a run decides it" % (p, names[0]))
            r = first[0][p]
            if p in history and r[5].startswith("made from (history"):
                continue   # a history row that decides the file comes first; its source is held above
            self.assertEqual(r[4:6], (names[0], mf.NAMED), "%s names %s alone, a file of another fuzz target with "
                                                           "Anthropic's copyright line: it takes it as its source with "
                                                           "no score" % (p, names[0]))
        measured = any(r[5] in ("made from (block)", "made from (share)") or r[5].startswith("made from (run of ")
                       for r in first[0].values())
        if case % 5 == 0:
            self.outs_under_two_hash_seeds(timeout=HANG)
        # review round 2's property: each row that a run on --apply's own output gives again is --apply's row, so
        # --check passes right after --apply (the record is the OUT of the --apply run)
        rc, out = self.cli(self.layout.record, "--apply", *self.history_args(), timeout=HANG)
        self.assertEqual(rc, 0, "--apply exits %d: every comment of a random unit closes and every file's licence "
                                "lines stand in its first lines, so what --apply refuses to write is the run's own "
                                "decision:\n%s" % (rc, out))
        rc, out = self.check(timeout=HANG)
        self.assertEqual(rc, 0, "--check after --apply exits %d:\n%s" % (rc, out))
        return measured

    def test_random_units(self):
        alarm = hasattr(signal, "SIGALRM")
        if alarm:
            def hang(_signum, _frame):
                raise AssertionError("a case ran over %d s: the run does not end" % HANG)

            self.addCleanup(signal.signal, signal.SIGALRM, signal.signal(signal.SIGALRM, hang))
        measured, failed = 0, False
        for case in range(CASES):
            failed = True
            with self.subTest(case=case):
                if alarm:
                    signal.alarm(HANG)
                try:
                    if self.one(case) and case < MEASURED_CASES:
                        measured += 1
                finally:
                    if alarm:
                        signal.alarm(0)
                failed = False
            # the first failing case is the one to read; and when the run does not end, each later case would take
            # HANG seconds too
            if failed:
                break
        if not failed and CASES >= MEASURED_CASES:
            self.assertGreaterEqual(measured, MEASURED_MIN, "%d of the first %d cases hold a row `made from (block)`, "
                                                            "`made from (share)` or `made from (run of N)`, fewer than "
                                                            "%d: the measure finds too few files made from a source"
                                                            % (measured, MEASURED_CASES, MEASURED_MIN))


if __name__ == "__main__":
    unittest.main()
