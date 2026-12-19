"""pack.py: how oft plan deals units into check jobs, how many CPUs a job's check gets, and which units no hosted job
can be planned to check."""
import collections
import contextlib
import functools
import json
import math
import os
import random
import tempfile
import unittest
from unittest import mock

from oft import facts, pack
from oft.tests import helpers
from oft.tests.helpers import REPO, internal_paths

# The fuzz targets are under projects/, beside tools/.  tools/oft alone (the runner image's copy, whose build runs these
# tests) has no projects/, so there it has no unit of a tree to count.
HAVE_PROJECTS = os.path.isdir(os.path.join(REPO, "projects"))
NO_PROJECTS = "no projects/ around tools/oft: the runner image holds tools/oft alone"
NOT_INTERNAL = ("no path of release_tree.INTERNAL outside tools/: a release's tree, whose counts of sweep-times.tsv "
                "are those of the units its cut carries")


@functools.cache
def tree_units():
    """The units this tree has, as the release cut counts the units it carries (`carried` in release_tree.plan: each
    fuzz target of the tree's facts).  release_tree.cut_pack_data keeps the readings and the sizes of those units and
    of no other unit.  So a release has the rows of fewer units than this repository.  In a release's tree a count of
    rows is the tree's own count (carried_readings); in this repository's tree (helpers.internal_paths) it is a fixed
    number."""
    return frozenset("%s/%s" % (h.project.name, h.name) for h in facts.load(REPO).harnesses())


def carried_readings():
    """The readings of templates/sweep-times.tsv (pack.read_sweep_times) of the units this tree has (tree_units)."""
    units = tree_units()
    return tuple(r for r in pack.read_sweep_times() if r[0] in units)


def skip_outside_this_repository(test):
    """Skips TEST, with the reason, where the counts of sweep-times.tsv are not fixed numbers: where tools/oft stands
    alone, and in a release's tree (helpers.internal_paths)."""
    if not HAVE_PROJECTS:
        test.skipTest(NO_PROJECTS)
    if not internal_paths():
        test.skipTest(NOT_INTERNAL)


@contextlib.contextmanager
def a_reading_lost(test, lost):
    """Inside the block, pack reads a copy of templates/sweep-times.tsv without the line of LOST, one of the readings of
    read_sweep_times: the mutant of a row lost from the file.  read_sweep_times takes the path of the file as its
    default argument, so the patch is of that default.  sweep(), times() and carried_readings then read the copy too.
    The copy is in a temporary directory that the block removes."""
    with open(pack.SWEEP_TIMES_TSV, encoding="utf-8") as f:
        lines = pack.table_lines(f.read(), pack.SWEEP_TIMES_COLUMNS, pack.SWEEP_TIMES_TSV)
    # sweep() refuses a unit read twice in one run, so the unit and the run name one line
    kept = [line for line, cells in lines if cells is None or cells[:2] != list(lost[:2])]
    test.assertEqual(len(kept), len(lines) - 1, lost)
    with tempfile.TemporaryDirectory(prefix="oft-pack-") as tmp:
        path = os.path.join(tmp, "sweep-times.tsv")
        with open(path, "w", encoding="utf-8") as f:
            f.write("".join(kept))
        with mock.patch.object(pack.read_sweep_times, "__defaults__", (path,)):
            yield


RUN = "cluster/20261107t222300z-b2f735"
LATER = "cluster/20261108t181007z-ad5fe9"
HEAD = "unit\trun\tseconds\tcpus\n"


def corpus_table(test, rows):
    """A corpus check table in the shape of dev/stream/data/corpus-checks.tsv, in a temporary directory the test
    removes: a comment, the header, then one tab-separated row for each of ROWS, given as (unit, job, result) in file
    order.  Returns its path."""
    tmp = tempfile.TemporaryDirectory(prefix="oft-pack-")
    test.addCleanup(tmp.cleanup)
    path = os.path.join(tmp.name, "corpus-checks.tsv")
    with open(path, "w", encoding="utf-8") as f:
        f.write("# a stand-in corpus check table\nrun\trun_commit\tunit\tkey\tjob\tresult\n")
        for unit, job, result in rows:
            f.write("\t".join(("corpus-0123abcd-20261107T1742Z", "0" * 40, unit, "1" * 64, job, result)) + "\n")
    return path


class Shards(unittest.TestCase):
    def test_the_longest_units_go_to_separate_jobs_and_the_rest_fill_every_job(self):
        times = {"a/1": 200, "a/2": 150, "a/3": 100, "a/4": 90}
        table = {u: (10, 30.0, 16) for u in times}
        cheap = ["c/%02d" % i for i in range(10)]
        got = pack.shards(list(times) + cheap, 3, set(times), table, times)
        # longest first, each to the least-loaded job: 200 | 150 | 100 + 90
        self.assertEqual([[u for u in s if u.startswith("a/")] for s in got], [["a/1"], ["a/2"], ["a/3", "a/4"]])
        self.assertEqual(sorted(u for s in got for u in s), sorted(list(times) + cheap))
        self.assertTrue(all(got))
        self.assertTrue(all(s == sorted(s) for s in got))

    def test_equal_times_give_no_job_more_than_its_share_of_proved_units(self):
        for p, n in ((7, 20), (20, 20), (45, 20), (61, 7)):
            with self.subTest(p=p, n=n):
                proved = ["p/%03d" % i for i in range(p)]
                got = pack.shards(proved + ["r/%04d" % i for i in range(500)], n, set(proved), {},
                                  {u: 10 for u in proved})
                self.assertLessEqual(max(sum(u in proved for u in s) for s in got), math.ceil(p / n))

    def test_the_jobs_depend_on_the_units_not_on_their_order(self):
        times = {"a/%d" % i: 10 * (i % 7) + 5 for i in range(30)}
        table = {u: (10, 30.0, 16) for u in times}
        units = list(times) + ["z/%d" % i for i in range(40)] + ["m/untimed"]
        proved = set(times) | {"m/untimed"}
        first = pack.shards(units, 6, proved, table, times)
        for seed in range(5):
            shuffled = list(units)
            random.Random(seed).shuffle(shuffled)
            self.assertEqual(pack.shards(shuffled, 6, proved, table, times), first)

    def test_a_job_per_unit_leaves_no_job_empty(self):
        got = pack.shards(["a/1", "b/1", "b/2"], 3, {"a/1"}, {"a/1": (300, 30.0, 16)}, {"a/1": 300})
        self.assertEqual(got, [["a/1"], ["b/1"], ["b/2"]])

    def test_a_unit_given_fewer_cpus_has_no_other_proved_unit_in_its_job(self):
        table = {"l/paintcmap": (53, 101.5, 8), "o/hashtable": (145, 68.1, 11), "c/rgb": (216, 83.9, 16),
                 "a/1": (60, 10.0, 16), "a/2": (50, 10.0, 16), "a/3": (40, 10.0, 16)}
        times = {"l/paintcmap": 122, "o/hashtable": 145, "c/rgb": 200, "a/1": 60, "a/2": 50, "a/3": 40}
        cheap = ["r/%d" % i for i in range(9)]
        got = pack.shards(list(table) + cheap, 4, set(table), table, times)
        proved = [[u for u in s if u in table] for s in got]
        self.assertEqual(proved, [["o/hashtable"], ["l/paintcmap"], ["c/rgb"], ["a/1", "a/2", "a/3"]])
        self.assertEqual([pack.job_cpus(s, table) for s in got], [11, 8, 0, 0])
        # with no job to spare for the others, the limited units are dealt like any other
        got = pack.shards(["l/paintcmap", "o/hashtable", "c/rgb"], 2, set(table), table, times)
        self.assertEqual(got, [["c/rgb"], ["l/paintcmap", "o/hashtable"]])


class Cap(unittest.TestCase):
    """A shard is never shorter than its longest unit, so a unit over the cap takes a job to itself and the units
    under it stay evenly spread: run 42556340137's shard 29 held a unit of 236 minutes that no table listed,
    with 58 others, and was cancelled at the 6-hour limit."""

    TIMES = {"big/one": 236, "a/1": 100, "a/2": 90, "a/3": 80, "a/4": 70, "a/5": 60, "a/6": 50}
    TABLE = {u: (10, 30.0, 16) for u in TIMES}

    def test_a_unit_over_the_cap_gets_a_job_of_its_own_and_the_rest_stay_balanced(self):
        got = pack.shards(list(self.TIMES), 4, set(self.TIMES), self.TABLE, self.TIMES, cap=210)
        self.assertEqual(got[0], ["big/one"])
        load = [sum(self.TIMES[u] for u in s) for s in got[1:]]
        self.assertEqual(sorted(load), [150, 150, 150])
        self.assertTrue(all(x <= 210 for x in load), load)

    def test_under_the_cap_a_long_unit_shares_its_job_like_any_other(self):
        """The cap is what holds a job to its planned length: with two jobs and no cap to speak of, the longest
        unit takes two of the small ones with it (356 minutes), and at 210 it does not."""
        units, n = list(self.TIMES), 2
        loose = pack.shards(units, n, set(self.TIMES), self.TABLE, self.TIMES, cap=300)
        self.assertEqual(loose, [["a/4", "a/6", "big/one"], ["a/1", "a/2", "a/3", "a/5"]])
        tight = pack.shards(units, n, set(self.TIMES), self.TABLE, self.TIMES, cap=210)
        self.assertEqual(tight, [["big/one"], ["a/1", "a/2", "a/3", "a/4", "a/5", "a/6"]])

    def test_an_untimed_proved_unit_gets_a_job_of_its_own_before_any_timed_one(self):
        times = dict(self.TIMES)
        del times["big/one"]
        got = pack.shards(list(self.TIMES), 4, set(self.TIMES), self.TABLE, times, cap=210)
        self.assertEqual(got[0], ["big/one"])
        self.assertEqual(pack.unmeasured(list(self.TIMES), set(self.TIMES), times), ["big/one"])

    def test_an_untimed_unit_counts_as_the_longest_timed_one_when_no_job_can_be_spared(self):
        """Two jobs, three proved units, one untimed: it is dealt like any other, at the longest time there is, so
        it never shares a job with another heavy unit."""
        times = {"a/1": 100, "a/2": 90}
        got = pack.shards(["a/1", "a/2", "u/untimed"], 2, {"a/1", "a/2", "u/untimed"},
                          {u: (10, 30.0, 16) for u in ("a/1", "a/2", "u/untimed")}, times, cap=50)
        self.assertEqual(got, [["a/1", "a/2"], ["u/untimed"]])

    def test_how_many_jobs_the_timed_units_need(self):
        """One job for each unit that takes a job to itself, and `cap` of the rest in each of the others."""
        times = {"big/one": 236, "a/1": 100, "a/2": 90, "a/3": 80, "a/4": 70, "a/5": 60, "a/6": 50}
        table = {u: (10, 30.0, 16) for u in times}
        # 236 alone, then 450 at 210 a job: one job and three
        self.assertEqual(pack.jobs_needed(table, times, cap=210), 1 + 3)
        # nothing above a cap of 300, and 686 at 300 a job: three jobs, none of them one unit's own
        self.assertEqual(pack.jobs_needed(table, times, cap=300), 3)
        # a unit the table limits on CPUs takes a job to itself whatever its time: 50 out, 636 at 300 a job
        limited = dict(table, **{"a/6": (10, 30.0, 8)})
        self.assertEqual(pack.jobs_needed(limited, times, cap=300), 1 + 3)
        self.assertEqual(pack.jobs_needed({}, {}, cap=210), 0)


class Cpus(unittest.TestCase):
    def test_a_job_gets_the_fewest_cpus_the_table_gives_its_units(self):
        table = {"l/paintcmap": (53, 101.5, 8), "o/hashtable": (145, 68.1, 11), "c/rgb": (216, 83.9, 16)}
        self.assertEqual(pack.job_cpus(["c/rgb", "l/paintcmap", "x/unlisted"], table), 8)
        self.assertEqual(pack.job_cpus(["c/rgb", "o/hashtable"], table), 11)

    def test_a_job_whose_units_all_passed_at_full_width_is_not_held_to_the_table_s_most(self):
        """0 means every CPU of the runner, so a larger runner (vars.PROOF_RUNNER) is not held to 16."""
        table = {"l/paintcmap": (53, 101.5, 8), "c/rgb": (216, 83.9, 16), "z/other": (10, 1.0, 16)}
        self.assertEqual(pack.job_cpus(["c/rgb", "z/other"], table), 0)
        self.assertEqual(pack.job_cpus(["x/unlisted"], table), 0)
        self.assertEqual({pack.job_cpus([u], pack.load()) for u in pack.load()}, {0, 8, 11})


class Table(unittest.TestCase):
    def test_the_tracked_table_loads_with_the_measured_16_core_outcomes(self):
        table = pack.load()
        self.assertGreater(len(table), 0)
        for unit in table:
            self.assertEqual(unit.count("/"), 1, unit)
        # out of memory at 16 CPUs (exit 137), and swapping at 16: fewer; passed at 16: 16
        self.assertEqual(table["leptonica/paintcmap_fuzzer"][2], 8)
        self.assertEqual(table["openssl/hashtable"][2], 11)
        for unit in ("cgif/cgif_rgb_fuzzer", "leptonica/graymorph_fuzzer"):
            self.assertEqual(table[unit][2], 16, unit)

    def test_a_unit_listed_twice_or_a_value_that_is_not_positive_is_refused(self):
        for rows in (["a/b\t5\t1.0\t16", "a/b\t6\t1.0\t16"], ["a/b\t0\t1.0\t16"], ["a/b\t5\t0\t16"],
                     ["a/b\t5\tnan\t16"], ["a/b\t5\t1.0\t0"]):
            with self.subTest(rows=rows):
                with tempfile.NamedTemporaryFile("w", suffix=".tsv", delete=False) as f:
                    f.write("unit\tminutes\tpeak_gib\tcpus\n" + "\n".join(rows) + "\n")
                try:
                    with self.assertRaises(ValueError):
                        pack.load(f.name)
                finally:
                    os.unlink(f.name)


class SweepTimes(unittest.TestCase):
    def assert_the_units_of_this_tree(self, rows, measured=None):
        """ROWS (sweep()'s) has one row for each unit with a reading, and MEASURED (times()'s), given, one time for
        each unit with a finished reading.  In this repository's tree (helpers.internal_paths) these counts, and the
        count of the readings of sweep-times.tsv, are fixed numbers that come from no file, so a row lost from the file
        fails here, also the row of a unit with two readings whose other reading stays its best
        (test_a_lost_reading_fails_the_counts_of_this_repository).  In a release's tree they are the counts of the
        readings of the units that the cut carries (carried_readings): the cut writes the file for those units alone,
        and its own tests (test_release_tree.CutPackData) guard it.  That count is a subtest, and it is skipped where
        tools/oft stands alone."""
        if internal_paths():
            # a change of sweep-times.tsv changes these numbers in the same pull request
            self.assertEqual(len(pack.read_sweep_times()), 175)
            self.assertEqual(len(rows), 95)
            if measured is not None:
                self.assertEqual(len(measured), 92)
            return
        with self.subTest("the units of this tree"):
            if not HAVE_PROJECTS:
                self.skipTest(NO_PROJECTS)
            readings = carried_readings()
            self.assertEqual(len(rows), len({unit for unit, _run, _m, _o in readings}))
            if measured is not None:
                self.assertEqual(len(measured), len({unit for unit, _run, _m, o in readings if o == "finished"}))

    def test_the_tracked_readings_are_well_formed_and_give_one_row_a_unit(self):
        """Every reading is well formed and every unit gets one row.  Which units they are is not written out
        here: tools/oft/tests ships, and a shipped file that names a fuzz target says it exists, which is what a
        hold withholds (release_tree.cut_pack_data takes the readings themselves out of the cut).  How many readings
        and units there are is written out for this repository's tree alone (assert_the_units_of_this_tree): the cut
        keeps the readings of the units it carries, so a release has fewer, and there the counts come from those units
        (tree_units)."""
        rows, measured = pack.sweep(), pack.times()
        self.assert_the_units_of_this_tree(rows, measured)
        readings = pack.read_sweep_times()
        witnessed = {(u, m, o) for u, _run, m, o in readings}
        for unit, (minutes, outcome) in rows.items():
            self.assertEqual(unit.count("/"), 1, unit)
            self.assertGreater(minutes, 0, unit)
            self.assertIn(outcome, ("finished", "cut"), unit)
            self.assertIn((unit, minutes, outcome), witnessed)
        for unit, _run, minutes, outcome in readings:
            selected_minutes, selected_outcome = rows[unit]
            if outcome == "finished":
                self.assertEqual(selected_outcome, "finished", unit)
            if outcome == selected_outcome:
                self.assertGreaterEqual(selected_minutes, minutes, unit)
        self.assertEqual(measured, {u: m for u, (m, o) in rows.items() if o == "finished"})
        cut = sorted(u for u, (_m, o) in rows.items() if o == "cut")
        self.assertEqual([u for u in cut if u in measured], [])
        # A release drops whole units' readings, so only the internal corpus has these fixed extrema.
        if not internal_paths():
            return
        self.assertEqual(len(cut), 3)
        self.assertEqual(sorted(m for u, (m, _o) in rows.items() if u in cut), [152, 342, 347])
        # the longest readings, which set what one shard cannot go below
        self.assertEqual(sorted(measured.values())[-3:], [259, 260, 302])

    def test_a_lost_reading_fails_the_counts_of_this_repository(self):
        """The mutant control of assert_the_units_of_this_tree, in this repository's tree (helpers.internal_paths):
        with sweep-times.tsv as it is, each test that counts its rows passes, and with a copy that lost one reading,
        each one fails.  Two readings are lost, each in a copy of its own.  The first is the first reading of a unit
        that the file reads once, and whose check finished: the copy has one reading, one unit and one finished unit
        fewer.  The second is the first reading of a unit that the file reads twice, whose other reading stays its
        best: the copy has one reading fewer, and its rows are the rows of the file.  No other assertion of those
        tests sees either loss.  Counts taken from the file itself (carried_readings) fall with it, so they pass each
        copy, and counts of rows alone pass the second: this control then fails."""
        skip_outside_this_repository(self)
        tests = (self.test_the_tracked_readings_are_well_formed_and_give_one_row_a_unit,
                 self.test_a_longer_cut_reading_changes_no_derived_row)
        for test in tests:
            test()
        readings, rows = pack.read_sweep_times(), pack.sweep()
        read = collections.Counter(unit for unit, _run, _m, _o in readings)
        once = [r for r in readings if read[r[0]] == 1 and r[3] == "finished"]
        self.assertTrue(once, "no unit of sweep-times.tsv has one reading alone, a finished one")
        twice = [r for i, r in enumerate(readings)
                 if read[r[0]] == 2 and pack.sweep(readings[:i] + readings[i + 1:]) == rows]
        self.assertTrue(twice, "no unit of sweep-times.tsv has two readings, one of which is not its best")
        for case, lost in (("a unit read once", once[0]), ("a unit read twice", twice[0])):
            with a_reading_lost(self, lost):
                for test in tests:
                    with self.subTest(case, test=test.__name__), self.assertRaises(AssertionError):
                        test()

    def test_a_finished_reading_beats_a_longer_cut_one(self):
        """A cut job gives a floor and never a time, so it never sets a unit's minutes where some run finished
        the check, and never labels such a row `finished` with its own figure (the second review of #2477)."""
        self.assertEqual(pack.best_reading([(169, "a", True), (179, "b", False)]), (169, "a", "finished"))
        self.assertEqual(pack.best_reading([(179, "b", False), (169, "a", True)]), (169, "a", "finished"))
        # among readings of one kind the longest wins
        self.assertEqual(pack.best_reading([(169, "a", True), (174, "b", True)]), (174, "b", "finished"))
        self.assertEqual(pack.best_reading([(100, "a", False), (152, "b", False)]), (152, "b", "cut"))
        # a unit nothing read has no row at all; none is made up here
        with self.assertRaises(ValueError):
            pack.best_reading([])

    def test_a_reading_listed_twice_a_time_that_is_not_positive_or_a_bad_outcome_is_refused(self):
        for rows in ((("a/b", "1", 5, "finished"), ("a/b", "1", 6, "finished")), (("a/b", "1", 0, "finished"),),
                     (("a/b", "1", -5, "finished"),), (("a/b", "", 5, "finished"),),
                     (("a/b", "  ", 5, "finished"),), (("a/b", "1", 5, "running"),),
                     (("a/b", "1", 5.5, "finished"),)):
            with self.subTest(rows=rows):
                with self.assertRaises(ValueError):
                    pack.sweep(rows)
        self.assertEqual(pack.sweep((("a/b", "1", 5, "cut"),)), {"a/b": (5, "cut")})
        # the same unit read in two runs is one row, not a repeat
        self.assertEqual(pack.sweep((("a/b", "1", 5, "finished"), ("a/b", "2", 9, "finished"))), {"a/b": (9, "finished")})

    def test_the_readings_are_read_from_the_sweep_times_file_row_by_row(self):
        """read_sweep_times reads templates/sweep-times.tsv beside pack.py, which sweep() and times() read with no rows
        given: every line but its comments, blank lines and header is a reading, its minutes a whole number.  A file
        with no header or another one, a row with another field count, and minutes that are not written as a whole
        number are each an error, so a line of the file is a reading or plainly not one."""
        self.assertEqual(os.path.realpath(pack.SWEEP_TIMES_TSV),
                         os.path.realpath(os.path.join(REPO, "tools", "oft", "templates", "sweep-times.tsv")))
        readings = pack.read_sweep_times()
        self.assertEqual(pack.sweep(readings), pack.sweep())
        self.assertEqual(pack.times(readings), pack.times())
        tmp = tempfile.TemporaryDirectory(prefix="oft-pack-")
        self.addCleanup(tmp.cleanup)
        path = os.path.join(tmp.name, "sweep-times.tsv")
        head = "# a stand-in\n\nunit\trun\tminutes\toutcome\n"
        with open(path, "w", encoding="utf-8") as f:
            f.write(head + "a/b\t1\t5\tfinished\n# a note between rows\na/b\t2\t9\tcut\n")
        self.assertEqual(pack.read_sweep_times(path), (("a/b", "1", 5, "finished"), ("a/b", "2", 9, "cut")))
        for name, text in (("no header", "# a stand-in\n"), ("rows before any header", "a/b\t1\t5\tfinished\n"),
                           ("another header", "unit\trun\tseconds\toutcome\na/b\t1\t5\tfinished\n"),
                           ("a row with a field more", head + "a/b\t1\t5\tfinished\tx\n"),
                           ("a row with a field less", head + "a/b\t1\t5\n"),
                           ("minutes with a fraction", head + "a/b\t1\t5.5\tfinished\n"),
                           ("minutes that are no number", head + "a/b\t1\tfive\tfinished\n"),
                           ("no minutes", head + "a/b\t1\t\tfinished\n")):
            with self.subTest(case=name):
                with open(path, "w", encoding="utf-8") as f:
                    f.write(text)
                with self.assertRaises(ValueError):
                    pack.read_sweep_times(path)

    def test_a_longer_cut_reading_changes_no_derived_row(self):
        """sweep() derives every row through best_reading, so the rule is what the packer runs and not a comment:
        adding a cut reading longer than a unit's finished one leaves that unit's row where it was, while a
        longer finished one moves it."""
        rows, readings = pack.sweep(), pack.read_sweep_times()
        self.assert_the_units_of_this_tree(rows)
        longest = sorted((m, u) for u, (m, o) in rows.items() if o == "finished")[-3:]
        self.assertEqual(len(longest), 3)
        for _m, unit in longest:
            with self.subTest(minutes=_m):
                was = rows[unit]
                self.assertEqual(was[1], "finished")
                longer = readings + ((unit, "a-later-run", was[0] + 500, "cut"),)
                self.assertEqual(pack.sweep(longer)[unit], was)
                finished = readings + ((unit, "a-later-run", was[0] + 500, "finished"),)
                self.assertEqual(pack.sweep(finished)[unit], (was[0] + 500, "finished"))
        # and every other row is untouched either way
        other = pack.sweep(readings + ((longest[0][1], "a-later-run", 9000, "cut"),))
        self.assertEqual({u: r for u, r in other.items() if u != longest[0][1]},
                         {u: r for u, r in rows.items() if u != longest[0][1]})

    def test_which_units_no_hosted_job_can_check(self):
        """A floor over the cap settles it as surely as a finished check does, and nothing else is read: no list
        of units is written by hand anywhere."""
        rows = {"a/finished-over": (300, "finished"), "a/cut-over": (300, "cut"),
                "a/finished-at": (240, "finished"), "a/cut-under": (50, "cut"), "a/small": (10, "finished")}
        self.assertEqual(pack.too_long_for_hosted(rows, cap=240), ["a/cut-over", "a/finished-over"])
        self.assertEqual(pack.too_long_for_hosted(rows, cap=400), [])
        if not internal_paths():
            swept = pack.sweep()
            over = pack.too_long_for_hosted(swept)
            self.assertTrue(all(swept[u][0] > pack.HOSTED_CAP for u in over), over)
            self.assertTrue(all(m <= pack.HOSTED_CAP for u, (m, _o) in swept.items() if u not in over), over)
            return
        swept = pack.sweep()
        over = pack.too_long_for_hosted(swept)
        self.assertEqual(len(over), 5)
        self.assertTrue(all(swept[u][0] > pack.HOSTED_CAP for u in over), over)

    def test_the_cluster_checks_are_cluster_runs_with_a_day(self):
        """Each check cluster_checks() names, from the table where this checkout has it and from the cluster-checks
        file where it does not, is a `<prefix>/<run>` dated to the UTC day in its own name, under either prefix of a
        run id (test_a_run_id_has_one_of_two_prefixes): a fixed row's job of cluster/20261107t222300z-b2f735 ran on
        2026-11-07, and so did the job of a row recorded before the rename, which keeps its old prefix.  Given rows, a
        unit listed twice, a run that is no `<prefix>/<run>` (no prefix, a VM job id with its upper-case T and Z) and a
        date that is no UTC day are each an error."""
        for unit, (run, _date) in pack.cluster_checks().items():
            with self.subTest(unit=unit):
                self.assertTrue(pack.RUN_ID.fullmatch(run), run)
        for run in ("cluster/20261107t222300z-b2f735", "farm/20261107t222300z-b2f735"):
            with self.subTest(run=run):
                table = corpus_table(self, (("a/b", run, "pass"),))
                self.assertEqual(pack.cluster_checks(table=table), {"a/b": (run, "2026-11-07")})
        for rows in ((("a/b", "cluster/20261107t222300z-b2f735", "2026-11-07"),
                      ("a/b", "cluster/20261107t222300z-b2f735", "2026-11-07")),
                     (("a/b", "20261107t222300z-b2f735", "2026-11-07"),),
                     (("a/b", "cluster/nope", "2026-11-07"),),
                     (("a/b", "cluster/20261107T222300Z-b2f735", "2026-11-07"),),
                     (("a/b", "cluster/20261107t222300z-b2f735", "7 Nov 2026"),)):
            with self.subTest(rows=rows):
                with self.assertRaises(ValueError):
                    pack.cluster_checks(rows)

    def test_a_run_id_has_one_of_two_prefixes(self):
        """pack.RUN_ID takes a run's stamp after `cluster/`, or after the build cluster's old word (pack.OLD_PREFIX) in
        a run recorded before the rename, and after no other word: another service's id with a stamp of the same
        shape, such as `gha/<stamp>`, is no build-cluster run, so cluster_checks refuses it in a given row and in a
        `pass` row of the table alike."""
        stamp = "20261107t222300z-b2f735"
        for prefix in ("cluster", pack.OLD_PREFIX):
            with self.subTest(prefix=prefix):
                self.assertTrue(pack.RUN_ID.fullmatch("%s/%s" % (prefix, stamp)))
        for prefix in ("gha", "lane", "clusters", pack.OLD_PREFIX + "s"):
            run = "%s/%s" % (prefix, stamp)
            with self.subTest(run=run):
                self.assertIsNone(pack.RUN_ID.fullmatch(run))
                with self.assertRaises(ValueError):
                    pack.cluster_checks((("a/b", run, "2026-11-07"),))
                with self.assertRaises(ValueError):
                    pack.cluster_checks(table=corpus_table(self, (("a/b", run, "pass"),)))

    def test_every_unit_no_hosted_job_can_check_has_a_cluster_check_to_name(self):
        """The summary of a skipped unit is only useful when there is a standing check to date."""
        checks = pack.cluster_checks()
        for unit in pack.too_long_for_hosted(pack.sweep()):
            self.assertIn(unit, checks, unit)

    def test_the_cluster_checks_are_the_last_pass_row_of_each_unit_of_the_table(self):
        """cluster_checks() reads the corpus check table: a unit with a `pass` row names the job of its last one in the
        file, dated to the UTC day of that job's run name; a `fail` row after it leaves it standing, and a unit with
        no `pass` row has no check.  A `pass` row whose job is no `<prefix>/<run>` is an error, as such a run in
        the cluster-checks file is.  A run recorded before the rename (an old prefix) and a `cluster/` run stand side
        by side."""
        table = corpus_table(self, (("a/twice", "farm/20261107t181007z-ad5fe9", "pass"),
                                    ("a/failed-after", "farm/20261108t235959z-0c1d2e", "pass"),
                                    ("a/twice", "cluster/20261110t000105z-3f4a5b", "pass"),
                                    ("a/failed-after", "cluster/20261111t010203z-6c7d8e", "fail"),
                                    ("a/never", "cluster/20261111t020304z-9fa0b1", "fail"),
                                    ("a/never", "-", "not-attempted")))
        self.assertEqual(pack.cluster_checks(table=table),
                         {"a/twice": ("cluster/20261110t000105z-3f4a5b", "2026-11-10"),
                          "a/failed-after": ("farm/20261108t235959z-0c1d2e", "2026-11-08")})
        for job in ("20261107t181007z-ad5fe9", "cluster/nope", "cluster/20261107T181007Z-ad5fe9", "gha/42556340137",
                    "-"):
            with self.subTest(job=job):
                bad = corpus_table(self, (("a/twice", "cluster/20261107t181007z-ad5fe9", "pass"), ("a/b", job, "pass")))
                with self.assertRaises(ValueError):
                    pack.cluster_checks(table=bad)

    def test_with_no_table_the_cluster_checks_file_is_read(self):
        """Where there is no corpus check table (the public repository, which the release cut leaves without
        dev/stream/), cluster_checks() reads the cluster-checks file, the rows the cut wrote from the table
        (cluster_checks_text); where there is one, that file is not read; where there is neither (a checkout of tools/
        alone), there is no check to name.  With nothing given, it reads dev/stream/data/corpus-checks.tsv beside the
        tools, then templates/cluster-checks.tsv beside pack.py.  The file holds a `cluster/` run and a run
        recorded before the rename alike."""
        table = corpus_table(self, (("a/tabled", "cluster/20261108t030733z-e9324c", "pass"),))
        here = os.path.dirname(table)
        copy = os.path.join(here, "cluster-checks.tsv")
        rows = [("a/copied", "cluster/20261107t222300z-b2f735", "2026-11-07"),
                ("a/recorded", "farm/20261107t181007z-ad5fe9", "2026-11-07")]
        with open(copy, "w", encoding="utf-8") as f:
            f.write(pack.cluster_checks_text(rows))
        none = os.path.join(here, "none.tsv")
        self.assertEqual(pack.cluster_checks(table=none, release=copy),
                         {"a/copied": ("cluster/20261107t222300z-b2f735", "2026-11-07"),
                          "a/recorded": ("farm/20261107t181007z-ad5fe9", "2026-11-07")})
        self.assertEqual(pack.cluster_checks(table=table, release=copy),
                         {"a/tabled": ("cluster/20261108t030733z-e9324c", "2026-11-08")})
        self.assertEqual(pack.cluster_checks(table=none, release=none), {})
        # the file is what read_cluster_checks reads, a header of its own and nothing but rows after it
        self.assertEqual(pack.read_cluster_checks(copy), tuple(rows))
        with open(copy, "a", encoding="utf-8") as f:
            f.write("a/short\tcluster/20261107t222300z-b2f735\n")
        with self.assertRaises(ValueError):
            pack.cluster_checks(table=none, release=copy)
        # the table is under dev/stream/, which a release does not carry (release_tree.INTERNAL): checked where it is
        if os.path.isdir(os.path.join(REPO, "dev", "stream")):
            self.assertEqual(os.path.realpath(pack.CORPUS_CHECKS),
                             os.path.realpath(os.path.join(REPO, "dev", "stream", "data", "corpus-checks.tsv")))
        self.assertEqual(os.path.realpath(pack.CLUSTER_CHECKS_TSV),
                         os.path.realpath(os.path.join(REPO, "tools", "oft", "templates", "cluster-checks.tsv")))


def counts(run, steps_line):
    """Whether RUN, a run of dev/stream/data/cluster-times-records.json, is a row of tools/oft/templates/
    cluster-times.tsv, by the rule the table's comment gives: the run passed a full check, so its job.json carries the
    label ossv-shape=proofs and no build store (`store` null), its result's `exit_code` is 0, and the last line of its
    job.log is one that STEPS_LINE, the stream's check-of-record reader's, accepts; and its job.json neither sets
    N6_LPS_CORE in its command (`n6_lps_core` null) nor holds an lps-core- archive among its inputs (`lps_core_inputs`
    empty), for such a run checked the tree against an LPS core of its own, not the release checker's (OSSV-1087).
    Which list of the index named the run, `last` or `recent`, decides nothing."""
    return (run["ossv_shape"] == "proofs" and run["store"] is None and run["exit_code"] == 0
            and run["last_line"] is not None and steps_line.match(run["last_line"]) is not None
            and not run["n6_lps_core"] and not run["lps_core_inputs"])


class ClusterTimes(unittest.TestCase):
    """pack.cluster_times reads the build cluster's readings, and pack.cluster_units names the units whose verdict
    comes from the build cluster: a hosted reading over the cap, or no finished hosted reading and a build-cluster
    run on 16 CPUs or more over the cap at the runner's 16.  The units here are made up: tools/oft/tests ships."""

    def table(self, text):
        with tempfile.NamedTemporaryFile("w", suffix=".tsv", delete=False, newline="") as f:
            f.write(text)
        self.addCleanup(os.unlink, f.name)
        return f.name

    def named(self, readings=(), rows=(), proved=("a/b",)):
        """cluster_units over made-up readings in read_sweep_times' shape and rows in cluster_times' shape."""
        cluster = {}
        for unit, run, seconds, cpus in rows:
            cluster.setdefault(unit, []).append((seconds, run, cpus))
        return pack.cluster_units(set(proved), sweep=pack.sweep_runs(readings), cluster=cluster)

    def test_the_readings_are_read_row_by_row_past_comments_and_blank_lines(self):
        path = self.table("# the readings\n\n" + HEAD + "a/b\t%s\t9000\t30\n# between\n"
                          "a/b\t%s\t100\t8\nc/d\t%s\t5\t16\n" % (RUN, LATER, RUN))
        self.assertEqual(pack.cluster_times(path), {"a/b": [(9000, RUN, 30), (100, LATER, 8)], "c/d": [(5, RUN, 16)]})
        self.assertEqual(pack.cluster_times(self.table("# none yet\n" + HEAD)), {})

    def test_a_table_that_is_not_one_is_refused_naming_the_file_and_its_line(self):
        """cluster_times refuses what cluster_lines refuses, naming its path: ClusterLines holds those cases, and these
        are the ones it does not.  A header ended CR LF is read from the file as written (cluster_times opens it with
        newline=""), so it is refused rather than read as one ended LF; and the refusal of a field short is matched
        whole here, the header's count of fields included."""
        row = "a/b\t%s\t9000\t30\n" % RUN
        cases = {"a row before the header": (row + HEAD, ":1: the header is not"),
                 "a line ended CR LF": (HEAD.replace("\n", "\r\n") + row, ":1: the header is not"),
                 "a field short": (HEAD + "a/b\t%s\t9000\n" % RUN, ":2: 3 tab-separated field(s), not the header's 4"),
                 "a field over": (HEAD + row.replace("\n", "\tx\n"), ":2: 5 tab-separated field(s)")}
        for what, (text, said) in cases.items():
            with self.subTest(what):
                path = self.table(text)
                with self.assertRaises(ValueError) as e:
                    pack.cluster_times(path)
                self.assertIn(path + said, str(e.exception))

    def test_a_run_on_more_cpus_than_the_runner_has_is_projected_to_its_16(self):
        self.assertEqual(pack.HOSTED_CPUS, 16)
        self.assertEqual(pack.at_16(7680, 30), 14400)
        self.assertEqual(pack.at_16(10115, 30), 10115 * 30 / 16)
        # on the runner's own width, the seconds as they are
        self.assertEqual(pack.at_16(7680, 16), 7680)

    def test_a_unit_neither_table_reads_is_not_named_and_gets_a_hosted_job_of_its_own(self):
        """D2: nothing measured says it does not fit, so it stays on the hosted runner, alone (unmeasured)."""
        self.assertEqual(self.named(), {})
        self.assertEqual(pack.unmeasured(["a/b", "c/d"], {"a/b", "c/d"}, {"c/d": 10}), ["a/b"])
        self.assertEqual(pack.shards(["a/b", "c/d", "e/f"], 2, {"a/b", "c/d", "e/f"}, {}, {"c/d": 10, "e/f": 20}),
                         [["a/b"], ["c/d", "e/f"]])

    def test_a_build_cluster_run_names_a_unit_with_no_hosted_reading_only_over_the_cap_at_16(self):
        """7,680 s at 30 CPUs is 14,400 s at 16, the cap itself: not over it.  One second more is."""
        self.assertEqual(self.named(rows=[("a/b", RUN, 7680, 30)]), {})
        self.assertEqual(self.named(rows=[("a/b", RUN, 7681, 30)]),
                         {"a/b": "no finished hosted reading; its longest build-cluster check, %s, took 7681 s at "
                                 "30 CPUs, 14402 s at 16, over 14400" % RUN})

    def test_a_reading_on_fewer_cpus_than_the_runner_has_counts_for_nothing(self):
        """R1, Verification c1: 30,666 s at 5 CPUs names no unit, which keeps a hosted job of its own, and 14,401 s
        at 16 does, whether the unit has no hosted reading or one cut under the cap."""
        five, sixteen = ("a/b", RUN, 30666, 5), ("a/b", LATER, 14401, 16)
        for readings in ((), [("a/b", "42597756616", 152, "cut")]):
            with self.subTest(readings=readings):
                self.assertEqual(self.named(readings, [five]), {})
                # so it stays hosted, alone: the packer reads finished sweep minutes only (unmeasured)
                measured = {**pack.times(readings), "c/d": 10}
                self.assertEqual(pack.unmeasured(["a/b", "c/d"], {"a/b", "c/d"}, measured), ["a/b"])
                self.assertEqual(self.named(readings, [five, sixteen]),
                                 {"a/b": "no finished hosted reading; its longest build-cluster check, %s, took "
                                         "14401 s at 16 CPUs, 14401 s at 16, over 14400" % LATER})

    def test_the_longest_run_at_16_decides_and_is_the_one_named(self):
        rows = [("a/b", RUN, 14000, 16), ("a/b", LATER, 9000, 30)]
        self.assertEqual(self.named(rows=rows),
                         {"a/b": "no finished hosted reading; its longest build-cluster check, %s, took 9000 s at "
                                 "30 CPUs, 16875 s at 16, over 14400" % LATER})
        # a unit's runs all under the cap: not named, however many there are
        self.assertEqual(self.named(rows=[("a/b", RUN, 7000, 30), ("a/b", LATER, 14000, 16)]), {})

    def test_a_hosted_reading_over_the_cap_names_the_unit_and_one_at_it_does_not(self):
        self.assertEqual(self.named([("a/b", "42556340137", 240, "finished")]), {})
        self.assertEqual(self.named([("a/b", "42556340137", 241, "finished")]),
                         {"a/b": "its hosted check took 241 minutes in run 42556340137 (finished), over the 240 a "
                                 "hosted job may take"})
        # a cut reading over the cap is a floor over it, which settles it as a finished one does (D3)
        self.assertEqual(self.named([("a/b", "42597756616", 241, "cut")]),
                         {"a/b": "its hosted check took 241 minutes in run 42597756616 (cut), over the 240 a hosted "
                                 "job may take"})

    def test_a_unit_whose_hosted_readings_are_all_cut_under_the_cap_is_decided_by_its_build_cluster_runs(self):
        """D3: a cut reading of 152 minutes says only that the check takes longer than that, so the unit is decided
        as one with no hosted reading: named by a build-cluster run over the cap at 16, and not named with none."""
        cut = [("a/b", "42556340137", 100, "cut"), ("a/b", "42597756616", 152, "cut")]
        self.assertEqual(self.named(cut, [("a/b", RUN, 7681, 30)]),
                         {"a/b": "no finished hosted reading; its longest build-cluster check, %s, took 7681 s at "
                                 "30 CPUs, 14402 s at 16, over 14400" % RUN})
        self.assertEqual(self.named(cut), {})
        self.assertEqual(self.named(cut, [("a/b", RUN, 7680, 30)]), {})

    def test_a_finished_hosted_reading_at_or_under_the_cap_keeps_the_unit_hosted_whatever_the_build_cluster_took(self):
        finished = [("a/b", "42556340137", 200, "finished"), ("a/b", "42597756616", 300, "cut")]
        self.assertEqual(self.named(finished, [("a/b", RUN, 99999, 30)]), {})

    def test_only_the_units_given_are_named_in_name_order_and_the_cap_is_a_parameter(self):
        readings = [("z/over", "42556340137", 300, "finished"), ("a/over", "42556340137", 250, "finished")]
        rows = [("m/long", RUN, 20000, 30), ("q/unproved", RUN, 20000, 30)]
        got = self.named(readings, rows, proved=("z/over", "m/long", "a/over", "c/plain"))
        self.assertEqual(list(got), ["a/over", "m/long", "z/over"])
        cluster = {"m/long": [(20000, RUN, 30)]}
        self.assertEqual(list(pack.cluster_units({"m/long", "a/over"}, sweep=pack.sweep_runs(readings),
                                                 cluster=cluster, cap=400)), ["m/long"])
        self.assertIn("over the 200 a hosted job may take",
                      pack.cluster_units({"a/over"}, sweep=pack.sweep_runs(readings), cluster={}, cap=200)["a/over"])

    def test_the_tracked_readings_load_and_each_names_a_unit(self):
        """The real cluster-times.tsv.  Which units it names is not written out here: tools/oft/tests ships."""
        readings = pack.cluster_times()
        self.assertGreater(len(readings), 0)
        for unit in readings:
            self.assertEqual(unit.count("/"), 1, unit)

    def test_a_run_whose_job_replaced_the_lps_core_counts_not_whichever_list_named_it(self):
        """OSSV-1087 R4: a run whose job.json sets N6_LPS_CORE in its command, or holds an lps-core- archive among its
        inputs, checked the tree against an LPS core of its own, so the row rule (counts) takes it for no reading of
        the unit though it passes every other condition, whether the index's `last` or its `recent` named it.  The
        runs are made up, in the shape of the runs of dev/stream/data/cluster-times-records.json, without the object
        names the copy gives (this file ships, and lint's links rule refuses a bucket's address in it)."""
        [steps_line] = helpers.check_of_record_readers(self, "STEPS_LINE")
        archive = "lps-core-8f8b18fe.installed.tgz"
        for listed in ("last", "recent"):
            passing = {"unit": "a/b", "run": RUN, "named_by": [{"list": listed}], "duration_s": 9000,
                       "exit_code": 0, "cpu": 30, "ossv_shape": "proofs", "store": None, "n6_lps_core": None,
                       "lps_core_inputs": [],
                       "last_line": "oft check: 5 step(s) passed, 0 failed; work files in /tmp/oft-check-_uawygd_"}
            with self.subTest(listed=listed):
                self.assertIs(counts(passing, steps_line), True)
                self.assertIs(counts({**passing, "n6_lps_core": archive}, steps_line), False)
                self.assertIs(counts({**passing, "lps_core_inputs": [archive]}, steps_line), False)

    def test_the_table_holds_each_run_of_its_copy_that_counts_and_no_other(self):
        """cluster-times.tsv's rows are read from the build cluster's records, which dev/stream/data/
        cluster-times-records.json copies, every run the index named whether it counts or not.  Where the copy is
        present the table's rows are exactly the copy's runs that count (counts, the rule the file's comment gives),
        so a passing run of the copy with no row, or a row with no passing run behind it, fails here; a clone without
        the copy, as the public repository is, skips."""
        copy = os.path.join(REPO, "dev", "stream", "data", "cluster-times-records.json")
        if not os.path.isfile(copy):
            self.skipTest("no dev/stream/data/cluster-times-records.json in this clone")
        # the reader of a build-cluster job's last log line that the stream's check of record uses
        [steps_line] = helpers.check_of_record_readers(self, "STEPS_LINE")
        with open(copy, encoding="utf-8") as f:
            runs = json.load(f)["runs"]
        want = {(r["unit"], r["run"], r["duration_s"], r["cpu"]) for r in runs if counts(r, steps_line)}
        got = {(unit, run, seconds, cpus) for unit, rows in pack.cluster_times().items() for seconds, run, cpus in rows}
        self.assertEqual(got, want)
        # and the copy names every run once, as the index named it
        self.assertEqual(len({(r["unit"], r["run"]) for r in runs}), len(runs))
        self.assertTrue(all(pack.RUN_ID.fullmatch(r["run"]) for r in runs))


class ClusterLines(unittest.TestCase):
    """pack.cluster_lines, the reader of the build cluster's readings (tools/oft/templates/cluster-times.tsv) that the
    release cut uses (release_tree.cut_cluster_times): each line comes back as written, and a line that is neither a
    comment, a blank, the header nor a reading is an error that names the file, and the line where there is one."""

    HEAD = "unit\trun\tseconds\tcpus\n"
    RUN = "farm/20261107t181007z-ad5fe9"
    ROW = "a/b\t%s\t9000\t30\n" % RUN

    def test_each_line_comes_back_as_written_with_the_cells_of_a_reading(self):
        text = "# the readings\n" + self.HEAD + "\n" + self.ROW
        self.assertEqual(pack.cluster_lines(text, "t.tsv"),
                         [("# the readings\n", None), (self.HEAD, None), ("\n", None),
                          (self.ROW, ["a/b", self.RUN, "9000", "30"])])

    def test_a_run_of_the_build_cluster_is_a_reading_under_either_of_its_two_prefixes(self):
        """RUN is a run recorded before the rename (its old prefix); a `cluster/` run is a reading just as it is, and
        a run under another word (another service's `gha/<stamp>`, or `lane/<stamp>`) is none."""
        for run in (self.RUN, "cluster/20261107t181007z-ad5fe9"):
            with self.subTest(run=run):
                row = "a/b\t%s\t9000\t30\n" % run
                self.assertEqual(pack.cluster_lines(self.HEAD + row, "t.tsv")[-1], (row, ["a/b", run, "9000", "30"]))
        for run in ("gha/20261107t181007z-ad5fe9", "lane/20261107t181007z-ad5fe9"):
            with self.subTest(run=run):
                with self.assertRaises(ValueError) as e:
                    pack.cluster_lines(self.HEAD + "a/b\t%s\t9000\t30\n" % run, "t.tsv")
                self.assertIn("t.tsv:2: the run %r" % run, str(e.exception))

    def test_a_line_that_is_no_reading_is_refused_naming_the_file_and_its_line(self):
        head, row = self.HEAD, self.ROW
        cases = {"no header": ("# a comment alone\n", ": no header line"),
                 "another header": (head.replace("seconds", "minutes") + row, ":1: the header is not"),
                 "a header ended CR LF": (head.replace("\n", "\r\n") + row, ":1: the header is not"),
                 "a row ended CR LF": (head + row.replace("\n", "\r\n"), ":2: cpus %r is not a positive" % "30\r"),
                 "a field short": (head + "a/b\t%s\t9000\n" % self.RUN, ":2: 3 tab-separated field(s)"),
                 "a run with no prefix": (head + row.replace(self.RUN, "20261107t181007z-ad5fe9"), ":2: the run"),
                 "a run with no stamp": (head + row.replace(self.RUN, "cluster/nope"), ":2: the run"),
                 "a VM job id": (head + row.replace(self.RUN, "cluster/20261107T181007Z-ad5fe9"), ":2: the run"),
                 "no seconds": (head + row.replace("\t9000\t", "\t0\t"), ":2: seconds '0' is not a positive"),
                 "seconds not whole": (head + row.replace("\t9000\t", "\t9000.5\t"), ":2: seconds '9000.5'"),
                 "seconds below zero": (head + row.replace("\t9000\t", "\t-9000\t"), ":2: seconds '-9000'"),
                 "no cpus": (head + row.replace("\t30\n", "\t0\n"), ":2: cpus '0' is not a positive"),
                 "cpus not a number": (head + row.replace("\t30\n", "\tmany\n"), ":2: cpus 'many'"),
                 "a unit's run listed twice": (head + row + row.replace("9000", "9100"),
                                               ":3: the run %s of a/b is listed twice" % self.RUN)}
        for what, (text, said) in cases.items():
            with self.subTest(what):
                with self.assertRaises(ValueError) as e:
                    pack.cluster_lines(text, "t.tsv")
                self.assertIn("t.tsv" + said, str(e.exception))
        # the same run of another unit is no repeat
        lines = pack.cluster_lines(head + row + row.replace("a/b", "c/d"), "t.tsv")
        self.assertEqual([cells[0] for _line, cells in lines if cells], ["a/b", "c/d"])


if __name__ == "__main__":
    unittest.main()
