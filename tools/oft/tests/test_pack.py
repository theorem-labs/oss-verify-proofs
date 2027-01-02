"""pack.py: how oft plan deals units into check jobs, how many CPUs a job's check gets, and which units no hosted job
can be planned to check."""
import contextlib
import functools
import os
import tempfile
import unittest
from unittest import mock

from oft import pack
from oft.tests import helpers
from oft.tests.helpers import internal_paths

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/proof-times.tsv",
)
# Over a release's tree, where no internal path is, tree_units reads the facts of every project, with the schemas and
# the templates; and pack.cluster_checks reads the cluster-checks.tsv that the release's cut writes among the templates
TEST_FOLDERS = (
    "/tools/oft/schemas",
    "/tools/oft/templates",
)
TEST_EXISTS = ("/projects",)
TEST_NAMED = (
    "/dev",
    "/oft",
    "/tools",
    ".",
    "data",
)
TEST_FACTS = True
CUT_SKIP_REASONS = (
    "a release's test action holds no file of a project: a checkout of the release runs this case",
    "no dev/stream/data/cluster-times-records.json in this clone",
    "no path of release_tree.INTERNAL outside tools/: a release's tree, whose counts of sweep-times.tsv are those of "
    "the units its cut carries",
)

NOT_INTERNAL = CUT_SKIP_REASONS[2]


@functools.cache
def tree_units():
    """The units this tree has, as the release cut counts the units it carries (`carried` in release_tree.plan: each
    fuzz target of the tree's facts).  release_tree.cut_pack_data keeps the readings and the sizes of those units and
    of no other unit.  So a release has the rows of fewer units than this repository.  In a release's tree a count of
    rows is the tree's own count (carried_readings); in this repository's tree (helpers.internal_paths) it is a fixed
    number."""
    return frozenset("%s/%s" % (h.project.name, h.name) for h in helpers.load_whole().harnesses())


def carried_readings():
    """The readings of templates/sweep-times.tsv (pack.read_sweep_times) of the units this tree has (tree_units)."""
    units = tree_units()
    return tuple(r for r in pack.read_sweep_times() if r[0] in units)


def skip_outside_this_repository(test):
    """Skips TEST, with the reason, where the counts of sweep-times.tsv are not fixed numbers: in a release's tree
    (helpers.internal_paths)."""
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
HEAD = "unit\trun\tseconds\tcpus\n"


class SweepTimes(unittest.TestCase):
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

    def test_every_unit_no_hosted_job_can_check_has_a_cluster_check_to_name(self):
        """The summary of a skipped unit is only useful when there is a standing check to date."""
        checks = pack.cluster_checks()
        for unit in pack.too_long_for_hosted(pack.sweep()):
            self.assertIn(unit, checks, unit)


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

    def test_a_table_that_is_not_one_is_refused_naming_the_file_and_its_line(self):
        """cluster_times refuses what cluster_lines refuses, naming its path.  A header ended CR LF is read from the
        file as written (cluster_times opens it with newline=""), so it is refused rather than read as one ended LF;
        and the refusal of a field short is matched whole here, the header's count of fields included."""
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

    def test_a_hosted_reading_over_the_cap_names_the_unit_and_one_at_it_does_not(self):
        self.assertEqual(self.named([("a/b", "42556340137", 240, "finished")]), {})
        self.assertEqual(self.named([("a/b", "42556340137", 241, "finished")]),
                         {"a/b": "its hosted check took 241 minutes in run 42556340137 (finished), over the 240 a "
                                 "hosted job may take"})
        # a cut reading over the cap is a floor over it, which settles it as a finished one does (D3)
        self.assertEqual(self.named([("a/b", "42597756616", 241, "cut")]),
                         {"a/b": "its hosted check took 241 minutes in run 42597756616 (cut), over the 240 a hosted "
                                 "job may take"})


if __name__ == "__main__":
    unittest.main()
