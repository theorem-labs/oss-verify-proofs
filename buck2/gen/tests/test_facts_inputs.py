"""Tests of facts_inputs.py, the list of the files that facts.load reads, over a copy of oft's fixture tree in the
per-project layout that main has, with oft's toy whole program laid in it whole (helpers.program_tree, "full").

The tools read under sys.addaudithook, which sees each open and each listing of a folder, with os.stat and os.lstat
patched to record each path, since a read of a file's existence alone raises no audit event.
"""

import contextlib
import io
import os
import shutil
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
GEN = os.path.dirname(HERE)
ROOT = os.path.dirname(os.path.dirname(GEN))
TOOLS = os.path.join(ROOT, "tools")
sys.path[:0] = [GEN, TOOLS]

import facts_inputs  # noqa: E402
from oft import check, dependencies, facts, generate, layout, lemmas, port  # noqa: E402
from oft.tests import helpers, test_scripted_split  # noqa: E402

# The audit hook stays for the process: it records only while RECORDING holds a recorder.
RECORDING = []


def _hook(event, args):
    if RECORDING and event in ("open", "os.listdir", "os.scandir"):
        RECORDING[-1].saw(event, args[0])


sys.addaudithook(_hook)


class Reads:
    """The paths under root that the tools read while it records: the files they open, the folders they list, and the
    paths they stat."""

    def __init__(self, root):
        self.root = os.path.realpath(root)
        self.opened, self.listed, self.statted = set(), set(), set()

    def rel(self, path):
        if isinstance(path, int) or path is None:
            return None
        path = os.fsdecode(path)
        full = os.path.normpath(path if os.path.isabs(path) else os.path.join(os.getcwd(), path))
        if full == self.root or full.startswith(self.root + "/"):
            return os.path.relpath(full, self.root)
        return None

    def saw(self, event, path):
        rel = self.rel("." if path is None else path)
        if rel is not None:
            (self.opened if event == "open" else self.listed).add(rel)

    @contextlib.contextmanager
    def recording(self):
        stat, lstat = os.stat, os.lstat

        def patched(real):
            def call(path, *a, **kw):
                rel = self.rel(path)
                if rel is not None:
                    self.statted.add(rel)
                return real(path, *a, **kw)
            return call

        os.stat, os.lstat = patched(stat), patched(lstat)
        RECORDING.append(self)
        try:
            yield self
        finally:
            RECORDING.pop()
            os.stat, os.lstat = stat, lstat


def fixture():
    """The rendered fixture, in the per-project layout, with the toy whole program laid whole and its list of top
    lemmas."""
    t = helpers.Tree()
    assert port.port_worktree(t.root, out=io.StringIO()) == 0
    assert t.generate() == 0, t.last_output
    helpers.program_tree(t, "full")
    lib = facts.load(t.root).proof_libs["toy/prog"]
    if not os.path.isfile(t.path(lemmas.path(lib))):
        t.write(lemmas.path(lib), "Closed.closed\n")
    return t


def units(root):
    tree = facts.load(root)
    return sorted("%s/%s" % (h.project.name, h.name) for h in tree.harnesses() if h.builds())


def run_tools(root, out):
    """facts.load, each unit's dependencies, generate.render_all and `oft check --facts-to out`, over root."""
    tree = facts.load(root)
    for h in tree.harnesses():
        dependencies.of_harness(h)
    generate.render_all(tree)
    return check.run(root, units(root), facts_to=out, out=io.StringIO())


def explicit(root):
    """tree_inputs and each unit's unit_inputs."""
    out = set(facts_inputs.tree_inputs(root))
    for unit in units(root):
        out |= set(facts_inputs.unit_inputs(root, unit))
    return out


def uncovered(root, reads, inputs, stand_ins):
    """[why] of each path read that the lists leave out: an opened file that inputs does not hold, a file whose
    existence alone was read that neither list holds, and a folder that was listed or statted and holds no path of
    either."""
    out = []
    held = set(inputs) | set(stand_ins)
    for rel in sorted(reads.opened):
        if os.path.isfile(os.path.join(root, rel)) and rel not in inputs:
            out.append("%s is opened and listed in no input" % rel)
    for rel in sorted(reads.statted - reads.opened):
        if os.path.isfile(os.path.join(root, rel)) and rel not in held:
            out.append("%s is read for its existence and listed in no input or stand-in" % rel)
    for rel in sorted(reads.listed | reads.statted):
        if os.path.isdir(os.path.join(root, rel)) and rel != "." and not any(p.startswith(rel + "/") for p in held):
            out.append("%s is a folder that the tools read and that holds no listed path" % rel)
    return out


def facts_files(folder):
    out = {}
    for dp, _dns, fns in os.walk(folder):
        for f in fns:
            with open(os.path.join(dp, f), "rb") as fh:
                out[os.path.relpath(os.path.join(dp, f), folder)] = fh.read()
    return out


class Inputs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.t = fixture()

    @classmethod
    def tearDownClass(cls):
        cls.t.close()

    def read(self):
        reads = Reads(self.t.root)
        with tempfile.TemporaryDirectory() as out, reads.recording():
            self.assertEqual(run_tools(self.t.root, out), 0)
        return reads

    def test_every_path_the_tools_read_is_listed(self):
        root = self.t.root
        self.assertEqual(uncovered(root, self.read(), explicit(root), facts_inputs.stand_ins(root)), [])

    def test_a_list_without_top_lemmas_txt_fails_naming_it(self):
        root = self.t.root
        listed = lemmas.path(facts.load(root).proof_libs["toy/prog"])
        inputs = explicit(root) - {listed}
        self.assertIn("%s is opened and listed in no input" % listed,
                      uncovered(root, self.read(), inputs, facts_inputs.stand_ins(root)))

    def test_the_toy_s_unit_inputs_hold_its_shape_files_list_and_model(self):
        inputs = facts_inputs.unit_inputs(self.t.root, "toy/prog")
        self.assertIn("projects/toy/prog/proofs/lib/top-lemmas.txt", inputs)
        self.assertIn("projects/toy/prog/proofs/lib/dependencies.yaml", inputs)
        self.assertIn("projects/toy/prog/shape/Shape.v", inputs)
        self.assertTrue([p for p in inputs if p.startswith(dependencies.root(dependencies.MODEL) + "/")])
        self.assertEqual([p for p in facts_inputs.unit_inputs(self.t.root, "zlib/checksum_fuzzer")
                          if p.startswith("dev/")], [])

    def test_every_explicit_path_matches_a_glob(self):
        root = self.t.root
        trees = facts_inputs.tree_globs()
        for rel in sorted(explicit(root) | set(facts_inputs.root_inputs(root))):
            self.assertTrue(facts_inputs.matches(rel, trees), rel)
        units = ["projects/*/" + g for g in facts_inputs.unit_globs()]
        for rel in facts_inputs.tree_inputs(root):
            if rel.startswith("projects/"):
                self.assertTrue(facts_inputs.matches(rel, units), rel)
        stand = ["projects/*/" + g for g in facts_inputs.stand_in_globs()] + list(facts_inputs.ROOT_STAND_IN_GLOBS)
        for rel in facts_inputs.stand_ins(root):
            self.assertTrue(facts_inputs.matches(rel, stand), rel)
        self.assertTrue(facts_inputs.stand_ins(root))

    def test_the_root_inputs_are_files_of_no_project(self):
        inputs = facts_inputs.root_inputs(self.t.root)
        self.assertIn("release.yaml", inputs)
        self.assertIn(facts.THEORIES[0], inputs)
        self.assertFalse([p for p in inputs if p.startswith("projects/")])


class CommonInputs(unittest.TestCase):
    """What the tools read of the shared proof library: the existence alone of the marker of a unit whose proofs use
    it and of its .v files, each a stand-in."""

    def test_every_path_the_tools_read_of_a_unit_that_opts_in_is_listed(self):
        t = fixture()
        with t:
            t.write("common/Lib/Base.v", "Definition zero := 0.\n")
            marker = layout.common_marker("toy", "prog", facts.load(t.root).unit_layout("toy/prog"))
            t.write(marker, "")
            self.assertEqual(t.generate(), 0, t.last_output)
            reads = Reads(t.root)
            with tempfile.TemporaryDirectory() as out, reads.recording():
                self.assertEqual(run_tools(t.root, out), 0)
            stand_ins = facts_inputs.stand_ins(t.root)
            self.assertEqual(uncovered(t.root, reads, explicit(t.root), stand_ins), [])
            self.assertIn(marker, stand_ins)
            self.assertEqual(facts_inputs.root_stand_ins(t.root), ["common/Lib/Base.v"])


class Comparison(unittest.TestCase):
    """`oft check --facts-to` over a tree of the listed paths alone, with an empty file for each stand-in, gives the
    facts or the refusal that it gives over the whole tree."""

    def listed(self, root):
        """A folder that holds the listed paths of the tree at root alone, with an empty file for each stand-in."""
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        for rel in sorted(explicit(root)):
            os.makedirs(os.path.dirname(os.path.join(folder.name, rel)), exist_ok=True)
            shutil.copyfile(os.path.join(root, rel), os.path.join(folder.name, rel))
        for rel in facts_inputs.stand_ins(root):
            os.makedirs(os.path.dirname(os.path.join(folder.name, rel)), exist_ok=True)
            open(os.path.join(folder.name, rel), "w").close()
        return folder.name

    def compare(self, t):
        root, sparse = t.root, self.listed(t.root)
        with tempfile.TemporaryDirectory() as tmp:
            whole_out, sparse_out = (os.path.join(tmp, d) for d in ("whole", "sparse"))
            out = io.StringIO()
            self.assertEqual(check.run(root, units(root), facts_to=whole_out, out=io.StringIO()), 0)
            self.assertEqual(check.run(sparse, units(root), facts_to=sparse_out, out=out), 0, out.getvalue())
            self.assertNotIn("error", out.getvalue())
            whole = facts_files(whole_out)
            self.assertTrue(whole)
            self.assertEqual(facts_files(sparse_out), whole)

    def test_the_listed_tree_gives_the_whole_tree_s_facts(self):
        t = fixture()
        with t:
            self.compare(t)

    def test_with_approvals_yaml_the_listed_tree_gives_the_whole_tree_s_facts(self):
        t = fixture()
        with t:
            t.put_yaml("approvals.yaml", {"schema": "oss-fuzz-theorems/approvals/1", "fuzz_targets": [{
                "fuzz_target": "zlib/checksum_fuzzer", "statements": ["plain_halts"], "approved_by": "approver",
                "date": "2026-10-19", "origin": "this-repository"}]})
            self.assertIn("approvals.yaml", facts_inputs.tree_inputs(t.root))
            self.compare(t)

    def split(self, statement, observed, data):
        """The fixture with its scripted fuzz target's halts statements split at the counting bit, and a counterexample
        of statement, which ends as observed says, whose input and control are data; and the counterexample's folder."""
        t = fixture()
        self.addCleanup(t.close)
        helpers.edit(t, test_scripted_split.DSL, test_scripted_split.with_split)
        folder = layout.counterexample_dir("zlib", "api-driver", statement, layout.NEW)
        t.put_yaml(folder + "/expect.yaml", {
            "schema": "oss-fuzz-theorems/counterexample/1", "statement": test_scripted_split.SID + statement,
            "input": "input.bin", "observed": dict(observed, build="plain"),
            "control": {"input": "control.bin", "exit": 0}, "disclosure": "public",
            "note": "A stand-in counterexample for these tests."})
        for name in ("input.bin", "control.bin"):
            t.write("%s/%s" % (folder, name), data, mode="wb")
        self.assertEqual(t.generate(), 0, t.last_output)
        return t, folder

    def test_a_right_counterexample_of_the_counting_twin_gives_the_whole_tree_s_facts(self):
        t, _folder = self.split("plain_halts_counting", {"exit": 134, "signal": "SIGABRT"},
                                test_scripted_split.COUNTING)
        self.compare(t)

    def test_a_control_of_the_other_half_is_refused_over_the_listed_tree(self):
        t, folder = self.split("plain_halts", {"exit": 17}, test_scripted_split.ORDINARY)
        self.compare(t)
        t.write(folder + "/control.bin", test_scripted_split.COUNTING, mode="wb")
        for tree, root in (("whole", t.root), ("listed", self.listed(t.root))):
            with self.subTest(tree), tempfile.TemporaryDirectory() as facts_to:
                out = io.StringIO()
                self.assertEqual(check.run(root, units(t.root), facts_to=facts_to, out=out), 1, out.getvalue())
                self.assertIn("the control (control.bin) asks for counting mode", out.getvalue())
                self.assertEqual(facts_files(facts_to), {})


if __name__ == "__main__":
    unittest.main()
