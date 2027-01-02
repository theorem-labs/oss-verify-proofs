"""The readers of the shared generated files (tools/oft/paths.py SHARED) outside `oft generate`, read with the rendered
files and without them.  This repository's main holds none of those files, so each reader renders them or reads the
sources.  The public repository's main holds them, as each release renders them, and each reader reads them there.
The readers: lps-impact's three tables (lps_impact.units_of, proof_units and write_impact read index/harnesses.tsv,
index/proofs.tsv and index/statements.tsv).

FixtureReaders always runs: the fixture tree, rendered once and committed, then committed again without its shared
files.  The same comparisons on a real checkout, HEAD against B, a commit whose tree holds the committed files, are
shared-readers-check.py, a file of Dispatch issue OSSV-668 kept outside this repository, which check c3 of that issue's
verification runs by path: CI's checkouts hold no such B, so a class of them here could only skip.
GitignoreBlock always runs too: it reads this tree's own .gitignore, whose block keeps the shared files out of this
repository's commits, and which a release's tree holds without that block."""
import os
import subprocess
import tempfile
import unittest

from oft import facts, lps_impact, paths, release_tree
from oft.tests import helpers
from oft.tests.test_records import add_proof

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/.gitignore",
    "/tools/oft/phrasebook.yaml",
)
TEST_FOLDERS = (
    "/tools/oft/schemas",
    "/tools/oft/templates",
    "fixtures/tree",
)
TEST_NAMED = ("README.md",)

INDEX = ("harnesses.tsv", "proofs.tsv", "statements.tsv")
# The statement the fixture gets a proof of, so that one of its units has a proof.
PROVED = "zlib/checksum_fuzzer/plain_halts"
# This tree's .gitignore, which GitignoreBlock reads
GITIGNORE = os.path.join(helpers.REPO, release_tree.GITIGNORE)
# One path of each pattern of paths.SHARED, in its order, and a fuzz target's page, which no pattern names and which
# this repository's main commits.
SHARED_EXAMPLES = ("README.md", "index/STATUS.md", "index/PROOFS.md", "index/statements.tsv",
                   "analyses/harness-checks/checks.tsv", "analyses/known-issues.md", "projects/zlib/README.md")
FUZZ_TARGET_PAGE = "projects/zlib/zlib_uncompress_fuzzer/README.md"


def lps_answers(root):
    """lps-impact's three reads of the tree at root: every unit and the proved units (units_of), the units with a
    proof (proof_units), and the impact list of a run in which every unit passed (write_impact)."""
    every = lps_impact.units_of(root, "all")
    rows = [dict(unit=u, parts="statements", result="pass", stage="none", first_error="") for u in every]
    with tempfile.TemporaryDirectory(prefix="oft-shared-") as out:
        with open(lps_impact.write_impact(root, out, rows), encoding="utf-8") as f:
            impact = f.read()
    return {"all": every, "proved": lps_impact.units_of(root, "proved"),
            "with a proof": sorted(lps_impact.proof_units(root)), "impact.tsv": impact}


def committed_index(repo, rev, dest):
    """Write the files of INDEX that rev's tree commits in the git repository repo, byte for byte, under
    dest/index/; dest."""
    os.makedirs(os.path.join(dest, "index"))
    for name in INDEX:
        blob = subprocess.run(["git", "-C", repo, "cat-file", "blob", "%s:index/%s" % (rev, name)],
                              capture_output=True, check=True).stdout
        with open(os.path.join(dest, "index", name), "wb") as f:
            f.write(blob)
    return dest


def ignored(gitignore, rels):
    """{rel: whether git ignores it} for each of rels, in a scratch git repository whose one ignore file is a
    .gitignore that holds the bytes gitignore: one `git check-ignore --no-index` of every path, which prints each path
    it ignores, exits 1 when it ignores none and 128 on an error.  The git runs with no global or system configuration
    and no home, so no excludes file of the person who runs the tests counts."""
    env = helpers.child_environment(helpers.NO_HOME, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")
    with tempfile.TemporaryDirectory(prefix="oft-shared-") as d:
        subprocess.run(["git", "init", "-q", d], env=env, capture_output=True, check=True)
        with open(os.path.join(d, ".gitignore"), "wb") as f:
            f.write(gitignore)
        r = subprocess.run(["git", "-C", d, "check-ignore", "--no-index", "--", *rels], env=env,
                           capture_output=True, text=True)
    assert r.returncode in (0, 1), "git check-ignore exited %d: %s" % (r.returncode, r.stderr)
    hit = set(r.stdout.splitlines())
    return {rel: rel in hit for rel in rels}


class AgainstBase:
    """HEAD of the git repository self.repo against B (self.base), whose tree holds the committed index files: each
    reader at HEAD, which holds none, gives the answer B's files give.  lps-impact renders its three tables from
    HEAD's facts in memory and writes no file."""

    def test_lps_impact_at_head_answers_as_the_files_b_commits(self):
        with tempfile.TemporaryDirectory(prefix="oft-shared-") as b:
            want = lps_answers(committed_index(self.repo, self.base, b))
        self.assertEqual(lps_answers(self.repo), want)
        self.assertFalse(os.path.exists(os.path.join(self.repo, "index", "harnesses.tsv")))


class FixtureReaders(AgainstBase, unittest.TestCase):
    """The fixture tree with a proof, rendered once and committed (B), read with its rendered files on disk; then with
    every shared file deleted and that deletion committed (H), read again: each reader answers alike both ways, and
    AgainstBase's comparisons, which shared-readers-check.py makes on a real checkout, hold."""

    @classmethod
    def setUpClass(cls):
        t = helpers.Tree(render=False)
        cls.addClassCleanup(t.close)
        cls.repo = t.root
        add_proof(t, PROVED)
        assert t.generate() == 0, t.last_output
        cls.base = helpers.git_repo(cls.repo)
        cls.rendered = lps_answers(cls.repo)
        cls.shared = [rel for rel in t.files() if paths.is_shared(rel)]
        for rel in cls.shared:
            os.remove(t.path(rel))
        helpers.git_commit(cls.repo, "untrack the shared generated files")

    def test_lps_impact_answers_alike_with_and_without_the_index_files(self):
        self.assertEqual(self.rendered["all"], ["json/fuzzer-parse_bjdata", "zlib/api-driver", "zlib/checksum_fuzzer"])
        self.assertEqual(self.rendered["proved"], ["zlib/checksum_fuzzer"])
        self.assertIn(PROVED + "\t", self.rendered["impact.tsv"])
        self.assertIn("index/statements.tsv", self.shared)
        self.assertEqual(lps_answers(self.repo), self.rendered)
        self.assertEqual([rel for rel in self.shared if os.path.exists(os.path.join(self.repo, rel))], [])


class GitignoreBlock(unittest.TestCase):
    """This tree's .gitignore and the block of the shared generated files in it: the marker line
    release_tree.GITIGNORE_MARKER, then release_tree.SHARED_IGNORES, the line of each pattern of paths.SHARED, in
    order.  This repository's tree holds the block, so that its main commits none of the shared files, and
    `./oft generate --shared-only` renders them.  It is the tree that holds a path of release_tree.INTERNAL outside
    tools/, a path that `oft release-tree` drops, other than the ones of helpers.KEPT_BY_A_RELEASE
    (helpers.internal_paths).  A release's tree holds no block (release_tree.cut_gitignore drops it, as each release
    commits its own render), and neither does the public repository's: there git ignores none of the shared files."""

    @classmethod
    def setUpClass(cls):
        with open(GITIGNORE, "rb") as f:
            cls.data = f.read()
        cls.lines = cls.data.decode("utf-8").splitlines()
        cls.marked = release_tree.GITIGNORE_MARKER in cls.lines

    def test_this_repository_holds_the_block(self):
        """The block is in this repository's tree, and not in any other tree: a release's or the public
        repository's."""
        internal = helpers.internal_paths()
        if internal:
            self.assertTrue(self.marked, "this tree holds %s, which `oft release-tree` drops, so it is this "
                                         "repository's tree, and its .gitignore holds no line %r"
                                         % (internal[0], release_tree.GITIGNORE_MARKER))
        else:
            self.assertFalse(self.marked, "this tree holds no path that `oft release-tree` drops outside tools/, so it "
                                          "is not this repository's tree, and its .gitignore holds the line %r, which "
                                          "the cut drops" % release_tree.GITIGNORE_MARKER)

    def test_the_lines_under_the_marker_are_those_of_the_shared_patterns(self):
        self.assertEqual([(p, rel) for p, rel in zip(paths.SHARED, SHARED_EXAMPLES) if paths.match(p, rel) is None],
                         [])
        self.assertEqual(len(SHARED_EXAMPLES), len(paths.SHARED))
        self.assertFalse(paths.is_shared(FUZZ_TARGET_PAGE))
        if self.marked:
            # one marker line, and under it the lines of release_tree.SHARED_IGNORES: cut_gitignore raises
            # ValueError, naming the line, for any other block
            self.assertIsInstance(release_tree.cut_gitignore(facts.Tree(helpers.REPO)), str)

    def test_git_ignores_the_shared_files_under_the_block_and_none_without_it(self):
        rels = SHARED_EXAMPLES + (FUZZ_TARGET_PAGE,)
        none = dict.fromkeys(rels, False)
        if not self.marked:
            self.assertEqual(ignored(self.data, rels), none)
            return
        self.assertEqual(ignored(self.data, rels), {rel: rel != FUZZ_TARGET_PAGE for rel in rels})
        # the release's copy: the cut drops the block, and git ignores none of the paths there
        cut = release_tree.cut_gitignore(facts.Tree(helpers.REPO))
        self.assertEqual(ignored(cut.encode("utf-8"), rels), none)


if __name__ == "__main__":
    unittest.main()
