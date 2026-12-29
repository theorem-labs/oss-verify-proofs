"""keys.py and plan.py: a part's key changes exactly when what its check reads changes, and a plan checks a part only
when, judged against a base, its key differs from the base's, and when its key has no recorded pass."""
import ast
import contextlib
import functools
import glob
import hashlib
import io
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
import types
import unittest
from types import SimpleNamespace
from unittest import mock

from oft import (check, dependencies, facts, generate, keys, layout, names, pack, paths, plan, port, release_tree,
                 rocq, rules, unitmodel, unitpaths, yamlio)
from oft.tests import helpers
from oft.tests.helpers import (A_CHECKER, B_CHECKER, B_COMMIT, DFLT, NEW_NAMESPACE, NEW_OPAM_STEM, OWN, OWN_YAML,
                               PROGRAM_UNIT, PUB_YAML, REPO, SIB, SIB_YAML, Tree, TreeCopy, add_findings, build_record,
                               bytecode_alias, bytecode_env, check_of_record_readers, gh_text, gh_truthy, gh_value,
                                   name_harness_model, program_tree, pub_fixture, ready_for_copies, rename_namespace,
                                   silent_git_origin, tree, with_scripts)
from oft.tests.test_facts_review_gate import evaluate
from oft.tests.test_fetch_check import (HAVE_ZSTD, OWN_CHECKER, Tools, live_code_unit, make_release, name_own_model,
                                        withdraw_every_statement, withhold_checksum_fuzzer)
from oft.tests.test_git_guard_workflows import START
from oft.tests.test_layout import old_layout_tree

GIT = ["git", "-c", "user.name=oft-tests", "-c", "user.email=oft-tests" + "@" + "example.invalid",
       "-c", "commit.gpgsign=false"]
# The environment of every process these tests start: git reads no configuration of this machine, and a workflow step
# sees a repository that is not theorem-labs/oss-verify-proofs, where pr.yml's plan step plans no part of a push, and
# not the runner's own event: each test names the event it means (run_step, pr_job, release_check).
GIT_ENV = dict({k: v for k, v in os.environ.items() if k != "GITHUB_EVENT_NAME"}, GIT_CONFIG_GLOBAL=os.devnull,
               GIT_CONFIG_NOSYSTEM="1", GITHUB_REPOSITORY="acme/proofs")
TOOLS = os.path.dirname(os.path.dirname(os.path.abspath(keys.__file__)))
UNIT = "zlib/checksum_fuzzer"
CX_UNIT = "json/fuzzer-parse_bjdata"
# The commits of this repository that a test here reads, by full id, one NAME=value a line: the release cut removes
# dev/stream/ whole and keeps this file, so a released tree names none of them.
TEST_COMMITS = os.path.join(REPO, "dev", "stream", "data", "test-commits.env")
# the corpus check table, which the internal repository lists in its tree and theorem-labs/oss-verify-proofs does not
CORPUS_TABLE = "dev/stream/data/corpus-checks.tsv"
# pr.yml's lint step that turns on git's parallel checkout before the checkout of the whole tree, and starts the
# base's fetch in the background there (docs/checking.md, "lint: the base's fetch")
LINT_PREFETCH = "git's parallel checkout (tools/oft/README.md, \"whole_tree_lint\", THE CHECKOUT)"
# the job's token, made up: the fixture's origin is a file: URL, which the token's extraheader does not reach
LINT_TOKEN = "ghs_stand-in-token-of-the-lint-job"


def git(t, *args):
    r = subprocess.run(GIT + ["-C", t.root, *args], env=GIT_ENV, capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError("git %s: %s" % (" ".join(args), r.stderr))
    return r.stdout.strip()


def commit(t):
    git(t, "add", "-A")
    git(t, "commit", "-q", "--allow-empty", "-m", "x")
    return git(t, "rev-parse", "HEAD")


def repo(t):
    """t as a git repository with a checker (tools/oft/check.py) and a file no check opens (tools/oft/lint.py), a
    counterexample and a finding; its first commit."""
    add_findings(t)
    t.write("tools/oft/check.py", "check\n")
    t.write("tools/oft/lint.py", "lint\n")
    # the shared actions pr.yml's base step requires on the base before a workflow uses them
    t.write(".github/actions/plan-drafts/action.yml", "name: plan-drafts\nruns:\n  using: composite\n  steps: []\n")
    t.write(".github/actions/place-drafts/action.yml", "name: place-drafts\nruns:\n  using: composite\n  steps: []\n")
    t.write(".gitattributes", "* text=auto eol=lf\n")
    git(t, "init", "-q")
    return commit(t)


def all_keys(t, facts_commit, change=None, tools=None):
    """{(unit, part): key} of every part the tree at t has to check."""
    change = change or facts_commit
    got = keys.keys(t.root, keys.wanted(facts.load(t.root)), facts_commit, change, tools or change)
    return {up: k for up, (k, _c) in got.items()}


def all_comps(t, facts_commit, change=None, tools=None):
    """{(unit, part): {component: id}} of every part the tree at t has to check."""
    change = change or facts_commit
    got = keys.keys(t.root, keys.wanted(facts.load(t.root)), facts_commit, change, tools or change)
    return {up: c for up, (_k, c) in got.items()}


def changed(a, b):
    return sorted(up for up in a if a[up] != b.get(up))


def tree_digest(t, rev):
    """The tree a deferred check's pin names (tools/oft/migration-pin.yaml): the SHA-256 of `git ls-tree -r REV`
    without the line of that file."""
    r = subprocess.run(GIT + ["-C", t.root, "ls-tree", "-r", rev], env=GIT_ENV, capture_output=True, check=True)
    lines = r.stdout.decode().splitlines(True)
    return hashlib.sha256("".join(l for l in lines if not l.endswith("\ttools/oft/migration-pin.yaml\n")).encode()
                          ).hexdigest()


def deferred_pin(tree_sha, check="deferred"):
    """A migration pin that defers the check of the tree tree_sha to a check of record, as the re-pin writes it."""
    return yamlio.dump({"schema": "oss-fuzz-theorems/migration-pin/1", "digest": "", "tree": tree_sha,
                        "check": check, "check_of_record": "a VM run of every part at the merge commit",
                        "pull_request": "release/join"})


def parts_of(all_of, parts, under=""):
    """[(unit, part)] of all_of with a part in parts, of a unit whose name starts with under."""
    return sorted(up for up in all_of if up[1] in parts and up[0].startswith(under))


def dune_case(test, t, before, rel, want):
    """Write a dune file at rel (a comment added to one that is there), commit, and check that the keys that moved
    against `before` are want; then put the tree back as it was and check that no key moved.  Every case is
    measured against the one baseline, so a regression in one does not cascade into the cases after it."""
    had = t.read(rel) if os.path.exists(t.path(rel)) else None
    try:
        t.write(rel, (had + "; a comment\n") if had is not None else "(dirs :standard)\n")
        git(t, "add", "-f", rel)
        test.assertEqual(changed(before, all_keys(t, commit(t))), want)
    finally:
        if had is None:
            os.remove(t.path(rel))
        else:
            t.write(rel, had)
        back = commit(t)
    test.assertEqual(changed(before, all_keys(t, back)), [])


# the attributes the repository's .gitattributes gives every file and a counterexample's inputs, in both layouts
LAYOUT_ATTRIBUTES = ("* text=auto eol=lf\ncounterexamples/**/*.bin binary\n"
                     "projects/*/*/counterexamples/**/*.bin binary\n")


def old_layout_repo(t):
    """t as test_layout.old_layout_tree lays it out (a proof with a proof library and a build record, a fuzz target
    with only a build record, a counterexample and a finding, all in the old layout) with a project's patch, rendered,
    with a checker and the repository's checkout attributes, as a git repository; its first commit."""
    old_layout_tree(t)
    t.write("patches/zlib/0001-stand-in.patch", "a stand-in patch\n")
    assert t.generate() == 0, t.last_output
    t.write("tools/oft/check.py", "check\n")
    t.write("tools/oft/lint.py", "lint\n")
    t.write(".gitattributes", LAYOUT_ATTRIBUTES)
    git(t, "init", "-q")
    return commit(t)


def port_layout(t):
    """`oft port-layout` and `oft generate` on t's working tree, committed: the new commit."""
    assert port.port_worktree(t.root, out=io.StringIO()) == 0
    assert t.generate() == 0, t.last_output
    return commit(t)


class Prepared:
    """The trees a test class builds once and hands each test a copy of (helpers.TreeCopy): a test that writes its
    tree writes its own copy, its git repository with it, and the tree kept serves the next test as it was made.  A
    tree is made when a test asks for it, so that a class whose tests are skipped makes none.  The first test that asks
    for a tree writes the tree made for it, since many trees serve one case alone (a case of its own files); the second
    asks for it again, so it is made once more and kept as made, and that test and every later one write a copy.
    Measured in the pod: tree() and PlanCase.released() take 0.45 s a case, 0.3 s of it in git; a copy of the tree they
    made with CLUSTER_TREE takes 0.17 s once its objects are in one pack (0.23 s) and its hooks/*.sample (which git never
    runs) are gone (ready_for_copies), and 0.45 s with its 170 loose objects and 14 samples: gVisor makes each file a
    copy writes dear."""

    def __init__(self):
        self.trees = {}
        self.asked = set()

    @contextlib.contextmanager
    def copy(self, key, make, pack=True):
        """(t, made): the tree that make(t) makes over a fresh tree(), or a copy of the one it made for key before,
        and what make returned (a commit, as repo returns its first).  With pack, the objects of a tree kept for its
        copies are packed; a caller that removes a loose object of the made tree from a copy asks for none."""
        key = (key, pack)
        if key in self.trees:
            source, made = self.trees[key]
            t = TreeCopy(source.root)
        else:
            t = Tree()
            try:
                made = make(t)
                if key in self.asked:
                    ready_for_copies(t, pack)
                    copy = TreeCopy(t.root)
                    self.trees[key] = (t, made)
                    t = copy
                self.asked.add(key)
            except BaseException:
                t.close()
                raise
        try:
            yield t, made
        finally:
            t.close()

    def close(self):
        for source, _made in self.trees.values():
            source.close()
        self.trees.clear()


class Scratch:
    """What a test class makes once for its tests, in a temporary directory of its own: the trees it copies
    (Prepared), and the bytecode cache of the Python children its steps start (PlanCase.tools_at)."""

    def __init__(self):
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-class-")
        self.prepared = Prepared()
        self.bytecode = os.path.join(self._tmp.name, "bytecode")
        # the cache mirrors the directory of each source file under it: this tools/'s own place there
        self.bytecode_tools = os.path.join(self.bytecode, os.path.realpath(TOOLS).lstrip(os.sep))
        os.makedirs(self.bytecode_tools)

    def close(self):
        self.prepared.close()
        self._tmp.cleanup()


class PreparedTrees:
    """The part of a test class whose tests start from trees it makes once (Scratch).  The scratch is made at its first
    use, not in setUpClass, so that a class whose tests are all skipped makes none, and so that a caller who makes an
    instance to borrow a helper (test_budgetwit_tools and test_workflow_verdicts do, with Plan's) gets one too;
    tearDownClass removes it, and for such a caller, who never reaches tearDownClass, the temporary directories' own
    finalizers do, at exit."""

    @property
    def scratch(self):
        cls = type(self)
        if cls.__dict__.get("_scratch") is None:
            cls._scratch = Scratch()
        return cls._scratch

    @classmethod
    def tearDownClass(cls):
        if cls.__dict__.get("_scratch") is not None:
            cls._scratch.close()
            cls._scratch = None
        super().tearDownClass()

    def repo_copy(self):
        """A copy of the fixture as repo makes it, made once a class: (t, its first commit)."""
        return self.scratch.prepared.copy(("repo",), repo)


class Keys(PreparedTrees, unittest.TestCase):
    def test_the_fixture_has_every_part(self):
        with self.repo_copy() as (t, _first):
            wanted = set(keys.wanted(facts.load(t.root)))
            self.assertLessEqual({(UNIT, "build"), (UNIT, "findings"), (CX_UNIT, "counterexamples")}, wanted)

    def test_the_version_names_the_formula_of_the_key(self):
        """Each raise of it changed what a key reads or how it is computed, so that no key of an earlier formula
        equals one of this one: 2 for the first step of the layout move (a component is the entries of a folder and
        the attributes of its files by their paths in it), 3 for the dune files of the build path (the lead's ruling
        of 2026-10-30), 4 for the licence evidence a proofs component leaves out (the lead's ruling of
        2026-11-05, unitpaths.PROOFS_DROP), 5 for the index of the record's evidence directory, which no check opens,
        which a licence-only change rewrites where a script writes it, and which that drop now names too, 6 for a
        Statements.v keyed by its Rocq code (OSSV-537, R10), 7 for the shared proof library, the component `common`
        of the build of a unit whose proofs opt in to it, and its package stanza in the dune-project component of a
        project whose proofs package depends on it (OSSV-1031)."""
        with self.repo_copy() as (t, head):
            got = keys.keys(t.root, keys.wanted(facts.load(t.root)), head, head, head)
            self.assertEqual({c["version"] for _k, c in got.values()}, {"7"})

    def test_a_component_reads_only_a_path_its_commit_s_listing_covers(self):
        """Attributes lists some paths of a commit once and serves every component from that listing: a path
        outside it raises instead of reading as "-", which would give a tree that holds the file the key of one
        that does not."""
        with self.repo_copy() as (t, head):
            at = keys.Attributes(t.root, head, ("projects",))
            self.assertNotEqual(at.id("projects/%s" % UNIT), "-")
            with self.assertRaisesRegex(ValueError, "^theories: no path of the listing"):
                at.id("theories")

    def test_a_test_repository_runs_no_background_git(self):
        """git's automatic maintenance after a commit could write into .git/objects while tree() deletes it."""
        with self.repo_copy() as (t, _first):
            for key, value in (("maintenance.auto", "false"), ("gc.auto", "0")):
                with self.subTest(key=key):
                    self.assertEqual(git(t, "config", "--get", key), value)

    def test_a_change_to_the_checker_changes_every_key(self):
        """The checker is every file of tools/ a check job puts on PYTHONPATH, with its checkout attributes."""
        changes = {"tools/oft/check.py": ("tools/oft/check.py", "check, changed\n"),
                   "a module beside oft/": ("tools/sitecustomize.py", "import os\n"),
                   "an attribute of a checker file": (".gitattributes",
                                                      "* text=auto eol=lf\ntools/oft/check.py -text\n"),
                   # oft check renders a statement folder's dune file and a proof library's with these templates
                   "the statement dune template": ("tools/oft/templates/harness-dune.tmpl", "@@ file\n"),
                   "the proof dune template": ("tools/oft/templates/proof-dune.tmpl", "@@ file\n")}
        for name, (path, text) in changes.items():
            with self.subTest(change=name), self.repo_copy() as (t, first):
                t.write(path, text)
                second = commit(t)
                before, after = all_keys(t, first), all_keys(t, second)
                self.assertEqual(changed(before, after), sorted(before))

    def test_a_proof_changes_the_build_of_its_unit_alone(self):
        with self.repo_copy() as (t, first):
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "Theorem x : True. Proof. exact I. Qed.\n")
            second = commit(t)
            self.assertEqual(changed(all_keys(t, first), all_keys(t, second)), [(UNIT, "build")])

    def test_a_file_under_proofs_lib_changes_no_key(self):
        """proofs/lib/ has no place in either layout (no row admits a file there, and oft port-layout refuses one),
        and no build reads it: no proof's dune file names a theory there."""
        with self.repo_copy() as (t, first):
            t.write("proofs/lib/Common.v", "Definition zero := 0.\n")
            self.assertEqual(changed(all_keys(t, first), all_keys(t, commit(t))), [])

    def test_dune_project_changes_the_builds_whose_bytes_of_it_change(self):
        """dune-project is the one file of a build path that dune_path_files leaves out: dune_project keys every
        byte of it a build reads, so a comment or another project's stanzas re-check no build, a project's own
        stanza re-checks that project's builds, and a form every build reads re-checks them all."""
        with self.repo_copy() as (t, first):
            before, before_comps = all_keys(t, first), all_comps(t, first)
            builds = sorted(up for up in before if up[1] == "build")
            text = t.read("dune-project")
            t.write("dune-project", text + '\n(package\n (name rocq-oss-fuzz-theorems-newproj)\n'
                                           ' (synopsis "Theorem statements about newproj (a project)")\n'
                                           ' (depends rocq-oss-fuzz-theorems-core))\n; a comment with a ( in it\n')
            self.assertEqual(changed(before, all_keys(t, commit(t))), [])
            t.write("dune-project", text + "; a comment, and nothing else, changed\n")
            self.assertEqual(changed(before, all_keys(t, commit(t))), [])
            self.assertIn("(name rocq-oss-fuzz-theorems-zlib)", text)
            t.write("dune-project", text.replace("(name rocq-oss-fuzz-theorems-zlib)",
                                                 "(name rocq-oss-fuzz-theorems-zlib)\n (tags (zlib))"))
            now = commit(t)
            zlib_builds = parts_of(builds, ("build",), "zlib/")
            self.assertEqual(changed(before, all_keys(t, now)), zlib_builds)
            zlib = all_comps(t, now)
            self.assertEqual(sorted(up for up in before_comps
                                    if before_comps[up].get("dune-project") != zlib[up].get("dune-project")),
                             zlib_builds)
            t.write("dune-project", text.replace("(using rocq", "(using  rocq", 1))
            self.assertEqual(changed(before, all_keys(t, commit(t))), builds)

    def test_a_counterexample_and_a_finding_change_their_own_part(self):
        with self.repo_copy() as (t, first):
            cx = next(os.path.join(dp, f) for dp, _d, fs in os.walk(t.path("counterexamples", CX_UNIT))
                      for f in fs if f.endswith(".yaml"))
            with open(cx, "a") as f:
                f.write("# x\n")
            second = commit(t)
            self.assertEqual(changed(all_keys(t, first), all_keys(t, second)), [(CX_UNIT, "counterexamples")])
            t.write("findings/zlib/unpatched.yaml", t.read("findings/zlib/unpatched.yaml") + "# x\n")
            third = commit(t)
            self.assertEqual(changed(all_keys(t, second), all_keys(t, third)), [(UNIT, "findings")])

    def test_a_harness_yaml_changes_every_part_of_its_project_alone(self):
        """`oft fetch` unpacks a project's archive only when every harness's builds are in it."""
        with self.repo_copy() as (t, first):
            t.write("projects/zlib/api-driver/harness.yaml", t.read("projects/zlib/api-driver/harness.yaml") + "#\n")
            second = commit(t)
            before = all_keys(t, first)
            self.assertEqual(changed(before, all_keys(t, second)),
                             sorted(up for up in before if up[0].startswith("zlib/")))

    def test_a_project_s_generated_files_change_no_key_and_its_facts_change_its_parts(self):
        """A proof re-renders projects/<p>/README.md; no check reads it."""
        with self.repo_copy() as (t, first):
            t.write("projects/zlib/README.md", t.read("projects/zlib/README.md") + "\nchanged\n")
            second = commit(t)
            self.assertEqual(changed(all_keys(t, first), all_keys(t, second)), [])
            t.write("projects/zlib/project.yaml", t.read("projects/zlib/project.yaml") + "# x\n")
            before = all_keys(t, second)
            self.assertEqual(changed(before, all_keys(t, commit(t))),
                             sorted(up for up in before if up[0].startswith("zlib/")))

    def test_an_attribute_that_changes_the_bytes_of_one_units_files_changes_that_unit_alone(self):
        """release/libreac's case: a .gitattributes line that gives one harness's files another attribute leaves
        every blob as it was."""
        with tree() as t:
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "Theorem x : True. Proof. exact I. Qed.\n")
            first = repo(t)
            t.write(".gitattributes", "* text=auto eol=lf\nproofs/%s/** -text\n" % UNIT)
            second = commit(t)
            self.assertEqual(changed(all_keys(t, first), all_keys(t, second)), [(UNIT, "build")])

    def test_project_of_names_the_project_of_a_file_a_key_reads_outside_its_harness_folders(self):
        """keys.project_of: p for projects/<p>/project.yaml, for p's unpatched.yaml in either layout and for a dune
        file directly in projects/<p>/ or proofs/<p>/, the files of p outside its harness folders that a key reads;
        None for a file of p that no key reads (its README.md, an opam file), for a file of a harness folder, for a
        dune file above p's folders or in a folder of p's that no build reads, and for a path outside a project."""
        for path, want in (("projects/zlib/project.yaml", "zlib"),
                           ("projects/zlib/unpatched.yaml", "zlib"),
                           ("findings/zlib/unpatched.yaml", "zlib"),
                           ("projects/zlib/dune", "zlib"),
                           ("proofs/zlib/dune", "zlib"),
                           ("projects/zlib/dune-workspace", "zlib"),
                           ("proofs/zlib/dune-file", "zlib"),
                           ("projects/zlib/README.md", None),
                           ("projects/zlib/rocq-oss-verify-zlib.opam", None),
                           ("projects/zlib/checksum_fuzzer/harness.yaml", None),
                           ("projects/zlib/checksum_fuzzer/dune", None),
                           ("projects/zlib/checksum_fuzzer/project.yaml", None),
                           ("projects/zlib/checksum_fuzzer/findings/stand-in-abort/finding.yaml", None),
                           ("findings/zlib/checksum_fuzzer/unpatched.yaml", None),
                           ("proofs/zlib/checksum_fuzzer/plain_halts/Proof.v", None),
                           ("proofs/zlib/project.yaml", None),
                           ("counterexamples/zlib/dune", None),
                           ("projects/dune", None),
                           ("dune", None),
                           ("dune-project", None),
                           ("theories/Images.v", None),
                           ("release.yaml", None),
                           ("project.yaml", None)):
            with self.subTest(path=path):
                self.assertEqual(keys.project_of(path), want)
        # the unpatched component of a findings key, in either layout, and the project file every key holds
        for lay in layout.LAYOUTS:
            self.assertEqual(keys.project_of(unitpaths.own(UNIT, "findings", lay)["unpatched"]), "zlib")
        self.assertEqual(keys.project_of(unitpaths.project_files("zlib", ["checksum_fuzzer"])[0]), "zlib")

    def test_project_of_owns_what_every_unit_s_keys_read_directly_in_its_project_s_own_folders(self):
        """keys.project_of held to the keys of every unit of the fixture tree: p owns each path of
        dune_path_files(p, h) that lies directly in a folder of p's own (three path parts, p the second), its
        project.yaml (unitpaths.project_files) and its unpatched.yaml in either layout; and no project owns a path of
        a harness folder, neither a path of dune_path_files that names the harness nor a file of the tree that
        layout.unit_of gives a unit."""
        with tree() as t:
            add_findings(t)
            units = sorted({unit for unit, _part in keys.wanted(facts.load(t.root))})
            self.assertLessEqual({UNIT, CX_UNIT}, set(units))
            files = t.files()
            for unit in units:
                p, h = unit.split("/")
                with self.subTest(unit=unit):
                    dune = keys.dune_path_files(p, h)
                    read = [rel for rel in dune if len(rel.split("/")) == 3 and rel.split("/")[1] == p]
                    self.assertTrue(read)
                    read += [unitpaths.project_files(p, ())[0]] + [layout.unpatched_path(p, lay)
                                                                   for lay in layout.LAYOUTS]
                    self.assertEqual({rel: keys.project_of(rel) for rel in read}, {rel: p for rel in read})
                    harness = [rel for rel in dune if h in rel.split("/")]
                    harness += [rel for rel in files if layout.unit_of(rel) == unit]
                    self.assertTrue(harness)
                    self.assertEqual([rel for rel in harness if keys.project_of(rel) is not None], [])


class KeysFilesNoCheckOpens(PreparedTrees, unittest.TestCase):
    """Keys's cases of the files that no check opens, which move no key (the shared generated files, the planner and
    its packer, the release cut's text search, the lists of internal paths, the enrollment scripts, the witness
    generator and port-layout), in a class of their own for their time: with them Keys took over the 60 s a class has
    alone on the pool's 16-CPU runner (Dispatch issue OSSV-1395; class-times.tsv's header has the seconds)."""

    def test_the_shared_generated_files_are_in_no_key(self):
        """The rule for the shared generated files rests on this: a commit that renders only them re-keys
        nothing, so a render of them, in a checkout or in a release, voids no check."""
        with self.repo_copy() as (t, c1):
            edited = [rel for rel in generate.existing_generated(t.root) if paths.is_shared(rel)]
            self.assertTrue(all(any(paths.match(p, r) is not None for r in edited) for p in paths.SHARED))
            for rel in edited:
                t.write(rel, "stale\n")
            c2 = commit(t)
            self.assertEqual(changed(all_keys(t, c1), all_keys(t, c2, tools=c1)), [])

    def test_a_change_to_a_file_no_check_opens_changes_no_key(self):
        with self.repo_copy() as (t, first):
            t.write("tools/oft/lint.py", "lint, changed\n")
            t.write("docs/x.md", "docs\n")
            t.write(".github/workflows/pr.yml", "on: push\n")
            # the images are keyed by the digests release.yaml pins, not by the files they are built from
            t.write("toolchain/runner.Dockerfile", "FROM scratch\n")
            t.write("toolchain/toolchain.lock", "checker: x\n")
            second = commit(t)
            self.assertEqual(changed(all_keys(t, first), all_keys(t, second)), [])

    def test_a_change_to_the_planner_changes_no_key(self):
        """plan.py is the planner that pr.yml's plan step runs (`oft plan`), and keys.NOT_THE_CHECKER names it: a
        change to it re-checks no fuzz target."""
        self.assertTrue(keys.not_the_checker("tools/oft/plan.py"))
        with tree() as t:
            t.write("tools/oft/plan.py", "plan\n")
            first = repo(t)
            t.write("tools/oft/plan.py", "plan, changed\n")
            second = commit(t)
            self.assertEqual(changed(all_keys(t, first), all_keys(t, second)), [])

    def test_the_packer_and_its_table_change_no_key(self):
        """pack.py and proof-times.tsv are the planner's: keys.NOT_THE_CHECKER names them, so adding or changing them
        re-checks no fuzz target."""
        for name in ("pack.py", "proof-times.tsv"):
            self.assertTrue(keys.not_the_checker("tools/oft/" + name), name)
        with self.repo_copy() as (t, first):
            t.write("tools/oft/pack.py", "pack\n")
            t.write("tools/oft/proof-times.tsv", "unit\tminutes\tpeak_gib\tcpus\n")
            second = commit(t)
            before = all_keys(t, first)
            self.assertEqual(changed(before, all_keys(t, second)), [])
            t.write("tools/oft/pack.py", "pack, changed\n")
            t.write("tools/oft/proof-times.tsv", "unit\tminutes\tpeak_gib\tcpus\n%s\t1\t1.0\t8\n" % UNIT)
            third = commit(t)
            self.assertEqual(changed(before, all_keys(t, third)), [])

    def test_the_shipped_text_search_and_the_migration_pin_change_no_key(self):
        """disclosure.py is the release cut's and the lint's, since only lint.py and release_tree.py import it and
        both are named too, and migration-pin.yaml is read by pr.yml's plan step alone: keys.NOT_THE_CHECKER names
        them, so setting the pin or changing the search re-checks no fuzz target."""
        for name in ("disclosure.py", "migration-pin.yaml"):
            self.assertTrue(keys.not_the_checker("tools/oft/" + name), name)
        with tree() as t:
            t.write("tools/oft/disclosure.py", "disclosure\n")
            t.write("tools/oft/migration-pin.yaml", "digest: ''\n")
            first = repo(t)
            t.write("tools/oft/disclosure.py", "disclosure, changed\n")
            t.write("tools/oft/migration-pin.yaml", "digest: '%s'\n" % ("a" * 64))
            second = commit(t)
            self.assertEqual(changed(all_keys(t, first), all_keys(t, second)), [])

    def test_the_lists_of_internal_paths_change_no_key(self):
        """lint.py's LINT_ONLY_INTERNAL and release_tree.py's INTERNAL name what only this repository has, such as
        .github/workflows/held-refscan.yml (Dispatch issue OSSV-377).  keys.NOT_THE_CHECKER names both files, so a new
        entry in them, and the workflow it names, re-check no fuzz target.  A change to a file of the checker still
        moves the digest."""
        for name in ("lint.py", "release_tree.py"):
            self.assertTrue(keys.not_the_checker("tools/oft/" + name), name)
        workflow = ".github/workflows/held-refscan.yml"
        with tree() as t:
            t.write("tools/oft/release_tree.py", 'INTERNAL = ("dev/enroll/",)\n')
            first = repo(t)
            before = all_keys(t, first)
            t.write("tools/oft/lint.py", 'LINT_ONLY_INTERNAL = ("dev/enroll/**", "%s")\n' % workflow)
            t.write("tools/oft/release_tree.py", 'INTERNAL = ("dev/enroll/", "%s")\n' % workflow)
            t.write(workflow, "on:\n  schedule:\n    - cron: '0 6 * * *'\n")
            second = commit(t)
            self.assertEqual(changed(before, all_keys(t, second)), [])
            self.assertEqual(keys.checker(t.root, first), keys.checker(t.root, second))
            t.write("tools/oft/check.py", "check, changed\n")
            third = commit(t)
            self.assertNotEqual(keys.checker(t.root, second), keys.checker(t.root, third))

    def test_the_enrollment_scripts_change_no_key(self):
        """tools/enroll/ is the enrollment pipeline enroll.yml and enroll-build.yml run, and `oft release-tree`
        removes it from a release: keys.NOT_THE_CHECKER names the directory, so adding a file to it or changing
        one re-checks no fuzz target."""
        self.assertTrue(keys.not_the_checker("tools/enroll/build"))
        with self.repo_copy() as (t, first):
            t.write("tools/enroll/build", "build\n")
            t.write("tools/enroll/tests/test_build.py", "import unittest\n")
            second = commit(t)
            before = all_keys(t, first)
            self.assertEqual(changed(before, all_keys(t, second)), [])
            t.write("tools/enroll/build", "build, changed\n")
            third = commit(t)
            self.assertEqual(changed(before, all_keys(t, third)), [])

    def test_the_witness_generator_changes_no_key(self):
        """tools/budgetwit/ is the budget-premise witness generator: it writes candidate proof text for a person to
        finish, and no check job opens it.  keys.NOT_THE_CHECKER names the directory, so adding a file to it or
        changing one re-checks no fuzz target.  A change to a file of the checker still moves the digest."""
        self.assertTrue(keys.not_the_checker("tools/budgetwit/gen_v.py"))
        self.assertTrue(keys.not_the_checker("tools/budgetwit/lean/emitter.py"))
        with self.repo_copy() as (t, first):
            t.write("tools/budgetwit/gen_v.py", "generate\n")
            t.write("tools/budgetwit/carriers/YK15.v.in", "(* carrier *)\n")
            second = commit(t)
            before = all_keys(t, first)
            self.assertEqual(changed(before, all_keys(t, second)), [])
            t.write("tools/budgetwit/gen_v.py", "generate, changed\n")
            third = commit(t)
            self.assertEqual(changed(before, all_keys(t, third)), [])
            t.write("tools/oft/check.py", "check, changed\n")
            fourth = commit(t)
            self.assertNotEqual(keys.checker(t.root, third), keys.checker(t.root, fourth))

    def test_a_change_to_port_layout_changes_no_key(self):
        """port.py and ci/port-check.sh move a tree to the per-project layout and check the moved tree; no check opens
        them (Checker says so), so a change to them re-checks no fuzz target."""
        ported = ("tools/oft/port.py", "tools/oft/ci/port-check.sh")
        with tree() as t:
            for rel in ported:
                t.write(rel, "port\n")
            first = repo(t)
            for rel in ported:
                t.write(rel, "port, changed\n")
            self.assertEqual(changed(all_keys(t, first), all_keys(t, commit(t))), [])


class KeysDune(PreparedTrees, unittest.TestCase):
    """Keys's cases of the dune files of a build path in the old layout, of the opam stem's dune-project stanzas and of
    what a hand-written dune file may hold, in a class of their own for their time: with them Keys took over the 60 s
    a class has alone on the pool's 16-CPU runner (Dispatch issue OSSV-1395; class-times.tsv's header has the
    seconds)."""

    def test_dune_project_ids_follow_the_opam_stem(self):
        """In a tree whose release.yaml names another opam stem, a build reads the stanzas of the packages that stem
        names: each is found, and a change to the project's own stanza re-keys that project's builds alone."""
        with tree(render=False) as t:
            rename_namespace(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            first = repo(t)
            self.assertEqual(keys.release_names(t.root, first), (NEW_NAMESPACE, NEW_OPAM_STEM))
            _shared, package, _ordered = unitpaths.dune_project_forms(unitpaths.forms(t.read("dune-project")), "zlib",
                                                                      NEW_OPAM_STEM)
            self.assertEqual(sorted(package), sorted(unitpaths.dune_packages("zlib", NEW_OPAM_STEM)))
            self.assertIn("rocq-oss-verify-zlib", package)
            before = all_keys(t, first)
            builds = sorted(up for up in before if up[1] == "build")
            text = t.read("dune-project")
            t.write("dune-project", text.replace("(name rocq-oss-verify-zlib)", "(name rocq-oss-verify-zlib)\n (tags (z))"))
            self.assertEqual(changed(before, all_keys(t, commit(t))), parts_of(builds, ("build",), "zlib/"))

    def test_a_dune_file_of_an_old_layout_build_path_changes_the_builds_under_it(self):
        """In the old layout a unit's build path is the repository root, projects/, projects/<p>/, its statement
        folder, proofs/, proofs/<p>/, its proofs folder, and the counterexamples and findings folders the new
        layout would put in the statement folder.  `dune build` of the statements and the proofs reads the files of
        that path, and no key held them before the lead's ruling of 2026-10-30: a dune file in any of them, under
        any of the names dune reads, now changes the build keys under it.  A dune file inside a unit's
        counterexamples or findings folder is in that folder's id as well, so it changes that part's key too, as
        any other file of the folder does; the barrier name, dune, is the one the folder's id drops.  The folders
        above the old layout's counterexamples and findings folders are on no build path, and a dune file there
        changes no key at all."""
        with self.repo_copy() as (t, first):
            before = all_keys(t, first)
            self.assertTrue(len({up[0].split("/")[0] for up in before if up[1] == "build"}) > 1, sorted(before))
            for rel, parts, under in (("dune", ("build",), ""), ("dune-workspace", ("build",), ""),
                                      ("proofs/dune", ("build",), ""), ("proofs/dune-file", ("build",), ""),
                                      ("proofs/zlib/dune", ("build",), "zlib/"),
                                      ("proofs/zlib/dune-workspace", ("build",), "zlib/"),
                                      ("proofs/%s/dune" % UNIT, ("build",), UNIT),
                                      ("counterexamples/%s/dune" % CX_UNIT, ("build", "counterexamples"), CX_UNIT),
                                      ("findings/%s/dune-workspace" % UNIT, ("build", "findings"), UNIT),
                                      ("counterexamples/dune-workspace", (), ""),
                                      ("counterexamples/json/dune-file", (), ""),
                                      ("findings/dune", (), "")):
                with self.subTest(rel=rel):
                    dune_case(self, t, before, rel, parts_of(before, parts, under))

    def test_what_a_hand_written_dune_file_may_hold_changes_no_key(self):
        """The tests' own theory and rules, as tests/ has them: none of it reaches another build."""
        with self.repo_copy() as (t, first):
            t.write("tests/dune", "(include_subdirs qualified)\n(data_only_dirs negative)\n"
                                  "(rocq.theory\n (name OssFuzzTheorems.Tests)\n (theories OssFuzzTheorems.Core))\n")
            t.write("tests/toy/dune", '(rule (targets x.v) (deps %{project_root}/docs/x.md) (action (copy %{deps} '
                                      '%{targets})))\n(alias (name toy))\n')
            t.write("tests/Model.v", "Definition x := 0.\n")
            self.assertEqual(changed(all_keys(t, first), all_keys(t, commit(t))), [])

    def test_hand_theory_follows_the_namespace(self):
        """tests/dune may declare the tests' theory in the namespace that release.yaml names at the commit it is read
        from, and no other: tests/ is no change's file, so a change's names do not reach it."""
        dune = "(include_subdirs qualified)\n(rocq.theory\n (name %s.Tests)\n (theories %s.Core))\n"
        with tree() as t:
            t.write("tests/dune", dune % (names.NAMESPACE_DEFAULT, names.NAMESPACE_DEFAULT))
            before = repo(t)
            keys.check_hand_dune(t.root, before)
            rename_namespace(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            renamed = commit(t)
            keys.check_hand_dune(t.root, before, renamed)   # tests/dune read at the facts commit, with its names
            with self.assertRaisesRegex(keys.NoKey, "^tests/dune: a hand-written dune file declares the theory "
                                                    "OssFuzzTheorems.Tests, .*; only OSSVerify.Tests may be declared"):
                keys.check_hand_dune(t.root, renamed)
            t.write("tests/dune", dune % (NEW_NAMESPACE, NEW_NAMESPACE))
            keys.check_hand_dune(t.root, commit(t))

    def test_theories_dune_holds_only_the_core_s_theory(self):
        """theories/ is in every build's key; a rule there could build the core from a file outside it."""
        with self.repo_copy() as (t, _first):
            t.write("theories/dune", "(rocq.theory (name OssFuzzTheorems.Core))\n"
                                     "(rule (targets X.v) (action (copy ../docs/x X.v)))\n")
            with self.assertRaisesRegex(keys.NoKey, "^theories/dune: a hand-written dune file with a rule stanza"):
                all_keys(t, commit(t))


class KeysModelsAndImages(PreparedTrees, unittest.TestCase):
    """Keys's cases of what every build reads (theories/, the toolchain, the images, rocqchk) and of a project's and a
    harness's own model and checker, in a class of their own for their time: with them Keys took over the 60 s a class
    has alone on the pool's 16-CPU runner (Dispatch issue OSSV-1395; class-times.tsv's header has the seconds)."""

    def test_theories_and_the_toolchain_change_every_build_and_nothing_else(self):
        for path, text in (("theories/Extra.v", "Definition x := 0.\n"),
                           ("toolchain/allowed-axioms.txt", "Corelib.Init.Something.prim\n")):
            with self.subTest(path=path), self.repo_copy() as (t, first):
                t.write(path, text)
                second = commit(t)
                before = all_keys(t, first)
                self.assertEqual(changed(before, all_keys(t, second)),
                                 sorted(up for up in before if up[1] == "build"))

    def test_each_image_changes_the_parts_that_run_in_it(self):
        for image, parts in (("runner", ("counterexamples", "findings")), ("checker", ("build",))):
            with self.subTest(image=image), self.repo_copy() as (t, first):
                r = t.yaml("release.yaml")
                r["images"][image] = r["images"][image].split("@")[0] + "@sha256:" + "4" * 64
                t.put_yaml("release.yaml", r)
                second = commit(t)
                before = all_keys(t, first)
                self.assertEqual(changed(before, all_keys(t, second)), sorted(up for up in before if up[1] in parts))

    def test_a_project_s_own_checker_changes_its_own_build_parts_and_no_other_key(self):
        """OSSV-769: a project that names its own model and checker in project.yaml has its build parts keyed with
        that checker (keys.checker_images, unitmodel.py), so a pass recorded in release.yaml's checker never counts
        for them; its other parts, which run in release.yaml's runner, move only with project.yaml (the project
        component); and every key of every other project is byte-identical under the same tools."""
        with self.repo_copy() as (t, first):
            before = keys.keys(t.root, keys.wanted(facts.load(t.root)), first, first, first)
            name_own_model(t, "json")
            second = commit(t)
            after = keys.keys(t.root, keys.wanted(facts.load(t.root)), second, second, second)
            release = t.yaml("release.yaml")["images"]
        self.assertEqual(sorted(after), sorted(before))
        self.assertLessEqual({(CX_UNIT, "build"), (CX_UNIT, "counterexamples")}, set(before))
        for up, (key, comp) in before.items():
            with self.subTest(part=up):
                moved = sorted(name for name in comp if comp[name] != after[up][1][name])
                if up[0] == CX_UNIT:
                    self.assertEqual(moved, ["image", "project"] if up[1] == "build" else ["project"])
                    self.assertNotEqual(after[up][0], key)
                    self.assertEqual(after[up][1]["image"], OWN_CHECKER if up[1] == "build" else release["runner"])
                else:
                    self.assertEqual(after[up][0], key)
                self.assertEqual(comp["image"], release["checker" if up[1] == "build" else "runner"])

    def test_a_project_that_names_one_block_alone_has_no_key(self):
        """unitmodel.resolve fails closed on a project.yaml that names semantics and no images, or images and no
        semantics: every part of that project is refused, naming the file, and no build of it is keyed at
        release.yaml's checker in its place.  Another project's units key as before."""
        for block, other in (("semantics", "images"), ("images", "semantics")):
            with self.subTest(block=block), self.repo_copy() as (t, first):
                name_own_model(t, "json", blocks=(block,))
                second = commit(t)
                for part in ("build", "counterexamples"):
                    with self.assertRaisesRegex(keys.NoKey, r"^projects/json/project\.yaml at %s: names %s and no %s: "
                                                % (second, block, other)):
                        keys.keys(t.root, [(CX_UNIT, part)], second, second, second)
                self.assertEqual(keys.keys(t.root, [(UNIT, "build")], second, second, second),
                                 keys.keys(t.root, [(UNIT, "build")], first, first, first))

    def test_a_harness_yaml_the_tree_lists_and_git_cannot_read_has_no_key(self):
        """Fail closed: git cat-file answers `missing`, with exit 0, for an object it cannot read as for a path the
        commit does not have.  On the shared fixture, pub/own's harness.yaml names model B and the commit's tree lists
        it; with its object gone, each part of pub/own is refused naming the file (keys.unit_models reads which
        harness.yaml the tree lists, and unitmodel.units_at_commit's GitReadError is a NoKey), never keyed at pub's
        checker as a harness the commit has not is."""
        with self.repo_copy() as (t, _first):
            pub_fixture(t)
            head = commit(t)
            self.assertEqual(keys.checker_images(t.root, head, [OWN, SIB]), {OWN: B_CHECKER, SIB: A_CHECKER})
            blob = git(t, "rev-parse", "%s:%s" % (head, OWN_YAML))
            os.remove(os.path.join(t.root, ".git", "objects", blob[:2], blob[2:]))
            refusal = r"^%s at %s: in the commit's tree, but git cannot read its object" % (re.escape(OWN_YAML), head)
            with self.assertRaisesRegex(keys.NoKey, refusal):
                keys.checker_images(t.root, head, [OWN, SIB])
            for part in ("build", "findings"):
                with self.subTest(part=part), self.assertRaisesRegex(keys.NoKey, refusal):
                    keys.keys(t.root, [(OWN, part)], head, head, head)

    def test_a_harness_s_own_checker_keys_its_build_parts(self):
        """OSSV-775 (R1, the content keys), on the shared fixture: pub/own's build part is keyed with the checker its
        harness.yaml names, over its project's (keys.unit_models, unitmodel.units_at_commit), pub/sib's with pub's,
        and dflt's units with release.yaml's; every other part with release.yaml's runner.  Which of theories/ a build
        is keyed with is the unit's own answer too (unitmodel.at_another_model): pub/own's key and view hold the
        files of theories/ that compile at every model and theories/dune alone, and dflt's units all of theories/.
        With pub at release.yaml's model again, pub/own still keys and views the core alone, by its own harness.yaml,
        and its sibling all of theories/."""
        with tree() as t:
            t.write("theories/Premises.v", "Definition premise := 0.\n")
            t.write("theories/dune", "(rocq.theory (name %s))\n" % names.rocq_core(names.NAMESPACE_DEFAULT))
            repo(t)
            pub_fixture(t)
            head = commit(t)
            comps = all_comps(t, head)
            release = t.yaml("release.yaml")["images"]
            at = keys.Attributes(t.root, head, keys.FACTS_PATHS)
            core, whole = at.id("theories", ("Premises.v",)), at.id("theories")
            self.assertNotEqual(core, whole)
            self.assertLessEqual({(OWN, "build"), (OWN, "findings"), (SIB, "build"), (DFLT, "build"),
                                  (DFLT, "counterexamples")}, set(comps))
            for (unit, part), comp in comps.items():
                with self.subTest(unit=unit, part=part):
                    if part != "build":
                        self.assertEqual(comp["image"], release["runner"])
                        continue
                    self.assertEqual(comp["image"], {OWN: B_CHECKER, SIB: A_CHECKER}.get(unit, release["checker"]))
                    self.assertEqual(comp["theories"], core if unit in (OWN, SIB) else whole)

            def theories(unit):
                return [r for r in unitpaths.view(t.root, unit, "build") if r.split("/")[0] == "theories"]
            self.assertEqual(theories(OWN), ["theories/Images.v", "theories/Shapes.v", "theories/dune"])
            self.assertEqual(theories(DFLT), ["theories"])
            t.put_yaml(PUB_YAML, {k: v for k, v in t.yaml(PUB_YAML).items() if k not in unitmodel.BLOCKS})
            comps = all_comps(t, commit(t))
            self.assertEqual((comps[(OWN, "build")]["image"], comps[(OWN, "build")]["theories"]), (B_CHECKER, core))
            self.assertEqual((comps[(SIB, "build")]["image"], comps[(SIB, "build")]["theories"]),
                             (release["checker"], whole))
            self.assertEqual(theories(OWN), ["theories/Images.v", "theories/Shapes.v", "theories/dune"])
            self.assertEqual(theories(SIB), ["theories"])

    def test_a_harness_s_own_model_moves_its_own_key(self):
        """R3: a unit's key digests its own harness's model fields.  On the shared fixture, a new commit of pub/own's
        model, with the same checker, moves each part of pub/own in its harness component alone (its statement
        folder, which holds its harness.yaml whole) and no other key; a new checker moves its build's image too."""
        with self.repo_copy() as (t, _first):
            pub_fixture(t)
            before = all_comps(t, commit(t))
            self.assertLessEqual({(OWN, "build"), (OWN, "findings")}, set(before))
            for changes, build_moves in (({"commit": "b1" * 20}, ["harness"]),
                                         ({"commit": "b1" * 20, "checker": B_CHECKER[:-64] + "7" * 64},
                                          ["harness", "image"])):
                with self.subTest(changes=sorted(changes)):
                    name_harness_model(t, **changes)
                    after = all_comps(t, commit(t))
                    self.assertEqual(sorted(after), sorted(before))
                    for up in before:
                        moved = sorted(name for name in before[up] if before[up][name] != after[up][name])
                        want = [] if up[0] != OWN else build_moves if up[1] == "build" else ["harness"]
                        self.assertEqual(moved, want, up)
                    name_harness_model(t)
                    self.assertEqual(all_comps(t, commit(t)), before)

    def test_a_harness_s_own_model_moves_no_key_of_its_siblings(self):
        """R3: a unit's key holds no model of its project's other harnesses.  pub/own takes its own model, its two
        blocks as docs/checking.md gives them (semantics, then images, each a block mapping, as the file's last
        entries), with a blank line and a comment line above them: the keys of pub/own's parts move, and no key of a
        sibling or of any other unit, though every harness.yaml is in every key of its project (keys._project).  It is
        there by its text less its blocks and the lines directly above them (unitmodel.strip_model), which is the text
        it had before.  A new model of it later moves no sibling's key either."""
        with self.repo_copy() as (t, first):
            before = all_keys(t, first)
            name_harness_model(t)
            text = t.read(OWN_YAML)
            self.assertRegex(text, r"[^\n]\n\n# [^\n]*\nsemantics:\n  name: [^\n]+\n  version: [^\n]+\n"
                                   r"  repository: [^\n]+\n  commit: %s\nimages:\n  checker: \S+\n\Z" % B_COMMIT)
            after = all_keys(t, commit(t))
            self.assertEqual(changed(before, after), parts_of(before, keys.PARTS, OWN))
            self.assertTrue(changed(before, after))
            name_harness_model(t, commit="b1" * 20, version="unreleased")
            self.assertEqual(changed(after, all_keys(t, commit(t))), parts_of(before, keys.PARTS, OWN))

    def test_a_sibling_s_other_fields_still_move_the_key(self):
        """R3 keeps every other input of the key: a harness.yaml at its own model is in its siblings' keys by every
        byte but its two blocks and the blank and comment lines directly above them, so a change to another of its
        fields (its summary), or a comment line elsewhere in it, moves every part of every unit of its project, in the
        project component, as a change to any harness.yaml does (the test of a harness.yaml that changes every part of
        its project alone, above); a unit of another project moves not."""
        with self.repo_copy() as (t, _first):
            pub_fixture(t)
            first = commit(t)
            before = all_comps(t, first)
            text = t.read(OWN_YAML)
            self.assertIn("\nsummary: ", text)
            for case, edited in (("its summary", text.replace("\nsummary: ", "\nsummary: Still ", 1)),
                                 ("a comment line at its top", "# a note above every entry\n" + text)):
                with self.subTest(case=case):
                    t.write(OWN_YAML, edited)
                    after = all_comps(t, commit(t))
                    self.assertEqual(changed(before, after), sorted(up for up in before if up[0].startswith("zlib/")))
                    for up in before:
                        if up[0].startswith("zlib/") and up[0] != OWN:
                            self.assertEqual([n for n in before[up] if before[up][n] != after[up][n]], ["project"])
                    t.write(OWN_YAML, text)
                    self.assertEqual(all_comps(t, commit(t)), before)

    def test_with_no_harness_at_its_own_model_the_project_component_is_the_object_id_digest(self):
        """D6 moves no key of today's tree: while no harness.yaml of a project holds `semantics` or `images`, the
        project component (keys._project) is the digest of each file's object id and attributes, as it was before
        OSSV-775; so it is while one holds either word in a comment alone and names no block.  When pub/own takes its
        own model, its object id moves and the component does not: it holds the blob id of its text less its blocks,
        computed from git's bytes, which is the object id it had before."""
        def object_id_digest(t, at):
            attrs = keys.Attributes(t.root, at, ("projects",))
            rows = keys.ls_tree(t.root, at, "--", "projects/zlib/")
            folders = [path.rsplit("/", 1)[-1] for _mode, kind, _oid, path in rows if kind == "tree"]
            files = unitpaths.project_files("zlib", folders)
            ids = keys.object_ids(t.root, ["%s:%s" % (at, f) for f in files])
            return keys.digest("%s=%s %s" % (f, ids["%s:%s" % (at, f)], attrs.of(f)) for f in files)

        def project(t, at):
            return keys._project(t.root, at, "zlib", keys.Attributes(t.root, at, ("projects",)))

        with self.repo_copy() as (t, first):
            self.assertEqual(project(t, first), object_id_digest(t, first))
            t.write(SIB_YAML, t.read(SIB_YAML) + "# names no semantics or images block\n")
            second = commit(t)
            self.assertEqual(project(t, second), object_id_digest(t, second))
            self.assertNotEqual(project(t, second), project(t, first))
            name_harness_model(t)
            third = commit(t)
            self.assertNotEqual(object_id_digest(t, third), object_id_digest(t, second))
            self.assertEqual(project(t, third), project(t, second))
            spec = "%s:%s" % (second, OWN_YAML)
            self.assertEqual(keys.blob_id(keys.blob_bytes(t.root, [spec])[spec][1], "0" * 40),
                             keys.object_ids(t.root, [spec])[spec])

    def test_rocqchk_changes_every_build_and_nothing_else(self):
        with self.repo_copy() as (t, head):
            wanted = keys.wanted(facts.load(t.root))
            plain = {up: k for up, (k, _c) in keys.keys(t.root, wanted, head, head, head).items()}
            checked = {up: k for up, (k, _c) in keys.keys(t.root, wanted, head, head, head, rocqchk=True).items()}
            self.assertEqual(changed(plain, checked), sorted(up for up in plain if up[1] == "build"))


class KeysShadowDune(PreparedTrees):
    """A hand-written dune file that could shadow a theory gives no key (keys.NoKey).  A dune file oft generate does
    not write, wherever lint admits one, could declare a theory a build finds before the installed one, or bring in
    what this reader cannot see.  So could one under projects/<p>/bin/, which lint never reads (paths.IGNORED_PATTERNS)
    and a pattern of two name segments would take for a harness's generated dune file: it is refused once it is
    tracked.  It is no test class itself: its 99 cases, each of the PATHS of KeysShadowDuneTop, KeysShadowDuneUnit and
    KeysShadowDuneLicencesAndBin with each of TEXTS on a copy of the class's repository (repo_copy), took over the 60 s
    a class has on the pool's 16-CPU runner in one test, so each of those three classes, a class of its own for its
    time, runs the test on its own three PATHS, and between them every case runs once (Dispatch issue OSSV-1395;
    class-times.tsv's header has the seconds)."""

    TEXTS = {"a shadow of the model": "(rocq.theory (name LinuxProcessSemantics))\n",
             "a shadow of the core": "(coq.theory (name OssFuzzTheorems.Core))\n",
             "a theory with no name": "(rocq.theory (theories Stdlib))\n",
             "an include": "(include ../shadow.inc)\n",
             "a subdir": "(subdir s (rocq.theory (name LinuxProcessSemantics)))\n",
             "a library": "(library (name zarith))\n",
             "the tests' name in a line comment": "(rocq.theory ; (name OssFuzzTheorems.Tests)\n"
                                                  " (name LinuxProcessSemantics))\n",
             # '#|' is not a comment to dune: its atoms around a stanza hide nothing
             "a theory between '#|' and '|#' atoms": "(rule (alias hide) (action (echo #|)))\n"
                                                     "(rocq.theory (name LinuxProcessSemantics))\n"
                                                     "(rule (alias hide2) (action (echo |#)))\n",
             # a block string runs to the end of its line, so the stanza after it is live
             "a theory after a block string": '(rule (alias hide) (action (echo "\\| x\n)))\n'
                                              "(rocq.theory (name LinuxProcessSemantics))\n"
                                              '; ")))\n',
             "the tests' name in a string": '(rocq.theory (synopsis "(name OssFuzzTheorems.Tests)")'
                                            ' (name LinuxProcessSemantics))\n',
             "two names": "(rocq.theory (name OssFuzzTheorems.Tests) (name LinuxProcessSemantics))\n"}

    def test_a_hand_written_dune_file_that_could_shadow_a_theory_gives_no_key(self):
        """Each of the class's PATHS, with each of TEXTS, tracked in a copy of the class's repository, gives no key."""
        for path in self.PATHS:
            for what, text in self.TEXTS.items():
                with self.subTest(path=path, what=what), self.repo_copy() as (t, _first):
                    t.write(path, text)
                    git(t, "add", "-f", path)
                    with self.assertRaisesRegex(keys.NoKey, "^%s: a hand-written dune file" % path):
                        all_keys(t, commit(t))


class KeysShadowDuneTop(KeysShadowDune, unittest.TestCase):
    """KeysShadowDune's cases in folders of the repository's top level, in a class of their own for their time
    (KeysShadowDune says why)."""

    PATHS = ("tests/shadow/dune", "docs/dune", "counterexamples/dune")


class KeysShadowDuneUnit(KeysShadowDune, unittest.TestCase):
    """KeysShadowDune's cases in a fuzz target's source and proofs folders, in a class of their own for their time
    (KeysShadowDune says why)."""

    PATHS = ("projects/%s/source/dune" % UNIT, "proofs/%s/plain_halts/classifier/dune" % UNIT,
             "proofs/%s/provenance/recipe/dune" % UNIT)


class KeysShadowDuneLicencesAndBin(KeysShadowDune, unittest.TestCase):
    """KeysShadowDune's cases in a provenance folder's LICENSES/ and in a project's bin/, in a class of their own for
    their time (KeysShadowDune says why)."""

    PATHS = ("proofs/%s/provenance/LICENSES/dune" % UNIT, "projects/zlib/bin/dune", "projects/zlib/bin/images/dune")


class KeysModelDune(PreparedTrees, unittest.TestCase):
    """The model's and a dependency folder's hand-written dune files, refused, and the model's rendered stanza, in no
    key; KeysShadowDune's classes hold the dune files elsewhere that could shadow a theory."""

    def test_a_hand_written_model_dune_file_that_declares_the_theory_is_still_refused(self):
        """The model keeps no dune file (OSSV-980, R5): oft check writes its stanza, untracked, and a tracked one -- the
        rendered stanza itself among them -- declares GatewayModel, which a build finds before any other, so
        check_hand_dune refuses it as it refuses every hand-written theory but the tests' own."""
        rel = helpers.PROGRAM_MODEL + "/dune"
        rendered = generate.dependency_dune("dev/gateway-model", names.OPAM_STEM_DEFAULT)
        for what, text in (("the rendered stanza", rendered),
                           ("a stanza of its own", "(rocq.theory (name GatewayModel) (theories Stdlib))\n")):
            with self.subTest(what=what), tree() as t:
                program_tree(t, "shapes")
                repo(t)
                t.write(rel, text)
                git(t, "add", "-f", rel)
                with self.assertRaisesRegex(keys.NoKey, "^%s: a hand-written dune file declares the theory GatewayModel"
                                            % re.escape(rel)):
                    all_keys(t, commit(t))

    def test_a_change_s_dune_file_in_a_dependency_s_folder_is_read_at_the_change(self):
        """The key reads a dependency's folder at the change (dependencies.is_dependency_path), and pr.yml's check job
        lays the change's folder over the base, so check_hand_dune reads a dune file there at the change too: one a
        change adds under the model's theories with a stanza HAND_DUNE_STANZAS does not name, or that declares a theory,
        is refused with the base as the facts, naming it, and with the change as the facts (the merge group) as
        before."""
        rel = helpers.PROGRAM_MODEL + "/sub/dune"
        for text, why in (("(library (name zarith))\n", "a hand-written dune file with a library stanza"),
                          ("(rocq.theory (name GatewayModel.Sub))\n",
                           "a hand-written dune file declares the theory GatewayModel.Sub")):
            with self.subTest(text=text), tree() as t:
                program_tree(t, "shapes")
                base = repo(t)
                t.write(rel, text)
                git(t, "add", "-f", rel)
                change = commit(t)
                refused = "^%s: %s" % (re.escape(rel), why)
                for facts_at, args in (("the base", (base, change)), ("the change", (change,))):
                    with self.subTest(facts=facts_at), self.assertRaisesRegex(keys.NoKey, refused):
                        keys.check_hand_dune(t.root, *args)

    def test_the_rendered_model_dune_is_in_no_key(self):
        """oft check writes the model's stanza in the tree it checks (check.render_dependencies), and .gitignore names
        it: a commit of that tree holds no such file, and every key is the key of the tree before the write."""
        ignore = os.path.join(REPO, ".gitignore")
        if not os.path.exists(ignore):
            self.skipTest("no .gitignore beside tools/oft")
        with tree() as t, open(ignore) as f:
            t.write(".gitignore", f.read())
            program_tree(t, "shapes")
            first = repo(t)
            before = all_keys(t, first)
            h = facts.load(t.root).projects["toy"].harnesses["prog"]
            out = io.StringIO()
            check.render_dependencies(t.root, h, out)
            rel = helpers.PROGRAM_MODEL + "/dune"
            self.assertEqual(out.getvalue(), "%s: written as this oft generate renders it\n" % rel)
            self.assertEqual(t.read(rel), generate.dependency_dune("dev/gateway-model", names.OPAM_STEM_DEFAULT))
            self.assertEqual(git(t, "status", "--porcelain", "--untracked-files=all"), "")
            second = commit(t)
            self.assertEqual(git(t, "ls-tree", "-r", "--name-only", second, "--", rel), "")
            self.assertEqual(all_keys(t, second), before)


class StatementCodeCase(PreparedTrees):
    """The helpers of the statement-code rule's tests, which StatementCode and StatementCodeShapesAndBatches share.  It
    is no test class itself."""

    @staticmethod
    def byte_cases():
        clean = b"Definition x := 0.\n"
        return [
            ("quotation", clean + b":{{ x }}\n", clean),
            ("comment open at the end", clean + b"(* unfinished", clean),
            ("string open at the end", clean + b'"unfinished', clean),
            ("NUL", clean + b"(* \0 *)\n", clean),
            ("carriage return", clean + b"(* \r *)\n", clean),
            ("not UTF-8", clean + b"\xff\n", clean),
            ("over facts.MAX_BYTES", b"(*" + b"x" * (facts.MAX_BYTES - 4) + b"*)\n",
             b"(*" + b"x" * (facts.MAX_BYTES - 5) + b"*)\n"),
            ("imeout outside comments", clean + b"Timeout 5 exact I.\n", clean),
            ("imeout outside comments", clean + b"Set Default Timeout 5.\n", clean),
            ("imeout outside comments", clean + b"Control.timeout 5.\n", clean),
            ("imeout outside comments", clean + b"timeoutf 5.\n", clean),
            ("imeout outside comments", clean + b'Definition s := "Timeout 5".\n', clean),
        ]

    def compare(self, before, after, moves, rel=None):
        with self.repo_copy() as (t, _first):
            rel = rel or "projects/%s/Statements.v" % UNIT
            wanted = keys.wanted(facts.load(t.root))
            t.write(".gitattributes", "* -text\n")
            t.write(rel, before, "wb")
            first = commit(t)
            a = keys.keys(t.root, wanted, first, first, first)
            t.write(rel, after, "wb")
            second = commit(t)
            b = keys.keys(t.root, wanted, second, second, first)
            self.assertEqual(changed(a, b), [(UNIT, "build"), (UNIT, "findings")] if moves else [])
            return a, b

    @contextlib.contextmanager
    def partial(self, origin="origin"):
        with self.repo_copy() as (source, base), tempfile.TemporaryDirectory() as d:
            wanted = keys.wanted(facts.load(source.root))
            expected = keys.keys(source.root, wanted, base, base, base)
            oids = []
            for unit in sorted({u for u, _p in wanted}):
                rel = "projects/%s/Statements.v" % unit
                oids.append(git(source, "rev-parse", "%s:%s" % (base, rel)))
                source.write(rel, source.read(rel) + "(* head of %s *)\n" % unit)
            head = commit(source)
            git(source, "config", "uploadpack.allowFilter", "true")
            git(source, "config", "uploadpack.allowAnySHA1InWant", "true")
            clone = SimpleNamespace(root=os.path.join(d, "clone"))
            done = subprocess.run(GIT + ["clone", "-q", "--depth=1", "--filter=blob:none", "--origin", origin,
                                         "file://" + source.root, clone.root], env=GIT_ENV, capture_output=True)
            self.assertEqual(done.returncode, 0, done.stderr)
            git(clone, "fetch", "-q", "--no-tags", "--depth=1", origin, base)
            inventory = git(clone, "cat-file", "--batch-all-objects", "--batch-check=%(objectname)").splitlines()
            self.assertEqual(set(oids) & set(inventory), set())
            self.assertEqual(len(set(oids)), 3)
            trace = os.path.join(d, "trace")
            yield clone, base, head, wanted, expected, sorted(oids), trace

    def traced(self, clone, base, wanted, trace):
        with mock.patch.dict(os.environ, GIT_TRACE=trace):
            return keys.keys(clone.root, wanted, base, base, base)

    def trace_counts(self, trace):
        with open(trace) as f:
            text = f.read()
        return (text.count("built-in: git cat-file --batch-all-objects"),
                len(re.findall(r"built-in: git fetch ", text)))


class StatementCode(StatementCodeCase, unittest.TestCase):
    def test_a_comment_only_change_moves_no_key(self):
        self.compare(b"Definition x := 0. (* one *)\n", b"Definition x := 0. (* two *)\n", False)

    def test_a_layout_only_change_moves_no_key(self):
        self.compare(b"Definition x := 0.\n", b"\n\n  Definition  x :=\n  0.\n", False)

    def test_a_code_change_moves_every_part_of_its_unit_alone(self):
        self.compare(b"Definition x := 0.\n", b"Definition x := 0.\nDefinition y := 1.\n", True)

    def test_a_comment_glued_to_a_token_stays_code(self):
        self.compare(b"a(*b*)\n", b"a(*c*)\n", True)

    def test_a_comment_marker_in_a_string_literal_stays_code(self):
        self.compare(b'Definition s := "(* x *)".\n', b'Definition s := "(* y *)".\n', True)

    def test_the_byte_read_shapes_have_exactly_the_cases_of_the_rule(self):
        self.assertEqual({name for name, _test in keys.BYTE_READ_SHAPES},
                         {name for name, _data, _clean in self.byte_cases()})

    def test_imeout_inside_a_comment_alone_keeps_the_code_read(self):
        self.compare(b"Definition x := 0. (* Timeout 5 *)\n",
                     b"Definition x := 0. (* Timeout 10 *)\n", False)

    def test_the_rule_reads_only_the_unit_s_own_statements_v(self):
        for rel in ("projects/%s/Distribution.v" % UNIT, "projects/%s/sub/Statements.v" % UNIT):
            with self.subTest(rel=rel):
                self.compare(b"Definition x := 0. (* one *)\n", b"Definition x := 0. (* two *)\n", True, rel)

    def test_a_real_statement_s_re_render_moves_no_key(self):
        folder = os.path.join(os.path.dirname(__file__), "fixtures", "statement-code")
        for name in ("zlib-checksum_fuzzer", "rust-example"):
            with self.subTest(unit=name):
                data = []
                for cut in ("before", "after"):
                    with open(os.path.join(folder, "%s-%s.v" % (name, cut)), "rb") as f:
                        data.append(f.read())
                self.assertNotEqual(keys.blob_id(data[0], "0" * 40), keys.blob_id(data[1], "0" * 40))
                self.assertEqual(rocq.code(data[0].decode()), rocq.code(data[1].decode()))
                a, b = self.compare(*data, False)
                self.assertEqual(a[(UNIT, "build")][1]["harness"], b[(UNIT, "build")][1]["harness"])

    def test_only_regular_statement_entries_are_read_as_code_and_git_ids_stay_in_the_listing(self):
        with self.repo_copy() as (t, _base):
            rel = "projects/%s/Statements.v" % UNIT
            wanted = keys.wanted(facts.load(t.root))
            t.write(rel, "Definition x := 0. (* one *)\n")
            os.chmod(t.path(rel), 0o755)
            first = commit(t)
            attrs = keys.Attributes(t.root, first, ("projects",))
            self.assertEqual(attrs.repo, t.root)
            entry = attrs.entry[rel]
            self.assertEqual(entry, "100755 blob " + git(t, "rev-parse", "%s:%s" % (first, rel)))
            self.assertEqual(keys.statement_ids(attrs, ("projects/%s" % UNIT,)),
                             {rel: "code:" + hashlib.sha256(b"Definition x := 0.").hexdigest()})
            self.assertEqual(attrs.entry[rel], entry)
            before = keys.keys(t.root, wanted, first, first, first)
            t.write(rel, "Definition x := 0. (* two *)\n")
            second = commit(t)
            self.assertEqual(keys.keys(t.root, wanted, second, second, first), before)
            os.chmod(t.path(rel), 0o644)
            third = commit(t)
            self.assertEqual(changed(before, keys.keys(t.root, wanted, third, third, first)),
                             [(UNIT, "build"), (UNIT, "findings")])
            os.remove(t.path(rel))
            os.symlink("(* one *)", t.path(rel))
            first = commit(t)
            before = keys.keys(t.root, wanted, first, first, first)
            os.remove(t.path(rel))
            os.symlink("(* two *)", t.path(rel))
            second = commit(t)
            self.assertEqual(changed(before, keys.keys(t.root, wanted, second, second, first)),
                             [(UNIT, "build"), (UNIT, "findings")])

    def test_imeout_covers_every_wall_clock_form(self):
        from oft import lint
        samples = [data.decode() for name, data, _clean in self.byte_cases() if name == "imeout outside comments"]
        patterns = (*lint.WALL_CLOCK, lint.TIMEOUT_COMMAND)
        for pattern in patterns:
            matched = [text for text in samples if pattern.search(text)]
            self.assertTrue(matched, pattern.pattern)
            for text in matched:
                self.assertIn("imeout", pattern.search(text).group(), pattern.pattern)

    def test_a_full_clone_lists_no_inventory_and_fetches_nothing(self):
        with self.repo_copy() as (t, base), tempfile.TemporaryDirectory() as d:
            wanted = keys.wanted(facts.load(t.root))
            expected = keys.keys(t.root, wanted, base, base, base)
            trace = os.path.join(d, "trace")
            self.assertEqual(self.traced(t, base, wanted, trace), expected)
            self.assertEqual(self.trace_counts(trace), (0, 0))

    def test_a_missing_blob_comes_from_the_inventory_not_from_a_failed_read(self):
        with self.partial() as (clone, base, _head, wanted, expected, _oids, trace):
            folder = os.path.dirname(trace)
            stand_in = os.path.join(folder, "git")
            real = shutil.which("git")
            with open(stand_in, "w") as f:
                f.write("#!%s\n" % sys.executable +
                        "import os, subprocess, sys\n"
                        "args = sys.argv[1:]\n"
                        "if 'cat-file' in args and '--batch-all-objects' not in args and "
                        "any(a.startswith('--batch-check') for a in args):\n"
                        "    done = subprocess.run([%r, *args], input=sys.stdin.buffer.read(),\n" % real +
                        "                          capture_output=True, env=dict(os.environ, GIT_NO_LAZY_FETCH='1'))\n"
                        "    missing = [l for l in done.stdout.splitlines() if l.endswith(b' missing')]\n"
                        "    if missing:\n"
                        "        print('fatal: could not fetch ' + missing[0].decode() + "
                        "' from promisor remote', file=sys.stderr)\n"
                        "        sys.exit(128)\n"
                        "    sys.stdout.buffer.write(done.stdout)\n"
                        "    sys.stderr.buffer.write(done.stderr)\n"
                        "    sys.exit(done.returncode)\n"
                        "os.execv(%r, [%r, *args])\n" % (real, real))
            os.chmod(stand_in, 0o755)
            with mock.patch.dict(os.environ, PATH=folder + os.pathsep + os.environ["PATH"]):
                self.assertEqual(self.traced(clone, base, wanted, trace), expected)
            self.assertEqual(self.trace_counts(trace), (2, 1))

    def test_an_unreachable_promisor_raises_no_key_naming_the_blobs(self):
        with self.partial() as (clone, base, _head, wanted, _expected, oids, trace):
            git(clone, "remote", "set-url", "origin", "file://" + os.path.join(os.path.dirname(trace), "removed"))
            with self.assertRaisesRegex(keys.NoKey, r"^3 Statements.v blobs still missing after fetch from origin: %s"
                                        % oids[0]):
                self.traced(clone, base, wanted, trace)
            self.assertEqual(self.trace_counts(trace), (2, 1))

    def test_the_promisor_remote_is_found_as_the_fetch_step_finds_it(self):
        with self.partial("upstream") as (clone, base, _head, wanted, expected, _oids, trace):
            self.assertEqual(self.traced(clone, base, wanted, trace), expected)
            self.assertEqual(self.trace_counts(trace), (2, 1))
            with open(trace) as f:
                self.assertRegex(f.read(), r"built-in: git fetch [^\n]*--stdin upstream")
            self.assertEqual(keys.promisor_remote(clone.root), "upstream")
            git(clone, "config", "remote.origin.promisor", "true")
            self.assertEqual(keys.promisor_remote(clone.root), "origin")
            git(clone, "config", "--unset", "remote.origin.promisor")
            git(clone, "config", "remote.upstream.promisor", "false")
            git(clone, "config", "extensions.partialClone", "upstream")
            self.assertEqual(keys.promisor_remote(clone.root), "upstream")


class StatementCodeShapesAndBatches(StatementCodeCase, unittest.TestCase):
    """Two of the statement-code rule's tests, in a class of their own for their time: each byte-read shape's case on a
    copy of the class's repository (compare), and the batched fetches of a blobless clone (partial).  With them
    StatementCode took over the 60 s a class has alone on the pool's 16-CPU runner (Dispatch issue OSSV-1395;
    class-times.tsv's header has the seconds)."""

    def test_each_byte_read_shape_keeps_the_bytes(self):
        for i, (shape, data, clean) in enumerate(self.byte_cases()):
            with self.subTest(shape=shape, row=i):
                self.assertEqual(keys.byte_read_shape(data), shape)
                self.assertIsNone(keys.byte_read_shape(clean))
                self.compare(b"(* one *)\n" + data, b"(* two *)\n" + data, True)

    def test_a_blobless_clone_fetches_the_missing_statements_in_batches(self):
        for batch, fetches in ((1000, 1), (2, 2)):
            with self.subTest(batch=batch), self.partial() as (clone, base, _head, wanted, expected, _oids, trace):
                with mock.patch.object(keys, "FETCH_BATCH", batch):
                    self.assertEqual(self.traced(clone, base, wanted, trace), expected)
                self.assertEqual(self.trace_counts(trace), (2, fetches))
                os.remove(trace)
                self.assertEqual(self.traced(clone, base, wanted, trace), expected)
                self.assertEqual(self.trace_counts(trace), (1, 0))


class View(unittest.TestCase):
    """check-units.sh checks each part in a view of the paths that unitpaths.view gives: a change to a file of the view
    changes the part's key, except for Statements.v's comments and layout outside its byte-read shapes (R10), and a
    change to any other file of the tree does not.  The view also holds the barrier dune of a per-project proofs or
    counterexamples folder, which the folder's own component leaves out (lint holds it to its rendering by the checker,
    whose id is in every key) and the unit's build key holds as a file of its build path (keys._dune_path), since a
    build reads it."""

    def test_a_file_changes_the_key_of_each_part_whose_view_holds_it_and_of_no_other(self):
        """Each file of the tree, with a sibling at its own model (OSSV-775): zlib/api-driver's harness.yaml names
        its own model, so every other view of zlib holds it as its filtered copy (unitpaths.siblings), the text the
        keys hold of it.  A byte added to it changes that copy too, and so every part of zlib; a change to its blocks
        alone leaves the copy as it was, and moves the parts of zlib/api-driver alone (R3)."""
        with tree() as t:
            t.write("toolchain/allowed-axioms.txt", "Corelib.Init.Something.prim\n")
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "(* stand-in *)\n")
            t.write("proofs/lib/Common.v", "Definition zero := 0.\n")
            name_harness_model(t, SIB)
            first = repo(t)
            before = all_keys(t, first)
            views = {up: unitpaths.view(t.root, *up) for up in before}
            self.assertLessEqual({(UNIT, "build"), (UNIT, "findings"), (CX_UNIT, "counterexamples")}, set(views))
            files = [l for l in git(t, "ls-files").splitlines()
                     if not l.startswith("tools/") and l not in (".gitattributes", "release.yaml", "dune-project")]
            # one file of each directory and one under each path of each view, so that every path of every view,
            # and many outside them, are tried
            under = {p: sorted(f for f in files if f == p or f.startswith(p + "/")) for v in views.values() for p in v}
            sample = sorted(set({os.path.dirname(f): f for f in sorted(files, reverse=True)}.values())
                            | {fs[0] for fs in under.values() if fs})
            self.assertGreater(len(sample), 20)
            self.assertIn(SIB_YAML, sample)
            self.assertTrue({"projects/%s/Statements.v" % u for u, _p in views} <= set(sample))
            for f in sample:
                with self.subTest(file=f):
                    with open(t.path(f), "ab") as fh:
                        fh.write(b"\n")
                    after = all_keys(t, commit(t))
                    holds = sorted(up for up, v in views.items() if any(f == p or f.startswith(p + "/") for p in v))
                    statement = any(f == "projects/%s/Statements.v" % u for u, _p in views)
                    self.assertEqual(changed(before, after), [] if statement else holds)
                    before = after
                    if statement:
                        with open(t.path(f), "a") as fh:
                            fh.write("Definition key_probe := 0.\n")
                        after = all_keys(t, commit(t))
                        self.assertEqual(changed(before, after), holds)
                        before = after
            zlib = [up for up in views if up[0].startswith("zlib/")]
            self.assertTrue(all(SIB_YAML in views[up] for up in zlib))
            copies = {up: unitpaths.siblings(t.root, up[0]) for up in zlib}
            self.assertEqual({up for up in zlib if SIB_YAML in copies[up]}, {up for up in zlib if up[0] != SIB})
            t.write(SIB_YAML, t.read(SIB_YAML).replace(B_COMMIT, "b1" * 20))
            after = all_keys(t, commit(t))
            self.assertEqual({up: unitpaths.siblings(t.root, up[0]) for up in zlib}, copies)
            self.assertEqual(changed(before, after), sorted(up for up in views if up[0] == SIB))

    def test_the_view_of_a_part(self):
        """The old layout: the statement folder by its entries but HARNESS_DROP, as the key holds it, and the unpatched
        binaries where `oft fetch --findings` puts them (layout.unpatched_bin_dir)."""
        with tree() as t:
            first = repo(t)
            t.write("toolchain/allowed-axioms.txt", "Corelib.Init.Something.prim\n")
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "(* stand-in *)\n")
            t.write("projects/zlib/bin/checksum_fuzzer/checksum_fuzzer.plain", "stand-in")
            t.write("projects/zlib/bin/api-driver/api-driver.plain", "stand-in")
            t.write("projects/zlib/unpatched-bin/checksum_fuzzer/checksum_fuzzer.plain", "stand-in")
            self.assertTrue(first)
            harnesses = ["projects/zlib/%s/harness.yaml" % h for h in ("api-driver",)]
            statement = ["projects/%s/%s" % (UNIT, e) for e in sorted(os.listdir(t.path("projects", UNIT)))
                         if e not in unitpaths.HARNESS_DROP]
            self.assertIn("projects/%s/harness.yaml" % UNIT, statement)
            self.assertTrue(os.path.exists(t.path("projects", UNIT, "README.md")))
            common = statement + ["projects/zlib/project.yaml"] + harnesses
            # the unit's proofs do not opt in to the shared proof library, so no view of it holds common/
            self.assertEqual(unitpaths.view(t.root, UNIT, "build"), sorted(common + [
                "projects/zlib/bin/checksum_fuzzer", "proofs/zlib/checksum_fuzzer", "theories",
                "toolchain/allowed-axioms.txt"]))
            self.assertEqual(unitpaths.view(t.root, UNIT, "findings"), sorted(common + [
                "findings/zlib/checksum_fuzzer", "findings/zlib/unpatched.yaml",
                "projects/zlib/unpatched-bin/checksum_fuzzer"]))
            os.symlink(t.path("proofs/zlib"), t.path("proofs/link"))
            with self.assertRaisesRegex(ValueError, "symbolic link"):
                unitpaths.view(t.root, "link/checksum_fuzzer", "build")

    def test_a_unit_view_reads_the_per_project_layout(self):
        """Task 3 of the join: own and view take each path from layout.py.  In a ported tree the view of each part
        holds the unit's own folder of that part under projects/<p>/<h>/, no path of the old layout, and none of the
        unit's other parts' folders."""
        self.assertEqual(unitpaths.own(UNIT, "build", layout.NEW)["proofs"], "projects/zlib/checksum_fuzzer/proofs")
        self.assertEqual(unitpaths.own(UNIT, "findings", layout.NEW)["unpatched"], "projects/zlib/unpatched.yaml")
        self.assertEqual(unitpaths.own(UNIT, "findings", layout.NEW)["findings"],
                         "projects/zlib/checksum_fuzzer/findings")
        self.assertEqual(unitpaths.own(CX_UNIT, "counterexamples", layout.NEW)["counterexamples"],
                         "projects/%s/counterexamples" % CX_UNIT)
        self.assertEqual(unitpaths.binaries(UNIT, "findings"), "projects/zlib/unpatched-bin/checksum_fuzzer")
        with tree() as t:
            old_layout_repo(t)
            port_layout(t)
            self.assertEqual(layout.of_tree(t.root), layout.NEW)
            want = {(UNIT, "build"): "projects/%s/proofs" % UNIT, (UNIT, "findings"): "projects/%s/findings" % UNIT,
                    (CX_UNIT, "counterexamples"): "projects/%s/counterexamples" % CX_UNIT}
            for (unit, part), folder in want.items():
                with self.subTest(unit=unit, part=part):
                    got = unitpaths.view(t.root, unit, part)
                    self.assertIn(folder, got)
                    self.assertEqual([r for r in got if r.split("/")[0] in layout.OLD_TOPS], [])
                    others = {"projects/%s/%s" % (unit, n) for n in layout.CHANGE_NAMES} - {folder}
                    self.assertEqual([r for r in got if any(r == o or r.startswith(o + "/") for o in others)], [])
                    self.assertNotIn("projects/%s/README.md" % unit, got)
            self.assertIn("projects/zlib/unpatched.yaml", unitpaths.view(t.root, UNIT, "findings"))

    def test_a_unit_view_reads_the_old_layout_of_an_old_tree(self):
        self.assertEqual(unitpaths.own(UNIT, "build", layout.OLD)["proofs"], "proofs/zlib/checksum_fuzzer")
        self.assertEqual(unitpaths.own(UNIT, "findings", layout.OLD)["unpatched"], "findings/zlib/unpatched.yaml")
        with tree() as t:
            old_layout_repo(t)
            self.assertEqual(layout.of_tree(t.root), layout.OLD)
            got = unitpaths.view(t.root, UNIT, "build")
            self.assertIn("proofs/zlib/checksum_fuzzer", got)
            self.assertNotIn("projects/zlib/checksum_fuzzer/proofs", got)

    def test_a_unit_in_both_layouts_has_no_view(self):
        """As it has no key (Layout.test_a_unit_in_both_layouts_has_no_key)."""
        with tree() as t:
            old_layout_repo(t)
            shutil.copytree(t.path("proofs", UNIT), t.path("projects", UNIT, "proofs"))
            with self.assertRaisesRegex(ValueError, "in both layouts"):
                unitpaths.view(t.root, UNIT, "build")

    def test_keys_and_views_are_equal_across_port_layout(self):
        """L1's invariant run through unitpaths: each part reads the same thing before and after `oft port-layout`
        and `oft generate` -- every component of its key but dune-path, which the barrier dune files the move writes
        in the new proofs and counterexamples folders change for a build (the lead's ruling of 2026-10-30:
        test_port_layout_changes_the_build_key_of_each_unit_that_gains_a_barrier) -- and its view holds the same
        files, each at the place layout.moved gives it, the moved tree's barriers, which its view does hold, taken
        out of the comparison."""
        def files(root, rels):
            out = set()
            for rel in rels:
                path = os.path.join(root, rel)
                if os.path.isdir(path):
                    out |= {os.path.relpath(os.path.join(dp, f), root) for dp, _d, fs in os.walk(path) for f in fs}
                elif os.path.exists(path):
                    out.add(rel)
            return out
        with tree() as t:
            a = old_layout_repo(t)
            want = keys.wanted(facts.load(t.root))
            before = {up: files(t.root, unitpaths.view(t.root, *up)) for up in want}
            comp_a = {up: c for up, (_k, c) in keys.keys(t.root, want, a, a, a).items()}
            b = port_layout(t)
            after = {up: files(t.root, unitpaths.view(t.root, *up)) for up in want}
            comp_b = {up: c for up, (_k, c) in keys.keys(t.root, want, b, b, a).items()}
            barriers = {os.path.join(d, "dune") for u, _p in want for d in layout.barrier_dirs(*u.split("/"))}

            def but_dune_path(comps):
                return {up: {n: v for n, v in c.items() if n != "dune-path"} for up, c in comps.items()}
            self.assertEqual(but_dune_path(comp_a), but_dune_path(comp_b))
            for up in want:
                with self.subTest(unit=up[0], part=up[1]):
                    self.assertEqual({layout.moved(f) or f for f in before[up]}, after[up] - barriers)

    def test_the_view_s_dune_project_holds_what_the_key_does(self):
        """The forms but the package stanzas, and the stanzas of the core, the meta package and the project's own."""
        with tree() as t, tempfile.TemporaryDirectory() as d:
            repo(t)
            out = os.path.join(d, "dune-project")
            done = subprocess.run([sys.executable, "-m", "oft.unitpaths", "--root", t.root, "--part", "build",
                                   "--dune-project-to", out, UNIT], capture_output=True, text=True,
                                  env=dict(os.environ, PYTHONPATH=TOOLS, PYTHONDONTWRITEBYTECODE="1"))
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertEqual(done.stdout.splitlines(), unitpaths.view(t.root, UNIT, "build"))
            with open(out) as f:
                text = f.read()
            parsed = unitpaths.forms(t.read("dune-project"))
            packages = re.findall(r"\(package\s+\(name\s+([^\s()]+)\)", text)
            self.assertEqual(packages, [n for n in unitpaths.dune_packages("zlib", names.OPAM_STEM_DEFAULT)
                                        if "(name %s)" % n in t.read("dune-project")])
            self.assertIn("rocq-oss-fuzz-theorems-zlib", packages)
            self.assertEqual(unitpaths.forms(text), [f for f in parsed if not unitpaths.PACKAGE.match(f)
                                                     or unitpaths.PACKAGE.match(f).group(1) in packages])
            self.assertTrue(text.startswith("(lang dune "), text[:40])

    def test_the_view_s_dune_project_names_the_tree_s_packages(self):
        """In a tree whose release.yaml names another opam stem, the view's dune-project keeps that stem's stanzas of
        the core, the meta package and the project's own, as the key does (keys.dune_project)."""
        with tree(render=False) as t, tempfile.TemporaryDirectory() as d:
            rename_namespace(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            repo(t)
            out = os.path.join(d, "dune-project")
            done = subprocess.run([sys.executable, "-m", "oft.unitpaths", "--root", t.root, "--part", "build",
                                   "--dune-project-to", out, UNIT], capture_output=True, text=True,
                                  env=dict(os.environ, PYTHONPATH=TOOLS, PYTHONDONTWRITEBYTECODE="1"))
            self.assertEqual(done.returncode, 0, done.stderr)
            with open(out) as f:
                packages = re.findall(r"\(package\s+\(name\s+([^\s()]+)\)", f.read())
            self.assertEqual(sorted(packages), sorted(unitpaths.dune_packages("zlib", NEW_OPAM_STEM)))
            self.assertIn("rocq-oss-verify-zlib", packages)

    def test_the_view_of_a_reading_unit_holds_the_model_and_no_other_unit_does(self):
        """OSSV-980, R5: the build view of the toy, whose dependency file names the model, holds the model's theories/
        (its folder, and nothing else of dev/gateway-model/), and the view of every other part of the tree holds nothing
        of the model; the toy with no dependency file holds none either.  A change to a file of the model changes the
        key of each part whose view holds it, the toy's build alone."""
        with tree() as t:
            program_tree(t, "shapes")
            t.write("dev/gateway-model/tests/run.sh", "#!/bin/sh\n")
            first = repo(t)
            before = all_keys(t, first)
            views = {up: unitpaths.view(t.root, *up) for up in before}
            self.assertIn(helpers.PROGRAM_MODEL, views[(PROGRAM_UNIT, "build")])
            self.assertEqual({up: [p for p in v if p.startswith("dev/")] for up, v in views.items()
                              if any(p.startswith("dev/") for p in v)},
                             {(PROGRAM_UNIT, "build"): [helpers.PROGRAM_MODEL]})
            t.write(helpers.PROGRAM_MODEL + "/Trace.v", t.read(helpers.PROGRAM_MODEL + "/Trace.v") + "\n")
            self.assertEqual(changed(before, all_keys(t, commit(t))), [(PROGRAM_UNIT, "build")])
            os.remove(t.path(helpers.program_lib(t), "dependencies.yaml"))
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertFalse([p for p in unitpaths.view(t.root, PROGRAM_UNIT, "build") if p.startswith("dev/")])


class Common(unittest.TestCase):
    """The shared proof library common/ (layout.COMMON_DIR) is the component `common` of the build of each
    unit whose proofs opt in to it (unitpaths.uses_common: the marker layout.COMMON_MARKER at the top of its proofs
    folder, in either layout), read at the change commit, and the view of that build holds it whole.  No other part
    holds it, nor the build of any other unit, with or without a proofs folder: its theories list no theory of it."""

    MARKER = layout.common_marker(*UNIT.split("/"), layout.OLD)

    def proofs_repo(self, t, opt_in=True):
        """t as repo() makes it, with a proof of UNIT, the one unit of the fixture with a proofs folder, and with
        opt_in the marker in its proofs folder, and a shared proof library of one file, common/Base.v, with the
        common/dune oft generate renders for it (generate.common_dune): its first commit.  The fixture has no file of
        common/, so it renders no common/dune (facts.Tree.has_common)."""
        self.assertFalse(os.path.lexists(t.path("common")))
        t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "(* stand-in *)\n")
        if opt_in:
            t.write(self.MARKER, "")
        t.write("common/Base.v", "Definition zero := 0.\n")
        loaded = facts.load(t.root)
        t.write("common/dune", generate.common_dune(loaded.namespace, loaded.opam_stem))
        return repo(t)

    def test_only_the_build_of_a_unit_that_opts_in_holds_common(self):
        for opt_in in (False, True):
            with self.subTest(opt_in=opt_in), tree() as t:
                head = self.proofs_repo(t, opt_in)
                comps = all_comps(t, head)
                self.assertEqual(sorted(up for up, c in comps.items() if "common" in c),
                                 [(UNIT, "build")] if opt_in else [])
                # the fixture has a build with no proofs folder, and parts of other kinds
                self.assertGreater(len([up for up in comps if up[1] == "build"]), 1)
                self.assertGreater(len([up for up in comps if up[1] != "build"]), 1)
                if opt_in:
                    self.assertNotEqual(comps[(UNIT, "build")]["common"], "-")
                for up in comps:
                    with self.subTest(unit=up[0], part=up[1]):
                        self.assertEqual("common" in unitpaths.view(t.root, *up), opt_in and up == (UNIT, "build"))

    def test_a_change_to_common_re_keys_the_build_of_each_unit_that_opts_in_alone(self):
        """A new file, a file at any depth, a changed file and the generated dune file of common/; with no unit that
        opts in, none of them re-keys any part.  A unit that gains the marker gains the component, its proofs
        component moves with it, and no other unit's key moves."""
        for opt_in in (False, True):
            with self.subTest(opt_in=opt_in), tree() as t:
                before = all_keys(t, self.proofs_repo(t, opt_in))
                steps = (("common/Lemmas.v", "Definition one := 1.\n"),
                         ("common/Sub/Deep.v", "Definition two := 2.\n"),
                         ("common/Lemmas.v", "Definition one := 1.\nDefinition three := 3.\n"),
                         ("common/dune", t.read("common/dune") + "; a comment\n"))
                for rel, text in steps:
                    with self.subTest(rel=rel):
                        t.write(rel, text)
                        after = all_keys(t, commit(t))
                        self.assertEqual(changed(before, after), [(UNIT, "build")] if opt_in else [])
                        before = after
                if not opt_in:
                    t.write(self.MARKER, "")
                    after = all_keys(t, commit(t))
                    self.assertEqual(changed(before, after), [(UNIT, "build")])
                    comps = all_comps(t, commit(t))[(UNIT, "build")]
                    self.assertNotEqual(comps["common"], "-")

    def test_the_marker_counts_in_either_layout_and_only_as_its_own_name(self):
        """unitpaths.uses_common reads the marker's path alone, in the layout the unit is in; another name in the same
        place, or the marker in a statement directory or in lib/, opts nothing in."""
        p, h = UNIT.split("/")
        for lay in layout.LAYOUTS:
            here = {layout.common_marker(p, h, lay)}
            self.assertTrue(unitpaths.uses_common(UNIT, "build", here.__contains__))
            for part in ("counterexamples", "findings"):
                self.assertFalse(unitpaths.uses_common(UNIT, part, here.__contains__))
        for rel in (layout.proofs_dir(p, h, layout.NEW) + "/uses_common",
                    layout.proof_dir(p, h, "plain_halts", layout.NEW) + "/uses-common",
                    layout.proof_lib_dir(p, h, layout.OLD) + "/uses-common"):
            with self.subTest(rel=rel):
                self.assertFalse(unitpaths.uses_common(UNIT, "build", {rel}.__contains__))
        with tree() as t:
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "(* stand-in *)\n")
            t.write(layout.proof_dir(p, h, "plain_halts", layout.OLD) + "/uses-common", "")
            self.assertNotIn("common", all_comps(t, repo(t))[(UNIT, "build")])

    def test_common_is_read_at_the_change_commit(self):
        """As the proofs are: the change brings it (layout.is_change), and the statements' commit does not."""
        with tree() as t:
            base = self.proofs_repo(t)
            t.write("common/Lemmas.v", "Definition one := 1.\n")
            head = commit(t)
            at = {(f, c): all_comps(t, f, change=c)[(UNIT, "build")]["common"]
                  for f in (base, head) for c in (base, head)}
            self.assertNotEqual(at[(base, base)], at[(head, head)])
            self.assertEqual(at[(base, head)], at[(head, head)])
            self.assertEqual(at[(head, base)], at[(base, base)])

    def test_a_hand_written_dune_file_under_common_gives_no_key(self):
        """common/dune is generated (paths.py's gen row), and check.py holds it to its rendering; any other dune file
        under common/ that declares a theory is a hand-written one, read at the change (keys.check_hand_dune)."""
        with tree() as t:
            self.proofs_repo(t)
            t.write("common/Sub/dune", "(rocq.theory (name OSSVerify.Common.Sub))\n")
            head = commit(t)
            with self.assertRaisesRegex(keys.NoKey, "common/Sub/dune: a hand-written dune file declares"):
                all_keys(t, head)


class CommonFirstFiles(unittest.TestCase):
    """The two-step merge: the tools that know common/ merge first, with no file of it, so their tree has no
    common/dune and no package stanza of the library in dune-project (oft generate renders both only while common/
    holds a .v file, facts.Tree.has_common).  The first library pull request then adds the library's files, the
    marker of each fuzz target that opts in, and what oft generate renders for them.  Each test names exactly which
    keys, and which components of each, that second step moves: the units that opt in, and the other builds of their
    projects by their dune-project component alone, and no other part."""

    OPTED = UNIT                                      # zlib/checksum_fuzzer
    MARKER = layout.common_marker(*UNIT.split("/"), layout.OLD)
    LIBRARY = ("common/Tiny.v", "Definition tiny := 0.\n")

    def first_step(self, t):
        """t, rendered, with a proof of OPTED that does not opt in, as a repository: the commit of the first step."""
        st = next(s for s in facts.load(t.root).statements() if s.id == self.OPTED + "/plain_halts")
        t.put_yaml("proofs/%s/plain_halts/proof.yaml" % self.OPTED, {
            "schema": "oss-fuzz-theorems/proof/1", "proves": st.id, "fingerprint": st.fingerprint})
        t.write("proofs/%s/plain_halts/Proof.v" % self.OPTED, "Theorem plain_halts_holds : True. Proof. exact I. Qed.\n")
        self.assertEqual(t.generate(), 0, t.last_output)
        self.assertFalse(os.path.lexists(t.path("common")))
        self.assertNotIn("-common", t.read("dune-project"))
        return repo(t)

    def render(self, t):
        self.assertEqual(t.generate(), 0, t.last_output)
        self.assertEqual(t.generate(check=True), 0, t.last_output)
        return commit(t)

    @staticmethod
    def moved(t, before, after, change=None):
        """{(unit, part): the names of its components that differ} for each part whose key differs; a component one
        side lacks differs."""
        a = all_comps(t, before, change=change and change[0])
        b = all_comps(t, after, change=change and change[1])
        out = {}
        for up in sorted(a):
            names_ = sorted(n for n in set(a[up]) | set(b[up]) if a[up].get(n) != b[up].get(n))
            if names_:
                out[up] = names_
        return out

    def zlib_builds(self, t, commit_):
        builds = sorted(up for up in all_keys(t, commit_) if up[1] == "build" and up[0].startswith("zlib/"))
        # the project has a build besides OPTED's, and another project has builds too
        self.assertIn((self.OPTED, "build"), builds)
        self.assertGreater(len(builds), 1, builds)
        self.assertTrue([up for up in all_keys(t, commit_) if up[1] == "build" and not up[0].startswith("zlib/")])
        return builds

    def test_the_first_step_s_tree_renders_as_before_the_library(self):
        """No common/dune, and dune-project byte for byte the text it was before the library: what main's tools render
        (the header names no library, and no stanza names its package)."""
        with tree() as t:
            self.first_step(t)
            text = t.read("dune-project")
            self.assertIn("; Per available project one package for its statements and one for its proofs, the\n"
                          "; core and a meta package.\n", text)
            self.assertNotIn("rocq-oss-fuzz-theorems-common", text)
            self.assertNotIn("shared proof library", text)
            self.assertNotIn("common/dune", generate.render_all(facts.load(t.root)))

    def test_the_library_s_first_files_with_an_opted_in_unit_re_key_its_project_s_builds_alone(self):
        """The first library pull request as one commit: common/Tiny.v, the marker of OPTED, and the rendering
        (common/dune, the library's stanza, the header line, the proofs package's depend and OPTED's proof dune
        file).  At the second commit against the first, as a release or a push to main compares them: OPTED's build
        moves by its proofs, its new component common and its dune-project; each other build of zlib by its
        dune-project alone (zlib's proofs package now depends on the library's, and the library's stanza is in what
        zlib's builds read); no part of another project, and no counterexamples or findings part, moves."""
        with tree() as t:
            first = self.first_step(t)
            builds = self.zlib_builds(t, first)
            t.write(*self.LIBRARY)
            t.write(self.MARKER, "")
            second = self.render(t)
            self.assertTrue(os.path.isfile(t.path("common", "dune")))
            self.assertIn("(name rocq-oss-fuzz-theorems-common)", t.read("dune-project"))
            want = {up: ["dune-project"] for up in builds}
            want[(self.OPTED, "build")] = ["common", "dune-project", "proofs"]
            self.assertEqual(self.moved(t, first, second), want)
            self.assertEqual(changed(all_keys(t, first), all_keys(t, second)), builds)

    def test_a_library_no_unit_opts_in_to_re_keys_nothing_and_the_first_marker_re_keys_its_project_s_builds(self):
        """The same two changes apart.  The library's files and their rendering alone (common/dune, the stanza, the
        header) move no key: no proofs package depends on the library, so no project's builds read its stanza, and no
        view holds common/.  The marker of OPTED, rendered, then moves exactly what the one-commit case moves."""
        with tree() as t:
            first = self.first_step(t)
            builds = self.zlib_builds(t, first)
            text = t.read("dune-project")
            t.write(*self.LIBRARY)
            library = self.render(t)
            self.assertTrue(os.path.isfile(t.path("common", "dune")))
            self.assertIn("(name rocq-oss-fuzz-theorems-common)", t.read("dune-project"))
            self.assertIn("; core, the shared proof library and a meta package.\n", t.read("dune-project"))
            self.assertNotEqual(t.read("dune-project"), text)
            self.assertEqual(self.moved(t, first, library), {})
            t.write(self.MARKER, "")
            opted = self.render(t)
            want = {up: ["dune-project"] for up in builds}
            want[(self.OPTED, "build")] = ["common", "dune-project", "proofs"]
            self.assertEqual(self.moved(t, library, opted), want)

    def test_the_first_library_pull_request_plans_the_opted_in_unit_alone(self):
        """As pr.yml's plan keys that pull request: the base's statements (facts, the first step) with the change's
        proofs and common/ (the second).  dune-project is read at the facts, so only OPTED's build moves, by its
        proofs and its common; the check job's work tree renders the library's stanza from those two (the work step
        copies common/, and the base's tools then render it), and both are in that key."""
        with tree() as t:
            first = self.first_step(t)
            t.write(*self.LIBRARY)
            t.write(self.MARKER, "")
            second = self.render(t)
            self.assertEqual(self.moved(t, first, first, change=(first, second)),
                             {(self.OPTED, "build"): ["common", "proofs"]})

    def test_a_build_reads_the_library_s_stanza_only_where_its_project_s_proofs_package_depends_on_it(self):
        """unitpaths.proofs_use_common reads the depend from the proofs package's (depends ...) field as an atom, and
        the key (keys.dune_project) and the view (dune_project_forms) keep the library's stanza by that answer alone."""
        with tree() as t:
            self.first_step(t)
            t.write(*self.LIBRARY)
            t.write(self.MARKER, "")
            self.render(t)
            parsed = unitpaths.forms(t.read("dune-project"))
            stem = names.OPAM_STEM_DEFAULT
            common = names.opam_package(stem, layout.COMMON_DIR)
            projects = sorted(facts.load(t.root).projects)
            self.assertEqual([p for p in projects if unitpaths.proofs_use_common(parsed, p, stem)], ["zlib"])
            for p in projects:
                with self.subTest(project=p):
                    package = unitpaths.dune_project_forms(parsed, p, stem)[1]
                    self.assertEqual(common in package, p == "zlib")
        stanza = ("(package\n (name rocq-s-zlib-proofs)\n (synopsis \"Proofs of rocq-s-common's (depends)\")\n"
                  " (license MIT)\n (depends %s)\n (allow_empty))")
        for depends, want in (("rocq-s-core rocq-s-common", True), ("rocq-s-core\n  (rocq-s-common (>= 1))", True),
                              ("rocq-s-core rocq-s-commons", False), ("rocq-s-core", False),
                              ('rocq-s-core "rocq-s-common"', False)):
            with self.subTest(depends=depends):
                self.assertEqual(unitpaths.proofs_use_common(unitpaths.forms(stanza % depends), "zlib", "s"), want)
        self.assertFalse(unitpaths.proofs_use_common([], "zlib", "s"))
        self.assertEqual(unitpaths.dune_packages("zlib", "s"), ["rocq-s-core", "rocq-s", "rocq-s-zlib",
                                                                "rocq-s-zlib-proofs"])
        self.assertEqual(unitpaths.dune_packages("zlib", "s", True), ["rocq-s-core", "rocq-s-common", "rocq-s",
                                                                      "rocq-s-zlib", "rocq-s-zlib-proofs"])


class AnotherModel(unittest.TestCase):
    """OSSV-769: a unit at another model (unitmodel.at_another_model: its project names a model and checker that are
    not release.yaml's) builds of theories/ only unitmodel.CORE_AT_EVERY_MODEL's files, so its build key and its view
    hold of theories/ only those and theories/dune (unitpaths.theories_drop): a change to theories/Premises.v re-keys
    it not, and still re-keys every unit at release.yaml's model, whose key and view hold all of theories/."""

    CORE = ["theories/ClassifierShapes.v", "theories/Driver.v", "theories/Images.v", "theories/Shapes.v",
            "theories/dune"]

    def base(self, t, blocks=None):
        """t, with theories/ as main has it (Premises.v, Driver.v, ClassifierShapes.v and dune beside the fixture's
        Shapes.v and Images.v), as a git repository in which json names its own model and checker (name_own_model), or
        the project.yaml blocks given; the commit."""
        t.write("theories/Premises.v", "Definition premise := 0.\n")
        t.write("theories/Driver.v", "Definition driver := 0.\n")
        t.write("theories/ClassifierShapes.v", "Definition classifier := 0.\n")
        t.write("theories/dune", "(rocq.theory (name %s))\n" % names.rocq_core(names.NAMESPACE_DEFAULT))
        repo(t)
        if blocks is None:
            name_own_model(t, "json")
        else:
            t.put_yaml("projects/json/project.yaml", dict(t.yaml("projects/json/project.yaml"), release="private",
                                                          **blocks))
        return commit(t)

    def moved_by(self, t, base, path):
        """The parts whose keys a commit that changes path alone (adds a file there, or a comment to the one there)
        moves, against base; the tree is put back as it was after."""
        had = t.read(path) if os.path.exists(t.path(path)) else None
        before = all_keys(t, base)
        try:
            t.write(path, (had or "") + ("; a change\n" if path.endswith("/dune") else "(* a change *)\n"))
            return changed(before, all_keys(t, commit(t)))
        finally:
            if had is None:
                os.remove(t.path(path))
            else:
                t.write(path, had)
            self.assertEqual(changed(before, all_keys(t, commit(t))), [])

    def test_premises_v_re_keys_no_unit_at_another_model_and_every_unit_at_release_yaml_s(self):
        """A change to a file of theories/ moves the build key of each unit whose view holds it and of no other: the
        CORE files and theories/dune move every build, theories/Premises.v and a new file every build but json's."""
        with tree() as t:
            base = self.base(t)
            builds = parts_of(all_keys(t, base), ("build",))
            self.assertIn((CX_UNIT, "build"), builds)
            self.assertIn((UNIT, "build"), builds)
            views = {up: unitpaths.view(t.root, *up) for up in builds}
            self.assertEqual([r for r in views[(CX_UNIT, "build")] if r.split("/")[0] == "theories"], self.CORE)
            self.assertIn("theories", views[(UNIT, "build")])
            for path in self.CORE + ["theories/Premises.v", "theories/Extra.v"]:
                with self.subTest(path=path):
                    holds = sorted(up for up, v in views.items() if any(path == p or path.startswith(p + "/")
                                                                        for p in v))
                    moved = self.moved_by(t, base, path)
                    self.assertEqual(moved, holds)
                    self.assertIn((UNIT, "build"), moved)
                    self.assertEqual((CX_UNIT, "build") in moved, path in self.CORE)

    def test_the_theories_component_of_a_unit_at_another_model_holds_the_core_and_its_dune_alone(self):
        """At release.yaml's model the component is theories/'s id, as it was before OSSV-769; at another model it is
        the id of theories/ less every entry but the CORE files and theories/dune."""
        with tree() as t:
            base = self.base(t)
            comps = all_comps(t, base)
            at = keys.Attributes(t.root, base, keys.FACTS_PATHS)
            self.assertEqual(comps[(UNIT, "build")]["theories"], at.id("theories"))
            self.assertEqual(comps[(CX_UNIT, "build")]["theories"], at.id("theories", ("Premises.v",)))
            self.assertNotEqual(at.id("theories", ("Premises.v",)), at.id("theories"))
            self.assertEqual(unitpaths.theories_drop(["ClassifierShapes.v", "Driver.v", "Extra", "Images.v",
                                                      "Premises.v", "Shapes.v", "dune"]), ("Extra", "Premises.v"))

    def test_a_project_that_names_release_yaml_s_model_and_checker_is_keyed_and_viewed_as_release_yaml_s(self):
        """Its own blocks, with release.yaml's model and checker in them: not at another model, so Premises.v re-keys
        its build too, and its view holds all of theories/.  The same commit with another checker is at another
        model."""
        with tree() as t:
            release = t.yaml("release.yaml")
            same = {"semantics": release["semantics"], "images": {"checker": release["images"]["checker"]}}
            base = self.base(t, same)
            self.assertIn((CX_UNIT, "build"), self.moved_by(t, base, "theories/Premises.v"))
            self.assertIn("theories", unitpaths.view(t.root, CX_UNIT, "build"))
        with tree() as t:
            release = t.yaml("release.yaml")
            base = self.base(t, {"semantics": release["semantics"], "images": {"checker": OWN_CHECKER}})
            self.assertNotIn((CX_UNIT, "build"), self.moved_by(t, base, "theories/Premises.v"))
            self.assertNotIn("theories/Premises.v", unitpaths.view(t.root, CX_UNIT, "build"))

    def test_the_view_command_reads_the_unit_s_model_from_the_tree(self):
        """check-units.sh and the n6 pod make each view with `python3 -m oft.unitpaths`, which reads the unit's model
        from ROOT's release.yaml and project.yaml: at another model the build's view holds no theories/Premises.v;
        the counterexamples' view holds no theories/ at all, at either model; a project.yaml the resolver refuses
        makes no build view, naming the file."""
        with tree() as t, tempfile.TemporaryDirectory() as d:
            self.base(t)

            def cli(part, unit):
                extra = ["--dune-project-to", os.path.join(d, "dune-project")] if part == "build" else []
                return subprocess.run([sys.executable, "-m", "oft.unitpaths", "--root", t.root, "--part", part]
                                      + extra + [unit], capture_output=True, text=True,
                                      env=dict(os.environ, PYTHONPATH=TOOLS, PYTHONDONTWRITEBYTECODE="1"))
            done = cli("build", CX_UNIT)
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertEqual(done.stdout.splitlines(), unitpaths.view(t.root, CX_UNIT, "build"))
            self.assertEqual([r for r in done.stdout.splitlines() if r.startswith("theories")], self.CORE)
            done = cli("counterexamples", CX_UNIT)
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertEqual([r for r in done.stdout.splitlines() if r.startswith("theories")], [])
            name_own_model(t, "json", blocks=("semantics",))
            done = cli("build", CX_UNIT)
            self.assertNotEqual(done.returncode, 0)
            self.assertIn("projects/json/project.yaml: names semantics and no images", done.stderr)
            self.assertEqual(done.stdout, "")


class ProofsDrop(unittest.TestCase):
    """Three parts of a unit's build record are in no key and in no view, in either layout
    (unitpaths.PROOFS_DROP): its prose, provenance/PROVENANCE.md; its licence evidence,
    provenance/evidence/licence/; and the index of its evidence directory,
    provenance/evidence/MANIFEST and MANIFEST.md.  The OSS Verify lead ruled on 2026-11-05, widened the same day,
    that a change to the prose or the licence evidence -- which no rule a check runs and no build opens -- does not
    take a unit's check of record away.  No rule a check runs and no build opens the index either, and it goes with
    the licence evidence it indexes: where mk_top_manifest.py writes it, from every file of evidence/ and the sha256
    of each, a licence-only change rewrites it, so keeping it keyed would move the build key anyway and defeat the
    drop.  An index a person wrote is left out by its path all the same.
    Everything else under provenance/ is still keyed: the record itself, PROVENANCE.yaml, which the rules read, and
    its recipe/, port/, LICENSES/ and every other evidence slice, each by its own files."""

    LICENCE = {"made-from.tsv": "path\tdecision\nlib/Common.v\tmade from lib/Other.v\n",
               "made_from.py": "# the script of record\n",
               "test_made_from.py": "# its tests\n",
               "left-bare.tsv": "path\treason\nlib/Common.v\tours\n"}
    PROSE = "# Build record\n\nThe rule found 148 such files.\n"

    def licence(self, t, folder, **rest):
        """Write the licence evidence of the unit's proofs folder, LICENCE with rest laid over it, under folder."""
        for name, text in dict(self.LICENCE, **rest).items():
            t.write("%s/provenance/evidence/licence/%s" % (folder, name), text)

    def proofs(self, t, folder="proofs/" + UNIT):
        """The build record under folder, its YAML and its prose, so that the unit has a proofs folder of its own:
        the folder's existence is keyed as it always was, and only what is under it can be dropped."""
        t.write("%s/provenance/PROVENANCE.yaml" % folder, build_record(None))
        t.write("%s/provenance/PROVENANCE.md" % folder, self.PROSE)

    def case(self, t, folder, first):
        """With the build record under folder and committed over the first commit: that writing the licence evidence
        moved no key, that changing any one of its files, adding another or taking one away moves none either, and
        that rewriting the record's prose moves none."""
        before = all_keys(t, first)
        self.licence(t, folder)
        self.assertEqual(changed(before, all_keys(t, commit(t), tools=first)), [])
        for name in sorted(self.LICENCE):
            with self.subTest(file=name):
                self.licence(t, folder, **{name: self.LICENCE[name] + "# another line\n"})
                self.assertEqual(changed(before, all_keys(t, commit(t), tools=first)), [])
        t.write("%s/provenance/evidence/licence/history.tsv" % folder, "\n")
        self.assertEqual(changed(before, all_keys(t, commit(t), tools=first)), [])
        os.remove(t.path("%s/provenance/evidence/licence/made_from.py" % folder))
        self.assertEqual(changed(before, all_keys(t, commit(t), tools=first)), [])
        t.write("%s/provenance/PROVENANCE.md" % folder, self.PROSE + "\nThe rule now finds 53 borderline files.\n")
        self.assertEqual(changed(before, all_keys(t, commit(t), tools=first)), [])

    def test_the_dropped_parts_of_the_record_of_the_old_layout_are_in_no_key(self):
        with tree() as t:
            self.proofs(t)
            first = repo(t)
            self.case(t, "proofs/" + UNIT, first)

    def test_the_dropped_parts_of_the_record_of_the_per_project_layout_are_in_no_key(self):
        with tree() as t:
            self.proofs(t)
            repo(t)
            ported = port_layout(t)
            self.case(t, "projects/%s/proofs" % UNIT, ported)

    def test_the_record_s_prose_alone_changes_no_key_and_the_record_itself_still_does(self):
        """#1846's case: a change to provenance/PROVENANCE.md alone, and nothing else, leaves every key as it was,
        while a change to provenance/PROVENANCE.yaml, which the rules read, still moves the unit's build key."""
        folder = "proofs/" + UNIT
        with tree() as t:
            self.proofs(t)
            self.licence(t, folder)
            first = repo(t)
            before = all_keys(t, first)
            t.write("%s/provenance/PROVENANCE.md" % folder, self.PROSE + "\nA line about the licence evidence.\n")
            self.assertEqual(changed(before, all_keys(t, commit(t), tools=first)), [])
            os.remove(t.path("%s/provenance/PROVENANCE.md" % folder))
            self.assertEqual(changed(before, all_keys(t, commit(t), tools=first)), [])
            record = "%s/provenance/PROVENANCE.yaml" % folder
            # the record stays a record the facts can read: what moves its id is one more comment line
            t.write(record, t.read(record) + "# a comment\n")
            self.assertEqual(changed(before, all_keys(t, commit(t), tools=first)), [(UNIT, "build")])

    def test_the_rest_of_the_provenance_still_changes_the_build_key(self):
        """What the ruling leaves in the key: the build record the rules read (PROVENANCE.yaml), the build recipe
        the rules reach (recipe/), the licence texts (LICENSES/), every other kind of evidence (evidence/mutants/,
        and a file of evidence/ that is not under its licence/), and a file named like the evidence index elsewhere
        in the record (provenance/MANIFEST): the drop takes the index by its path, not by its name."""
        folder = "proofs/" + UNIT
        record = "%s/provenance/PROVENANCE.yaml" % folder
        for rel in ("provenance/PROVENANCE.yaml", "provenance/recipe/build.sh", "provenance/LICENSES/MIT.txt",
                    "provenance/evidence/mutants/1/notes.md", "provenance/evidence/licence-of-record.md",
                    "provenance/MANIFEST"):
            with self.subTest(file=rel), tree() as t:
                self.proofs(t)
                self.licence(t, folder)
                at = "%s/%s" % (folder, rel)
                if at != record:
                    t.write(at, "before\n")
                first = repo(t)
                before = all_keys(t, first)
                t.write(at, (t.read(at) + "# a comment\n") if at == record else "after\n")
                self.assertEqual(changed(before, all_keys(t, commit(t), tools=first)), [(UNIT, "build")])

    def test_the_proofs_component_leaves_the_dropped_parts_out_in_either_layout(self):
        for lay in layout.LAYOUTS:
            for rel in ("provenance/PROVENANCE.md", "provenance/evidence/licence"):
                self.assertIn(rel, unitpaths.drop("proofs", lay))
        self.assertEqual(unitpaths.drop("proofs", layout.NEW), unitpaths.PROOFS_DROP + ("dune",))
        self.assertEqual(unitpaths.drop("proofs", layout.OLD), unitpaths.PROOFS_DROP)
        self.assertNotIn("provenance/PROVENANCE.yaml", unitpaths.PROOFS_DROP)

    INDEX = ("MANIFEST", "MANIFEST.md")

    def index(self, t, folder, n):
        """Write the index of the evidence directory under folder, as mk_top_manifest.py writes it after
        the nth change under evidence/: both files name every file of the directory with its sha256, so any change
        under it, a licence-only one among them, rewrites both."""
        for name in self.INDEX:
            t.write("%s/provenance/evidence/%s" % (folder, name),
                    "# generated by mk_top_manifest.py from every slice of this directory; do not edit\n"
                    "licence/made-from.tsv file %064x\n" % n)

    def index_only(self, t, folder, first, before, n):
        """That regenerating the index alone, the nth time, moves no key."""
        self.index(t, folder, n)
        self.assertEqual(changed(before, all_keys(t, commit(t), tools=first)), [])

    def test_a_licence_change_that_regenerates_the_evidence_index_moves_no_key(self):
        """Pull request 2279's case, in either layout: a change to the licence evidence alone also rewrites
        provenance/evidence/MANIFEST and MANIFEST.md, the generated index of the directory it sits in, and the
        unit's build key stays as it was.  Before the index was dropped, #2279 moved libreac/fuzz_scene's build key
        from a11a2c3154a7 to 9253403c81ff -- in its proofs component alone -- and its merge group ran a 2-hour
        hosted check of record."""
        for ported in (False, True):
            with self.subTest(ported=ported), tree() as t:
                self.proofs(t)
                first = repo(t)
                if ported:
                    first = port_layout(t)
                folder = "projects/%s/proofs" % UNIT if ported else "proofs/" + UNIT
                self.licence(t, folder)
                self.index(t, folder, 1)
                before = all_keys(t, commit(t), tools=first)
                for name in sorted(self.LICENCE):
                    with self.subTest(file=name):
                        self.licence(t, folder, **{name: self.LICENCE[name] + "# another line\n"})
                        self.index(t, folder, 2)
                        self.assertEqual(changed(before, all_keys(t, commit(t), tools=first)), [])
                self.index_only(t, folder, first, before, 3)

    def test_a_proof_file_still_moves_the_key_though_a_regenerated_index_does_not(self):
        """The control the drop must keep: a change to a .v file of the unit's proofs still moves its build key,
        while regenerating the evidence index alone moves none."""
        folder = "proofs/" + UNIT
        with tree() as t:
            self.proofs(t)
            self.licence(t, folder)
            self.index(t, folder, 1)
            t.write("%s/lib/L.v" % folder, "(* stand-in *)\n")
            first = repo(t)
            before = all_keys(t, first)
            self.index_only(t, folder, first, before, 2)
            t.write("%s/lib/L.v" % folder, "(* stand-in, changed *)\n")
            self.index(t, folder, 3)
            self.assertEqual(changed(before, all_keys(t, commit(t), tools=first)), [(UNIT, "build")])

    def test_another_evidence_slice_still_moves_the_key_though_a_regenerated_index_does_not(self):
        """Every evidence slice but the licence one is keyed by its own files, its own index among them: a change to
        evidence/mutants/MANIFEST, the index of that slice, still moves the unit's build key, since the drop takes the
        evidence directory's index by its path and not every file of that name; and the evidence directory's index
        that the change regenerates is not what moves it, since regenerating that index alone moves no key."""
        folder = "proofs/" + UNIT
        slice_file = "%s/provenance/evidence/mutants/MANIFEST" % folder
        with tree() as t:
            self.proofs(t)
            self.licence(t, folder)
            self.index(t, folder, 1)
            t.write(slice_file, "before\n")
            first = repo(t)
            before = all_keys(t, first)
            self.index_only(t, folder, first, before, 2)
            t.write(slice_file, "after\n")
            self.index(t, folder, 3)
            self.assertEqual(changed(before, all_keys(t, commit(t), tools=first)), [(UNIT, "build")])

    def test_the_record_itself_still_moves_the_key_though_a_regenerated_index_does_not(self):
        """The record the rules read, provenance/PROVENANCE.yaml, stays keyed: a change to it still moves the
        unit's build key, while regenerating the evidence index alone moves none."""
        folder = "proofs/" + UNIT
        record = "%s/provenance/PROVENANCE.yaml" % folder
        with tree() as t:
            self.proofs(t)
            self.licence(t, folder)
            self.index(t, folder, 1)
            first = repo(t)
            before = all_keys(t, first)
            self.index_only(t, folder, first, before, 2)
            # the record stays a record the facts can read: what moves its id is one more comment line
            t.write(record, t.read(record) + "# a comment\n")
            self.index(t, folder, 3)
            self.assertEqual(changed(before, all_keys(t, commit(t), tools=first)), [(UNIT, "build")])

    def test_the_proofs_component_and_the_view_leave_the_evidence_index_out(self):
        for lay in layout.LAYOUTS:
            for rel in ("provenance/evidence/MANIFEST", "provenance/evidence/MANIFEST.md"):
                self.assertIn(rel, unitpaths.drop("proofs", lay))
        folder = "proofs/" + UNIT
        with tree() as t:
            self.proofs(t)
            self.licence(t, folder)
            self.index(t, folder, 1)
            t.write("%s/provenance/evidence/mutants/1/input.bin" % folder, "x")
            repo(t)
            got = unitpaths.view(t.root, UNIT, "build")
            for name in self.INDEX:
                rel = "%s/provenance/evidence/%s" % (folder, name)
                self.assertFalse(any(rel == p or rel.startswith(p + "/") for p in got), rel)
            self.assertIn("%s/provenance/evidence/mutants" % folder, got)
            self.assertIn("%s/provenance/PROVENANCE.yaml" % folder, got)

    def test_the_view_of_a_build_leaves_the_dropped_parts_out(self):
        """The view check-units.sh mounts holds the proofs folder's entries down to each dropped path, and no
        dropped path itself, in either layout; a proofs folder with none of them is mounted whole, as before.  A file
        beside the index whose name only starts like it, MANIFEST.tsv, is still mounted, and so is a file named like
        the index elsewhere in the record: provenance/MANIFEST, and provenance/evidence/mutants/MANIFEST, an evidence
        slice's own index, since the drop takes the index by its path, not by its name."""
        for ported in (False, True):
            with self.subTest(ported=ported), tree() as t:
                # only the record's YAML at first: a proofs folder with no dropped path is mounted whole
                t.write("proofs/%s/provenance/PROVENANCE.yaml" % UNIT, build_record(None))
                repo(t)
                if ported:
                    port_layout(t)
                folder = "projects/%s/proofs" % UNIT if ported else "proofs/" + UNIT
                self.assertIn(folder, unitpaths.view(t.root, UNIT, "build"))
                t.write("%s/provenance/PROVENANCE.md" % folder, self.PROSE)
                self.licence(t, folder)
                self.index(t, folder, 1)
                t.write("%s/provenance/evidence/MANIFEST.tsv" % folder, "a table of record\n")
                t.write("%s/provenance/evidence/mutants/1/input.bin" % folder, "x")
                t.write("%s/provenance/MANIFEST" % folder, "the record's own list\n")
                t.write("%s/provenance/evidence/mutants/MANIFEST" % folder, "the index of the mutants slice\n")
                got = unitpaths.view(t.root, UNIT, "build")
                self.assertNotIn(folder, got)
                self.assertEqual([r for r in got if r.startswith("%s/provenance/evidence/licence" % folder)], [])
                self.assertNotIn("%s/provenance/PROVENANCE.md" % folder, got)
                for name in self.INDEX:
                    self.assertNotIn("%s/provenance/evidence/%s" % (folder, name), got)
                self.assertIn("%s/provenance/evidence/MANIFEST.tsv" % folder, got)
                for rel in ("provenance/MANIFEST", "provenance/evidence/mutants/MANIFEST"):
                    at = "%s/%s" % (folder, rel)
                    self.assertTrue(any(at == p or at.startswith(p + "/") for p in got), at)
                self.assertIn("%s/provenance/evidence/mutants" % folder, got)
                self.assertIn("%s/provenance/PROVENANCE.yaml" % folder, got)
                # the barrier dune of a per-project proofs folder is still mounted: a build reads it
                self.assertEqual(ported, "%s/dune" % folder in got)
                # every file of the folder but the dropped paths is under some path of the view
                for dp, _dn, fn in os.walk(t.path(folder)):
                    for name in fn:
                        rel = os.path.relpath(os.path.join(dp, name), t.root)
                        under = any(rel == p or rel.startswith(p + "/") for p in got)
                        dropped = ("/provenance/evidence/licence/" in "/" + rel
                                   or rel.endswith("/provenance/PROVENANCE.md")
                                   or any(rel.endswith("/provenance/evidence/" + n) for n in self.INDEX))
                        self.assertEqual(under, not dropped, rel)



class Checker(unittest.TestCase):
    def audited(self, program, *args):
        """`python3 -c <program> <args>` with tools/ on PYTHONPATH, under an audit hook that records each file the
        run opens: (the files of tools/ it opens, each relative to tools/, the absolute path of every file it opens,
        the finished run).  A module Python loads from its cached bytecode (written by any earlier run without -B, in
        __pycache__ or under PYTHONPYCACHEPREFIX) counts as its source file, so the audit sees it whether or not a
        cache exists.  A .pyc that names no source (source_from_cache refuses it) stays as it is: an audit hook that
        raised would end the run."""
        hook = ("import sys, os, importlib.util\n"
                "seen = set()\n"
                "def hook(ev, args):\n"
                "    if ev == 'open' and isinstance(args[0], str):\n"
                "        p = args[0]\n"
                "        if p.endswith('.pyc'):\n"
                "            try:\n"
                "                p = importlib.util.source_from_cache(p)\n"
                "            except ValueError:\n"
                "                pass\n"
                "        seen.add(os.path.abspath(p))\n"
                "sys.addaudithook(hook)\n"
                + program +
                "with open(os.environ['AUDIT_OPENED'], 'w') as f:\n"
                "    f.write('\\n'.join(sorted(seen)))\n")
        with tempfile.NamedTemporaryFile("r") as listed:
            pythonpath = TOOLS + os.pathsep + os.environ.get("PYTHONPATH", "")
            done = subprocess.run([sys.executable, "-c", hook, *args], capture_output=True, text=True,
                                  env=dict(os.environ, PYTHONPATH=pythonpath, AUDIT_OPENED=listed.name,
                                           PYTHONDONTWRITEBYTECODE="1"))
            paths = listed.read().splitlines()
        tools = TOOLS + os.sep
        return {p[len(tools):] for p in paths if p.startswith(tools) and "__pycache__" not in p}, paths, done

    def opened(self, t, module, *args):
        """`python3 -m <module> --root <t> <args>`, run as check-units.sh runs it, audited: (the files of tools/ it
        opens, each relative to tools/, the files of t it opens, each relative to t, what it prints)."""
        opened, paths, done = self.audited("import runpy\n"
                                           "sys.argv = [sys.argv[1]] + sys.argv[2:]\n"
                                           "try:\n"
                                           "    runpy.run_module(sys.argv[0], run_name='__main__')\n"
                                           "except SystemExit:\n"
                                           "    pass\n", module, "--root", t.root, *args)
        root = os.path.abspath(t.root) + os.sep
        return opened, {p[len(root):] for p in paths if p.startswith(root)}, done.stdout + done.stderr

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_check_and_its_fetch_open_no_file_outside_the_checker(self):
        """`python3 -m oft.check` and `python3 -m oft.fetch`, as check-units.sh runs them, fetch, unpack and check a
        tree without opening any file of tools/ that keys leaves out of every key (a file keys.not_the_checker names),
        and without opening a project's or a fuzz target's README.md, which no key holds."""
        with tree() as t, tempfile.TemporaryDirectory() as assets:
            add_findings(t)
            make_release(t, assets)
            # a proof whose fingerprint is current and an allowlist, so that the check enters the proof's step
            t.write("toolchain/allowed-axioms.txt", "Corelib.Init.Something.prim\n")
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "(* stand-in *)\n")
            t.write("proofs/%s/lib/L.v" % UNIT, "(* stand-in *)\n")
            fingerprint = next(st for h in facts.load(t.root).harnesses() for st in h.statements.values()
                               if st.id == "%s/plain_halts" % UNIT).fingerprint
            t.put_yaml("proofs/%s/plain_halts/proof.yaml" % UNIT, {
                "schema": "oss-fuzz-theorems/proof/1", "proves": "%s/plain_halts" % UNIT, "fingerprint": fingerprint})
            runs = {"fetch --list": self.opened(t, "oft.fetch", "--list", "zlib"),
                    "fetch --findings --list": self.opened(t, "oft.fetch", "--findings", "--list", "zlib"),
                    "fetch --source": self.opened(t, "oft.fetch", "--source", assets, "zlib"),
                    # a step may fail for want of dune, rocq, qemu or a binary, after the check has entered it; the
                    # counterexample's unit has no proof, so it is checked by itself (naming proofs refuses it)
                    "check": self.opened(t, "oft.check", "--parts", "statements,proofs,counterexamples,findings",
                                         UNIT),
                    "check counterexamples": self.opened(t, "oft.check", "--parts", "counterexamples", CX_UNIT)}
            self.assertTrue(os.listdir(t.path("projects", "zlib", "bin")), "fetch --source unpacked nothing")
            said = runs["check"][2] + runs["check counterexamples"][2]
            for step in ("statements", "proofs/%s/plain_halts" % UNIT, "counterexamples/%s/" % CX_UNIT,
                         "findings/%s/" % UNIT):
                self.assertIn(step, said, "the check never reached this step")
            self.assertIn("oft/check.py", runs["check"][0])
            for name, (opened, read, _said) in runs.items():
                with self.subTest(run=name):
                    self.assertIn("oft/facts.py", opened)
                    self.assertEqual(sorted(p for p in opened if keys.not_the_checker("tools/" + p)), [])
                    self.assertIn("projects/zlib/project.yaml", read)
                    self.assertFalse([f for f in read if f.endswith("/README.md") and f.startswith("projects/")])
            # the views check-units.sh makes, which load none of the facts: the statement folder by its entries, its
            # README.md left out (unitpaths.HARNESS_DROP)
            for part, extra in (("build", ("--dune-project-to", os.path.join(assets, "dune-project"))),
                                ("findings", ())):
                with self.subTest(run="unitpaths " + part):
                    opened, _read, said = self.opened(t, "oft.unitpaths", "--part", part, *extra, UNIT)
                    self.assertIn("projects/%s/harness.yaml\n" % UNIT, said)
                    self.assertNotIn("projects/%s/README.md\n" % UNIT, said)
                    self.assertIn("oft/unitpaths.py", opened)
                    self.assertEqual(sorted(p for p in opened if keys.not_the_checker("tools/" + p)), [])

    def test_the_key_code_opens_no_file_outside_the_checker(self):
        """The stream's check-of-record tool runs a commit's own key code when that commit's keys.checker is a
        trusted commit's (Git.untrusted).  That is sound only while computing a key opens no file of tools/ that
        keys.NOT_THE_CHECKER leaves out of the checker id.  Otherwise two commits that differ only in that file have
        one id, and the untrusted commit's file runs.  So `from oft import keys`, then keys.checker, keys.wanted and
        keys.keys of every part of a commit, as the tool and dev/stream/bin/check_key_equal.py call them, open no such
        file: no module and no data file."""
        with tree() as t:
            first = repo(t)
            opened, _paths, done = self.audited(
                "from oft import keys\n"
                "from oft import facts\n"
                "root, commit = sys.argv[1:]\n"
                "print(keys.checker(root, commit))\n"
                "for unit, part in keys.keys(root, keys.wanted(facts.load(root)), commit, commit, commit,\n"
                "                            rocqchk=False):\n"
                "    print(unit, part)\n", t.root, first)
            wanted = keys.wanted(facts.load(t.root))
            self.assertEqual({part for _unit, part in wanted}, set(keys.PARTS))
            self.assertEqual((done.returncode, done.stdout.splitlines()),
                             (0, [keys.checker(t.root, first)] + [" ".join(up) for up in wanted]), done.stderr)
            self.assertIn("oft/keys.py", opened)
            self.assertEqual(sorted(p for p in opened if keys.not_the_checker("tools/" + p)), [])

    def test_the_migration_pin_and_the_ci_helpers_are_not_the_checker(self):
        """The pin is read only by pr.yml's plan step and release-check's, from the base; ci/pr-steps.sh and
        ci/pin-digests.sh are run by hand on a clone; ci/project-models/ is the lps_pin job's action, and
        ci/project-models/tests-image.py both plan steps' and verify-pins' reader of the test image's pin;
        ci/model-projects.py the plan's comparison of each project.yaml with the base's; ci/model-cut.sh is run by
        images.yml's line_model step and weekly.yml's determinism job; tools/publish/ is the publishing workflow's,
        which no check opens (plan D8): a change to any of them leaves keys.checker as it was, so setting or emptying
        the pin, these scripts and the publishing tools re-key nothing.  A change to a file of the checker still moves
        it."""
        for name in ("migration-pin.yaml", "ci/pr-steps.sh", "ci/pin-digests.sh", "ci/project-models/action.yml",
                     "ci/project-models/tests-image.py", "ci/model-projects.py", "ci/model-cut.sh"):
            self.assertTrue(keys.not_the_checker("tools/oft/" + name), name)
        self.assertTrue(keys.not_the_checker("tools/publish/release.py"))
        with tree() as t:
            first = repo(t)
            t.write("tools/oft/migration-pin.yaml", deferred_pin("e" * 64))
            t.write("tools/oft/ci/pin-digests.sh", "#!/bin/bash\n")
            t.write("tools/oft/ci/pr-steps.sh", "#!/bin/bash\n")
            t.write("tools/oft/ci/project-models/action.yml", "name: project-models\n")
            t.write("tools/oft/ci/project-models/tests-image.py", "print('tests_repin=false')\n")
            t.write("tools/oft/ci/model-projects.py", "print('[]')\n")
            t.write("tools/oft/ci/model-cut.sh", "#!/bin/bash\n")
            t.write("tools/publish/publish.py", "print('publish')\n")
            second = commit(t)
            self.assertEqual(keys.checker(t.root, first), keys.checker(t.root, second))
            t.write("tools/oft/check.py", "check, with a fix\n")
            third = commit(t)
            self.assertNotEqual(keys.checker(t.root, first), keys.checker(t.root, third))

    def test_nsrename_is_not_the_checker(self):
        """tools/oft/nsrename.py renames a tree's Rocq namespace (`oft rename-namespace`); no check opens it, so a fix
        to it leaves keys.checker as it was and re-checks no fuzz target (OSSV-162 plan D2).  A change to a file of
        the checker still moves it."""
        self.assertTrue(keys.not_the_checker("tools/oft/nsrename.py"))
        self.assertFalse(keys.not_the_checker("tools/oft/nsrename.pyc"))
        with tree() as t:
            t.write("tools/oft/nsrename.py", "rename\n")
            first = repo(t)
            t.write("tools/oft/nsrename.py", "rename, with a fix\n")
            second = commit(t)
            self.assertEqual(keys.checker(t.root, first), keys.checker(t.root, second))
            t.write("tools/oft/check.py", "check, with a fix\n")
            third = commit(t)
            self.assertNotEqual(keys.checker(t.root, first), keys.checker(t.root, third))

    def test_the_deviation_reader_is_not_the_checker(self):
        """tools/oft/deviation.py reads a fuzz target's deviation record again for oft lint and the enrolment writer
        (OSSV-484 plan t2); no check opens it, so a fix to it leaves keys.checker as it was and re-checks no fuzz
        target.  That holds only while no check opens it: oft.check, oft.rules, oft.facts and oft.fetch do not import
        it (rules.check leaves it out, as it leaves out symbols.py).  A change to a file of the checker still moves
        the key."""
        self.assertTrue(keys.not_the_checker("tools/oft/deviation.py"))
        self.assertFalse(keys.not_the_checker("tools/oft/deviation.pyc"))
        done = subprocess.run([sys.executable, "-c", "import sys, oft.check, oft.rules, oft.facts, oft.fetch; "
                               "print('oft.deviation' in sys.modules)"],
                              capture_output=True, text=True, env=dict(os.environ, PYTHONPATH=self.pythonpath()))
        self.assertEqual((done.returncode, done.stdout, done.stderr), (0, "False\n", ""))
        with tree() as t:
            t.write("tools/oft/deviation.py", "deviation\n")
            first = repo(t)
            t.write("tools/oft/deviation.py", "deviation, with a fix\n")
            second = commit(t)
            self.assertEqual(keys.checker(t.root, first), keys.checker(t.root, second))
            t.write("tools/oft/check.py", "check, with a fix\n")
            third = commit(t)
            self.assertNotEqual(keys.checker(t.root, first), keys.checker(t.root, third))

    def test_the_tool_check_reads_no_module_outside_the_checker(self):
        """The statements part runs binary_code.py's tool check, which has its own ELF and .eh_frame reader: importing
        oft.check loads binary_code and neither symbols.py nor elf.py, which the checker leaves out
        (keys.NOT_THE_CHECKER), so the tool check reads no module whose change re-keys no unit."""
        done = subprocess.run([sys.executable, "-c", "import sys, oft.check; print(sorted(m for m in ('oft.binary_code', "
                               "'oft.symbols', 'oft.elf') if m in sys.modules))"],
                              capture_output=True, text=True, env=dict(os.environ, PYTHONPATH=self.pythonpath()))
        self.assertEqual((done.returncode, done.stdout, done.stderr), (0, "['oft.binary_code']\n", ""))

    @staticmethod
    def pythonpath():
        """tools/, then the PYTHONPATH of this run: a run whose packages are on its PYTHONPATH (the checker image's)
        gives a child the same imports, as opened does."""
        return TOOLS + os.pathsep + os.environ.get("PYTHONPATH", "")

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_unit_s_statements_open_no_file_outside_the_checker(self):
        """The statements part of a unit with a live: code check, run as check-units.sh runs it, in the view
        `oft.unitpaths --part build` gives (the facts written beforehand with --facts-to), runs the tool check, prints
        its verdicts and opens no file of tools/ that keys leaves out of every key (R5 case 9)."""
        with tree() as t, tempfile.TemporaryDirectory() as d:
            c = live_code_unit(t, tempfile.mkdtemp(dir=d))
            facts_dir = os.path.join(d, "facts")
            self.assertEqual(check.run(t.root, [UNIT], facts_to=facts_dir, out=io.StringIO()), 0)
            view = os.path.join(d, "view")
            for rel in unitpaths.view(t.root, UNIT, "build"):
                src, dst = t.path(rel), os.path.join(view, rel)
                os.makedirs(os.path.dirname(dst), exist_ok=True)
                (shutil.copytree if os.path.isdir(src) else shutil.copy2)(src, dst)
            done = subprocess.run([sys.executable, "-m", "oft.unitpaths", "--root", t.root, "--part", "build",
                                   "--dune-project-to", os.path.join(view, "dune-project"), UNIT],
                                  capture_output=True, text=True,
                                  env=dict(os.environ, PYTHONPATH=TOOLS, PYTHONDONTWRITEBYTECODE="1"))
            self.assertEqual(done.returncode, 0, done.stderr)
            stand_in = Tools(os.path.join(d, "tools"))
            with mock.patch.dict(os.environ, {"PATH": stand_in.bin + os.pathsep + os.environ["PATH"]}):
                opened, _read, said = self.opened(SimpleNamespace(root=view), "oft.check", "--facts-from", facts_dir,
                                                  "--parts", "statements", UNIT)
            self.assertIn("oft/binary_code.py", opened)
            self.assertEqual(sorted(p for p in opened if keys.not_the_checker("tools/" + p)), [])
            for b in ("plain", "asan"):
                self.assertIn("live: code checks[0] %s %s: accepted" % (c["where"], b), said)
            self.assertIn("statements compiled", said)


class Layout(unittest.TestCase):
    """A key holds what a check reads, not where it lies, so that the layout move of every proof, counterexample and
    finding into the per-project layout leaves every key as it was, but for the barrier dune files the move writes
    into a unit's build path (the lead's ruling of 2026-10-30)."""

    def test_a_statement_folder_without_a_barrier_has_another_build_key(self):
        """`oft generate` writes the barrier of a per-project proofs and counterexamples folder, and the folder's id
        leaves it out, so that the layout move carries that id: the unit's build key holds each barrier as a file of
        its build path instead, since the statement folder's id drops those folders (layout.CHANGE_NAMES) and the
        statement theory would take them.  A tree whose folder has no barrier has another build key, that unit's
        alone, and the folder's own component is the same on both sides."""
        for unit, part, folder in ((UNIT, "build", "proofs"), (CX_UNIT, "counterexamples", "counterexamples")):
            with self.subTest(folder=folder), tree() as t:
                old_layout_repo(t)
                with_barrier = port_layout(t)
                rel = "projects/%s/%s/dune" % (unit, folder)
                text = t.read(rel)
                os.remove(t.path(rel))
                without = commit(t)
                self.assertEqual(changed(all_keys(t, with_barrier), all_keys(t, without)), [(unit, "build")])
                comps = (all_comps(t, with_barrier)[(unit, part)], all_comps(t, without)[(unit, part)])
                self.assertEqual(comps[0][folder], comps[1][folder])
                build = (all_comps(t, with_barrier)[(unit, "build")], all_comps(t, without)[(unit, "build")])
                self.assertNotEqual(build[0]["dune-path"], build[1]["dune-path"])
                t.write(rel, text)
                self.assertEqual(changed(all_keys(t, with_barrier), all_keys(t, commit(t))), [])

    def test_a_harness_readme_changes_no_key(self):
        """No check reads a fuzz target's README.md (Checker says so), and oft generate renders it again when its
        proofs move or change: it is in no key, in either layout."""
        for ported in (False, True):
            with self.subTest(ported=ported), tree() as t:
                first = old_layout_repo(t)
                if ported:
                    first = port_layout(t)
                rel = "projects/%s/README.md" % UNIT
                t.write(rel, t.read(rel) + "\nchanged\n")
                self.assertEqual(changed(all_keys(t, first), all_keys(t, commit(t))), [])

    def test_statements_come_from_facts_and_proofs_from_change_in_the_new_layout(self):
        """A change that is not a release is checked on the base's statements and its own proofs (D6), also when
        both lie in one statement folder."""
        with tree() as t:
            old_layout_repo(t)
            f = port_layout(t)
            want = [(UNIT, "build")]
            t.write("projects/%s/Statements.v" % UNIT,
                    t.read("projects/%s/Statements.v" % UNIT) + "Definition key_probe := 0.\n")
            t.write("projects/%s/proofs/plain_halts/Proof.v" % UNIT, "Theorem x : True. Proof. exact I. Qed.\n")
            c = commit(t)
            base, mixed, own = (keys.keys(t.root, want, x, y, f)[want[0]][1] for x, y in ((f, f), (f, c), (c, c)))
            self.assertEqual(mixed["harness"], base["harness"])
            self.assertNotEqual(own["harness"], base["harness"])
            self.assertNotEqual(mixed["proofs"], base["proofs"])
            self.assertEqual(mixed["proofs"], own["proofs"])

    def test_a_unit_in_both_layouts_has_no_key(self):
        """facts.load refuses such a unit and loads neither copy; a key would read only one of them."""
        cases = {"proofs": ("proofs/%s/plain_halts" % UNIT, "projects/%s/proofs/plain_halts" % UNIT, (UNIT, "build")),
                 "counterexamples": ("counterexamples/%s/plain_halts" % CX_UNIT,
                                     "projects/%s/counterexamples/plain_halts" % CX_UNIT, (CX_UNIT, "counterexamples")),
                 "findings": ("findings/%s/stand-in-abort" % UNIT, "projects/%s/findings/stand-in-abort" % UNIT,
                              (UNIT, "findings")),
                 "unpatched": ("findings/zlib/unpatched.yaml", "projects/zlib/unpatched.yaml", (UNIT, "findings"))}
        for name, (old, new, up) in cases.items():
            with self.subTest(copy=name), tree() as t:
                old_layout_repo(t)
                (shutil.copytree if os.path.isdir(t.path(old)) else shutil.copy)(t.path(old), t.path(new))
                c = commit(t)
                with self.assertRaisesRegex(keys.NoKey, "^%s: in both layouts$" % up[0]):
                    keys.keys(t.root, [up], c, c, c)

    def test_a_harness_a_change_enrols_keys_against_a_base_that_has_it_not(self):
        """The other side of the refusal: a pull request that enrols a fuzz target is planned on the base's
        statements, where its harness folder is not yet, and it often brings no proofs, so both components read "-"
        and the key stands.  1,346 of the 2,216 units main's enrolling commits add read "-" for both at their base,
        so the refusal asks where the harness folder is, not what the components say."""
        with tree() as t:
            base = old_layout_repo(t)
            shutil.copytree(t.path("projects/zlib/api-driver"), t.path("projects/zlib/enrolled_fuzzer"))
            head = commit(t)
            up = ("zlib/enrolled_fuzzer", "build")
            key, comp = keys.keys(t.root, [up], base, head, base)[up]
            self.assertRegex(key, "^[0-9a-f]{64}$")
            self.assertEqual((comp["harness"], comp["proofs"]), ("-", "-"))
            # the same unit, keyed over commits that have it not, is still refused, and the refusal names both
            with self.assertRaisesRegex(keys.NoKey, "^no unit zlib/enrolled_fuzzer: projects/zlib/enrolled_fuzzer "
                                        "is no fuzz target's statement folder at %s$" % base):
                keys.keys(t.root, [up], base, base, base)
            bad = ("zlib/enrolled-fuzzer", "build")
            with self.assertRaisesRegex(keys.NoKey, "^no unit zlib/enrolled-fuzzer: projects/zlib/enrolled-fuzzer "
                                        "is no fuzz target's statement folder at %s or %s$" % (base, head)):
                keys.keys(t.root, [bad], base, head, base)

    def test_a_real_units_absent_proofs_and_allowed_axioms_still_key(self):
        """The inputs of a real unit that are legitimately absent are no refusal: a fuzz target with no proofs (2,084
        of the 2,191 parts of main on 2026-11-09) and a tree with no toolchain/allowed-axioms.txt keep their keys."""
        with tree() as t:
            c = repo(t)
            comps = all_comps(t, c)
            self.assertEqual(comps[(UNIT, "build")]["proofs"], "-")
            self.assertEqual(comps[(UNIT, "build")]["allowed-axioms"], "-")
            self.assertEqual(sorted(all_keys(t, c)), sorted(keys.wanted(facts.load(t.root))))

    def test_a_hand_written_dune_file_in_a_changes_new_layout_proofs_gives_no_key(self):
        """A dune file under projects/<p>/<h>/proofs/ is the change's, as one under proofs/<p>/<h>/ is: the plan
        reads it from the change, not from the base."""
        with tree() as t:
            old_layout_repo(t)
            base = port_layout(t)
            path = "projects/%s/proofs/plain_halts/classifier/dune" % UNIT
            t.write(path, "(rocq.theory (name LinuxProcessSemantics))\n")
            git(t, "add", "-f", path)
            head = commit(t)
            with self.assertRaisesRegex(keys.NoKey, "^%s: a hand-written dune file" % path):
                keys.keys(t.root, [(UNIT, "build")], base, head, base)

    def test_a_projects_first_patch_changes_no_key(self):
        """No check reads a project's patches (disclosure and release-tree do), in either layout; projects/<p>/patches/
        is no fuzz target's folder, so it adds no harness.yaml to the project's id."""
        for ported in (False, True):
            with self.subTest(ported=ported), tree() as t:
                first = old_layout_repo(t)
                if ported:
                    first = port_layout(t)
                t.write(layout.patches_dir("json", layout.NEW if ported else layout.OLD) + "/0001-x.patch", "x\n")
                self.assertEqual(changed(all_keys(t, first), all_keys(t, commit(t))), [])


class LayoutBuildPath(unittest.TestCase):
    """Layout's cases of a unit's build path and build key in the per-project layout, in a class of their own for their
    time: with them Layout took over the 60 s a class has alone on the pool's 16-CPU runner (Dispatch issue OSSV-1395;
    class-times.tsv's header has the seconds).  Layout says what a key holds."""

    def test_port_layout_changes_the_build_key_of_each_unit_that_gains_a_barrier(self):
        """The L2 invariant, as the lead's ruling of 2026-10-30 leaves it: `oft port-layout` and `oft generate` move
        every file of the fixture (a proof library, a fuzz target with only a build record, a counterexample and a
        finding), render the harness pages again and write a barrier dune file in each per-project proofs and
        counterexamples folder, both of which a build's dune reads through the statement folder.  Every
        counterexamples and findings key is as it was.  The build key of each unit that gains a barrier changes,
        and in its dune-path component alone: a pass recorded before the move is not a pass of the moved tree,
        which dune reads those barriers for."""
        with tree() as t:
            a = old_layout_repo(t)
            want = keys.wanted(facts.load(t.root))
            self.assertLessEqual({(UNIT, "build"), ("zlib/api-driver", "build"), (CX_UNIT, "counterexamples"),
                                  (UNIT, "findings")}, set(want))
            b = port_layout(t)
            self.assertEqual(keys.wanted(facts.load(t.root)), want)
            moved = git(t, "diff", "--name-only", a, b).splitlines()
            for rel in ("projects/%s/proofs/dune" % UNIT, "projects/zlib/api-driver/proofs/dune",
                        "projects/%s/counterexamples/dune" % CX_UNIT, "projects/%s/README.md" % UNIT,
                        "projects/%s/proofs/lib/A.v" % UNIT, "projects/zlib/unpatched.yaml",
                        "projects/zlib/patches/0001-stand-in.patch"):
                self.assertIn(rel, moved)
            before, after = keys.keys(t.root, want, a, a, a), keys.keys(t.root, want, b, b, a)
            gained = sorted(up for up in want if up[1] == "build"
                            and any(os.path.exists(t.path("projects/%s/%s/dune" % (up[0], n)))
                                    for n in layout.CHANGE_NAMES))
            self.assertLessEqual({(UNIT, "build"), ("zlib/api-driver", "build"), (CX_UNIT, "build")}, set(gained))
            self.assertEqual(sorted(up for up in want if before[up][0] != after[up][0]), gained)
            self.assertEqual({up: before[up][0] for up in want if up[1] != "build"},
                             {up: after[up][0] for up in want if up[1] != "build"})
            for up in gained:
                self.assertEqual({n for n, v in before[up][1].items() if after[up][1][n] != v}, {"dune-path"}, up)
            # each moved folder is in its part's key: the keys are not equal because both sides read nothing
            for up, name in (((UNIT, "build"), "proofs"), (("zlib/api-driver", "build"), "proofs"),
                             ((CX_UNIT, "counterexamples"), "counterexamples"), ((UNIT, "findings"), "findings"),
                             ((UNIT, "findings"), "unpatched")):
                self.assertNotEqual(after[up][1][name], "-", (up, name))

    def test_a_dune_file_of_a_new_layout_build_path_changes_the_builds_under_it(self):
        """In the per-project layout a unit's build path is the repository root, projects/, projects/<p>/, its
        statement folder, and the three folders the statement folder's (include_subdirs qualified) takes: proofs/,
        counterexamples/ and findings/.  `oft generate` writes a barrier dune file in the first two, which shuts
        them out of the statement theory (generate.render_all); the findings folder has none, so a dune file there
        would be taken into that theory.  A dune file in any of the three changes the build keys under it, both
        barriers included; the statement folder's own dune file is in every part of that unit (the folder is), and
        a dune file inside the counterexamples or findings folder is in that folder's id too, unless it is the
        barrier, which the id drops.  No counterexamples or findings key holds a dune file of a path."""
        with tree() as t:
            old_layout_repo(t)
            first = port_layout(t)
            before = all_keys(t, first)
            cases = (("projects/dune", parts_of(before, ("build",))),
                     ("projects/dune-workspace", parts_of(before, ("build",))),
                     ("projects/zlib/dune", parts_of(before, ("build",), "zlib/")),
                     ("projects/zlib/dune-file", parts_of(before, ("build",), "zlib/")),
                     ("projects/%s/dune" % UNIT, parts_of(before, keys.PARTS, UNIT)),
                     ("projects/%s/proofs/dune" % UNIT, [(UNIT, "build")]),
                     ("projects/%s/proofs/dune-workspace" % UNIT, [(UNIT, "build")]),
                     ("projects/%s/counterexamples/dune" % CX_UNIT, [(CX_UNIT, "build")]),
                     ("projects/%s/counterexamples/dune-file" % CX_UNIT,
                      parts_of(before, ("build", "counterexamples"), CX_UNIT)),
                     ("projects/%s/findings/dune" % UNIT, parts_of(before, ("build", "findings"), UNIT)),
                     ("projects/%s/findings/dune-workspace" % UNIT,
                      parts_of(before, ("build", "findings"), UNIT)))
            for rel, want in cases:
                with self.subTest(rel=rel):
                    dune_case(self, t, before, rel, want)

    def test_the_build_path_reads_a_proofs_folder_s_dune_from_the_change_and_the_rest_from_the_facts(self):
        """A pull request that is not a release is checked on the base's statements with its own proofs (D6).  A
        dune file of a proofs folder is the change's, as check_hand_dune reads it; one above the folder is the
        base's, so the change's copy of it is in no key of that run."""
        with tree() as t:
            old_layout_repo(t)
            base = port_layout(t)
            want = [(UNIT, "build")]
            t.write("projects/%s/proofs/dune-workspace" % UNIT, "(dirs :standard)\n")
            t.write("projects/zlib/dune", "(dirs :standard)\n")
            git(t, "add", "-f", "projects/%s/proofs/dune-workspace" % UNIT, "projects/zlib/dune")
            head = commit(t)
            of = {name: keys.keys(t.root, want, f, c, base)[want[0]][1]["dune-path"]
                  for name, (f, c) in {"base": (base, base), "mixed": (base, head), "head": (head, head)}.items()}
            self.assertNotEqual(of["mixed"], of["base"])   # the proofs folder's dune-workspace is the change's
            self.assertNotEqual(of["mixed"], of["head"])   # projects/zlib/dune is the base's

    def test_a_proof_change_changes_only_its_units_build_key(self):
        """In the per-project layout a proof lies in its statement folder, which every part of its unit reads: it
        still changes the build of its unit alone."""
        with tree() as t:
            old_layout_repo(t)
            first = port_layout(t)
            t.write("projects/%s/proofs/plain_halts/Proof.v" % UNIT, "Theorem x : True. Proof. exact I. Qed.\n")
            self.assertEqual(changed(all_keys(t, first), all_keys(t, commit(t))), [(UNIT, "build")])


class LayoutNoFuzzTarget(unittest.TestCase):
    """Layout's case of the names that name no fuzz target, in each part and in either layout, in a class of its own
    for its time: with it Layout took over the 60 s a class has alone on the pool's 16-CPU runner (Dispatch issue
    OSSV-1395; class-times.tsv's header has the seconds).  Layout says what a key holds."""

    def test_a_name_that_is_no_fuzz_target_has_no_key(self):
        """A name that names no fuzz target is refused, in every part and in either layout: its statement folder is
        a fuzz target's folder at neither commit, so there is nothing to key (OSSV-457).  Before this, each of these
        names answered a distinct well-formed key, which a marker could carry and a reader compare with the real
        unit's.  A name that lands on a file of the project (projects/<p>/README.md, projects/<p>/project.yaml) and
        one of the names layout.NOT_A_HARNESS keeps for the project's own folders are refused too: the path is
        there, and it is no unit.  projects/zlib/patches is such a folder in the per-project layout, so the ported
        case keys it as a path that exists.  A name that is no <project>/<harness> pair is refused by name too."""
        bad = {"a typo": "zlib/checksum-fuzzer", "a harness nobody enrolled": "zlib/nonexistent_fuzzer",
               "a misspelled project": "zlib-ng/checksum_fuzzer", "the project's readme": "zlib/README.md",
               "the project's facts": "zlib/project.yaml"}
        bad.update({"the reserved name " + n: "zlib/" + n for n in layout.NOT_A_HARNESS})
        for ported in (False, True):
            with tree() as t:
                c = old_layout_repo(t)
                if ported:
                    c = port_layout(t)
                # the counter-case: a real fuzz target's folder keys in every part it has
                self.assertEqual(len(keys.keys(t.root, [(UNIT, p) for p in ("build", "findings")], c, c, c)), 2)
                self.assertTrue(os.path.isfile(t.path("projects/zlib/README.md")))
                self.assertEqual(os.path.isdir(t.path("projects/zlib/patches")), ported)
                for why, unit in bad.items():
                    for part in keys.PARTS:
                        with self.subTest(ported=ported, unit=why, part=part):
                            want = (r"^no unit %s: projects/%s is no fuzz target's statement folder at %s$"
                                    % (unit, unit, c))
                            with self.assertRaisesRegex(keys.NoKey, want):
                                keys.keys(t.root, [(unit, part)], c, c, c)
                # a name that is no <project>/<harness> pair at all names no folder to look for, and is refused by
                # name rather than by an IndexError on its missing "/"
                for unit in ("zlib", "", "zlib/", "/checksum_fuzzer", "zlib/a/b"):
                    with self.subTest(ported=ported, unit="no pair: %r" % unit):
                        want = "^no unit %s: a unit name is <project>/<harness>$" % re.escape(repr(unit))
                        with self.assertRaisesRegex(keys.NoKey, want):
                            keys.keys(t.root, [(unit, "build")], c, c, c)


@functools.cache
def workflow_with_scripts(path):
    """The workflow at path, as with_scripts gives it, parsed once a process (PlanCase.run_step and pr_job read pr.yml
    in every case): no test writes in what it returns."""
    return with_scripts(yamlio.load_file(path))


class PlanCase(PreparedTrees):
    """Plan's tests and their helpers, whose tests run pr.yml's plan job, release-check.yml's plan step and
    gateway-model-group.yml's route job as GitHub runs them, over git trees made for each case.  It is no test class
    itself: the classes after it each run a part of its tests (runs), Plan the rest.

    Plan's tests take 456 s on CI's runner together (Dispatch issue OSSV-1033), where a class has 60 s: most of it the
    jobs themselves, whose plan step alone takes 1.3 s in the pod for `oft plan`.  So each class runs a part that ends
    within 35 s on the runner (by the seconds of CI's run 46419965187), and the tests too long for one class are each
    split into tests that take a part of its cases (UNREAD_LEGS, and the merge queue's credit for tools).
    Each class pays 2-3 s on the runner for its own process and imports, so a part that takes far less than 35 s
    alone shares a class with what its tests run (PlanStep, PlanGateway and the release-check classes).
    What a case needs and does not change is made once a class: the released tree it starts from, as a repository, of
    which it writes a copy (released_copy); the parse of the workflow (workflow_doc); and the bytecode of the tools/oft
    its steps' Python children import (tools_at, child_env): `import oft.__main__` takes 2.0 s in the pod compiled
    afresh and 0.6 s from the cache.  The head of a job is a clone of t's own repository, one commit deep, with no bare
    clone between them."""

    def workflow_doc(self, name):
        """.github/workflows/<name> as with_scripts reads it.  The test is skipped where the workflow is not, as in the
        runner image, whose build runs these tests with tools/oft alone (toolchain/runner.Dockerfile)."""
        path = os.path.join(REPO, ".github", "workflows", name)
        if name == "release-check.yml":
            # a negative control runs these cases against another copy of the workflow: OFT_RELEASE_CHECK_YML names it
            path = os.environ.get("OFT_RELEASE_CHECK_YML") or path
        if not os.path.exists(path):
            self.skipTest("no .github/workflows/%s beside tools/oft" % name)
        return workflow_with_scripts(path)

    def released_copy(self, files=None, pack=True):
        """A copy of the tree released makes from the fixture with files ({path: text}; None for no file) written
        before it: (t, base), base its first commit.  The tree is made once a class for each files and pack
        (Prepared)."""
        files = {rel: text for rel, text in (files or {}).items() if text is not None}

        def make(t):
            for rel, text in files.items():
                t.write(rel, text)
            return self.released(t)
        return self.scratch.prepared.copy(("released",) + tuple(sorted(files.items())), make, pack)

    def tools_at(self, link):
        """Put this tools/ at link, a symbolic link, where a step takes the tools it runs from (the base's worktree, or
        the clone), with one bytecode cache for every case of the class (child_env): link's own folder in the cache is
        a link to this tools/'s there (bytecode_alias)."""
        os.symlink(TOOLS, link)
        bytecode_alias(self.scratch.bytecode, os.path.join(os.path.realpath(os.path.dirname(link)),
                                                           os.path.basename(link)), self.scratch.bytecode_tools)

    def child_env(self, **more):
        """The environment of a step a test runs: this process's (GIT_ENV), with more over it, and Python's bytecode in
        the class's cache (bytecode_env)."""
        return bytecode_env(self.scratch.bytecode, GIT_ENV, **more)

    def plan(self, t, **kw):
        buf = io.StringIO()
        plan.plan(t.root, out=buf, **kw)
        return json.loads(buf.getvalue())

    def checked(self, p):
        return sorted((r["unit"], r["part"]) for r in p["parts"] if r["check"])

    def test_a_hosted_plan_leaves_out_a_unit_no_hosted_job_can_check_and_names_it(self):
        """pack.HOSTED_CAP, through `oft plan --hosted`: a unit the sweep measured above the cap is in no job,
        in no part and not in units, and the plan carries one sentence about it for the run's summary with the
        build-cluster check of record that still stands for it.  Without --hosted the same tree plans it as usual, and a
        unit under the cap is planned either way."""
        over = {UNIT: (400, "finished"), CX_UNIT: (10, "finished")}
        checks = {UNIT: ("farm/20261107t222300z-b2f735", "2026-11-07")}
        with self.repo_copy() as (t, head):
            with mock.patch.object(plan.pack, "sweep", return_value=over), \
                    mock.patch.object(plan.pack, "cluster_checks", return_value=checks):
                packed = self.plan(t, change=head)
                self.assertIn(UNIT, packed["units"])
                self.assertEqual(packed["skipped"], [])
                skipped = self.plan(t, change=head, hosted=True)
            self.assertNotIn(UNIT, skipped["units"])
            self.assertNotIn(UNIT, [r["unit"] for r in skipped["parts"]])
            self.assertEqual([j for j in skipped["jobs"] if UNIT in j["units"].split()], [])
            # the unit under the cap is planned as before
            self.assertIn(CX_UNIT, skipped["units"])
            self.assertEqual(skipped["skipped"],
                             ["%s: not checked this week -- 400 minutes on a 16-core runner, over the "
                              "240-minute hosted cap; last passing build-cluster check of record "
                              "farm/20261107t222300z-b2f735 (2026-11-07)." % UNIT])

    def test_a_skipped_unit_with_no_cluster_check_says_so_and_a_floor_says_at_least(self):
        """The sentence's two other shapes: a floor rather than a time, and a unit the build-cluster register has no
        passing check for, which is a different thing from an old one and is never written as one."""
        self.assertEqual(plan.hosted_skips([UNIT], {UNIT: (400, "cut")}, {}),
                         ["%s: not checked this week -- at least 400 minutes on a 16-core runner, over the "
                          "240-minute hosted cap; no build-cluster check found." % UNIT])

    def test_the_plan_names_each_planned_unit_whose_verdict_comes_from_the_build_cluster(self):
        """plan.json's `cluster`: each unit of `units` that pack.cluster_units names among the units whose proof
        library it builds (a proof or a list of top lemmas), with its reason, and no unit the plan does not plan.
        The plan still deals such a unit a job; what reads `cluster` decides where its verdict comes from.  A hosted
        plan, which leaves a unit over the cap out of `units`, leaves it out of `cluster` too."""
        said = {UNIT: "its hosted check took 400 minutes in run 1 (finished), over the 240 a hosted job may take",
                "not/planned": "no finished hosted reading; its longest build-cluster check, "
                               "cluster/20261107t222300z-b2f735, took 20000 s at 30 CPUs, 37500 s at 16, over 14400"}
        with self.repo_copy() as (t, head):
            with mock.patch.object(plan.pack, "cluster_units", return_value=said):
                p = self.plan(t, change=head)
            self.assertEqual(p["cluster"], {UNIT: said[UNIT]})
            self.assertIn(UNIT, p["units"])
            self.assertEqual(len([j for j in p["jobs"] if UNIT in j["units"].split()]), 1)
            with mock.patch.object(plan.pack, "sweep", return_value={UNIT: (400, "finished")}), \
                    mock.patch.object(plan.pack, "cluster_units", return_value=said):
                hosted = self.plan(t, change=head, hosted=True)
            self.assertNotIn(UNIT, hosted["units"])
            self.assertEqual(hosted["cluster"], {})

    def test_a_change_is_checked_on_what_it_changes(self):
        with self.repo_copy() as (t, base):
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "Theorem x : True. Proof. exact I. Qed.\n")
            t.write("tools/oft/check.py", "check, changed\n")
            head = commit(t)
            p = self.plan(t, change=head, base=base, kind="maintainer")
            self.assertEqual(self.checked(p), [(UNIT, "build")])
            row = next(r for r in p["parts"] if r["check"])
            self.assertEqual(row["why"], "changed: proofs")
            self.assertEqual(p["units"], [UNIT])
            # a job's whole shape: the fields the workflows read (pr.yml, release-check.yml and weekly.yml read index,
            # check_units, proof_units, projects, counterexamples, findings and cpus; pr.yml lemma_units too), the job's
            # units, its checkers (here release.yaml's checker, the one image of its check_units' builds), and no key,
            # which the parts carry.  The Proof.v above has no proof.yaml, so facts sees no proof and proof_units is
            # empty.
            checker = t.yaml("release.yaml")["images"]["checker"]
            self.assertEqual(p["jobs"], [{"index": 0, "units": UNIT, "check_units": UNIT, "proof_units": "",
                                          "lemma_units": "", "projects": "zlib", "counterexamples": "", "findings": "",
                                          "cpus": 0, "checkers": [{"image": checker, "units": UNIT}]}])

    def test_a_change_that_adds_a_shadowing_dune_file_fails_its_own_plan(self):
        """A change that is not a release is checked on the base's tests/, but its own dune files reach main."""
        for kind in ("maintainer", "contributor"):
            with self.subTest(kind=kind), self.repo_copy() as (t, base):
                t.write("tests/x/dune", "(env (_ (flags (:standard -type-in-type))))\n")
                head = commit(t)
                with self.assertRaisesRegex(keys.NoKey, "^tests/x/dune: a hand-written dune file with a env stanza"):
                    self.plan(t, change=head, base=base, kind=kind)

    def test_a_comment_only_statement_change_plans_nothing(self):
        with self.repo_copy() as (t, base):
            rel = "projects/%s/Statements.v" % UNIT
            text = t.read(rel)
            t.write(rel, text + "\n\n(* a note *)\n")
            head = commit(t)
            self.assertEqual(self.checked(self.plan(t, change=head, base=base, kind="release")), [])
            t.write(rel, text + "Definition key_probe := 0.\n")
            head = commit(t)
            self.assertEqual(self.checked(self.plan(t, change=head, base=base, kind="release")),
                             [(UNIT, "build"), (UNIT, "findings")])

    def test_a_change_that_is_not_a_release_is_checked_on_the_bases_statements(self):
        with self.repo_copy() as (t, base):
            t.write("projects/zlib/project.yaml", t.read("projects/zlib/project.yaml") + "# x\n")
            head = commit(t)
            self.assertEqual(self.checked(self.plan(t, change=head, base=base, kind="contributor")), [])
            self.assertEqual({u for u, _ in self.checked(self.plan(t, change=head, base=base, kind="release"))},
                             {u for u, _ in keys.wanted(facts.load(t.root)) if u.startswith("zlib/")})

    def test_a_recorded_pass_is_not_checked_again(self):
        """A part with a pass record at its key in the store that `oft plan --store` names is not checked again, and
        its why names the record.  The record is in test_plan_store's stand-in of the Cloud Storage API."""
        # test_plan_store imports this module's repository helpers, so it is imported here and not at the top
        from oft.tests import test_plan_store as store
        with self.repo_copy() as (t, base), store.StandIn() as s:
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "Theorem x : True. Proof. exact I. Qed.\n")
            head = commit(t)
            row = next(r for r in self.plan(t, change=head, base=base)["parts"] if r["check"])
            name = plan.record_name(UNIT, "build", row["key"])
            s.objects[name] = store.record_of(row, head)
            done = store.oft("--root", t.root, "plan", "--change", head, "--base", base, "--store", store.STORE,
                             env=s.env())
        self.assertEqual(done.returncode, 0, done.stderr)
        p = json.loads(done.stdout)
        self.assertEqual(self.checked(p), [])
        self.assertIn("recorded pass: " + name, [r["why"] for r in p["parts"] if r["unit"] == UNIT])

    def test_a_finding_on_a_harness_that_withholds_every_build_is_a_job_that_fetches_and_builds_nothing(self):
        """pr.yml runs a check job for it and required wants it to pass; check-units.sh fetches only its unpatched
        binaries."""
        with self.repo_copy() as (t, _first):
            withhold_checksum_fuzzer(t)
            p = self.plan(t, change=commit(t))
            self.assertNotIn((UNIT, "build"), self.checked(p))
            job = next(j for j in p["jobs"] if UNIT in j["units"].split())
            self.assertEqual((job["check_units"], job["projects"], job["counterexamples"], job["findings"]),
                             ("", "", "", UNIT))

    def test_with_no_base_every_part_without_a_recorded_pass_is_checked(self):
        with self.repo_copy() as (t, head):
            p = self.plan(t, change=head)
            self.assertTrue(p["all"])
            self.assertEqual(self.checked(p), keys.wanted(facts.load(t.root)))
            self.assertEqual({r["why"] for r in p["parts"]}, {"no recorded pass"})

    def test_a_change_that_enrols_a_harness_plans_it_against_a_base_that_has_it_not(self):
        """The base has no key for a unit the change brings, and keys() refuses a unit at neither of its commits
        (OSSV-457), so the plan asks the base only for the units the base has.  Without that, every pull request
        that enrols a fuzz target would end in NoKey."""
        for kind in ("release", "maintainer", "contributor"):
            with self.subTest(kind=kind), self.repo_copy() as (t, base):
                new = "zlib/enrolled_fuzzer"
                shutil.copytree(t.path("projects/zlib/api-driver"), t.path("projects/%s" % new))
                head = commit(t)
                p = self.plan(t, change=head, base=base, kind=kind)
                row = next(r for r in p["parts"] if r["unit"] == new)
                self.assertEqual((row["check"], row["why"]), (True, "the base has not this unit"))
                self.assertRegex(row["key"], "^[0-9a-f]{64}$")
                # the units the base has keep a base key to be compared with: for a maintainer or contributor
                # change, whose facts are the base's, nothing of zlib/checksum_fuzzer moved; for a release, the new
                # harness.yaml is in its project's id
                self.assertEqual(next(r for r in p["parts"] if r["unit"] == UNIT and r["part"] == "build")["why"],
                                 "changed: project" if kind == "release" else "unchanged from the base")

    def test_a_harness_whose_every_statement_is_withdrawn_has_no_build_to_check(self):
        """Its builds are published, but its Statements.v defines no statement, so no check job builds it."""
        with self.repo_copy() as (t, _first):
            withdraw_every_statement(t, "checksum_fuzzer")
            p = self.plan(t, change=commit(t))
            self.assertNotIn((UNIT, "build"), keys.wanted(facts.load(t.root)))
            self.assertNotIn(UNIT, p["check_units"])
            self.assertIn(("zlib/api-driver", "build"), self.checked(p))

    def test_a_harness_with_published_builds_and_no_statement_to_check_is_an_error_of_the_facts(self):
        """wanted leaves a harness with no statement Statements.v carries out of every check, so the facts may not
        reach that state by mistake: an empty or missing statements map, or every statement withheld while a build is
        published.  Withdrawing every one, each with its reason, is the one way there, and it is no error."""
        rel = "projects/zlib/checksum_fuzzer/harness.yaml"

        def errors(t):
            tree_ = facts.load(t.root)
            rules.check(tree_)
            return [e for e in tree_.errors if e.startswith(rel)]

        def withhold(y):
            for st in y["statements"].values():
                for k in ("basis", "reason", "witness", "withheld", "gap"):
                    st.pop(k, None)
                st.update(status="withheld", withheld="not-yet-published")

        for name, change, want in (("empty", lambda y: y.update(statements={}), "expected a non-empty mapping"),
                                   ("missing", lambda y: y.pop("statements"), "missing key 'statements'"),
                                   ("withheld", withhold, "publishes a build, but every statement is withheld")):
            with self.subTest(statements=name), tree() as t:
                y = t.yaml(rel)
                change(y)
                t.put_yaml(rel, y)
                self.assertTrue(any(want in e for e in errors(t)), errors(t))
        with tree() as t:
            withdraw_every_statement(t, "checksum_fuzzer")
            self.assertEqual(errors(t), [])

    def test_the_plan_lists_a_whole_program_with_no_statement_as_a_build_part(self):
        """A whole program may hold no statement (OSSV-980, R3), and it is a build part all the same, so that pr.yml's
        check jobs and the unit driver compile its images and its Symbols.v; one with a statement is too.  A fuzz target
        with no statement to check stays an error of the facts (the test above)."""
        for variant in ("bare", "full"):
            with self.subTest(variant=variant), tree() as t:
                program_tree(t, variant)
                head = repo(t)
                self.assertIn((PROGRAM_UNIT, "build"), keys.wanted(facts.load(t.root)))
                p = self.plan(t, change=head)
                self.assertIn((PROGRAM_UNIT, "build"), self.checked(p))
                self.assertIn(PROGRAM_UNIT, p["units"])
                job = next(j for j in p["jobs"] if PROGRAM_UNIT in j["units"].split())
                self.assertIn(PROGRAM_UNIT, job["check_units"].split())
                self.assertNotIn(PROGRAM_UNIT, job["proof_units"].split())

    def test_a_job_lists_its_whole_programs_with_a_list_of_top_lemmas(self):
        """lemma_units (OSSV-980, R4): the whole programs of a job's check_units whose proof library lists its top
        lemmas, which check-units.sh checks on their lemmas too: the toy with its list, with or without a statement
        (lemmas, full), and not the toy with none (bare) or a fuzz target."""
        for variant, listed in (("bare", False), ("lemmas", True), ("full", True)):
            with self.subTest(variant=variant), tree() as t:
                program_tree(t, variant)
                head = repo(t)
                p = self.plan(t, change=head)
                job = next(j for j in p["jobs"] if PROGRAM_UNIT in j["units"].split())
                self.assertEqual(job["lemma_units"].split(), [PROGRAM_UNIT] if listed else [])
                self.assertTrue(all(u == PROGRAM_UNIT for j in p["jobs"] for u in j["lemma_units"].split()))

    def test_a_lemma_library_is_packed_and_sized_as_a_proof_library(self):
        """A list without a statement proof still builds a proof library: it gets the library's CPU limit and
        packing weight. A unit with both is dealt once, and the other proved units keep their full-width job."""
        table = {PROGRAM_UNIT: (10, 8, 8), UNIT: (9, 8, 16), CX_UNIT: (8, 8, 16)}
        for variant, with_proof in (("lemmas", False), ("full", False), ("full", True)):
            with self.subTest(variant=variant, proof=with_proof), tree() as t:
                program_tree(t, variant)
                tree_ = facts.load(t.root)
                for unit in (UNIT, CX_UNIT) + ((PROGRAM_UNIT,) if with_proof else ()):
                    st = next(s for s in tree_.statements() if s.id.startswith(unit + "/"))
                    folder = layout.proof_dir(*st.id.split("/"), layout.of_tree(t.root))
                    t.put_yaml(folder + "/proof.yaml", {
                        "schema": "oss-fuzz-theorems/proof/1", "proves": st.id, "fingerprint": st.fingerprint})
                    t.write(folder + "/Proof.v", "Theorem holds : True. Proof. exact I. Qed.\n")
                head = repo(t)
                sweep = {UNIT: (9, "finished"), CX_UNIT: (8, "finished"), PROGRAM_UNIT: (10, "finished")}
                with mock.patch.object(plan.pack, "load", return_value=table), \
                        mock.patch.object(plan.pack, "sweep", return_value=sweep):
                    p = self.plan(t, change=head, units=set(table), max_jobs=2)
                    self.assertEqual(len(p["jobs"]), 2)
                    job = next(j for j in p["jobs"] if PROGRAM_UNIT in j["units"].split())
                    self.assertEqual((job["units"], job["cpus"]), (PROGRAM_UNIT, 8))
                    self.assertEqual(job["proof_units"], PROGRAM_UNIT if with_proof else "")
                    self.assertEqual(job["lemma_units"], PROGRAM_UNIT)
                    other = next(j for j in p["jobs"] if j is not job)
                    self.assertEqual(other["units"].split(), sorted((UNIT, CX_UNIT)))
                    self.assertEqual((other["proof_units"].split(), other["lemma_units"], other["cpus"]),
                                     (sorted((UNIT, CX_UNIT)), "", 0))
                    self.assertEqual(sorted(u for j in p["jobs"] for u in j["units"].split()), sorted(table))

    def test_a_lemma_library_with_a_long_cluster_reading_is_routed_to_the_cluster(self):
        run = "cluster/20261213t000000z-000001"
        readings = {u: [(15000, run, 16)] for u in (PROGRAM_UNIT, UNIT)}
        for variant, listed in (("bare", False), ("lemmas", True)):
            with self.subTest(variant=variant), tree() as t:
                program_tree(t, variant)
                head = repo(t)
                with mock.patch.object(plan.pack, "sweep", return_value={}), \
                        mock.patch.object(plan.pack, "sweep_runs", return_value={}), \
                        mock.patch.object(plan.pack, "cluster_times", return_value=readings):
                    p = self.plan(t, change=head, units={PROGRAM_UNIT, UNIT})
                self.assertEqual(set(p["cluster"]), {PROGRAM_UNIT} if listed else set())

    def test_a_plan_on_the_plan_job_s_sparse_checkout_lists_the_same_lemma_units(self):
        """pr.yml's and release-check.yml's plan jobs check the tree out without its proof libraries (their sparse
        lists, read here), and a whole program's list of top lemmas is in its library: the plan asks the change's
        commit, not the checkout, whether the library lists its top lemmas, in either layout.  So on each of those
        checkouts the toy with its list (lemmas) is in its job's lemma_units, as on a whole one, and the toy with none
        (bare) is not."""
        lists = {}
        for workflow in ("pr.yml", "release-check.yml"):
            path = os.path.join(REPO, ".github", "workflows", workflow)
            if not os.path.exists(path):
                self.skipTest("no .github/workflows/%s beside tools/oft" % workflow)
            lists[workflow] = next(s["with"]["sparse-checkout"].split()
                                   for s in yamlio.load_file(path)["jobs"]["plan"]["steps"]
                                   if "sparse-checkout" in (s.get("with") or {}))
        for variant, listed in (("bare", []), ("lemmas", [PROGRAM_UNIT])):
            with tree() as t:
                program_tree(t, variant)
                repo(t)
                for lay in layout.LAYOUTS:
                    if lay == layout.NEW:
                        port_layout(t)
                    lib = helpers.program_lib(t)
                    self.assertEqual(layout.of_tree(t.root), lay)
                    for workflow, patterns in lists.items():
                        with self.subTest(variant=variant, layout=lay, workflow=workflow):
                            git(t, "sparse-checkout", "set", "--no-cone", *patterns)
                            self.assertFalse(os.path.exists(t.path(lib)), "the checkout leaves the library out")
                            p = self.plan(t)
                            job = next(j for j in p["jobs"] if PROGRAM_UNIT in j["units"].split())
                            self.assertEqual(job["lemma_units"].split(), listed)
                    git(t, "sparse-checkout", "disable")
                    self.assertEqual(os.path.exists(t.path(lib)), variant == "lemmas")

    def test_each_job_lists_its_units_with_a_proof(self):
        """check-units.sh checks proof_units with their proofs and the other check_units on their statements."""
        with self.repo_copy() as (t, _first):
            st = next(x for x in facts.load(t.root).statements() if x.id == UNIT + "/plain_halts")
            t.put_yaml("proofs/%s/plain_halts/proof.yaml" % UNIT, {
                "schema": "oss-fuzz-theorems/proof/1", "proves": st.id, "fingerprint": st.fingerprint})
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "Theorem plain_halts_holds : True. Qed.\n")
            p = self.plan(t, change=commit(t), max_jobs=1)
            self.assertEqual(len(p["jobs"]), 1)
            self.assertIn("zlib/api-driver", p["jobs"][0]["check_units"].split())
            self.assertEqual(p["jobs"][0]["proof_units"], UNIT)
            self.assertEqual(p["jobs"][0]["cpus"], pack.job_cpus(p["jobs"][0]["proof_units"].split(), pack.load()))

    def test_a_job_holding_paintcmap_gets_the_8_cpus_the_table_gives_it(self):
        """leptonica/paintcmap_fuzzer ran out of memory at 16 CPUs (proof-times.tsv gives it 8): a plan job holding
        it carries cpus 8, which check-units.sh gives the checker container, and it is dealt a job of its own among
        the proved units.  The fixture has no leptonica, so its proved zlib unit stands in, with the tracked row."""
        lep = "leptonica/paintcmap_fuzzer"
        real = pack.load()
        self.assertEqual(real[lep][2], 8)
        self.assertEqual(pack.job_cpus([lep, "zlib/api-driver"], real), 8)
        with self.repo_copy() as (t, _first):
            st = next(x for x in facts.load(t.root).statements() if x.id == UNIT + "/plain_halts")
            t.put_yaml("proofs/%s/plain_halts/proof.yaml" % UNIT, {
                "schema": "oss-fuzz-theorems/proof/1", "proves": st.id, "fingerprint": st.fingerprint})
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "Theorem plain_halts_holds : True. Qed.\n")
            head = commit(t)
            table = dict(real)
            table[UNIT] = table.pop(lep)
            with mock.patch.object(plan.pack, "load", return_value=table):
                for max_jobs in (1, 20):
                    with self.subTest(max_jobs=max_jobs):
                        p = self.plan(t, change=head, max_jobs=max_jobs)
                        job = next(j for j in p["jobs"] if UNIT in j["units"].split())
                        self.assertEqual(job["cpus"], 8)
                        if max_jobs > 1:
                            self.assertEqual(job["proof_units"], UNIT)
                            self.assertEqual({j["cpus"] for j in p["jobs"] if j is not job}, {0})

    def test_a_limited_unit_without_a_proof_leaves_its_job_at_every_cpu(self):
        """A unit the table limits but whose proofs the job does not check (its statements, counterexamples or
        findings alone) never needs fewer CPUs: a job whose only proof is an unlimited unit gets 0, every CPU, though
        it also holds the limited one.  (A review found two such jobs in main's full plan, at 8 and 11.)"""
        lep = "leptonica/paintcmap_fuzzer"
        with self.repo_copy() as (t, _first):
            st = next(x for x in facts.load(t.root).statements() if x.id == UNIT + "/plain_halts")
            t.put_yaml("proofs/%s/plain_halts/proof.yaml" % UNIT, {
                "schema": "oss-fuzz-theorems/proof/1", "proves": st.id, "fingerprint": st.fingerprint})
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "Theorem plain_halts_holds : True. Qed.\n")
            head = commit(t)
            table = dict(pack.load())
            # zlib/api-driver, checked on its statements only, takes paintcmap's limit
            table["zlib/api-driver"] = table.pop(lep)
            with mock.patch.object(plan.pack, "load", return_value=table):
                p = self.plan(t, change=head, max_jobs=1)
            [job] = p["jobs"]
            self.assertIn("zlib/api-driver", job["check_units"].split())
            self.assertEqual(job["proof_units"], UNIT)
            self.assertEqual(job["cpus"], 0)

    def test_a_job_of_one_checker_image_names_it_with_its_check_units(self):
        """Each job's checkers: one {image, units} for each checker image of its check_units, the image being the
        `image` component that keys.keys gives each unit's build part.  With every unit at release.yaml's model, the
        one job of a plan of every unit names release.yaml's checker, with all of its check_units in their order."""
        with tree() as t:
            p = self.plan(t, change=repo(t), max_jobs=1)
            [job] = p["jobs"]
            self.assertEqual(job["check_units"].split(), [DFLT, SIB, OWN])
            self.assertEqual(job["checkers"],
                             [{"image": t.yaml("release.yaml")["images"]["checker"], "units": job["check_units"]}])

    def test_a_job_of_two_checker_images_names_each_sorted_by_image(self):
        """A harness that names its own model and checker (OSSV-775: helpers.name_harness_model on the shared
        fixture's pub/own) is built in its own checker.  The one job of a plan of every unit then has one entry for
        each image, sorted by image whatever order its units come in, and each entry lists its units in check_units'
        order.  Each entry's image is the `image` component of its units' build parts in the plan's parts, as keys.keys
        gives it."""
        early = B_CHECKER[:-64] + "0" * 64   # an image that sorts before the fixture's release.yaml checker
        for checker in (B_CHECKER, early):
            with self.subTest(checker=checker), tree() as t:
                release = t.yaml("release.yaml")["images"]["checker"]
                self.assertLess(early, release)
                self.assertLess(release, B_CHECKER)
                repo(t)
                name_harness_model(t, checker=checker)
                p = self.plan(t, change=commit(t), max_jobs=1)
                [job] = p["jobs"]
                self.assertEqual(job["check_units"].split(), [DFLT, SIB, OWN])
                self.assertEqual({r["unit"]: r["components"]["image"] for r in p["parts"] if r["part"] == "build"},
                                 {DFLT: release, SIB: release, OWN: checker})
                rest = {"image": release, "units": "%s %s" % (DFLT, SIB)}
                own = {"image": checker, "units": OWN}
                self.assertEqual(job["checkers"], [rest, own] if checker == B_CHECKER else [own, rest])

    def test_a_harness_at_its_own_checker_changes_no_job_but_its_checkers(self):
        """checkers is a field of each job and no dealing (OSSV-1011 R2: the units are dealt into at most 20 jobs as
        before): a harness that names its own checker leaves the plan's jobs as they were, each with the same units
        and the same other fields, and only the checkers of the job that holds it name its checker."""
        with tree() as t:
            release = t.yaml("release.yaml")["images"]["checker"]
            before = self.plan(t, change=repo(t))
            name_harness_model(t)
            after = self.plan(t, change=commit(t))
        self.assertEqual(len(after["jobs"]), 3)
        self.assertEqual([{k: v for k, v in j.items() if k != "checkers"} for j in after["jobs"]],
                         [{k: v for k, v in j.items() if k != "checkers"} for j in before["jobs"]])
        for b, a in zip(before["jobs"], after["jobs"]):
            with self.subTest(units=a["units"]):
                self.assertEqual(b["checkers"], [{"image": release, "units": a["check_units"]}])
                self.assertEqual(a["checkers"],
                                 [{"image": B_CHECKER if a["check_units"] == OWN else release,
                                   "units": a["check_units"]}])

    def test_a_job_with_no_build_unit_names_no_checker(self):
        """A job none of whose units has a build to check (here a finding on a harness that withholds every build)
        has checkers [], so no build is checked for it in any checker; every job with check_units names one."""
        with tree() as t:
            repo(t)
            withhold_checksum_fuzzer(t)
            p = self.plan(t, change=commit(t))
            job = next(j for j in p["jobs"] if UNIT in j["units"].split())
            self.assertEqual((job["check_units"], job["checkers"]), ("", []))
            self.assertEqual([j for j in p["jobs"] if bool(j["check_units"]) != bool(j["checkers"])], [])

    def test_the_jobs_of_a_plan_of_every_harness_stay_under_400000_characters(self):
        """weekly.yml's and release-check.yml's `plan` output is the plan's jobs as `jq -c .jobs` writes them, and
        GitHub allows 1 MB of outputs per job, counted in UTF-16.  checkers lists each job's check_units a second time,
        and still the jobs of a plan of every harness of this checkout (projects/*/*/harness.yaml), dealt by
        pack.shards into 20 jobs, are under 400,000 characters of JSON.  In that plan each harness has a build to
        check and a proof (the most a job lists), the harnesses with counterexamples or findings in this checkout have
        those parts too, and every second project is at a checker of its own, so that a job has two entries.
        plan.plan runs on the checkout's names with facts.load, keys.wanted and rows standing in, so no key of the
        real tree is computed.  The names are ASCII, so a character is one UTF-16 unit."""
        top = os.path.join(REPO, "projects")
        if not os.path.isdir(top):
            self.skipTest("no projects/ beside tools/oft")
        units = sorted("/".join(path.split(os.sep)[-3:-1])
                       for path in glob.glob(os.path.join(top, "*", "*", "harness.yaml")))
        # 2,219 on 2026-11-29: a few would hold nothing
        self.assertGreater(len(units), 2000)
        own = set(sorted({u.split("/")[0] for u in units})[1::2])
        others = [(u, part) for u in units for part in ("counterexamples", "findings")
                  if os.path.isdir(os.path.join(top, u, part))]
        wanted = sorted([(u, "build") for u in units] + others)
        rows = [({"unit": u, "part": part, "key": "0" * 64, "check": True, "why": "no recorded pass"},
                 {"image": (B_CHECKER if u.split("/")[0] in own else A_CHECKER) if part == "build" else "runner"},
                 None) for u, part in wanted]
        # each a fuzz target, as plan.lemma_units reads the tree's harnesses for its whole programs (OSSV-980)
        harness = lambda u: types.SimpleNamespace(name=u.split("/")[1], project=types.SimpleNamespace(
            name=u.split("/")[0]), whole_program=lambda: False)
        statements = [types.SimpleNamespace(harness=harness(u), proof=True) for u in units]
        tree_ = types.SimpleNamespace(statements=lambda: statements, harnesses=lambda: [s.harness for s in statements])
        buf = io.StringIO()
        with mock.patch.object(plan.facts, "load", return_value=tree_), \
                mock.patch.object(plan.keys, "wanted", return_value=wanted), \
                mock.patch.object(plan, "rows", return_value=rows), contextlib.redirect_stderr(io.StringIO()):
            plan.plan(REPO, out=buf)
        jobs = json.loads(buf.getvalue())["jobs"]
        self.assertEqual(len(jobs), 20)
        self.assertEqual(sorted(u for j in jobs for c in j["checkers"] for u in c["units"].split()), units)
        self.assertGreater(sum(len(j["checkers"]) == 2 for j in jobs), 0)
        size = len(json.dumps(jobs, separators=(",", ":")))
        self.assertLess(size, 400000)

    # proof-times.tsv's rows (minutes, peak GiB, CPUs) for plan_to_drop's units: pa/slow gets fewer CPUs than the most
    DROP_TABLE = {"pa/slow": (300, 60, 8), "pb/fast": (20, 8, 16)}

    def plan_to_drop(self):
        """A plan of made-up units as plan() writes one: a job of two proved units, the first of which DROP_TABLE
        gives fewer CPUs; a job of one proved unit; and a job that runs a counterexample and a finding alone."""
        units = [("pa/other", "build"), ("pa/slow", "build"), ("pb/fast", "build"), ("pc/cx", "counterexamples"),
                 ("pd/finding", "findings")]
        parts = [{"unit": u, "part": p, "key": "%064x" % n, "check": True, "why": "no recorded pass", "components": {}}
                 for n, (u, p) in enumerate(units)]
        jobs = [{"index": 0, "units": "pa/slow pb/fast", "check_units": "pa/slow pb/fast",
                 "proof_units": "pa/slow pb/fast", "projects": "pa pb", "counterexamples": "", "findings": "",
                 "cpus": 8},
                {"index": 1, "units": "pa/other", "check_units": "pa/other", "proof_units": "pa/other",
                 "projects": "pa", "counterexamples": "", "findings": "", "cpus": 0},
                {"index": 2, "units": "pc/cx pd/finding", "check_units": "", "proof_units": "", "projects": "pc",
                 "counterexamples": "pc/cx", "findings": "pd/finding", "cpus": 0}]
        return {"all": True, "units": [u for u, _p in units], "check_units": ["pa/other", "pa/slow", "pb/fast"],
                "parts": parts, "jobs": jobs, "skipped": [], "cluster": {"pa/slow": "a made-up reason"}}

    def test_drop_units_takes_the_units_out_of_each_job_and_deals_nothing_again(self):
        """plan.drop_units, for a run that takes some units' verdicts from elsewhere: a job that loses every unit
        goes, the jobs left are numbered from 0 again, a job that keeps a unit keeps every other field, its projects
        follow what it keeps (a finding needs none), and the parts and the plan's other fields stay as they were.  A
        unit the plan does not have changes nothing."""
        before = self.plan_to_drop()
        before["jobs"][0]["note"] = "a field drop_units does not know"
        with mock.patch.object(plan.pack, "load", return_value=self.DROP_TABLE):
            got = plan.drop_units(before, ["pa/slow", "pa/other", "pc/cx", "no/such"])
        self.assertEqual(got["jobs"], [
            {"index": 0, "units": "pb/fast", "check_units": "pb/fast", "proof_units": "pb/fast", "projects": "pb",
             "counterexamples": "", "findings": "", "cpus": 0, "note": "a field drop_units does not know"},
            {"index": 1, "units": "pd/finding", "check_units": "", "proof_units": "", "projects": "",
             "counterexamples": "", "findings": "pd/finding", "cpus": 0}])
        self.assertEqual((got["units"], got["check_units"]), (["pb/fast", "pd/finding"], ["pb/fast"]))
        rest = ("units", "check_units", "jobs")
        self.assertEqual({k: v for k, v in got.items() if k not in rest},
                         {k: v for k, v in self.plan_to_drop().items() if k not in rest})
        # the plan it was given is not changed
        self.assertEqual(before["jobs"][0]["units"], "pa/slow pb/fast")
        self.assertEqual(len(before["jobs"]), 3)

    def test_a_kept_job_s_projects_and_cpus_follow_the_units_it_keeps(self):
        with mock.patch.object(plan.pack, "load", return_value=self.DROP_TABLE):
            for gone, projects, cpus in ((["pa/slow"], "pb", 0), (["pb/fast"], "pa", 8), ([], "pa pb", 8)):
                with self.subTest(gone=gone):
                    job = plan.drop_units(self.plan_to_drop(), gone)["jobs"][0]
                    self.assertEqual((job["projects"], job["cpus"]), (projects, cpus))
                    self.assertEqual(job["cpus"], pack.job_cpus(job["proof_units"].split(), self.DROP_TABLE))

    def test_drop_units_takes_the_units_out_of_each_job_s_checkers(self):
        """drop_units takes the units out of each job's checkers too, since pr.yml's legs step makes one route job for
        each checker image there: an image left with no unit goes, one that keeps a unit keeps its image, and a job
        of a plan older than `checkers` gets none."""
        before = self.plan_to_drop()
        before["jobs"][0]["checkers"] = [{"image": "img-a", "units": "pa/slow"}, {"image": "img-b", "units": "pb/fast"}]
        before["jobs"][1]["checkers"] = [{"image": "img-a", "units": "pa/other"}]
        with mock.patch.object(plan.pack, "load", return_value=self.DROP_TABLE):
            got = plan.drop_units(before, ["pa/slow"])
        self.assertEqual([j.get("checkers") for j in got["jobs"]],
                         [[{"image": "img-b", "units": "pb/fast"}], [{"image": "img-a", "units": "pa/other"}], None])
        self.assertEqual(before["jobs"][0]["checkers"][0]["units"], "pa/slow")

    def test_drop_units_takes_the_units_out_of_each_job_s_lemma_units(self):
        """drop_units takes the units out of each job's lemma_units too (OSSV-980): a whole program dropped is not
        audited on its top lemmas by the job that no longer checks it, one kept stays, and a job of a plan older than
        lemma_units gets none."""
        before = self.plan_to_drop()
        before["jobs"][0]["lemma_units"] = "pa/slow pb/fast"
        before["jobs"][1]["lemma_units"] = "pa/other"
        with mock.patch.object(plan.pack, "load", return_value=self.DROP_TABLE):
            got = plan.drop_units(before, ["pa/slow"])
        self.assertEqual([j.get("lemma_units") for j in got["jobs"]], ["pb/fast", "pa/other", None])
        self.assertEqual(before["jobs"][0]["lemma_units"], "pa/slow pb/fast")

    def test_drop_units_sizes_the_union_of_kept_proofs_and_top_lemmas(self):
        before = self.plan_to_drop()
        before["jobs"][0].update(proof_units="pb/fast", lemma_units="pa/slow pb/fast")
        with mock.patch.object(plan.pack, "load", return_value=self.DROP_TABLE):
            for gone, proofs, lemmas, cpus in (([], "pb/fast", "pa/slow pb/fast", 8),
                                              (["pb/fast"], "", "pa/slow", 8),
                                              (["pa/slow"], "pb/fast", "pb/fast", 0)):
                with self.subTest(gone=gone):
                    job = plan.drop_units(before, gone)["jobs"][0]
                    self.assertEqual((job["proof_units"], job["lemma_units"], job["cpus"]), (proofs, lemmas, cpus))
                    self.assertEqual(job["units"].split(), [u for u in ("pa/slow", "pb/fast") if u not in gone])
        self.assertEqual(before["jobs"][0]["lemma_units"], "pa/slow pb/fast")

    def test_drop_units_gives_a_job_what_plan_gives_the_units_it_keeps(self):
        """Over what plan() writes for the fixture tree in one job: the job drop_units leaves is the one plan()
        writes for the same units, field by field, and so are the plan's units and check_units.  The units dropped
        are the proved one the table limits to 8 CPUs (as test_a_job_holding_paintcmap_gets_the_8_cpus_the_table_
        gives_it makes it) and the one with counterexamples, so the job's cpus move."""
        with self.repo_copy() as (t, _first):
            st = next(x for x in facts.load(t.root).statements() if x.id == UNIT + "/plain_halts")
            t.put_yaml("proofs/%s/plain_halts/proof.yaml" % UNIT, {
                "schema": "oss-fuzz-theorems/proof/1", "proves": st.id, "fingerprint": st.fingerprint})
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "Theorem plain_halts_holds : True. Qed.\n")
            head = commit(t)
            table = dict(pack.load())
            table[UNIT] = table.pop("leptonica/paintcmap_fuzzer")
            with mock.patch.object(plan.pack, "load", return_value=table):
                every = self.plan(t, change=head, max_jobs=1)
                kept = self.plan(t, change=head, units=set(every["units"]) - {UNIT, CX_UNIT}, max_jobs=1)
                got = plan.drop_units(every, {UNIT, CX_UNIT})
        self.assertLessEqual({UNIT, CX_UNIT}, set(every["units"]))
        self.assertEqual(every["jobs"][0]["cpus"], 8)
        self.assertEqual(got["jobs"], kept["jobs"])
        self.assertNotEqual(got["jobs"][0]["cpus"], 8)
        self.assertEqual((got["units"], got["check_units"]), (kept["units"], kept["check_units"]))
        self.assertEqual(got["parts"], every["parts"])

    def test_oft_plan_drop_writes_the_dropped_plan(self):
        """`oft plan-drop --plan FILE --units FILE`, as a workflow step runs it: the plan on standard output, with
        the units of a file of one unit per line taken out (a blank line, and the blanks around a name, are no
        unit)."""
        before = self.plan_to_drop()
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "plan.json"), "w", encoding="utf-8") as f:
                json.dump(before, f)
            with open(os.path.join(d, "units.txt"), "w", encoding="utf-8") as f:
                f.write("pa/slow\n\n  pc/cx \n")
            r = subprocess.run([sys.executable, "-B", "-m", "oft", "plan-drop", "--plan", os.path.join(d, "plan.json"),
                                "--units", os.path.join(d, "units.txt")], cwd=TOOLS, capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(json.loads(r.stdout), plan.drop_units(before, {"pa/slow", "pc/cx"}))
        self.assertEqual([j["units"] for j in json.loads(r.stdout)["jobs"]], ["pb/fast", "pa/other", "pd/finding"])

    def test_explain_marks_what_differs_from_the_base(self):
        with self.repo_copy() as (t, base):
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "Theorem x : True. Proof. exact I. Qed.\n")
            head = commit(t)
            buf = io.StringIO()
            self.assertEqual(plan.explain(t.root, UNIT, change=head, base=base, out=buf), 0)
            lines = buf.getvalue().splitlines()
            self.assertIn("%s build" % UNIT, [" ".join(l.split()[:2]) for l in lines if not l.startswith(" ")])
            self.assertEqual([l.split()[1] for l in lines if l.startswith("  *")], ["proofs"])

    def workflow(self, t, d, remote=True):
        """A bare remote of t's repository with a clone of it, as a workflow's plan job has them: (remote, clone).
        Without remote, for a step that pushes nothing, the clone's origin is t's repository itself, which holds the
        same history, and the bare clone is not made: (None, clone)."""
        clone = os.path.join(d, "head")
        origin = os.path.join(d, "remote.git") if remote else None
        if origin:
            subprocess.run(GIT + ["clone", "-q", "--bare", t.root, origin], env=GIT_ENV, check=True)
        subprocess.run(GIT + ["clone", "-q", origin or t.root, clone], env=GIT_ENV, check=True)
        os.mkdir(os.path.join(d, "bin"))
        with open(os.path.join(d, "bin", "python"), "w") as f:
            f.write('#!/bin/sh\nexec "%s" "$@"\n' % sys.executable)
        os.chmod(os.path.join(d, "bin", "python"), 0o755)
        return origin, clone

    def plan_trees(self, d, base):
        """d's head/ (workflow's clone) and base/ as pr.yml's keys job gives its plan step them: head/ in the sparse set
        of the plan job's checkout of head, which keys repeats, and base/ a worktree of head/'s repository at the commit
        base, as the base step adds one, with this tools/ in place of its own (tools_at), as in pr_job.  The base's
        preparation in the plan step reads both with git (pr_checkout.py plan), and adds the files it selects to head/'s
        sparse set."""
        steps = self.workflow_doc("pr.yml")["jobs"]["plan"]["steps"]
        given = next(s["with"] for s in steps if str(s.get("uses", "")).startswith("actions/checkout@")
                     and (s.get("with") or {}).get("path") == "head")
        head, work = os.path.join(d, "head"), os.path.join(d, "base")
        subprocess.run(GIT + ["-C", head, "worktree", "add", "-q", "--detach", work, base], env=GIT_ENV, check=True)
        cone = given.get("sparse-checkout-cone-mode", True) not in (False, "false")
        subprocess.run(GIT + ["-C", head, "sparse-checkout", "set", "--cone" if cone else "--no-cone",
                              *given["sparse-checkout"].split()], env=GIT_ENV, check=True)
        shutil.rmtree(os.path.join(work, "tools"))
        self.tools_at(os.path.join(work, "tools"))

    def run_step(self, d, workflow, cwd, **env):
        """The step with id plan of the workflow (pr.yml's keys job's, release-check.yml's plan job's; the text of the
        script it calls, helpers.with_scripts), run as GitHub runs it in cwd: (its plan.json, or None when it wrote
        none, its outputs); its output and job summary in self.said.  The event is a pull request's unless env names
        GITHUB_EVENT_NAME.  The test is skipped where the workflow is not, as in the runner image, whose build runs these
        tests with tools/oft alone (toolchain/runner.Dockerfile)."""
        job = "keys" if workflow == "pr.yml" else "plan"
        step = next(s for s in self.workflow_doc(workflow)["jobs"][job]["steps"] if s.get("id") == "plan")
        tmp = tempfile.mkdtemp(dir=d)
        with open(os.path.join(tmp, "plan.sh"), "w") as f:
            f.write(step["run"])
        env.setdefault("GITHUB_EVENT_NAME", "pull_request")
        # GITHUB_REPOSITORY is a stand-in, as in pr_job: the plan step plans no part for a push on
        # theorem-labs/oss-verify-proofs (test_workflow_verdicts.PublicPushTest), and a CI run of a push to main there
        # has that name and GITHUB_EVENT_NAME=push in its environment.  A caller's env still sets either.
        env = self.child_env(PATH=os.path.join(d, "bin") + os.pathsep + os.environ["PATH"], RUNNER_TEMP=tmp,
                             GITHUB_OUTPUT=os.path.join(tmp, "output"),
                             GITHUB_STEP_SUMMARY=os.path.join(tmp, "summary"),
                             **{"GITHUB_REPOSITORY": "example/repository", **env})
        r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", os.path.join(tmp, "plan.sh")],
                           cwd=cwd, env=env, capture_output=True, text=True)
        self.said = r.stdout + r.stderr
        self.assertEqual(r.returncode, 0, self.said)
        if os.path.exists(os.path.join(tmp, "summary")):
            with open(os.path.join(tmp, "summary")) as f:
                self.said += f.read()
        plan_json = os.path.join(tmp, "plan.json")
        with open(os.path.join(tmp, "output")) as o:
            output = o.read()
        if not os.path.exists(plan_json):
            return None, output
        with open(plan_json) as f:
            return json.load(f), output

    def record(self, t, remote, back, entries):
        """Push a check-results commit holding a pass of each (unit, part, key) of entries, then check out back."""
        git(t, "checkout", "-q", "--orphan", keys.STORE_BRANCH)
        git(t, "rm", "-rq", "--cached", ".")
        for unit, part, key in entries:
            t.write(keys.record_path(unit, part, key), "{}\n")
            git(t, "add", keys.record_path(unit, part, key))
        git(t, "commit", "-q", "-m", "record")
        git(t, "push", "-q", "-f", remote, "%s:refs/heads/%s" % (keys.STORE_BRANCH, keys.STORE_BRANCH))
        git(t, "checkout", "-q", "-f", back)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_pr_plan_step_checks_a_changed_proof_whatever_check_results_holds(self):
        """pr.yml's plan step over a remote with the base and the change, base/ a worktree of the base with this
        tools/ (plan_trees).  Nothing protects a branch check-results yet, so a pass pushed there must not skip the
        proof."""
        with self.repo_copy() as (t, base), tempfile.TemporaryDirectory() as d:
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "Theorem x : True. Proof. exact I. Qed.\n")
            head = commit(t)
            remote, _clone = self.workflow(t, d)
            self.plan_trees(d, base)
            got, output = self.run_step(d, "pr.yml", d, KIND="maintainer", BASE=base, ROUTED="true")
            self.assertEqual((got["units"], "units=1\n" in output), ([UNIT], True), output)
            key = next(r["key"] for r in got["parts"] if r["check"])
            self.record(t, remote, head, [(UNIT, "build", key)])
            got, output = self.run_step(d, "pr.yml", d, KIND="maintainer", BASE=base, ROUTED="true")
            self.assertEqual((got["units"], "units=1\n" in output), ([UNIT], True), output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_run_step_lets_a_caller_set_the_repository(self):
        """run_step's stand-in repository name gives way to one a caller passes, so a caller can still run the plan
        step as a push on the public repository, where it plans no part."""
        with self.repo_copy() as (t, base), tempfile.TemporaryDirectory() as d:
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "Theorem x : True. Proof. exact I. Qed.\n")
            commit(t)
            self.workflow(t, d)
            self.plan_trees(d, base)
            got, output = self.run_step(d, "pr.yml", d, KIND="maintainer", BASE=base, ROUTED="true",
                                        GITHUB_REPOSITORY="theorem-labs/oss-verify-proofs", GITHUB_EVENT_NAME="push")
            self.assertEqual((got["units"], "units=0\n" in output), ([], True), output)
            got, output = self.run_step(d, "pr.yml", d, KIND="maintainer", BASE=base, ROUTED="true")
            self.assertEqual((got["units"], "units=1\n" in output), ([UNIT], True), output)

    def pr_job(self, t, d, event, event_base, job="plan", reach_event=None, prefetch=False, kill_fetch=False,
               then=(), base_edit=None, lint_changed_only=False, **base_env):
        """The plan, lint or lint_records job's base step on a depth-1 clone of t. For plan, run the keys job's plan
        step and plan's reach step with this tools/ (the fixture has stand-ins). reach_event overrides reach's event.
        For lint, prefetch runs the existing starter first, with its env read from plan outputs; lint_changed_only
        selects its full-head four-CPU arm. kill_fetch kills the shell before its result; then names success readers.
        base_edit changes the base step for a negative control. Return (exit, log, outputs, plan.json or changed paths).
        A failed base step returns no outputs or paths."""
        workflow = self.workflow_doc("pr.yml")
        steps = {s.get("id"): s for s in workflow["jobs"][job]["steps"]}
        if job == "plan":
            # the keys job's plan step runs oft plan; the plan job's own stops at its answer tools (PLAN_TOOLS_ONLY)
            steps["plan"] = next(s for s in workflow["jobs"]["keys"]["steps"] if s.get("id") == "plan")
        # the head: a clone one commit deep whose origin is t's own repository, which holds t's history as a bare clone
        # of it would, one clone fewer a case
        subprocess.run(GIT + ["clone", "-q", "--depth=1", "file://" + t.root, os.path.join(d, "head")], env=GIT_ENV,
                       check=True)
        os.mkdir(os.path.join(d, "bin"))
        with open(os.path.join(d, "bin", "python"), "w") as f:
            f.write('#!/bin/sh\nexec "%s" "$@"\n' % sys.executable)
        os.chmod(os.path.join(d, "bin", "python"), 0o755)
        # the one call of gh a push or a merge queue group makes: the base step's reads of the trees API for the
        # unread-tables legs, which the reach step collects; here every fuzz target's .v files are 10 MB; any other call
        # fails, so no test of the plan job reaches GitHub
        with open(os.path.join(d, "bin", "gh"), "w") as f:
            f.write('#!/bin/sh\ncase "$1 $2" in "api repos/example/repository/git/trees/"*) echo 10000000 ;;'
                    ' *) echo "gh: no network in this test" >&2; exit 1 ;; esac\n')
        os.chmod(os.path.join(d, "bin", "gh"), 0o755)
        tmp = os.path.join(d, "runner-temp")
        os.mkdir(tmp)
        out = os.path.join(tmp, "output")
        # FAST_FILTER as the reach step's env gives this event, or reach_event.
        reach = next(s for s in workflow["jobs"]["plan"]["steps"] if s.get("id") == "reach")
        fast = gh_text(gh_value(reach["env"]["FAST_FILTER"],
                                {"github": {"event_name": reach_event or event, "repository": "example/repository"}}))
        # GITHUB_REPOSITORY is a stand-in: the plan step plans no part for a push on theorem-labs/oss-verify-proofs
        # (test_workflow_verdicts.PublicPushTest), and a CI run there has that name in its environment
        env = self.child_env(PATH=os.path.join(d, "bin") + os.pathsep + os.environ["PATH"], RUNNER_TEMP=tmp,
                             GITHUB_OUTPUT=out, GITHUB_STEP_SUMMARY=os.path.join(tmp, "summary"), GITHUB_WORKSPACE=d,
                             GITHUB_EVENT_NAME=event, EVENT_BASE=event_base, KIND="release", FAST_FILTER=fast,
                             GITHUB_REPOSITORY="example/repository")
        if prefetch:
            served = os.path.join(d, "served")
            os.makedirs(os.path.join(served, "example"))
            os.symlink(t.root, os.path.join(served, "example", "repository"))
            env.update(GITHUB_SERVER_URL="file://" + served, GIT_CONFIG_GLOBAL=os.path.join(tmp, "gitconfig"))
            steps["prefetch"] = next(s for s in workflow["jobs"][job]["steps"] if s.get("name") == LINT_PREFETCH)
            if kill_fetch:
                with open(os.path.join(d, "bin", "git"), "w") as f:
                    f.write('#!/bin/bash\nfor arg; do\n  if [ "$arg" = fetch ]; then kill -KILL "$PPID"; exit 1; fi\n'
                            'done\nexec %s "$@"\n' % shlex.quote(shutil.which("git")))
                os.chmod(os.path.join(d, "bin", "git"), 0o755)

        def run(step, **more):
            with open(os.path.join(tmp, step + ".sh"), "w") as f:
                text = steps[step]["run"]
                if step == "base" and base_edit:
                    old, new = base_edit
                    self.assertIn(old, text)
                    text = text.replace(old, new)
                f.write(text)
            return subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", os.path.join(tmp, step + ".sh")],
                                  cwd=d, env=dict(env, **more), capture_output=True, text=True)

        def outputs():
            with open(out) as f:
                return dict(line.rstrip("\n").split("=", 1) for line in f if "=" in line)

        said = ""
        if prefetch:
            scope = {"needs": {"plan": {"outputs": {"base": base_env["PLAN_BASE"],
                                                   "routed": base_env["PLAN_ROUTED"],
                                                   "lint_changed_only": "true" if lint_changed_only else "false"}}},
                     "github": {"token": LINT_TOKEN}}
            given = {k: gh_text(gh_value(v, scope)) for k, v in steps["prefetch"]["env"].items()}
            r = run("prefetch", **given)
            said += r.stdout + r.stderr
            self.assertEqual(r.returncode, 0, said)
        r = run("base", **base_env)
        said += r.stdout + r.stderr
        if r.returncode != 0:
            return r.returncode, said, {}, None
        got = outputs()
        if job in ("lint", "lint_records"):
            for index, name in enumerate(then):
                key = "then-%d" % index
                steps[key] = next(s for s in workflow["jobs"][job]["steps"] if s.get("name") == name)
                r = run(key, BASE=got["base"])
                said += r.stdout + r.stderr
                if r.returncode:
                    return r.returncode, said, got, None
            with open(os.path.join(tmp, "changed.txt")) as f:
                return 0, said, got, f.read().splitlines()
        shutil.rmtree(os.path.join(d, "base", "tools"))
        self.tools_at(os.path.join(d, "base", "tools"))
        for step in ("plan", "reach"):
            r = run(step, BASE=got["base"], ROUTED=got["routed"],
                    GITHUB_EVENT_NAME=(reach_event or event) if step == "reach" else event)
            said += r.stdout + r.stderr
            self.assertEqual(r.returncode, 0, said)
        with open(os.path.join(tmp, "plan.json")) as f:
            return 0, said, outputs(), json.load(f)

    def pr_plan_job(self, t, d, event, event_base):
        return self.pr_job(t, d, event, event_base, "plan")

    def every_unit(self, t):
        return sorted({unit for unit, _part in keys.wanted(facts.load(t.root))})

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_a_push_of_changelog_md_alone_plans_nothing_and_starts_every_slow_job(self):
        """A push to main is routed by its own diff from main before the push: CHANGELOG.md is read by no check, so
        the run plans no harness.  A push that no merge queue run checked starts every slow job whole (the reach
        step's fast filter; Dispatch issue OSSV-737, R6): the tools' tests, the whole_tree_lint job and the controls
        run."""
        with self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
            t.write("CHANGELOG.md", "## 2026.11.0\n\nnothing\n")
            commit(t)
            rc, output, got, plan_json = self.pr_plan_job(t, d, "push", base)
            self.assertEqual(rc, 0, output)
            self.assertEqual((plan_json["units"], plan_json["jobs"]), ([], []), output)
            self.assertEqual({k: got.get(k) for k in ("base", "routed", "units", "repository_lint", "tests", "controls")},
                             {"base": base, "routed": "true", "units": "0", "repository_lint": "true",
                              "tests": "true", "controls": "true"}, output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_a_merge_queue_group_that_changes_one_unit_plans_that_unit(self):
        """A merge queue group is routed by its diff from the queue's base: one changed proof plans its own unit's
        build. Other slow jobs run whole; the controls skip the proof-only change."""
        with self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
            t.write("proofs/%s/plain_halts/Proof.v" % CX_UNIT, "(* another stand-in *)\n")
            commit(t)
            rc, output, got, plan_json = self.pr_plan_job(t, d, "merge_group", base)
            self.assertEqual(rc, 0, output)
            self.assertEqual(plan_json["units"], [CX_UNIT], output)
            self.assertEqual([(r["unit"], r["part"]) for r in plan_json["parts"] if r["check"]], [(CX_UNIT, "build")])
            self.assertEqual({k: got.get(k) for k in ("routed", "units", "repository_lint", "tests", "controls")},
                             {"routed": "true", "units": "1", "repository_lint": "true", "tests": "true",
                              "controls": "false"}, output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_a_merge_group_checks_controls_inputs_against_its_entry_ahead_not_main(self):
        """M is main; A changes a controls input; B changes only CHANGELOG.md after A. A runs controls, B against A
        skips them, and B against M runs them. The base step's EVENT_BASE supplies the entry ahead, not main's tip."""
        with self.released_copy() as (t, main):
            t.write("theories/Controls.v", "(* a changed controls input *)\n")
            ahead = commit(t)
            with tempfile.TemporaryDirectory() as d:
                rc, output, got, _ = self.pr_plan_job(t, d, "merge_group", main)
                self.assertEqual((rc, got.get("base"), got.get("controls")), (0, main, "true"), output)
            t.write("CHANGELOG.md", "## Only this entry's release note\n")
            head = commit(t)
            self.assertEqual(len({main, ahead, head}), 3)
            for base, want in ((ahead, "false"), (main, "true")):
                with self.subTest(base=base), tempfile.TemporaryDirectory() as d:
                    rc, output, got, _ = self.pr_plan_job(t, d, "merge_group", base)
                    self.assertEqual((rc, got.get("base"), got.get("routed"), got.get("controls")),
                                     (0, base, "true", want), output)

    # (fuzz targets with a .v file, baselines, legs) of test_unread_legs_pack_the_fuzz_targets_a_change_touches's cases.
    # In the pod the first six take 4 s each, and the last two 8 s and 7 s, since the change writes 130 files, and
    # 2,100: the last two are a test of their own, so that neither test takes 30 s.
    UNREAD_LEGS = ((0, 0, 1), (1, 0, 1), (2, 0, 1), (6, 0, 1), (7, 0, 2), (0, 9, 1), (130, 0, 22), (0, 2100, 1))

    def unread_legs_case(self, cases):
        """The reach step's unread_legs and unread_units for a merge queue group whose change writes, beside
        CHANGELOG.md, a .v file under proofs/ of each of with_v fuzz targets and as many baselines as baselines, for
        each (with_v, baselines, legs) of cases: legs legs, which list each of those fuzz targets once."""
        for with_v, baselines, legs in cases:
            with self.subTest(with_v=with_v, baselines=baselines), self.released_copy() as (t, base), \
                    tempfile.TemporaryDirectory() as d:
                t.write("CHANGELOG.md", "## 2026.11.0\n\nnothing\n")
                for i in range(with_v):
                    t.write("projects/legs/h%04d/proofs/lib/A.v" % i, "Definition a : nat := 0.\n")
                for i in range(baselines):
                    t.write("dev/stream/data/unread-tables/legs__b%04d.tsv" % i, "# a baseline\n")
                commit(t)
                rc, output, got, _plan_json = self.pr_plan_job(t, d, "merge_group", base)
                self.assertEqual(rc, 0, output)
                self.assertEqual(json.loads(got.get("unread_legs", "null")), list(range(legs)), output)
                units = json.loads(got["unread_units"])
                self.assertEqual((len(units), sorted(u for leg in units for u in leg)),
                                 (legs, ["legs/h%04d" % i for i in range(with_v)]), output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_unread_legs_pack_the_fuzz_targets_a_change_touches(self):
        """The reach step's unread_legs and unread_units, the matrix of the unread_tables job and each leg's list: the
        fuzz targets with a .v file under proofs/ that the change touches (under projects/<p>/<h>/ or as a baseline
        dev/stream/data/unread-tables/<p>__<h>.tsv), packed by the bytes of their .v files (here 10 MB each, 25 s of
        estimated work, so 6 to a leg of 150 s), and one leg when it touches none; a fuzz target with no .v file,
        which the ratchet passes at once, is in no leg.  The two widest changes are
        test_unread_legs_pack_the_fuzz_targets_of_a_wide_change's (UNREAD_LEGS)."""
        self.unread_legs_case(self.UNREAD_LEGS[:6])

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_unread_legs_pack_the_fuzz_targets_of_a_wide_change(self):
        """The two widest changes of test_unread_legs_pack_the_fuzz_targets_a_change_touches (UNREAD_LEGS): 2,100
        baselines of fuzz targets with no .v file, as a change that rewrote every baseline would touch, ask for one
        leg and not 2,100, and 130 fuzz targets with a .v file ask for 22 legs and not 130."""
        self.unread_legs_case(self.UNREAD_LEGS[6:])

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_a_push_with_no_base_to_compare_with_plans_every_part(self):
        """A push that made the branch (before: all zeros) has no base to diff against, and a push whose base cannot
        be fetched (a force push that dropped it) has none to read: each is a change of every path, judged by its own
        tools, and runs in full: every part planned, the tools' tests and the whole_tree_lint job, and the controls."""
        for name, before in (("made the branch", "0" * 40), ("a base the remote does not have", "1" * 40)):
            with self.subTest(case=name), self.released_copy() as (t, _base), tempfile.TemporaryDirectory() as d:
                t.write("CHANGELOG.md", "## 2026.11.0\n\nnothing\n")
                head = commit(t)
                rc, output, got, plan_json = self.pr_plan_job(t, d, "push", before)
                self.assertEqual(rc, 0, output)
                self.assertEqual(plan_json["units"], self.every_unit(t), output)
                self.assertEqual(sorted((r["unit"], r["part"]) for r in plan_json["parts"] if r["check"]),
                                 sorted(keys.wanted(facts.load(t.root))), output)
                self.assertEqual({k: got.get(k) for k in ("base", "routed", "repository_lint", "tests", "controls")},
                                 {"base": head, "routed": "false", "repository_lint": "true", "tests": "true",
                                  "controls": "true"}, output)
                self.assertIn("every part is planned", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_a_merge_queue_group_whose_base_cannot_be_fetched_fails(self):
        """A merge queue group is judged by its base's tools: without that base it fails rather than judge the group
        by the tools the group brings."""
        with self.released_copy() as (t, _base), tempfile.TemporaryDirectory() as d:
            t.write("CHANGELOG.md", "## 2026.11.0\n\nnothing\n")
            commit(t)
            rc, output, _got, plan_json = self.pr_plan_job(t, d, "merge_group", "1" * 40)
            self.assertNotEqual(rc, 0, output)
            self.assertIsNone(plan_json)
            self.assertIn("cannot be fetched", output)

    # A tree that holds the files of pr.yml's cluster suites table, and a tool under dev/stream/ that none of them reads.
    CLUSTER_TREE = {"dev/stream/bin/test_ossv_job_cluster.py": "# its tests\n",
                    "dev/stream/bin/test_ossv_job_cluster_logs.py": "# its tests\n",
                    "dev/stream/bin/test_ossv_n6.py": "# its tests\n",
                    "dev/stream/bin/test_ossv_lean_build.py": "# its tests\n",
                    "dev/stream/bin/ossv-say": "# a tool no cluster suite runs\n"}
    CLUSTER_WORKFLOW = ("# the workflow\njobs:\n  cluster_tests:\n    runs-on: ubuntu-24.04\n"
                        "  stream_tools:\n    runs-on: ubuntu-24.04\n")

    def cluster_legs(self):
        """{file: legs} of pr.yml's own cluster suites table, the one the reach step reads."""
        path = os.path.join(REPO, ".github", "workflows", "pr.yml")
        if not os.path.exists(path):
            self.skipTest("no .github/workflows/pr.yml beside tools/oft")
        with open(path, encoding="utf-8") as stream:
            text = stream.read()
        table = re.search(r"\n *# cluster suites\n(.*?)\n *# end of cluster suites\n", text, re.S)
        self.assertIsNotNone(table, "no cluster suites table in pr.yml")
        rows = re.findall(r"^ +'(test_[a-z0-9_]+\.py) ([0-9]+) [^']+'$", table.group(1), re.M)
        self.assertTrue(rows, table.group(1))
        return {file: int(legs) for file, legs in rows}

    def cluster_answer(self, event, change, tree_files=None, reach_event=None):
        """The reach step's answers for a push or merge queue group that writes `change` (path: text, or None to remove
        the path) over a released tree holding CLUSTER_TREE (or `tree_files`), with the reach step's FAST_FILTER for
        reach_event when given (pr_job): cluster_tests, the legs as {file: count} (each file's legs checked to be
        indices 0 to count - 1 of that count), stream_tools, and the output.  The text of the stream-changed.txt the
        step wrote for the stream_check job, or None when it wrote none, is in self.stream_changed.
        The call removes its runner's temporary directory before it returns."""
        files = self.CLUSTER_TREE if tree_files is None else tree_files
        with self.released_copy(files) as (t, base), tempfile.TemporaryDirectory() as d:
            for rel, text in change.items():
                if text is None:
                    os.remove(t.path(rel))
                else:
                    t.write(rel, text)
            commit(t)
            rc, output, got, _plan_json = self.pr_job(t, d, event, base, reach_event=reach_event)
            self.assertEqual(rc, 0, output)
            stream_changed = os.path.join(d, "runner-temp", "stream-changed", "stream-changed.txt")
            self.stream_changed = None
            if os.path.exists(stream_changed):
                with open(stream_changed) as f:
                    self.stream_changed = f.read()
            legs = {}
            for leg in json.loads(got["cluster_legs"]):
                legs.setdefault(leg["file"], []).append((leg["index"], leg["count"]))
            for file, got_legs in legs.items():
                self.assertEqual(got_legs, [(i, len(got_legs)) for i in range(len(got_legs))], output)
            self.assertEqual(got["cluster_tests"], "true" if legs else "false", output)
            return got["cluster_tests"], {file: len(v) for file, v in legs.items()}, got.get("stream_tools"), output

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_every_cluster_leg_runs_in_a_push_and_a_merge_queue_group_whatever_the_change(self):
        """A push that no merge queue run checked and a merge queue group start every slow job whole (the reach
        step's fast filter; Dispatch issue OSSV-737, R6): every leg of each file of pr.yml's cluster suites table,
        whatever the change, one that no suite reads among them, and the stream tools' jobs with them.  A step that
        still routed the legs by the files each suite reads runs none for dev/stream/bin/ossv-say or CHANGELOG.md, and
        all but the Lean build's file for dev/stream's copy of the fork pin, which the build-cluster runner's and the N6
        driver's tests read as data (tools/oft/tests/test_fork_pin.py holds it equal to the record of the fork build):
        it fails here."""
        legs = self.cluster_legs()
        for event in ("push", "merge_group"):
            for rel in ("dev/stream/bin/test_ossv_n6.py", "dev/stream/bin/ossv-say", "CHANGELOG.md",
                        "dev/stream/bin/testdata/fork-pin-images.yaml"):
                with self.subTest(event=event, path=rel):
                    cluster, got, stream, output = self.cluster_answer(event, {rel: "# changed\n"})
                    self.assertEqual((cluster, got, stream), ("true", legs, "true"), output)
                    for file, count in legs.items():
                        self.assertIn("the tests of bin/%s run in %d leg(s)" % (file, count), output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_on_a_pull_request_each_cluster_suite_runs_for_a_file_its_row_reads_and_only_then(self):
        """On a pull request of this repository (the reach step's FAST_FILTER true; Dispatch issue OSSV-1029, R3) each
        file of the cluster suites table runs its legs for a change to a path of its row: its own test file;
        dev/stream/conftest.py, which every row names; tools/oft/layout.py, which the N6 driver's row takes with the
        rest of tools/oft but its tests; dev/stream's copy of the fork pin, which the build-cluster runner's and the N6
        driver's tests read as data, their two rows; and a change to the cluster_tests job of pr.yml, which runs every
        row.  The node-log file (test_ossv_job_cluster_logs.py) loads the build-cluster runner's tests by path, so its
        row names that file and each file the walk reaches from it: it runs with that row for the runner's tests and
        for the fork pin.
        A file of dev/stream/bin/ that no row names, a change to another job of pr.yml and a README run no leg.
        A step that kept the fast filter of OSSV-737 runs no leg for any of them, and one that ran every leg whole runs
        them for README.md: each fails here."""
        legs = self.cluster_legs()
        tree = dict(self.CLUSTER_TREE, **{".github/workflows/pr.yml": self.CLUSTER_WORKFLOW})
        job, other = (self.CLUSTER_WORKFLOW.replace("runs-on: ubuntu-24.04\n  stream_tools", "runs-on: ubuntu-latest\n"
                                                    "  stream_tools"),
                      self.CLUSTER_WORKFLOW.replace("  stream_tools:\n    runs-on: ubuntu-24.04",
                                                    "  stream_tools:\n    runs-on: ubuntu-latest"))
        self.assertNotIn(self.CLUSTER_WORKFLOW, (job, other))
        for name, change, want in (
                ("the build-cluster runner's tests", {"dev/stream/bin/test_ossv_job_cluster.py": "# changed\n"},
                 ["test_ossv_job_cluster.py", "test_ossv_job_cluster_logs.py"]),
                ("the N6 driver's tests", {"dev/stream/bin/test_ossv_n6.py": "# changed\n"}, ["test_ossv_n6.py"]),
                ("the Lean build's tests", {"dev/stream/bin/test_ossv_lean_build.py": "# changed\n"},
                 ["test_ossv_lean_build.py"]),
                ("dev/stream/conftest.py", {"dev/stream/conftest.py": "# changed\n"}, sorted(legs)),
                ("a file of tools/oft", {"tools/oft/layout.py": "# changed\n"}, ["test_ossv_n6.py"]),
                ("dev/stream's copy of the fork pin", {"dev/stream/bin/testdata/fork-pin-images.yaml": "# changed\n"},
                 ["test_ossv_job_cluster.py", "test_ossv_job_cluster_logs.py", "test_ossv_n6.py"]),
                ("the cluster_tests job", {".github/workflows/pr.yml": job}, sorted(legs)),
                ("another job of pr.yml", {".github/workflows/pr.yml": other}, []),
                ("a tool no row names", {"dev/stream/bin/ossv-say": "# changed\n"}, []),
                ("README.md", {"README.md": "# changed\n"}, [])):
            with self.subTest(case=name):
                cluster, got, _stream, output = self.cluster_answer("push", change, tree_files=tree,
                                                                    reach_event="pull_request")
                self.assertEqual((cluster, got), ("true" if want else "false", {f: legs[f] for f in want}), output)

    # Run in a fresh interpreter: the modules `import oft.check` loads, one line, and then every file under tools/oft/
    # that is not Python source and that the import opens (builtins.open and io.open, which pathlib uses), the other.
    IMPORT_READS = r"""
import builtins, io, os, sys
seen, real = set(), io.open
def spy(file, *a, **k):
    if isinstance(file, (str, bytes, os.PathLike)):
        seen.add(os.path.abspath(os.fsdecode(file)))
    return real(file, *a, **k)
builtins.open = io.open = spy
import oft.check
here = os.path.abspath("oft")
print(" ".join(sorted(m for m in sys.modules if m == "oft" or m.startswith("oft."))))
print(" ".join(sorted(os.path.relpath(p, here) for p in seen if p.startswith(here + os.sep) and not p.endswith(".py"))))
"""

    def test_the_controls_rule_names_each_module_oft_check_imports(self):
        """The controls' path rule on a pull request of this repository (the reach step's `checker`): each module
        `import oft.check` loads, each file under tools/oft/ it reads, and requirements.txt, and no other file of
        tools/oft, so a change to the checker's code runs the controls and a change to the lint alone does not."""
        path = os.path.join(REPO, ".github", "workflows", "pr.yml")
        if not os.path.exists(path):
            self.skipTest("no .github/workflows/pr.yml beside tools/oft")
        with open(path, encoding="utf-8") as f:
            text = f.read()
        modules = re.search(r"\n *checker='\^tools/oft/\(([a-z_|]+)\)\\\.py\$'\n", text)
        data = re.search(r"\n *checker\+='\|\^tools/oft/\(([a-z_./\\|]+)\)\$'\n", text)
        self.assertIsNotNone(modules, "no checker= line in pr.yml")
        self.assertIsNotNone(data, "no checker+= line in pr.yml")
        imported, read = subprocess.run(
            [sys.executable, "-c", self.IMPORT_READS], cwd=TOOLS, env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"),
            capture_output=True, text=True, check=True).stdout.split("\n")[:2]
        self.assertEqual(sorted(modules.group(1).split("|")),
                         sorted("__init__" if m == "oft" else m[len("oft."):] for m in imported.split()))
        self.assertIn("phrasebook.yaml", read.split())
        self.assertEqual(sorted(data.group(1).split("|")),
                         sorted([re.escape(f) for f in read.split()] + [r"requirements\.txt"]))

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_a_cluster_suite_whose_file_the_tree_does_not_hold_runs_nothing(self):
        """A tree with one file of the table runs that file's legs alone, and a tree with no dev/stream/ (the public
        repository's) runs no leg and no stream tools' job, in a push as in a merge queue group."""
        legs = self.cluster_legs()
        only_cluster = {"dev/stream/bin/test_ossv_job_cluster.py": "# its tests\n"}
        for event in ("push", "merge_group"):
            with self.subTest(event=event, tree="the build-cluster runner's tests alone"):
                cluster, got, stream, output = self.cluster_answer(event, {"CHANGELOG.md": "# changed\n"},
                                                                   tree_files=only_cluster)
                self.assertEqual((cluster, got, stream),
                                 ("true", {"test_ossv_job_cluster.py": legs["test_ossv_job_cluster.py"]}, "true"),
                                 output)
                self.assertIn("the head tree holds no dev/stream/bin/test_ossv_n6.py: its tests do not run", output)
            with self.subTest(event=event, tree="no dev/stream/"):
                cluster, got, stream, output = self.cluster_answer(event, {"CHANGELOG.md": "# changed\n"},
                                                                   tree_files={})
                self.assertEqual((cluster, got, stream), ("false", {}, "false"), output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_a_released_tree_runs_no_cluster_leg_for_a_change_to_a_file_of_tools_oft(self):
        """A release carries no dev/stream/ (release_tree.INTERNAL), and the reach step's legs loop runs no row
        whose file the tree has not got, so a released tree answers cluster_legs=[] and cluster_tests=false for a change
        to a file of tools/oft -- although a push starts every slow job whole (the fast filter), and a file of
        tools/oft such as lint.py is kept by the release.  A row that reached a tree with no dev/stream/ would ask
        the public plan for the legs of a suite whose file is not there."""
        self.assertIn("dev/stream/", release_tree.INTERNAL)
        rel = "tools/oft/lint.py"
        released = {path: text for path, text in dict(self.CLUSTER_TREE, **{rel: "# the lint\n"}).items()
                    if not any(path.startswith(cut) for cut in release_tree.INTERNAL)}
        self.assertEqual([path for path in released if path.startswith("dev/stream/")], [], released)
        self.assertIn(rel, released)
        cluster, legs, _stream, output = self.cluster_answer("push", {rel: "# changed\n"}, tree_files=released)
        self.assertEqual((cluster, legs), ("false", {}), output)
        # and no row was judged at all: the step says of each suite whether it runs only where its file is in the
        # tree, so a released tree writes none of those lines
        self.assertNotIn("the tests of bin/", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_a_run_that_starts_every_slow_job_hands_stream_tools_the_rows_under_dev_stream_alone(self):
        """In a push and a merge queue group the reach step answers stream_tools=true for any change of a tree that
        holds dev/stream/, and writes stream-changed.txt, which that job downloads with `if-no-files-found: error`.
        The file holds the rows under dev/stream/ alone: for tools/publish/withheld.yaml alone it holds none, so the
        grep that finds no such row exits 1 under `set -euo pipefail`, and that must not end the step.  With a path
        under dev/stream/ beside it, the list holds that path's row and no other.  A tree with no dev/stream/ writes
        no list."""
        held = {"tools/publish/withheld.yaml": "# changed\n"}
        for event in ("push", "merge_group"):
            with self.subTest(event=event, change="a file of tools/publish/ alone"):
                _cluster, _legs, stream, output = self.cluster_answer(event, held)
                self.assertEqual((stream, self.stream_changed), ("true", ""), output)
            with self.subTest(event=event, change="with a path under dev/stream/"):
                _cluster, _legs, stream, output = self.cluster_answer(
                    event, dict(held, **{"dev/stream/bin/ossv-say": "# changed\n"}))
                self.assertEqual((stream, self.stream_changed), ("true", "dev/stream/bin/ossv-say\n"), output)
            with self.subTest(event=event, change="a tree with no dev/stream/"):
                _cluster, _legs, stream, output = self.cluster_answer(event, held, tree_files={})
                self.assertEqual((stream, self.stream_changed), ("false", None), output)

    # A file of the model gateway's formal model, and a stand-in of dev/gateway-model/ci/inputs.ere, the rows that the
    # route script of gateway-model-group.yml's route step routes the model's jobs by for a file outside
    # dev/gateway-model/: a comment, an empty line (which must match no path) and two rows.  No row is for
    # dev/gateway-model/: the script routes a change there by a test of its own.  The step runs the group's base's
    # script, which reads the base's rows, only where the head tree holds dev/gateway-model/ (a head tree that holds no
    # dev/gateway-model/ gets false from the step).
    GATEWAY_TREE = {"dev/gateway-model/README.md": "# the model\n",
                    "dev/gateway-model/ci/inputs.ere": ("# the rows\n\n^toolchain/allowed-axioms\\.txt$\n"
                                                        "^\\.github/workflows/gateway-model\\.yml$\n")}
    GATEWAY_JOB = "  gateway_model:\n    uses: ./.github/workflows/gateway-model-group.yml\n"
    GATEWAY_PR_YML_SAID = ("gateway_model: pr.yml's job gateway_model, required's need of it or the workflows that "
                           "pr.yml or the released pr.yml calls changed, or the base's pr.yml cannot be read, or the "
                           "base's or the head's pr.yml does not parse or has a marked block that does not close: the "
                           "gateway_model jobs build the model and run its checks")
    # The route script's own test of a change under dev/gateway-model/, and a control's edit that takes it out
    GATEWAY_DIRECTORY_TEST = ("elif dir_hit=$(LC_ALL=C grep -m 1 -E '^\"?dev/gateway-model/' \"$changed\"); then",
                              "elif false; then")
    GATEWAY_ROUTE = "dev/gateway-model/ci/route.sh"
    # The route step's copy of the base's script, and a control's edit that copies the head's instead
    GATEWAY_BASE_COPY = ('git cat-file blob "$BASE:$ROUTE" > "$RUNNER_TEMP/gw-route.sh"',
                         'cp "$ROUTE" "$RUNNER_TEMP/gw-route.sh"')
    # The pins that the route job installs from the group's base, and their text in each base here
    GATEWAY_PINS = ("tools/oft/requirements.txt", "# the base's pins\n")
    # The step base's one fetch of the base's blobs, as its run text writes it
    GATEWAY_BATCH = "git -c fetch.negotiationAlgorithm=noop fetch"

    def gateway_edit(self, old, new):
        """A `script` of gateway_answer: this repository's route script with its one `old` text replaced by `new` (a
        control's edit)."""
        def edit(text):
            self.assertEqual(text.count(old), 1, old)
            return text.replace(old, new)
        return edit

    def gateway_answer(self, change, tree_files=None, event="merge_group", repin=None, script=lambda text: text,
                       step_edits=(), lost=None, base_sha=None):
        """gateway-model-group.yml's route job as GitHub runs it in a merge queue group (or under `event`'s name) whose
        head writes `change` (path: text, or None to delete the path) and, with `repin`, moves release.yaml's
        images.<repin> to another digest, over a released tree, the group's base, that holds GATEWAY_TREE (or
        `tree_files`), the pins of GATEWAY_PINS and, as its pr.yml, CLUSTER_WORKFLOW, or the texts that `tree_files`
        gives those two paths (None: the released tree holds no such file).  A base that holds a file under
        dev/gateway-model/ also holds a route script (GATEWAY_ROUTE): the text `script` gives of this repository's, or
        none when `script` is None.  `step_edits` are a control's (old, new) edits, each of the one step whose run holds
        old, once.  `lost` is a path of the base whose blob the group's remote has lost, so that git cannot fetch it.
        `base_sha` is the merge group's base_sha where it is not the base's (a commit the remote does not hold).
        The job's steps that have a run run in order, each when its `if:` holds, with the env of the workflow, the job
        and the step, read over the event and the steps before it; the clone and this Python stand in for the steps
        that use actions/checkout and actions/setup-python.  They run in a clone one commit deep of the head, as
        actions/checkout makes it, whose remote serves a fetch without blobs, as GitHub's does, and each blob git then
        asks for.  `python -m pip` installs nothing here: it records the text of the file of its -r, as the step gives
        it, in self.gateway_pip.  (the job's answer, or None when a step failed, its exit then in self.gateway_rc; the
        steps' output)."""
        path = os.path.join(REPO, ".github", "workflows", "gateway-model-group.yml")
        route = os.path.join(REPO, self.GATEWAY_ROUTE)
        if not (os.path.exists(path) and os.path.exists(route)):
            self.skipTest("no .github/workflows/gateway-model-group.yml and %s beside tools/oft" % self.GATEWAY_ROUTE)
        workflow = yamlio.load_file(path)
        job = workflow["jobs"]["route"]
        # the stall guard's start reaches GitHub's API and holds no rule of the route; test_git_guard holds it
        steps = [s for s in job["steps"] if "run" in s and s != START]
        for old, new in step_edits:
            edited = [s for s in steps if old in s["run"]]
            self.assertEqual([s["run"].count(old) for s in edited], [1], old)
            edited[0]["run"] = edited[0]["run"].replace(old, new)
        with open(route, encoding="utf-8") as f:
            script_text = f.read()
        files = dict({".github/workflows/pr.yml": self.CLUSTER_WORKFLOW, self.GATEWAY_PINS[0]: self.GATEWAY_PINS[1]},
                     **(self.GATEWAY_TREE if tree_files is None else tree_files))
        if script is not None and any(rel.startswith("dev/gateway-model/") for rel in files):
            files[self.GATEWAY_ROUTE] = script(script_text)
        # a blob the remote has lost is a loose object of t's repository, which released_copy without pack leaves
        with self.released_copy(files, pack=lost is None) as (t, base), tempfile.TemporaryDirectory() as d:
            for rel, body in change.items():
                if body is None:
                    os.remove(t.path(rel))
                else:
                    t.write(rel, body)
            if repin:
                release = t.yaml("release.yaml")
                release["images"][repin] = release["images"][repin].split("@")[0] + "@sha256:" + "4" * 64
                t.put_yaml("release.yaml", release)
            commit(t)
            # the group's remote is t's own repository, which serves the head and the base as a bare clone of it would,
            # one clone fewer a case
            remote, head = t.root, os.path.join(d, "head")
            subprocess.run(GIT + ["-C", remote, "config", "uploadpack.allowFilter", "true"], env=GIT_ENV, check=True)
            if lost is not None:
                oid = subprocess.run(GIT + ["-C", remote, "rev-parse", "%s:%s" % (base, lost)], env=GIT_ENV, check=True,
                                     capture_output=True, text=True).stdout.strip()
                os.remove(os.path.join(remote, ".git", "objects", oid[:2], oid[2:]))
            subprocess.run(GIT + ["clone", "-q", "--depth=1", "file://" + remote, head], env=GIT_ENV, check=True)
            os.mkdir(os.path.join(d, "bin"))
            pip = os.path.join(d, "pip")
            with open(os.path.join(d, "bin", "python"), "w") as f:
                f.write('#!/bin/sh\n'
                        'if [ "$1" = -m ] && [ "$2" = pip ]; then\n'
                        '  while [ "$#" -gt 1 ] && [ "$1" != -r ]; do shift; done\n'
                        '  [ "$1" = -r ] && cat "$2" >> "%s" && printf "\\0" >> "%s"\n'
                        '  exit\n'
                        'fi\n'
                        'exec "%s" "$@"\n' % (pip, pip, sys.executable))
            os.chmod(os.path.join(d, "bin", "python"), 0o755)
            tmp = os.path.join(d, "runner-temp")
            os.mkdir(tmp)
            github = {"event_name": event}
            if event == "merge_group":
                github["event"] = {"merge_group": {"base_sha": base if base_sha is None else base_sha}}
            ran, output, self.gateway_rc = {}, "", 0
            for n, step in enumerate(steps):
                scope = {"github": github, "steps": ran}
                # every step before it passed, so its `if:` alone decides, as GitHub reads one without a status function
                condition = str(step.get("if", "true")).strip()
                if condition.startswith("${{") and condition.endswith("}}"):
                    condition = condition[3:-2]
                if not gh_truthy(gh_value("${{ %s }}" % condition, scope)):
                    continue
                env = dict(GIT_ENV, PATH=os.path.join(d, "bin") + os.pathsep + os.environ["PATH"], RUNNER_TEMP=tmp,
                           GITHUB_OUTPUT=os.path.join(tmp, "output-%d" % n))
                # the env of the workflow, then the job's, then the step's own, as GitHub merges them
                given = {**(workflow.get("env") or {}), **(job.get("env") or {}), **(step.get("env") or {})}
                for k, v in given.items():
                    value = gh_value(v, scope)
                    env[k] = "" if value is None else str(value)
                run = os.path.join(tmp, "step-%d.sh" % n)
                with open(run, "w") as f:
                    f.write(step["run"])
                # GitHub's shell for a run that names none
                r = subprocess.run(["bash", "-e", run], cwd=head, env=env, capture_output=True, text=True)
                output += r.stdout + r.stderr
                if r.returncode != 0:
                    self.gateway_rc = r.returncode
                    break
                if "id" in step:
                    outputs = {}
                    if os.path.exists(env["GITHUB_OUTPUT"]):
                        with open(env["GITHUB_OUTPUT"], encoding="utf-8") as f:
                            outputs = dict(line.split("=", 1) for line in f.read().splitlines())
                    ran[step["id"]] = {"outputs": outputs}
            self.gateway_pip = []
            if os.path.exists(pip):
                with open(pip, encoding="utf-8") as f:
                    self.gateway_pip = f.read().split("\0")[:-1]
            if self.gateway_rc != 0:
                return None, output
            got = gh_value(job["outputs"]["run"], {"github": github, "steps": ran})
            self.assertIn(got, ("true", "false"), output)
            return got, output

    def test_the_gateway_model_jobs_run_in_a_merge_queue_group_that_touches_what_they_read_and_only_there(self):
        """The model gateway's formal model's build and checks are heavy tests, so gateway-model-group.yml's
        route step runs them in a merge queue group alone, and in a group that touches a file of dev/gateway-model/
        (by the route script's own test: no row of the stand-in is for that directory) or a file that a row of
        inputs.ere matches: a group that touches neither (nor release.yaml or pr.yml, which other tests take) does not
        run them, nor does the step under another event's name (on a pull request the label check-model runs
        gateway-model.yml), nor a group whose head tree holds no dev/gateway-model/.  A group that also changes pr.yml
        outside its gateway_model job still runs them for the model's file, or for the file of a row."""
        got, output = self.gateway_answer({"dev/gateway-model/x": "x\n"})
        self.assertEqual(got, "true", output)
        self.assertIn("gateway_model: dev/gateway-model/x changed: the gateway_model jobs build the model and run its "
                      "checks", output)
        got, output = self.gateway_answer({"toolchain/allowed-axioms.txt": "x\n"})
        self.assertEqual(got, "true", output)
        got, output = self.gateway_answer({"docs/unrelated.md": "x\n"})
        self.assertEqual(got, "false", output)
        self.assertIn("the gateway_model jobs do not run", output)
        got, output = self.gateway_answer({"dev/gateway-model/x": "x\n"}, event="pull_request")
        self.assertEqual(got, "false", output)
        self.assertIn("gateway_model: this pull_request run is no merge queue group", output)
        got, output = self.gateway_answer({"toolchain/allowed-axioms.txt": "x\n"}, tree_files={})
        self.assertEqual(got, "false", output)
        workflow = self.CLUSTER_WORKFLOW + self.GATEWAY_JOB
        other = workflow.replace("  stream_tools:\n    runs-on: ubuntu-24.04\n",
                                 "  stream_tools:\n    runs-on: ubuntu-22.04\n")
        self.assertNotEqual(workflow, other)
        for rel in ("dev/gateway-model/x", "toolchain/allowed-axioms.txt"):
            with self.subTest(also="pr.yml", path=rel):
                got, output = self.gateway_answer(
                    {rel: "x\n", ".github/workflows/pr.yml": other},
                    tree_files=dict(self.GATEWAY_TREE, **{".github/workflows/pr.yml": workflow}))
                self.assertEqual(got, "true", output)
                self.assertIn(f"gateway_model: {rel} changed", output)

    def test_a_change_to_the_gateway_model_inputs_alone_runs_the_gateway_model_jobs(self):
        """The route script routes a change under dev/gateway-model/ by a test of its own, whatever the rows of
        dev/gateway-model/ci/inputs.ere say, so the rows cannot keep a change to their own file from running the jobs:
        a merge queue group that changes only that file runs them, with the file as this repository holds it (no row
        for that directory), and with rows that match no path, before the change or after it.  With this repository's
        rows, a group that changes only gateway-model-group.yml, which holds the route step, runs them too.  Its
        control takes the script's own test out, and the group that leaves rows matching no path then does not run
        them: the test finds it."""
        path = os.path.join(REPO, "dev", "gateway-model", "ci", "inputs.ere")
        if not os.path.exists(path):
            self.skipTest("no dev/gateway-model/ci/inputs.ere beside tools/oft")
        with open(path, encoding="utf-8") as f:
            rows = f.read()
        inputs = "dev/gateway-model/ci/inputs.ere"
        nothing = "# a row that matches no path\n^no/such/path$\n"
        cases = (("as this repository holds it", rows, rows + "# changed\n"),
                 ("rows that match no path after the change", rows, nothing),
                 ("rows that match no path before the change", nothing, nothing + "# changed\n"))
        for name, before, after in cases:
            with self.subTest(case=name):
                got, output = self.gateway_answer({inputs: after},
                                                  tree_files=dict(self.GATEWAY_TREE, **{inputs: before}))
                self.assertEqual(got, "true", output)
                self.assertIn("gateway_model: dev/gateway-model/ci/inputs.ere changed: the gateway_model jobs build the "
                              "model and run its checks", output)
        group = ".github/workflows/gateway-model-group.yml"
        with self.subTest(case="the route step's own workflow, by this repository's rows"):
            got, output = self.gateway_answer({group: "# changed\n"},
                                              tree_files=dict(self.GATEWAY_TREE, **{inputs: rows}))
            self.assertEqual(got, "true", output)
            self.assertIn(f"gateway_model: {group} changed", output)
        with self.subTest(case="control: the step without its own test"):
            got, output = self.gateway_answer({inputs: nothing},
                                              tree_files=dict(self.GATEWAY_TREE, **{inputs: rows}),
                                              script=self.gateway_edit(*self.GATEWAY_DIRECTORY_TEST))
            self.assertEqual(got, "false", output)

    def test_the_route_step_fails_where_a_row_of_the_gateway_model_inputs_does_not_compile(self):
        """A row of dev/gateway-model/ci/inputs.ere that grep cannot compile (`(`) leaves the route step no route: grep
        exits 2, and the step fails, exit 1, naming the file, for a change no row would match too, rather than read
        grep's failure as no match.  Its control reads grep's exits 1 and 2 alike, `|| true` in place of
        `|| [ $? = 1 ]`, and then answers false for that change: the test finds it."""
        inputs = "dev/gateway-model/ci/inputs.ere"
        files = dict(self.GATEWAY_TREE, **{inputs: "# the rows\n^toolchain/allowed-axioms\\.txt$\n(\n"})
        got, output = self.gateway_answer({"docs/unrelated.md": "x\n"}, tree_files=files)
        self.assertIsNone(got, output)
        self.assertEqual(self.gateway_rc, 1, output)
        self.assertIn("::error::grep cannot read the rows of dev/gateway-model/ci/inputs.ere: the gateway_model jobs "
                      "cannot be routed", output)
        with self.subTest(case="control: grep's exit 2 read as no match"):
            got, output = self.gateway_answer(
                {"docs/unrelated.md": "x\n"}, tree_files=files,
                script=self.gateway_edit('-f "$RUNNER_TEMP/gw-inputs" "$changed" || [ $? = 1 ])',
                                         '-f "$RUNNER_TEMP/gw-inputs" "$changed" || true)'))
            self.assertEqual(got, "false", output)

    def test_a_change_to_pr_yml_runs_the_gateway_model_jobs_only_when_it_changes_them(self):
        """pr.yml's gateway_model job, parsed (its call of gateway-model-group.yml, a change to which a row of
        dev/gateway-model/ci/inputs.ere routes), whether required needs that job, and the workflows of this repository
        that the jobs of pr.yml and of the released pr.yml call (`uses: ./.github/workflows/...`; the released pr.yml is
        pr.yml without its marked blocks, as release_tree.strip_internal_blocks reads them, and tests/cut.py holds its
        calls to the files the release carries), at the head against the base's: a change to any of them runs the jobs
        in a merge queue group, a job the base did not have is a change, and so is a base whose pr.yml git cannot read
        (here a base with no pr.yml) and a pr.yml whose marked blocks do not close.  So a change that only moves a
        marker line, so that the released pr.yml keeps the gateway_model job and calls gateway-model-group.yml, runs
        them, and so does one that deletes both marker lines around that job, although neither changes pr.yml parsed.
        A change to another job, to required's need of another job, to a comment outside every job, to a comment
        other than a marker line beside marked blocks, to the job that makes a call alone or to a call of another
        repository's workflow does not."""
        workflow = self.CLUSTER_WORKFLOW
        with_job = workflow + self.GATEWAY_JOB
        stream_changed = workflow.replace("  stream_tools:\n    runs-on: ubuntu-24.04\n",
                                          "  stream_tools:\n    runs-on: ubuntu-22.04\n")
        with_needs = workflow + "  required:\n    needs: [cluster_tests, gateway_model]\n"
        with_call = with_job + "  other:\n    uses: ./.github/workflows/other.yml\n"
        with_remote = with_job + "  remote:\n    uses: acme/flows/.github/workflows/x.yml@v1\n"
        # the gateway_model job in a marked block, as this repository's pr.yml holds it, so that the released pr.yml
        # neither has the job nor calls gateway-model-group.yml
        begin, end = "  # BEGIN-INTERNAL\n", "  # END-INTERNAL\n"
        marked = workflow + begin + self.GATEWAY_JOB + end
        cases = (("a gateway_model job the base did not have", workflow, with_job, "true"),
                 ("the gateway_model job's call", with_job,
                  with_job.replace("gateway-model-group.yml", "gateway-model-other.yml"), "true"),
                 ("another job", workflow, stream_changed, "false"),
                 ("required's need of the gateway_model job", with_needs,
                  with_needs.replace(", gateway_model]", "]"), "true"),
                 ("required's need of another job", with_needs, with_needs.replace("[cluster_tests, ", "["), "false"),
                 ("a comment outside every job", workflow,
                  workflow.replace("# the workflow\n", "# the workflow, again\n"), "false"),
                 ("a base whose pr.yml git cannot read", None, self.CLUSTER_WORKFLOW, "true"),
                 ("a call of a workflow the base did not call", with_job, with_call, "true"),
                 ("another job's call", with_call, with_call.replace("other.yml", "else.yml"), "true"),
                 ("the job that makes a call alone", with_call, with_call.replace("  other:\n", "  renamed:\n"),
                  "false"),
                 ("a call of another repository's workflow", with_remote, with_remote.replace("@v1", "@v2"), "false"),
                 ("a marker line moved, so that the released pr.yml calls gateway-model-group.yml", marked,
                  workflow + begin + end + self.GATEWAY_JOB, "true"),
                 ("both marker lines deleted", marked, with_job, "true"),
                 ("a marker line deleted, so that a marked block does not close", marked,
                  workflow + begin + self.GATEWAY_JOB, "true"),
                 ("a comment other than a marker line, beside marked blocks", marked,
                  marked.replace("# the workflow\n", "# the workflow, again\n"), "false"))
        for name, before, after, want in cases:
            with self.subTest(change=name):
                self.assertNotEqual(before, after)
                got, output = self.gateway_answer({".github/workflows/pr.yml": after},
                                                  tree_files=dict(self.GATEWAY_TREE,
                                                                  **{".github/workflows/pr.yml": before}))
                self.assertEqual(got, want, output)
                if want == "true":
                    self.assertIn(self.GATEWAY_PR_YML_SAID, output)

    def test_a_checker_repin_runs_the_gateway_model_jobs_and_a_runner_repin_alone_does_not(self):
        """The model's build and checks run in release.yaml's images.checker, so a merge queue group that names another
        checker image runs their jobs; they read nothing of images.runner, so a group that repins that image alone does
        not."""
        got, output = self.gateway_answer({}, repin="checker")
        self.assertEqual(got, "true", output)
        self.assertIn("gateway_model: release.yaml names another checker image, or the base's release.yaml cannot be "
                      "read: the gateway_model jobs build the model and run its checks", output)
        got, output = self.gateway_answer({}, repin="runner")
        self.assertEqual(got, "false", output)
        self.assertIn("the gateway_model jobs do not run", output)

    def test_the_gateway_model_jobs_are_skipped_on_every_event_in_a_tree_without_the_model(self):
        """pr.yml's gateway_model job calls gateway-model-group.yml in a merge queue group alone, once the plan passed,
        on no draft, and the called build, mutants and gather run only when its route step answers true.  A tree
        without dev/gateway-model/ gets false from the route step on every event, for each change that routes the
        model's jobs where the tree holds the model (a file a row of inputs.ere matches, pr.yml's gateway_model job,
        release.yaml's checker image), so nothing builds there.  The step answers false there from the step base's
        answer model=false alone: where the step base's answer is lost, in a tree with the model or without it, the
        step fails, exit 1, rather than answer either way.  Its controls: the same changes in a merge queue group whose
        tree holds the model answer true, and build, mutants and gather run on the answer true alone."""
        path = os.path.join(REPO, ".github", "workflows", "pr.yml")
        group = os.path.join(REPO, ".github", "workflows", "gateway-model-group.yml")
        if not (os.path.exists(path) and os.path.exists(group)):
            self.skipTest("no .github/workflows/pr.yml and gateway-model-group.yml beside tools/oft")
        call_if = yamlio.load_file(path)["jobs"]["gateway_model"]["if"]
        success = {"result": "success", "outputs": {}}
        for event in ("merge_group", "push", "pull_request"):
            with self.subTest(call=event):
                self.assertEqual(evaluate(call_if, {"plan": success}, github={"event_name": event}),
                                 event == "merge_group")
        for name, plan in (("a draft", {"result": "success", "outputs": {"hold": "draft"}}),
                           ("plan failed", {"result": "failure", "outputs": {}})):
            with self.subTest(call=name):
                self.assertFalse(evaluate(call_if, {"plan": plan}, github={"event_name": "merge_group"}))
        jobs = yamlio.load_file(group)["jobs"]

        def runs(job, answer):
            needs = {"route": {"result": "success", "outputs": {"run": answer}}}
            needs.update({n: success for n in jobs[job].get("needs") or [] if n != "route"})
            return evaluate(jobs[job].get("if", "true"), needs)
        for job in ("build", "mutants", "gather"):
            with self.subTest(job=job):
                self.assertEqual((runs(job, "true"), runs(job, "false")), (True, False))
        changes = (("a file a row matches", {"toolchain/allowed-axioms.txt": "x\n"}, None),
                   ("the gateway_model job",
                    {".github/workflows/pr.yml": self.CLUSTER_WORKFLOW + self.GATEWAY_JOB}, None),
                   ("the checker image", {}, "checker"))
        for event in ("merge_group", "push", "pull_request"):
            for name, change, repin in changes:
                with self.subTest(event=event, change=name):
                    got, output = self.gateway_answer(change, tree_files={}, event=event, repin=repin)
                    self.assertEqual(got, "false", output)
                    if event == "merge_group":
                        self.assertIn("the head tree holds no dev/gateway-model/: the gateway_model jobs do not run",
                                      output)
        for name, change, repin in changes:
            with self.subTest(control="a merge queue group whose tree holds the model", change=name):
                got, output = self.gateway_answer(change, repin=repin)
                self.assertEqual(got, "true", output)
        for name, files, answer in (("a tree with the model", None, "true"), ("a tree without it", {}, "false")):
            with self.subTest(case="the step base's answer model lost", tree=name):
                got, output = self.gateway_answer({"toolchain/allowed-axioms.txt": "x\n"}, tree_files=files,
                                                  step_edits=[('echo "model=%s" >> "$GITHUB_OUTPUT"' % answer, "true")])
                self.assertIsNone(got, output)
                self.assertEqual(self.gateway_rc, 1, output)
                self.assertIn("::error::the step base answered model=, neither true nor false: the gateway_model jobs "
                              "cannot be routed", output)

    def test_the_route_step_fails_where_the_tree_holds_the_gateway_model_and_no_row_of_its_inputs(self):
        """A group whose base holds dev/gateway-model/ and its route script gives the route step no row to route the
        model's jobs by where git cannot read the base's dev/gateway-model/ci/inputs.ere (the base holds none) and
        where its lines are comments and empty lines alone: the step fails, exit 1, for a change to a path no row would
        match too, rather than answer false, and its error says which of the two happened.  Its controls drop each
        check, going on whatever git or grep did (`; false` in place of the test of its exit): without the check of
        git's read, a file git cannot read fails as one with no row, and without the check of the rows, a file of
        comments alone answers false; the test finds both.  A blob of the base that the group's remote has lost fails
        the step base's one fetch first (test_a_base_blob_the_remote_lost_fails_the_route_job_at_its_one_fetch)."""
        inputs = "dev/gateway-model/ci/inputs.ere"
        unread = ("::error::the group's base holds dev/gateway-model/ci/route.sh, and git cannot read its "
                  "dev/gateway-model/ci/inputs.ere")
        no_row = ("::error::the group's base holds dev/gateway-model/ci/route.sh, and its "
                  "dev/gateway-model/ci/inputs.ere holds no row")
        read = 'git cat-file blob "$BASE:dev/gateway-model/ci/inputs.ere" > "$RUNNER_TEMP/gw-inputs.ere"'
        rows_out = "LC_ALL=C grep -Ev '^(#|$)' \"$RUNNER_TEMP/gw-inputs.ere\" > \"$RUNNER_TEMP/gw-inputs\""
        model = {"dev/gateway-model/README.md": "# the model\n"}
        # (name, the head's change, the base's files, the error)
        cases = (("no inputs.ere", {"docs/unrelated.md": "x\n"}, model, unread),
                 ("comments alone", {"docs/unrelated.md": "x\n"}, dict(model, **{inputs: "# the rows\n\n"}), no_row))
        for name, change, files, said in cases:
            other = no_row if said == unread else unread
            with self.subTest(case=name):
                got, output = self.gateway_answer(change, tree_files=files)
                self.assertIsNone(got, output)
                self.assertEqual(self.gateway_rc, 1, output)
                self.assertIn(said, output)
                self.assertNotIn(other, output)
            check = read if said == unread else rows_out
            with self.subTest(case=f"control, {name}: the step without that check"):
                got, output = self.gateway_answer(change, tree_files=files,
                                                  script=self.gateway_edit(f"! {check}; then", f"{check}; false; then"))
                self.assertNotIn(said, output)
                if said == unread:
                    self.assertIsNone(got, output)
                    self.assertIn(no_row, output)
                else:
                    self.assertEqual(got, "false", output)

    def test_a_base_blob_the_remote_lost_fails_the_route_job_at_its_one_fetch(self):
        """The route job's step base fetches, in one request, each blob of the base that the steps after it read (the
        route script, inputs.ere, the pins, release.yaml, pr.yml) and that the clone lacks, and those steps read with
        GIT_NO_LAZY_FETCH=1.  So a blob the group's remote has lost (here one the head changed, so the head's checkout
        does not hold it either) fails the job in the step base, with its error, before any later step reads or
        installs anything.  Its controls take the fetch out of the step base, and the remote then holds every blob: a
        read that could fetch would still answer, and each read after the step fails instead, so none of them fetches a
        blob of its own: the pip step's read of the pins, and, where that one may fetch its blob, the route step's read
        of the base's script (which the head changed, so its checkout does not hold the base's)."""
        error = "::error::the base's blobs that the route job reads did not come in its one fetch"
        narrowed = 'echo "gateway_model: nothing changed"\necho "run=false" >> "$GITHUB_OUTPUT"\n'
        inputs = "dev/gateway-model/ci/inputs.ere"
        rel, _ = self.GATEWAY_PINS
        for lost, change in ((self.GATEWAY_ROUTE, {self.GATEWAY_ROUTE: narrowed}),
                             (inputs, {inputs: self.GATEWAY_TREE[inputs] + "# changed\n"}),
                             (rel, {rel: "# the head's pins\n", "toolchain/allowed-axioms.txt": "x\n"})):
            with self.subTest(lost=lost):
                got, output = self.gateway_answer(change, lost=lost)
                self.assertIsNone(got, output)
                self.assertEqual((self.gateway_rc, self.gateway_pip), (1, []), output)
                self.assertIn(error, output)
                self.assertNotIn("gateway_model:", output)
        no_fetch = (self.GATEWAY_BATCH, "true || " + self.GATEWAY_BATCH)
        pins_read = 'git cat-file blob "$BASE:tools/oft/requirements.txt"'
        pins = {rel: "# the head's pins\n"}
        for name, change, edits, pip in (
                ("the step base fetches nothing", dict(pins, **{"toolchain/allowed-axioms.txt": "x\n"}), [no_fetch],
                 []),
                ("the step base fetches nothing, and the pip step may fetch its blob",
                 dict(pins, **{self.GATEWAY_ROUTE: narrowed}),
                 [no_fetch, (pins_read, "env -u GIT_NO_LAZY_FETCH " + pins_read)], [self.GATEWAY_PINS[1]])):
            with self.subTest(case="control: " + name):
                got, output = self.gateway_answer(change, step_edits=edits)
                self.assertIsNone(got, output)
                self.assertEqual((self.gateway_rc, self.gateway_pip), (128, pip), output)
                self.assertNotIn(error, output)
                self.assertNotIn("gateway_model:", output)

    def test_the_route_step_runs_the_group_s_base_s_route_script(self):
        """The route step runs dev/gateway-model/ci/route.sh as the group's base holds it, not the head's copy, so a
        change cannot narrow the script to skip its own build: a head whose script answers false at once, or that
        drops the script, still runs the jobs, since the base's script routes any change under dev/gateway-model/,
        and the base's rows, not the head's, route the rest.  The step reads the base's script with git cat-file blob,
        and fails rather than answer false where that script fails (exit 3 here), where its path is a directory (git's
        `bad file`, exit 128).
        Its control copies the head's script (`cp "$ROUTE"`), and the narrowed script then answers false: the test
        finds it."""
        narrowed = 'echo "gateway_model: nothing changed"\necho "run=false" >> "$GITHUB_OUTPUT"\n'
        for name, change in (("a head script that answers false", {self.GATEWAY_ROUTE: narrowed}),
                             ("a head without the script", {self.GATEWAY_ROUTE: None})):
            with self.subTest(case=name):
                got, output = self.gateway_answer(change)
                self.assertEqual(got, "true", output)
                self.assertIn(f"gateway_model: {self.GATEWAY_ROUTE} changed: the gateway_model jobs build the model "
                              "and run its checks", output)
        with self.subTest(case="head rows that match no path, beside a file the base's rows match"):
            inputs = "dev/gateway-model/ci/inputs.ere"
            got, output = self.gateway_answer({inputs: "^no/such/path$\n", "toolchain/allowed-axioms.txt": "x\n"},
                                              script=self.gateway_edit(*self.GATEWAY_DIRECTORY_TEST))
            self.assertEqual(got, "true", output)
            self.assertIn("gateway_model: toolchain/allowed-axioms.txt changed", output)
        with self.subTest(case="a base script that fails"):
            got, output = self.gateway_answer({"docs/unrelated.md": "x\n"}, script=lambda text: "exit 3\n")
            self.assertIsNone(got, output)
            self.assertEqual(self.gateway_rc, 3, output)
        with self.subTest(case="a base whose script is a directory"):
            got, output = self.gateway_answer({"docs/unrelated.md": "x\n"}, script=None,
                                              tree_files=dict(self.GATEWAY_TREE,
                                                              **{self.GATEWAY_ROUTE + "/not-a-script": "x\n"}))
            self.assertIsNone(got, output)
            self.assertEqual(self.gateway_rc, 128, output)
            self.assertIn(f":{self.GATEWAY_ROUTE}: bad file", output)
        with self.subTest(case="control: the step copies the head's script"):
            got, output = self.gateway_answer({self.GATEWAY_ROUTE: narrowed}, step_edits=[self.GATEWAY_BASE_COPY])
            self.assertEqual(got, "false", output)

    def test_the_gateway_model_route_installs_the_base_s_pins_and_only_where_it_runs_the_base_s_script(self):
        """The base's route.sh reads release.yaml and pr.yml with PyYAML, which the route job installs before the
        route step, so what pip installs runs in the job that routes the group's own build: its packages, and their
        console scripts ahead of git and grep on PATH.  So the job installs the pins of the group's base's
        tools/oft/requirements.txt, read from git, never the head's (here a group whose head writes its own), and only
        where the route step runs the base's script: not under another event's name, nor where the head tree holds no
        dev/gateway-model/, nor where the base holds no script, which answer false, false and true, with nothing
        installed.  A base whose requirements.txt git cannot read fails the job before the route step, whatever the
        head holds, and so does a base that git cannot fetch (a commit the remote does not hold), with nothing
        installed.  Its control installs the head's file, as checked out, and pip then gets the head's pins: the test
        finds it."""
        rel, pins = self.GATEWAY_PINS
        own = {rel: "# the head's pins\n", "toolchain/allowed-axioms.txt": "x\n"}
        got, output = self.gateway_answer(own)
        self.assertEqual((got, self.gateway_pip), ("true", [pins]), output)
        for name, kwargs, want in (("a pull_request run", {"event": "pull_request"}, "false"),
                                   ("a head tree without dev/gateway-model/", {"tree_files": {}}, "false"),
                                   ("a base without the script", {"script": None}, "true")):
            with self.subTest(case=name):
                got, output = self.gateway_answer(own, **kwargs)
                self.assertEqual((got, self.gateway_pip), (want, []), output)
        with self.subTest(case="a base without requirements.txt"):
            got, output = self.gateway_answer(own, tree_files=dict(self.GATEWAY_TREE, **{rel: None}))
            self.assertIsNone(got, output)
            self.assertEqual((self.gateway_rc, self.gateway_pip), (128, []), output)
            self.assertIn(f"fatal: path '{rel}' ", output)
            self.assertNotIn("gateway_model:", output)
        with self.subTest(case="a base that git cannot fetch"):
            missing = "1" * 40
            got, output = self.gateway_answer(own, base_sha=missing)
            self.assertIsNone(got, output)
            self.assertEqual((self.gateway_rc, self.gateway_pip), (128, []), output)
            self.assertIn("upload-pack: not our ref " + missing, output)
            self.assertNotIn("gateway_model:", output)
        with self.subTest(case="control: the job installs the head's requirements.txt"):
            got, output = self.gateway_answer(own, step_edits=[('-r "$RUNNER_TEMP/gw-requirements.txt"', "-r " + rel)])
            self.assertEqual(self.gateway_pip, [own[rel]], output)

    def test_the_route_step_runs_the_gateway_model_jobs_where_the_group_s_base_has_no_route_script(self):
        """A group whose base holds no dev/gateway-model/ci/route.sh has no base script to route by, so the step runs
        the jobs wherever the head tree holds dev/gateway-model/: for a base that holds the model and not the script,
        whatever the group changes, and for a base without the model, whose group adds it.  A head tree that holds no
        dev/gateway-model/ still answers false
        (test_the_gateway_model_jobs_are_skipped_on_every_event_in_a_tree_without_the_model).  Its control drops that
        answer, and the step then fails where the base holds no script: the test finds it."""
        route = os.path.join(REPO, self.GATEWAY_ROUTE)
        from oft import lint, release_tree
        # each case runs this repository's route script: a tree without tools/publish/ (lint.PUBLISH_DIR, lint's sign of
        # this repository's tree) is a release's, whose cut removes the script (release_tree.INTERNAL)
        if not os.path.isdir(os.path.join(REPO, lint.PUBLISH_DIR)) and release_tree._under(self.GATEWAY_ROUTE,
                                                                                           release_tree.INTERNAL):
            self.skipTest("no %s/ beside tools/oft: a release's tree, whose cut removes %s"
                          % (lint.PUBLISH_DIR, self.GATEWAY_ROUTE))
        said = (f"gateway_model: the group's base holds no {self.GATEWAY_ROUTE}: the gateway_model jobs build the "
                "model and run its checks")
        with self.subTest(case="a base with the model and no script"):
            got, output = self.gateway_answer({"docs/unrelated.md": "x\n"}, script=None)
            self.assertEqual(got, "true", output)
            self.assertIn(said, output)
        with self.subTest(case="a base without the model, whose group adds it"):
            with open(route, encoding="utf-8") as f:
                adds = dict(self.GATEWAY_TREE, **{self.GATEWAY_ROUTE: f.read()})
            got, output = self.gateway_answer(adds, tree_files={})
            self.assertEqual(got, "true", output)
            self.assertIn(said, output)
        with self.subTest(case="control: the step without its answer for a base with no script"):
            got, output = self.gateway_answer({"docs/unrelated.md": "x\n"}, script=None,
                                              step_edits=[('elif [ "$SCRIPT" != true ]; then', "elif false; then")])
            self.assertIsNone(got, output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_a_tree_without_dev_stream_runs_no_stream_tools_job(self):
        """A release's tree holds no dev/stream/: the cut removes it.  There the four stream jobs have no tools to
        check, and they fail on the paths they do not find (base/dev/stream/bin, dev/stream/tests/run_outside_tests.py,
        head/dev/stream).  So the reach step reads the base's tree with git ls-tree, as plan-elsewhere.sh reads its
        table, and that rule decides first, before a whole run and FAST_FILTER do (Dispatch issue OSSV-737).  A push
        starts every slow job whole where the tree holds dev/stream/: the four stream jobs and every cluster leg.  The
        same change in a tree without dev/stream/ runs none of them: the step writes stream_tools=false and
        no stream-changed.txt, and required reads each stream job as skipped. The file is
        tools/oft/migration-pin.yaml, which the pull request of a release cut empties (Dispatch issue OSSV-838).  A
        change that removes dev/stream/ from a base that lists it runs the stream jobs, as it did before the step read a
        tree: the head's tree alone would skip them, and `required` would pass (the reviewer's second pre-review of
        OSSV-838, N1)."""
        change = {"tools/oft/migration-pin.yaml": "schema: oss-fuzz-theorems/migration-pin/1\ndigest: ''\n"}
        every = self.cluster_legs()
        cluster, legs, stream, output = self.cluster_answer("push", change)
        self.assertEqual((cluster, legs, stream), ("true", every, "true"), output)
        self.assertEqual(self.stream_changed, "", output)
        # CLUSTER_TREE is all dev/stream/ (#2869's cluster rows name no other path), so the tree without it is empty, as
        # test_a_cluster_suite_whose_file_the_tree_does_not_hold_runs_nothing builds the public repository's
        self.assertEqual([rel for rel in self.CLUSTER_TREE if not rel.startswith("dev/stream/")], [])
        without = {}
        cluster, legs, stream, output = self.cluster_answer("push", change, tree_files=without)
        self.assertEqual((cluster, legs, stream), ("false", {}, "false"), output)
        self.assertIsNone(self.stream_changed, output)
        self.assertIn("the base's tree lists no dev/stream/ (a release's tree): the stream tools check does not run",
                      output)
        removed = {rel: None for rel in self.CLUSTER_TREE if rel.startswith("dev/stream/")}
        cluster, legs, stream, output = self.cluster_answer("push", removed)
        self.assertEqual((cluster, legs, stream), ("false", {}, "true"), output)
        self.assertEqual(sorted(self.stream_changed.splitlines()), sorted(removed), output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_lint_job_takes_the_plan_job_s_base_and_lists_the_same_paths(self):
        """Both lint jobs use the plan's base, routing and path listing, with their trusted base read set.
        Full-head lint takes its prefetched store; left-out lint and lint_records can still fetch in place.
        Neither re-routes a change. A missing base, a base it cannot fetch, and a base it does not fetch (routed not
        true) that the clone lacks stop either job."""
        path = os.path.join(REPO, ".github", "workflows", "pr.yml")
        if not os.path.exists(path):
            self.skipTest("no .github/workflows/pr.yml beside tools/oft")
        jobs = yamlio.load_file(path)["jobs"]

        def base_step(job):
            return next(s for s in jobs[job]["steps"] if s.get("id") == "base")

        def listing(job):
            found = re.findall(r"# routing\n(.*?)# end of routing\n", base_step(job)["run"], re.S)
            self.assertEqual(len(found), 1, job)
            return found[0]
        self.assertEqual(jobs["plan"]["outputs"]["routed"], "${{ steps.base.outputs.routed }}")
        for job in ("lint", "lint_records"):
            self.assertEqual(listing(job), listing("plan"))
            self.assertEqual(base_step(job)["env"], {"PLAN_BASE": "${{ needs.plan.outputs.base }}",
                                                     "PLAN_ROUTED": "${{ needs.plan.outputs.routed }}"})
            self.assertIn("plan", jobs[job]["needs"])
            for word in ("EVENT_BASE", "cat-file -p HEAD", "gh api", "GITHUB_EVENT_NAME"):
                self.assertNotIn(word, base_step(job)["run"], word)
        variants = (("lint", False), ("lint", True), ("lint_records", False))

        def base_files(t, commit_id, d):
            listed = git(t, "ls-tree", "-r", "--name-only", commit_id).splitlines()
            expected = [p for p in listed if "/" not in p or p.startswith((
                "tools/", "findings/", "dev/stream/bin/", ".github/scripts/pr/"))
                or re.fullmatch(r"projects/[^/]+/unpatched\.yaml|projects/[^/]+/[^/]+/findings/.*", p)]
            root = os.path.join(d, "base")
            actual = [os.path.relpath(os.path.join(dp, f), root) for dp, _dirs, files in os.walk(root)
                      for f in files if f != ".git"]
            self.assertEqual(sorted(actual), sorted(expected))
        for name, event, before in (("a merge queue group", "merge_group", None),
                                    ("before all zeros", "push", "0" * 40),
                                    ("a base the remote does not have", "push", "1" * 40)):
            with self.subTest(case=name), self.released_copy() as (t, base):
                t.write("proofs/%s/plain_halts/Proof.v" % CX_UNIT, "(* another stand-in *)\n")
                commit(t)
                with tempfile.TemporaryDirectory() as d:
                    rc, output, planned, _plan = self.pr_job(t, d, event, before or base, job="plan")
                    self.assertEqual(rc, 0, output)
                    with open(os.path.join(d, "runner-temp", "changed.txt")) as f:
                        plan_changed = f.read().splitlines()
                for job, prefetch in variants:
                    with self.subTest(job=job, prefetch=prefetch), tempfile.TemporaryDirectory() as d:
                        rc, output, got, changed = self.pr_job(t, d, event, "", job=job, prefetch=prefetch,
                                                               PLAN_BASE=planned["base"],
                                                               PLAN_ROUTED=planned["routed"])
                        self.assertEqual(rc, 0, output)
                        self.assertEqual((got["base"], got["routed"]), (planned["base"], planned["routed"]), output)
                        self.assertEqual(changed, plan_changed)
                        base_files(t, planned["base"], d)
        with self.released_copy() as (t, base):
            t.write("proofs/%s/plain_halts/Proof.v" % CX_UNIT, "(* another stand-in *)\n")
            head = commit(t)
            # routed anything but true fetches no base, so git's worktree add finds none in this clone
            missing = "fatal: invalid reference: " + base
            for name, plan_base, routed, said in (("no base", "", "true", "the plan named no base"),
                                                  ("routed left unset", base, "", missing),
                                                  ("routed of another word", base, "yes", missing),
                                                  ("not routed, yet a base", base, "false", missing),
                                                  ("a base the remote does not have", "1" * 40, "true",
                                                   "cannot be fetched")):
                for job, prefetch in variants:
                    with self.subTest(case=name, job=job, prefetch=prefetch), tempfile.TemporaryDirectory() as d:
                        rc, output, got, changed = self.pr_job(t, d, "merge_group", "", job=job, prefetch=prefetch,
                                                               PLAN_BASE=plan_base, PLAN_ROUTED=routed)
                        self.assertNotEqual(rc, 0, output)
                        self.assertIn(said, output)
                        self.assertEqual((got, changed), ({}, None))
            for job, prefetch in variants:
                with self.subTest(job=job, prefetch=prefetch), tempfile.TemporaryDirectory() as d:
                    rc, output, got, changed = self.pr_job(t, d, "push", "", job=job, prefetch=prefetch,
                                                           PLAN_BASE=head, PLAN_ROUTED="false")
                    self.assertEqual((rc, got.get("routed")), (0, "false"), output)
                    base_files(t, head, d)

    def test_an_unavailable_background_base_fails_lint_before_its_readers(self):
        """Run the actual starter and consumer against a local origin, not a stand-in fetch status. A remote without
        the planned base and a fetch shell killed before writing its result must both stop the base step."""
        for killed in (False, True):
            with self.subTest(killed=killed), self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
                rc, output, got, changed = self.pr_job(t, d, "merge_group", "", job="lint", prefetch=True,
                                                       lint_changed_only=True, kill_fetch=killed,
                                                       PLAN_BASE=base if killed else "1" * 40, PLAN_ROUTED="true")
                self.assertNotEqual(rc, 0, output)
                self.assertIn("::error::the base %s, which the plan judged this change against, cannot be fetched"
                              % (base if killed else "1" * 40), output)
                self.assertEqual((got, changed), ({}, None))
                self.assertFalse(os.path.exists(os.path.join(d, "base")))

    def test_the_prefetched_base_keeps_head_s_lazy_blob_reads_for_the_strip_check(self):
        """An edited rename needs its old blob for git diff -M. It is in neither the depth-1 head nor the blobless
        store. The strip step must fetch it as before; removing head's promisor registration makes that step fail."""
        old, new = ("proofs/%s/plain_halts/%s.v" % (CX_UNIT, name) for name in ("Before", "After"))
        text = "".join("(* line %d *)\n" % i for i in range(50))
        promisor = ('    git -C head config remote.origin.promisor true &&\n'
                    '    git -C head config remote.origin.partialclonefilter blob:none &&\n')
        with self.released_copy({old: text}) as (t, base):
            git(t, "config", "uploadpack.allowFilter", "true")
            git(t, "config", "uploadpack.allowAnySHA1InWant", "true")
            os.remove(t.path(old))
            t.write(new, text + "(* edited *)\n")
            commit(t)
            for control in (False, True):
                with self.subTest(control=control), tempfile.TemporaryDirectory() as d:
                    rc, output, _got, _changed = self.pr_job(
                        t, d, "merge_group", "", job="lint", prefetch=True, lint_changed_only=True,
                        PLAN_BASE=base, PLAN_ROUTED="true",
                        then=("a proof file of a unit with a licence record keeps Anthropic's copyright line "
                              "(the strip check)",), base_edit=(promisor, "") if control else None)
                    if control:
                        self.assertNotEqual(rc, 0, output)
                        self.assertIn("git diff of the base", output)
                    else:
                        self.assertEqual(rc, 0, output)
                        self.assertIn("no proof file lost Anthropic's copyright line", output)

    def test_the_prefetched_base_reuses_restored_blobs_for_its_sparse_worktree(self):
        """After the real blobless prefetch, make its origin unreachable. Base checkout must use head's restored
        blobs. Removing the store's alternate makes the same checkout fail instead of hiding a refetch."""
        worktree = 'git -C "$base_repo" worktree add'
        with self.released_copy() as (t, base):
            git(t, "config", "uploadpack.allowFilter", "true")
            git(t, "config", "uploadpack.allowAnySHA1InWant", "true")
            t.write("docs/changed.md", "a head-only file outside the base read set\n")
            commit(t)
            for control in (False, True):
                before = 'git -C "$base_repo" remote set-url origin "$RUNNER_TEMP/unreachable"\n'
                if control:
                    before += 'rm "$RUNNER_TEMP/base-fetch.git/objects/info/alternates"\n'
                with self.subTest(control=control), tempfile.TemporaryDirectory() as d:
                    rc, output, got, _changed = self.pr_job(
                        t, d, "merge_group", "", job="lint", prefetch=True, lint_changed_only=True,
                        PLAN_BASE=base, PLAN_ROUTED="true", base_edit=(worktree, before + worktree))
                    if control:
                        self.assertNotEqual(rc, 0, output)
                        self.assertIn("unreachable", output)
                    else:
                        self.assertEqual(rc, 0, output)
                        self.assertEqual(got["base"], base)

    def release_check(self, t, d, python=None, **env):
        """release-check.yml's plan step, run in a clone of t's last commit with this tools/: (its plan, outputs).
        env carries what the workflow puts in the job's environment: EVENT_BASE, the commit the push is judged
        against, and GITHUB_EVENT_NAME, which is a push when EVENT_BASE is given and a dispatch (every part
        planned) otherwise, unless env names it.  python, if given, is the text of the `python` the step runs (in
        place of workflow()'s, which runs this one)."""
        _remote, clone = self.workflow(t, d, remote=False)
        if python is not None:
            with open(os.path.join(d, "bin", "python"), "w") as f:
                f.write(python)
        shutil.rmtree(os.path.join(clone, "tools"))
        self.tools_at(os.path.join(clone, "tools"))
        env.setdefault("GITHUB_EVENT_NAME", "push" if "EVENT_BASE" in env else "workflow_dispatch")
        return self.run_step(d, "release-check.yml", clone, **env)

    def assertDeferred(self, got, output):
        """A push that changes shared tooling: no plan.json, no part, and the deferral."""
        self.assertIsNone(got, output)
        self.assertEqual(sorted(output.splitlines()), ["deferred=true", "full=false", "plan=[]", "units=0"])

    def released(self, t):
        """A release tree's first commit: a committed proof of CX_UNIT and the fixture's finding on UNIT, so that
        both harnesses have a part to check."""
        proved = "%s/plain_halts" % CX_UNIT
        st = next(st for h in facts.load(t.root).harnesses() for st in h.statements.values() if st.id == proved)
        t.write("proofs/%s/Proof.v" % proved, "(* stand-in *)\n")
        t.put_yaml("proofs/%s/proof.yaml" % proved, {
            "schema": "oss-fuzz-theorems/proof/1", "proves": proved, "fingerprint": st.fingerprint})
        return repo(t)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_checks_every_part_of_each_harness_with_a_proof_or_a_finding(self):
        """A harness with a committed finding is planned, also when it withholds every build and has no proof, and
        only the harnesses with published builds are built; no other harness is planned."""
        with tree() as t, tempfile.TemporaryDirectory() as d:
            proved = "%s/plain_halts" % CX_UNIT
            st = next(st for h in facts.load(t.root).harnesses() for st in h.statements.values() if st.id == proved)
            t.write("proofs/%s/Proof.v" % proved, "(* stand-in *)\n")
            t.put_yaml("proofs/%s/proof.yaml" % proved, {
                "schema": "oss-fuzz-theorems/proof/1", "proves": proved, "fingerprint": st.fingerprint})
            withhold_checksum_fuzzer(t)
            repo(t)
            got, output = self.release_check(t, d)
            self.assertEqual(got["units"], [CX_UNIT, UNIT])
            self.assertEqual(got["check_units"], [CX_UNIT])
            self.assertEqual(" ".join(j["findings"] for j in got["jobs"]).split(), [UNIT])
            self.assertEqual(sorted((r["unit"], r["part"]) for r in got["parts"] if r["check"]),
                             [up for up in keys.wanted(facts.load(t.root)) if up[0] in (CX_UNIT, UNIT)])
            self.assertIn("units=2\n", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_plans_findings_in_a_tree_with_no_proofs(self):
        """The cross-model review's case: a tree with a finding and no proofs/ directory plans that finding."""
        with self.repo_copy() as (t, _first), tempfile.TemporaryDirectory() as d:
            self.assertFalse(os.path.exists(t.path("proofs")))
            got, output = self.release_check(t, d)
            self.assertEqual(got["units"], [UNIT])
            self.assertEqual(" ".join(j["findings"] for j in got["jobs"]).split(), [UNIT])
            self.assertIn("units=1\n", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_plans_nothing_for_a_changelog_or_docs_only_commit(self):
        """A commit that changes only CHANGELOG.md or docs/ changes no key, so it plans no proof job."""
        for path, text in (("CHANGELOG.md", "## 2026.11.0\n\nnothing\n"), ("docs/why.md", "why\n")):
            with self.subTest(path=path), self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
                t.write(path, text)
                commit(t)
                got, output = self.release_check(t, d, EVENT_BASE=base)
                self.assertEqual((got["units"], got["jobs"]), ([], []), output)
                self.assertIn("units=0\n", output)
                self.assertIn("full=false\n", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_checks_the_one_unit_whose_proof_changed(self):
        """A commit that changes one unit's proofs re-checks that unit's build, and nothing else."""
        with self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
            t.write("proofs/%s/plain_halts/Proof.v" % CX_UNIT, "(* another stand-in *)\n")
            commit(t)
            got, output = self.release_check(t, d, EVENT_BASE=base)
            self.assertEqual(got["units"], [CX_UNIT], output)
            self.assertEqual([(r["unit"], r["part"]) for r in got["parts"] if r["check"]], [(CX_UNIT, "build")])
            self.assertIn("units=1\n", output)
            self.assertIn("full=false\n", output)
            self.assertIn("deferred=false\n", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_leaves_a_change_through_shared_files_to_the_release_gate(self):
        """theories/ is in every build key, yet no harness's own file: a push that changes it alone checks nothing
        here and lists both harnesses as deferred; with a proof of one harness beside it, only that harness is
        checked here, and the other is deferred.  A dispatch of the same commit checks every part."""
        with self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
            t.write("theories/Extra.v", "Definition x := 0.\n")
            commit(t)
            got, output = self.release_check(t, d, EVENT_BASE=base)
            self.assertEqual((got["units"], got["jobs"]), ([], []), output)
            self.assertIn("units=0\n", output)
            self.assertIn("deferred=true\n", output)
        with self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
            t.write("theories/Extra.v", "Definition x := 0.\n")
            t.write("proofs/%s/plain_halts/Proof.v" % CX_UNIT, "(* another stand-in *)\n")
            commit(t)
            got, output = self.release_check(t, d, EVENT_BASE=base)
            self.assertEqual(got["units"], [CX_UNIT], output)
            self.assertIn("units=1\n", output)
            self.assertIn("deferred=true\n", output)
            with tempfile.TemporaryDirectory() as d2:
                got, output = self.release_check(t, d2, GITHUB_EVENT_NAME="workflow_dispatch")
            self.assertEqual(got["units"], [CX_UNIT, UNIT], output)
            self.assertIn("full=true\n", output)
            self.assertIn("deferred=false\n", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_plans_nothing_for_a_release_version_and_date(self):
        """release.yaml's version and date name no input of a check: the release commit itself plans no proof job."""
        with self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
            release = t.yaml("release.yaml")
            release["release"], release["date"] = "2026.12.0", "2026-12-07"
            t.put_yaml("release.yaml", release)
            commit(t)
            got, output = self.release_check(t, d, EVENT_BASE=base)
            self.assertEqual((got["units"], got["jobs"]), ([], []), output)
            self.assertIn("units=0\n", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_defers_a_new_checker_pin(self):
        """The checker image is in every build key, and in no harness's own file: a new pin checks nothing here, and
        both builds are left to the publishing gate."""
        with self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
            release = t.yaml("release.yaml")
            release["images"]["checker"] = "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:" + "4" * 64
            t.put_yaml("release.yaml", release)
            commit(t)
            got, output = self.release_check(t, d, EVENT_BASE=base)
            self.assertEqual((got["units"], got["jobs"]), ([], []), output)
            self.assertIn("units=0\n", output)
            self.assertIn("full=false\n", output)
            self.assertIn("deferred=true\n", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_runs_no_check_for_a_push_that_changes_shared_tooling(self):
        """No key can tell a change to the tools the check job runs (one tools/ id on both sides of a comparison), so
        a dispatch plans every part outright; a push that changes them, toolchain/ or keys.py, or that has no base to
        compare with, runs no check job here and defers to the publishing gate: tooling alone checks nothing."""
        for path, text in (("tools/oft/check.py", "check, with a fix\n"),
                           ("toolchain/runner.Dockerfile", "FROM scratch\n"),
                           ("tools/oft/keys.py", "keys, with a narrower checker\n")):
            with self.subTest(path=path), self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
                t.write(path, text)
                commit(t)
                self.assertDeferred(*self.release_check(t, d, EVENT_BASE=base))
        with self.released_copy() as (t, _base), tempfile.TemporaryDirectory() as d:
            self.assertDeferred(*self.release_check(t, d, EVENT_BASE="0" * 40))
        with self.released_copy() as (t, _base), tempfile.TemporaryDirectory() as d:
            t.write("tools/oft/check.py", "check, with a fix\n")
            commit(t)
            got, output = self.release_check(t, d)
            self.assertEqual(got["units"], [CX_UNIT, UNIT], output)
            self.assertEqual(sorted((r["unit"], r["part"]) for r in got["parts"] if r["check"]),
                             [up for up in keys.wanted(facts.load(t.root)) if up[0] in (CX_UNIT, UNIT)])
            self.assertIn("units=2\n", output)
            self.assertIn("full=true\n", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_checks_its_own_harness_in_full_beside_shared_tooling(self):
        """A push that changes the checker (or toolchain/) and one harness's proof checks that harness here, every
        part of it with this commit's checker, and defers every other harness: a proof change does not ride in
        unchecked behind a tool change."""
        for path, text in (("tools/oft/check.py", "check, with a fix\n"),
                           ("toolchain/runner.Dockerfile", "FROM scratch\n")):
            with self.subTest(path=path), self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
                t.write(path, text)
                t.write("proofs/%s/plain_halts/Proof.v" % CX_UNIT, "(* another stand-in *)\n")
                commit(t)
                got, output = self.release_check(t, d, EVENT_BASE=base)
                self.assertEqual(got["units"], [CX_UNIT], output)
                self.assertEqual(sorted((r["unit"], r["part"]) for r in got["parts"] if r["check"]),
                                 [up for up in keys.wanted(facts.load(t.root)) if up[0] == CX_UNIT])
                self.assertIn("units=1\n", output)
                self.assertIn("full=false\n", output)
                self.assertIn("deferred=true\n", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_checks_a_project_in_full_beside_shared_tooling_for_a_file_a_key_reads(self):
        """A push that changes the checker and a file of a project outside its harness folders that a content key
        reads (keys.project_of) -- its project.yaml, its unpatched.yaml in the layout the tree has, or a dune file in
        projects/<p>/ (on every build path of p) -- checks here every harness of that project with a proof or a
        finding, every part of each with this commit's checker, and defers every other harness.  The fixture's json
        has one such harness, CX_UNIT, with its proof; its zlib has one, UNIT, with its finding."""
        for path, unit, line in (("projects/json/project.yaml", CX_UNIT, "# a comment, which changes no fact\n"),
                                 ("findings/zlib/unpatched.yaml", UNIT, "# a comment, which changes no fact\n"),
                                 ("projects/json/dune", CX_UNIT, "(dirs :standard)\n")):
            with self.subTest(path=path), tree() as t, tempfile.TemporaryDirectory() as d:
                base = self.released(t)
                # the fixture's finding on UNIT, and the unpatched.yaml it runs on, are in the old layout
                self.assertEqual(layout.of_tree(t.root), layout.OLD)
                t.write("tools/oft/check.py", "check, with a fix\n")
                t.write(path, (t.read(path) if os.path.exists(t.path(path)) else "") + line)
                commit(t)
                got, output = self.release_check(t, d, EVENT_BASE=base)
                self.assertEqual(got["units"], [unit], output)
                self.assertEqual(sorted((r["unit"], r["part"]) for r in got["parts"] if r["check"]),
                                 [up for up in keys.wanted(facts.load(t.root)) if up[0] == unit])
                self.assertIn("units=1\n", output)
                self.assertIn("full=false\n", output)
                self.assertIn("deferred=true\n", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_owns_no_harness_for_a_project_file_no_key_reads(self):
        """A push that changes the checker and a file of a project that no content key reads -- its generated
        README.md, or the opam file an older tree has beside project.yaml, deleted -- checks no harness here and
        defers: such a push across every project would otherwise check the whole corpus with the new checker."""
        readme = "projects/json/README.md"
        opam = "projects/json/%s.opam" % names.opam_package(NEW_OPAM_STEM, "json")
        for name in ("README.md changed", "opam file deleted"):
            with self.subTest(name), tree() as t, tempfile.TemporaryDirectory() as d:
                base = self.released(t)
                if name == "README.md changed":
                    self.assertTrue(os.path.exists(t.path(readme)))
                    t.write(readme, t.read(readme) + "\nOne more line of prose.\n")
                else:
                    t.write(opam, 'opam-version: "2.0"\n')
                    base = commit(t)
                    os.remove(t.path(opam))
                t.write("tools/oft/check.py", "check, with a fix\n")
                commit(t)
                self.assertDeferred(*self.release_check(t, d, EVENT_BASE=base))

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_fails_when_it_cannot_ask_which_projects_a_push_owns(self):
        """A `python` that fails when the step asks keys.project_of, and runs this one otherwise, fails the step:
        a push that changes the checker and json's project.yaml must not own no project, and so check none of json's
        harnesses, because the question failed."""
        with tree() as t, tempfile.TemporaryDirectory() as d:
            base = self.released(t)
            t.write("tools/oft/check.py", "check, with a fix\n")
            t.write("projects/json/project.yaml", t.read("projects/json/project.yaml") + "# a comment\n")
            commit(t)
            asked = os.path.join(d, "asked")
            shim = ('#!/bin/sh\ncase "$*" in *project_of*) : > %s; exit 1 ;; esac\nexec %s "$@"\n'
                    % (shlex.quote(asked), shlex.quote(sys.executable)))
            with self.assertRaises(AssertionError):
                self.release_check(t, d, python=shim, EVENT_BASE=base)
            self.assertTrue(os.path.exists(asked))

    def pinned_push(self, t, first, extra=None, check="deferred", table=True):
        """Over t, a released tree whose first commit is first (released_copy), a base that pins, for a deferred
        check, the tree of the push after it, and that push: it changes the checker and a proof (so it would plan a
        part here), and, with extra, also writes that file, which the pinned tree does not hold.  With table the
        base's tree lists the corpus check table, as the internal repository's does, and without it the tree lists
        none, as theorem-labs/oss-verify-proofs's (whose release cut removes dev/stream/).  The base."""
        if table:
            t.write(CORPUS_TABLE, "run\trun_commit\tunit\tkey\tjob\tresult\n")
            first = commit(t)

        def change():
            t.write("tools/oft/check.py", "check, with a fix\n")
            t.write("proofs/%s/plain_halts/Proof.v" % CX_UNIT, "(* another stand-in *)\n")
        change()
        pinned = tree_digest(t, commit(t))
        git(t, "reset", "-q", "--hard", first)
        t.write("tools/oft/migration-pin.yaml", deferred_pin(pinned, check))
        base = commit(t)
        change()
        if extra:
            t.write(extra, "one more file\n")
        head = commit(t)
        self.assertEqual(tree_digest(t, head) == pinned, extra is None)
        self.assertEqual(bool(git(t, "ls-tree", base, "--", CORPUS_TABLE)), table)
        return base

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_release_check_defers_the_pinned_tree_push_on_its_merge_queue_runs(self):
        """The push of the join's merge commit (plan D12): main before it pins `check: deferred` and this very tree,
        and pr.yml's merge queue run passed each commit of the push (the queue step's answer), which held the tree to
        the corpus check table's rows or checked it.  So the step plans nothing, defers, and names those runs and the
        check of record, whatever the push changes."""
        with self.released_copy() as (t, first), tempfile.TemporaryDirectory() as d:
            base = self.pinned_push(t, first)
            got, output = self.release_check(t, d, EVENT_BASE=base, QUEUE_CHECKED="true", QUEUE_RUNS="4242")
            self.assertIsNone(got, output)
            self.assertEqual(sorted(output.splitlines()),
                             ["check_of_record=a VM run of every part at the merge commit", "deferred=true",
                              "full=false", "plan=[]", "units=0"])
            self.assertIn("### no part checked here: the tree the base pins for a deferred check (release/join)",
                          self.said)
            self.assertIn("pr.yml's merge queue runs that passed main-gate on the commits of this push: 4242", self.said)
            self.assertIn("The check of record: a VM run of every part at the merge commit", self.said)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_release_check_does_not_defer_the_pinned_tree_push_on_the_pin_alone(self):
        """The pin's check_of_record is a sentence, which defers nothing where the base lists the corpus check table:
        with no merge queue run that passed the push (a push past the queue), or an answer that names no run, the pinned
        tree's push is planned as any other push is: its own harness in full beside the checker change."""
        for queue in ({}, {"QUEUE_CHECKED": "true", "QUEUE_RUNS": ""}, {"QUEUE_CHECKED": "false", "QUEUE_RUNS": "4242"}):
            with self.subTest(**queue), self.released_copy() as (t, first), tempfile.TemporaryDirectory() as d:
                base = self.pinned_push(t, first)
                got, output = self.release_check(t, d, EVENT_BASE=base, **queue)
                self.assertEqual(got["units"], [CX_UNIT], output)
                self.assertIn("no merge queue run of pr.yml passed each commit of this push", self.said)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_release_check_does_not_defer_another_tree(self):
        """The same pin, a pushed tree with one more file: planned as today (#389), its own harness in full beside the
        checker change; a pin whose check is empty, and a dispatch, are planned as today too."""
        with self.released_copy() as (t, first), tempfile.TemporaryDirectory() as d:
            base = self.pinned_push(t, first, extra="docs/more.md")
            got, output = self.release_check(t, d, EVENT_BASE=base)
            self.assertEqual(got["units"], [CX_UNIT], output)
            self.assertNotIn("the tree the base pins", self.said)
        with self.released_copy() as (t, first), tempfile.TemporaryDirectory() as d:
            base = self.pinned_push(t, first, check="")
            got, output = self.release_check(t, d, EVENT_BASE=base)
            self.assertEqual(got["units"], [CX_UNIT], output)
        with self.released_copy() as (t, first), tempfile.TemporaryDirectory() as d:
            self.pinned_push(t, first)
            got, output = self.release_check(t, d)
            self.assertIn("full=true\n", output)
            self.assertEqual(got["units"], [CX_UNIT, UNIT], output)
        # no corpus check table in the base's tree (spec v99 R5) defers the pinned tree alone: another tree, a pin
        # without a deferred check and a dispatch are planned as above
        with self.released_copy() as (t, first), tempfile.TemporaryDirectory() as d:
            base = self.pinned_push(t, first, extra="docs/more.md", table=False)
            got, output = self.release_check(t, d, EVENT_BASE=base)
            self.assertEqual(got["units"], [CX_UNIT], output)
            self.assertNotIn("the tree the base pins", self.said)
        with self.released_copy() as (t, first), tempfile.TemporaryDirectory() as d:
            base = self.pinned_push(t, first, check="", table=False)
            got, output = self.release_check(t, d, EVENT_BASE=base)
            self.assertEqual(got["units"], [CX_UNIT], output)
        with self.released_copy() as (t, first), tempfile.TemporaryDirectory() as d:
            self.pinned_push(t, first, table=False)
            got, output = self.release_check(t, d)
            self.assertIn("full=true\n", output)
            self.assertEqual(got["units"], [CX_UNIT, UNIT], output)

    PIN_LINE = "a VM run of every part at the merge commit"

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_release_check_defers_the_pinned_tree_push_on_the_pin_s_line_where_the_base_lists_no_corpus_table(self):
        """Spec v99 R5, check c34: where the base's tree lists no dev/stream/data/corpus-checks.tsv, as
        theorem-labs/oss-verify-proofs's does not (the release cut removes dev/stream/, and its main has no merge
        queue), the pin's check_of_record line defers the push of the pinned tree.  The step plans nothing and names
        that line, with no merge queue run asked for, whatever the queue step answered: nothing, no run, or runs.  And
        the verdict step passes that answer, with the plan's own outputs and no merge queue run."""
        wf = yamlio.load_file(os.path.join(REPO, ".github", "workflows", "release-check.yml"))
        name = "every job green, and every planned harness checked"
        step = next((s for s in wf["jobs"]["release-check"]["steps"] if s.get("name") == name), None)
        self.assertIsNotNone(step, "release-check.yml's job release-check has no step named %r" % name)
        verdict = step["run"]
        for queue in ({}, {"QUEUE_CHECKED": "true", "QUEUE_RUNS": ""}, {"QUEUE_CHECKED": "false", "QUEUE_RUNS": "4242"},
                      {"QUEUE_CHECKED": "true", "QUEUE_RUNS": "4242"}):
            with self.subTest(**queue), self.released_copy() as (t, first), tempfile.TemporaryDirectory() as d:
                base = self.pinned_push(t, first, table=False)
                got, output = self.release_check(t, d, EVENT_BASE=base, **queue)
                self.assertIsNone(got, output)
                self.assertEqual(sorted(output.splitlines()),
                                 ["check_of_record=" + self.PIN_LINE, "deferred=true", "full=false", "plan=[]",
                                  "units=0"])
                self.assertIn("### no part checked here: the tree the base pins for a deferred check (release/join)",
                              self.said)
                self.assertIn("The base lists no dev/stream/data/corpus-checks.tsv, so the pin's line is the deferral",
                              self.said)
                self.assertIn("The check of record: " + self.PIN_LINE, self.said)
                self.assertNotIn("merge queue runs that passed main-gate", self.said)
                answers = dict(line.split("=", 1) for line in output.splitlines())
                # no unit of the build cluster (the plan wrote no cluster), so the marker step was skipped, and
                # CLUSTER, COVERED and UNCOVERED are empty, as the release-check verdict's own test below sets them
                r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", verdict],
                                   env=dict(os.environ, UNITS=answers["units"], FULL=answers["full"],
                                            DEFERRED=answers["deferred"], CHECK_OF_RECORD=answers["check_of_record"],
                                            QUEUE_RUNS=answers.get("queue_runs", ""), LPS_PIN="false",
                                            LPS_PIN_RESULT="skipped", PLAN_RESULT="success", CHECK_RESULT="skipped",
                                            DRAFTS_LISTED="false", DRAFTS_RESULT="skipped",
                                            CLUSTER="", COVERED="", UNCOVERED="",
                                            GITHUB_SERVER_URL="https://github.com", GITHUB_REPOSITORY="a/b"),
                                   capture_output=True, text=True)
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                self.assertIn("the check of record: " + self.PIN_LINE, r.stdout)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_release_check_defers_nothing_on_the_pin_s_line_where_the_base_lists_the_corpus_table(self):
        """The other side of the same rule: where the base's tree lists the table (the internal repository), the pin's
        line alone defers nothing, and the push of the pinned tree is deferred on passed merge queue runs only (the
        control)."""
        for case, queue, deferred in (("control: passed merge queue runs", {"QUEUE_CHECKED": "true",
                                                                           "QUEUE_RUNS": "4242"}, True),
                                      ("no queue answer", {}, False),
                                      ("a queue that checked no commit", {"QUEUE_CHECKED": "false",
                                                                          "QUEUE_RUNS": "4242"}, False)):
            with self.subTest(case=case), self.released_copy() as (t, first), tempfile.TemporaryDirectory() as d:
                base = self.pinned_push(t, first, table=True)
                got, output = self.release_check(t, d, EVENT_BASE=base, **queue)
                self.assertEqual(got is None, deferred, output)
                self.assertEqual("check_of_record=" + self.PIN_LINE in output, deferred, output)
                self.assertNotIn("the pin's line is the deferral", self.said)
                if not deferred:
                    self.assertEqual(got["units"], [CX_UNIT], output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_release_check_fails_when_the_base_s_tree_cannot_be_read_for_the_corpus_check_table(self):
        """git cannot list the base's tree for dev/stream/data/corpus-checks.tsv: the step fails, as it does for the
        pin, and never reads that as a tree with no table (which would defer on the pin's line)."""
        for table in (False, True):
            with self.subTest(table=table), self.released_copy() as (t, first), tempfile.TemporaryDirectory() as d:
                base = self.pinned_push(t, first, table=table)
                self.assertIn("the base's tree cannot be read for its corpus check table",
                              self.failed_release_check(t, d, base, ls_tree_fails=True))

    def failed_release_check(self, t, d, base, git_show_fails=False, ls_tree_fails=False):
        """release-check.yml's plan step for the push after base, which must fail: its output.  With git_show_fails,
        the step's git cannot read the base's pin blob, with ls_tree_fails it cannot list the base's tree for the corpus
        check table (and runs as git otherwise)."""
        _remote, clone = self.workflow(t, d, remote=False)
        shutil.rmtree(os.path.join(clone, "tools"))
        self.tools_at(os.path.join(clone, "tools"))
        refused = []
        if git_show_fails:
            refused.append(('"show %s:tools/oft/migration-pin.yaml"' % base, "unable to read the blob"))
        if ls_tree_fails:
            refused.append(('"ls-tree %s -- %s"' % (base, CORPUS_TABLE), "unable to read the tree"))
        if refused:
            with open(os.path.join(d, "bin", "git"), "w") as f:
                f.write('#!/bin/sh\ncase "$*" in\n%sesac\nexec %s "$@"\n'
                        % ("".join('  %s) echo "fatal: %s" >&2; exit 128 ;;\n' % row for row in refused),
                           shlex.quote(shutil.which("git"))))
            os.chmod(os.path.join(d, "bin", "git"), 0o755)
        with self.assertRaises(AssertionError) as raised:
            self.run_step(d, "release-check.yml", clone, EVENT_BASE=base, GITHUB_EVENT_NAME="push")
        return str(raised.exception)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_release_check_fails_a_deferred_pin_of_another_word(self):
        """A pin's `check` is read exactly: another word, or `deferred` with a blank, fails the step."""
        for check in ("later", "deferred ", " deferred"):
            with self.subTest(check=check), self.released_copy() as (t, first), tempfile.TemporaryDirectory() as d:
                base = self.pinned_push(t, first, check=check)
                self.assertIn("neither deferred nor empty", self.failed_release_check(t, d, base))

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_release_check_fails_when_the_base_s_pin_cannot_be_read(self):
        """The base's tree lists the pin and git cannot read its blob: the step fails, rather than plan the push as if
        nothing were pinned (for the join's push, every part of every unit on hosted runners)."""
        with self.released_copy() as (t, first), tempfile.TemporaryDirectory() as d:
            base = self.pinned_push(t, first)
            self.assertIn("the base's migration pin cannot be read",
                          self.failed_release_check(t, d, base, git_show_fails=True))

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_plans_by_key_for_a_change_to_tools_no_check_opens(self):
        """A change under tools/ to files keys.NOT_THE_CHECKER names (the lint, the planner, the tests) leaves
        keys.checker as it was, so the step plans by key, and a commit that changes nothing else plans no proof:
        every such commit used to re-check every part."""
        for paths in (("tools/oft/lint.py",), ("tools/oft/plan.py", "tools/oft/tests/test_x.py")):
            with self.subTest(paths=paths), self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
                for p in paths:
                    t.write(p, "# changed\n")
                commit(t)
                got, output = self.release_check(t, d, EVENT_BASE=base)
                self.assertEqual((got["units"], got["jobs"]), ([], []), output)
                self.assertIn("units=0\n", output)
                self.assertIn("full=false\n", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_defers_when_the_checker_id_cannot_be_computed(self):
        """A base with no tools/oft/ has no checker id (keys.NoKey): a push fails closed to no hosted check, and the
        publishing gate's run."""
        with self.released_copy() as (t, first), tempfile.TemporaryDirectory() as d:
            shutil.rmtree(t.path("tools", "oft"))
            base = commit(t)
            git(t, "checkout", first, "--", "tools")
            commit(t)
            self.assertDeferred(*self.release_check(t, d, EVENT_BASE=base))

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_defers_when_neither_checker_id_can_be_computed(self):
        """Both ids failing must not read as two equal ids (an empty string each): a `python` that fails whenever it
        is asked for keys.checker, and runs this one otherwise, defers the push."""
        with self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
            t.write("tools/oft/lint.py", "# changed\n")
            commit(t)
            shim = ('#!/bin/sh\ncase "$*" in *keys.checker*) echo "no checker id" >&2; exit 1 ;; esac\n'
                    'exec %s "$@"\n' % shlex.quote(sys.executable))
            self.assertDeferred(*self.release_check(t, d, python=shim, EVENT_BASE=base))

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_plans_no_proof_for_a_workflow_only_commit(self):
        """A commit under .github/workflows/, alone or with a CHANGELOG note (the shape of the commit that carries
        this router to the public repository), plans no proof: pr.yml's run of the same push runs the tools' own
        tests, which read these workflow files, and the controls in full for any change under .github/."""
        for paths in ((".github/workflows/release-check.yml",),
                      (".github/workflows/release-check.yml", "CHANGELOG.md")):
            with self.subTest(paths=paths), self.released_copy({p: "# a note\n" for p in paths}) as (t, base), \
                    tempfile.TemporaryDirectory() as d:
                for p in paths:
                    t.write(p, "# a note, changed\n")
                commit(t)
                got, output = self.release_check(t, d, EVENT_BASE=base)
                self.assertEqual((got["units"], got["jobs"]), ([], []), output)
                self.assertIn("units=0\n", output)
                self.assertIn("full=false\n", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_plans_nothing_for_a_push_the_merge_queue_checked_with_these_tools(self):
        """A push whose every commit passed pr.yml's merge queue run on its own parent (the queue step's answer), and
        whose tools are the ones each of those runs planned with, was planned and checked there with the same keys:
        the plan names no part and names those runs (one commit, and a batch of two).  A push that takes the full plan
        (a change to the checker, or to keys.py, which defines it) is checked here in full whatever the queue found.
        A change to tools/ outside the checker: test_a_push_the_merge_queue_checked_keeps_its_credit_only_for_tools_no_
        plan_opens."""
        proof = "proofs/%s/plain_halts/Proof.v" % CX_UNIT
        for checked, runs, commits in (("true", "11", 1), ("true", "11 12", 2), ("false", "", 1), ("", "", 1)):
            with self.subTest(checked=checked, commits=commits), self.released_copy() as (t, base), \
                    tempfile.TemporaryDirectory() as d:
                for n in range(commits):
                    t.write(proof, "(* another stand-in, %d *)\n" % n)
                    commit(t)
                got, output = self.release_check(t, d, EVENT_BASE=base, QUEUE_CHECKED=checked, QUEUE_RUNS=runs)
                if checked == "true":
                    self.assertIsNone(got, output)
                    self.assertEqual(sorted(output.splitlines()),
                                     ["deferred=false", "full=false", "plan=[]", "queue_runs=" + runs, "units=0"])
                else:
                    # the queue step did not answer true: the push is planned by its own change
                    self.assertEqual(got["units"], [CX_UNIT], output)
                    self.assertNotIn("queue_runs=", output)
        for name, path, text in (("the checker", "tools/oft/check.py", "check, with a fix\n"),
                                 ("keys.py", "tools/oft/keys.py", "keys, with a narrower checker\n")):
            with self.subTest(change=name), self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
                t.write(path, text)
                commit(t)
                self.assertDeferred(*self.release_check(t, d, EVENT_BASE=base, QUEUE_CHECKED="true",
                                                        QUEUE_RUNS="11"))

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_a_push_the_merge_queue_checked_keeps_its_credit_only_for_tools_no_plan_opens(self):
        """The cases of test_the_release_check_plan_step_plans_nothing_for_a_push_the_merge_queue_checked_with_these_
        tools that change tools/ outside the checker, a test of their own so that neither takes 30 s: a change to
        files of tools/ that neither a check nor a plan opens keeps the queue's credit, and a change to the planner is
        planned here by key with this commit's tools, since the queue planned with the parent's planner; so is a push
        whose tools/ changed in one commit and back in the next."""
        proof = "proofs/%s/plain_halts/Proof.v" % CX_UNIT
        # a change to files of tools/ that neither a check nor a plan opens keeps the queue's credit: the lint, and
        # lint-exceptions.yaml, whose licence-pending rows #679 dropped (run 41545320386 re-checked 28 harnesses)
        for path in ("tools/oft/lint-exceptions.yaml", "tools/oft/lint.py", "tools/oft/tests/test_x.py"):
            with self.subTest(keeps=path), self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
                t.write(path, "# changed, and read by no check and no plan\n")
                t.write(proof, "(* another stand-in *)\n")
                commit(t)
                got, output = self.release_check(t, d, EVENT_BASE=base, QUEUE_CHECKED="true", QUEUE_RUNS="11")
                self.assertIsNone(got, output)
                self.assertEqual(sorted(output.splitlines()),
                                 ["deferred=false", "full=false", "plan=[]", "queue_runs=11", "units=0"])
        # the planner (plan.PLANNER: __main__.py's cmd_plan, plan.py, pack.py) is no part of the checker, but a plan
        # runs it: a change to it is planned here by key.  The list lives in plan.py, outside the checker, so that
        # setting it re-keys no unit; plan.py is in it, so changing the list loses the credit too.
        self.assertEqual(plan.PLANNER, ("tools/oft/__main__.py", "tools/oft/plan.py", "tools/oft/pack.py"))
        self.assertFalse(hasattr(keys, "PLANNER"))
        for path in plan.PLANNER:
            self.assertTrue(keys.not_the_checker(path), path)
            with self.subTest(planner=path), self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
                t.write(path, "# a planner, with a new rule\n")
                commit(t)
                got, output = self.release_check(t, d, EVENT_BASE=base, QUEUE_CHECKED="true", QUEUE_RUNS="11")
                self.assertIsNotNone(got, output)
                self.assertIn("full=false\n", output)
                self.assertNotIn("queue_runs=", output)
        with self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
            had = os.path.exists(t.path("tools/oft/plan.py"))
            planner = open(t.path("tools/oft/plan.py")).read() if had else None
            t.write("tools/oft/plan.py", "# a planner, with a new rule\n")
            commit(t)
            if had:
                t.write("tools/oft/plan.py", planner)
            else:
                os.remove(t.path("tools/oft/plan.py"))
            t.write(proof, "(* another stand-in *)\n")
            commit(t)
            got, output = self.release_check(t, d, EVENT_BASE=base, QUEUE_CHECKED="true", QUEUE_RUNS="11 12")
            self.assertEqual(got["units"], [CX_UNIT], output)
            self.assertNotIn("queue_runs=", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_a_push_that_drops_plan_py_from_the_planner_and_changes_it_loses_the_queue_credit(self):
        """same_tools reads plan.PLANNER from the commit's own plan.py, for both sides of its comparison.  A push that
        takes plan.py out of the list and changes it in the same push would then digest both sides without it, and
        keep the credit for a planner change; planned_tools keeps tools/oft/plan.py by name, so it is planned by key.
        The `python` here runs the step with a PLANNER that lacks plan.py, as such a push's plan.py would."""
        proof = "proofs/%s/plain_halts/Proof.v" % CX_UNIT
        with self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
            t.write("tools/oft/plan.py", "# a planner, with a new rule, no longer in its own list\n")
            t.write(proof, "(* another stand-in *)\n")
            commit(t)
            site = os.path.join(d, "site")
            os.mkdir(site)
            with open(os.path.join(site, "sitecustomize.py"), "w") as f:
                f.write("try:\n    from oft import plan\nexcept ImportError:\n    pass\nelse:\n"
                        "    plan.PLANNER = tuple(p for p in plan.PLANNER if p != 'tools/oft/plan.py')\n")
            shim = ('#!/bin/sh\nPYTHONPATH=%s${PYTHONPATH:+:$PYTHONPATH} exec %s "$@"\n'
                    % (shlex.quote(site), shlex.quote(sys.executable)))
            got, output = self.release_check(t, d, python=shim, EVENT_BASE=base, QUEUE_CHECKED="true",
                                             QUEUE_RUNS="11")
            self.assertIsNotNone(got, output)
            self.assertEqual(got["units"], [CX_UNIT], output)
            self.assertNotIn("queue_runs=", output)

    # A stand-in for pack.cluster_units, whose tables name real units and none of the fixture's, and the id of the
    # repository whose release-check plan step takes the units it names out of plan.json (GITHUB_REPOSITORY_ID)
    CLUSTER_WHY = "its hosted check took 300 minutes in run 1 (finished), over the 240 a hosted job may take"
    INTERNAL_ID = "1425069221"

    def cluster_python(self, d, *units):
        """The text of a `python` that runs this one with pack.cluster_units naming each of UNITS that has a proof,
        with CLUSTER_WHY, in every interpreter that can import oft (a sitecustomize in d/site)."""
        site = os.path.join(d, "site")
        os.makedirs(site, exist_ok=True)
        with open(os.path.join(site, "sitecustomize.py"), "w") as f:
            f.write("try:\n    from oft import pack\nexcept ImportError:\n    pass\nelse:\n"
                    "    pack.cluster_units = lambda proved, *a, **k: {u: %r for u in sorted(proved) if u in %r}\n"
                    % (self.CLUSTER_WHY, units))
        return ('#!/bin/sh\nPYTHONPATH=%s${PYTHONPATH:+:$PYTHONPATH} exec %s "$@"\n'
                % (shlex.quote(site), shlex.quote(sys.executable)))

    @staticmethod
    def outputs_of(output):
        """{name: value} of the step's GITHUB_OUTPUT lines."""
        return dict(line.split("=", 1) for line in output.splitlines())

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_leaves_a_unit_of_the_build_cluster_to_the_marker_on_its_commit(self):
        """In the internal repository, a planned unit no hosted job can check in the time it may run (the plan's
        `cluster`) leaves plan.json, so no check job starts for it, and the step names it in `cluster`, with its
        reason and its parts as the plan wrote them, `check` fields and all, beside keys.checker of the commit, which
        the marker on it must name.  A manual start of that one unit (c5's) is no full plan of nothing: it is planned,
        and `units` is 0.  A push the merge queue checked plans nothing, here too, and names no unit of the cluster."""
        with self.released_copy() as (t, _base):
            for name, env, left in (("a manual start of the one unit", dict(UNITS=CX_UNIT), []),
                                    ("a dispatch of every unit", {}, [UNIT])):
                with self.subTest(case=name), tempfile.TemporaryDirectory() as d:
                    got, output = self.release_check(t, d, python=self.cluster_python(d, CX_UNIT),
                                                     GITHUB_REPOSITORY_ID=self.INTERNAL_ID,
                                                     GITHUB_REF="refs/heads/legion/a-branch", **env)
                    outputs = self.outputs_of(output)
                    self.assertEqual(got["units"], left, output)
                    self.assertNotIn(CX_UNIT, " ".join(j["units"] for j in got["jobs"]).split())
                    self.assertEqual((outputs["units"], outputs["full"]), (str(len(left)), "true"))
                    cluster = json.loads(outputs["cluster"])
                    self.assertEqual(cluster, [{"unit": CX_UNIT, "reason": self.CLUSTER_WHY, "parts": [
                        {k: p[k] for k in ("unit", "part", "key", "check", "components")}
                        for p in got["parts"] if p["unit"] == CX_UNIT]}])
                    self.assertIn(True, [p["check"] for p in cluster[0]["parts"]])
                    self.assertEqual(outputs["checker"], keys.checker(t.root, "HEAD"))
                    self.assertIn("### checked on the build cluster, not here: 1\n- %s: %s\n"
                                  % (CX_UNIT, self.CLUSTER_WHY), self.said)
        with self.released_copy() as (t, base), tempfile.TemporaryDirectory() as d:
            t.write("proofs/%s/plain_halts/Proof.v" % CX_UNIT, "(* another stand-in *)\n")
            commit(t)
            got, output = self.release_check(t, d, python=self.cluster_python(d, CX_UNIT),
                                             GITHUB_REPOSITORY_ID=self.INTERNAL_ID, EVENT_BASE=base,
                                             QUEUE_CHECKED="true", QUEUE_RUNS="11")
            self.assertIsNone(got, output)
            self.assertEqual(sorted(output.splitlines()),
                             ["deferred=false", "full=false", "plan=[]", "queue_runs=11", "units=0"])

    def test_the_release_check_verdict_reads_no_answer_it_cannot_read(self):
        """release-check's one required check, run as GitHub runs it: it passes a plan that named parts only when the
        check passed, a plan of nothing only when no check ran, merge queue runs only with nothing planned, and a
        deferral only with no full plan and no merge queue runs; an empty or other answer of the plan fails it.  A unit
        of the build cluster (the plan's `cluster`, in the internal repository) counts as checked when the marker step
        found the marker on the commit to cover it, and fails the run, with that step's line, when it did not."""
        path = os.path.join(REPO, ".github", "workflows", "release-check.yml")
        if not os.path.exists(path):
            self.skipTest("no .github/workflows/release-check.yml beside tools/oft")
        wf = yamlio.load_file(path)
        self.assertEqual(wf["jobs"]["plan"]["outputs"]["deferred"], "${{ steps.plan.outputs.deferred }}")
        self.assertEqual((wf["jobs"]["plan"]["outputs"]["cluster"], wf["jobs"]["plan"]["outputs"]["checker"]),
                         ("${{ steps.plan.outputs.cluster }}", "${{ steps.plan.outputs.checker }}"))
        job = wf["jobs"]["release-check"]
        self.assertEqual(" ".join(job["if"].split()), "always()")
        step = next(s for s in job["steps"] if s.get("name") == "every job green, and every planned harness checked")
        self.assertIs(step, job["steps"][-1])
        self.assertEqual(step["env"], {"UNITS": "${{ needs.plan.outputs.units }}",
                                       "FULL": "${{ needs.plan.outputs.full }}",
                                       "DEFERRED": "${{ needs.plan.outputs.deferred }}",
                                       "CHECK_OF_RECORD": "${{ needs.plan.outputs.check_of_record }}",
                                       "QUEUE_RUNS": "${{ needs.plan.outputs.queue_runs }}",
                                       "PLAN_RESULT": "${{ needs.plan.result }}",
                                       "CHECK_RESULT": "${{ needs.check.result }}",
                                       "LPS_PIN": "${{ needs.plan.outputs.lps_pin }}",
                                       "LPS_PIN_RESULT": "${{ needs.lps_pin.result }}",
                                       "DRAFTS_LISTED": "${{ needs.plan.outputs.draft_legs != '[]' }}",
                                       "DRAFTS_RESULT": "${{ needs.fetch-drafts.result }}",
                                       "CLUSTER": "${{ needs.plan.outputs.cluster }}",
                                       "COVERED": "${{ steps.marker.outputs.covered }}",
                                       "UNCOVERED": "${{ steps.marker.outputs.uncovered }}"})

        def verdict(**env):
            # no draft listed, so fetch-drafts was skipped, as the step's own fetch-drafts check requires; and
            # no release.yaml, toolchain/ or theories/ file changed, so the LPS pin job was skipped (its own cases are
            # in test_workflow_verdicts.LpsPinTest); no unit of the build cluster, so the marker step was skipped
            base = dict(UNITS="0", FULL="false", DEFERRED="false", CHECK_OF_RECORD="", QUEUE_RUNS="",
                        LPS_PIN="false", LPS_PIN_RESULT="skipped",
                        PLAN_RESULT="success", CHECK_RESULT="skipped", DRAFTS_LISTED="false", DRAFTS_RESULT="skipped",
                        CLUSTER="", COVERED="", UNCOVERED="",
                        GITHUB_SERVER_URL="https://github.com", GITHUB_REPOSITORY="example/repository")
            base.update(env)
            with tempfile.TemporaryDirectory() as d:
                summary = os.path.join(d, "summary")
                r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", step["run"]],
                                   env=dict(os.environ, GITHUB_STEP_SUMMARY=summary, **base), capture_output=True,
                                   text=True)
                said = r.stdout + r.stderr
                if os.path.exists(summary):
                    with open(summary) as f:
                        said += f.read()
            return r.returncode, said
        # one made-up unit of the build cluster, as the plan step names it, and the marker step's line for it when the
        # marker on the commit does not cover it
        long = "acme/long_fuzzer"
        cluster = json.dumps([{"unit": long, "reason": "its hosted check took 300 minutes in run 1 (finished), over "
                                                       "the 240 a hosted job may take", "parts": []}])
        line = ("build cluster: acme/long_fuzzer is not covered: no marker was read for commit %s (no VM evidence "
                "comment of the App's for it, or its comments cannot be read) (%s: no VM evidence comment of the "
                "App's for it, or its comments cannot be read). Run ossv-queue-check --commit %s, then gh run rerun "
                "1 --failed. A merger runs it from its issue pod, under the merger's rules in "
                ".legion/roles/merger.md." % (("c" * 40,) * 3))
        covered = dict(CLUSTER=cluster, COVERED=json.dumps([long]), UNCOVERED="{}")
        uncovered = dict(CLUSTER=cluster, COVERED="[]", UNCOVERED=json.dumps({long: line}))
        for name, env in (("nothing planned", {}), ("planned and checked", dict(UNITS="3", CHECK_RESULT="success")),
                          ("a full plan checked", dict(UNITS="3", FULL="true", CHECK_RESULT="success")),
                          ("the queue checked it", dict(QUEUE_RUNS="11 12")),
                          ("deferred, nothing planned", dict(DEFERRED="true")),
                          ("deferred, own harnesses checked",
                           dict(DEFERRED="true", UNITS="1", CHECK_RESULT="success")),
                          # the push of the tree main before it pins with a deferred check (plan D12)
                          ("the pinned tree, deferred to its check of record",
                           dict(DEFERRED="true", CHECK_OF_RECORD="a VM run of every part")),
                          # the release line's drafts: listed and fetched
                          ("a draft listed and fetched", dict(UNITS="3", CHECK_RESULT="success", DRAFTS_LISTED="true",
                                                              DRAFTS_RESULT="success")),
                          # a change to the pins or theories/ the LPS pin job held to them
                          ("the pins or theories/ changed and held", dict(LPS_PIN="true", LPS_PIN_RESULT="success")),
                          # a manual start of one unit of the build cluster (c5): no check job, and the marker on the
                          # commit covers it
                          ("a full plan of one unit of the build cluster, covered", dict(FULL="true", **covered)),
                          ("a unit of the build cluster covered, and one checked here",
                           dict(UNITS="1", CHECK_RESULT="success", **covered))):
            with self.subTest(case=name):
                rc, out = verdict(**env)
                self.assertEqual(rc, 0, out)
                deferral = "the publishing gate's run on the release commit" in out
                self.assertEqual(deferral, env.get("DEFERRED") == "true" and not env.get("CHECK_OF_RECORD"), out)
                self.assertEqual("the check of record: a VM run of every part" in out, "CHECK_OF_RECORD" in env, out)
                self.assertEqual("and 1 of the build cluster covered by the marker on this commit" in out,
                                 "CLUSTER" in env, out)
        # the same unit not covered: the run fails with the marker step's line for it, in the log and the summary
        for name, env in (("a full plan", dict(FULL="true", **uncovered)),
                          ("beside a unit checked here", dict(UNITS="1", CHECK_RESULT="success", **uncovered))):
            with self.subTest(case="a unit of the build cluster not covered: " + name):
                rc, out = verdict(**env)
                self.assertEqual(rc, 1, out)
                self.assertIn("::error::" + line, out.splitlines())
                self.assertIn(line, out.splitlines())
                self.assertNotIn("harnesses checked", out)
        for name, env in (("the plan failed", dict(PLAN_RESULT="failure")), ("no units answer", dict(UNITS="")),
                          ("units not a count", dict(UNITS="x")), ("no full answer", dict(FULL="")),
                          ("no deferred answer", dict(DEFERRED="")), ("a deferred answer of another word",
                                                                      dict(DEFERRED="yes")),
                          ("deferred with a full plan", dict(DEFERRED="true", FULL="true", UNITS="2",
                                                             CHECK_RESULT="success")),
                          ("deferred with merge queue runs", dict(DEFERRED="true", QUEUE_RUNS="11")),
                          ("deferred, a check that failed", dict(DEFERRED="true", UNITS="1", CHECK_RESULT="failure")),
                          ("the pinned tree deferred, yet a part planned",
                           dict(DEFERRED="true", CHECK_OF_RECORD="a VM run", UNITS="1", CHECK_RESULT="success")),
                          ("a full plan of nothing", dict(FULL="true")),
                          ("a check that failed", dict(UNITS="3", CHECK_RESULT="failure")),
                          ("a check that did not run", dict(UNITS="3", CHECK_RESULT="skipped")),
                          ("a check with nothing planned", dict(CHECK_RESULT="success")),
                          ("queue runs with parts planned", dict(QUEUE_RUNS="11", UNITS="2", CHECK_RESULT="success")),
                          ("queue runs with a full plan", dict(QUEUE_RUNS="11", FULL="true", UNITS="2",
                                                               CHECK_RESULT="success")),
                          ("a garbled run list", dict(QUEUE_RUNS="11 x")),
                          ("a draft listed, its fetch failed", dict(DRAFTS_LISTED="true", DRAFTS_RESULT="failure")),
                          ("a draft listed, its fetch did not run", dict(DRAFTS_LISTED="true", DRAFTS_RESULT="skipped")),
                          ("no draft listed, yet fetch-drafts ran", dict(DRAFTS_RESULT="success")),
                          ("no lps_pin answer", dict(LPS_PIN="")),
                          # #2360's shape on the push path: a theories/ change no job compiled
                          ("the pins or theories/ changed, nothing held them", dict(LPS_PIN="true")),
                          ("the pins or theories/ changed, the LPS pin job failed", dict(LPS_PIN="true",
                                                                                         LPS_PIN_RESULT="failure")),
                          ("no release.yaml, toolchain/ or theories/ change, yet the LPS pin job ran",
                           dict(LPS_PIN_RESULT="success")),
                          # the build cluster's units and the marker step's verdict must agree
                          ("a unit of the build cluster the marker step did not judge",
                           dict(FULL="true", CLUSTER=cluster)),
                          ("a verdict on no unit of the build cluster",
                           dict(COVERED=json.dumps([long]), UNCOVERED="{}")),
                          ("a verdict on another unit",
                           dict(FULL="true", CLUSTER=cluster, COVERED='["acme/other_fuzzer"]', UNCOVERED="{}")),
                          ("a verdict that is no list", dict(FULL="true", CLUSTER=cluster, COVERED="acme/long_fuzzer",
                                                             UNCOVERED="{}")),
                          ("a cluster that is no list", dict(FULL="true", CLUSTER="acme/long_fuzzer", **{
                              k: v for k, v in covered.items() if k != "CLUSTER"}))):
            with self.subTest(case=name):
                self.assertEqual(verdict(**env)[0], 1)


# {name of a test of PlanCase: the class that runs it}, as the classes below claim them (runs)
RUNS = {}


def runs(*names):
    """A class decorator for a test class of PlanCase: the class runs the tests of PlanCase named and no other of them.
    unittest's loader collects a test_ name only where the class's attribute is callable, so each other test is None
    in the class.  A name that is no test of PlanCase fails, and so does a test another class runs already: no test is
    lost, and none runs twice."""
    def decorate(cls):
        tests = {name for name in dir(PlanCase) if name.startswith("test")}
        for name in names:
            if name not in tests:
                raise AssertionError("%s runs %s, which is no test of PlanCase" % (cls.__name__, name))
            if name in RUNS:
                raise AssertionError("%s runs %s, which %s runs already" % (cls.__name__, name, RUNS[name]))
            RUNS[name] = cls.__name__
        for name in tests - set(names):
            setattr(cls, name, None)
        return cls
    return decorate


@runs("test_the_pr_plan_step_checks_a_changed_proof_whatever_check_results_holds",
      "test_run_step_lets_a_caller_set_the_repository",
      "test_the_lint_job_takes_the_plan_job_s_base_and_lists_the_same_paths",
      "test_an_unavailable_background_base_fails_lint_before_its_readers",
      "test_the_prefetched_base_keeps_head_s_lazy_blob_reads_for_the_strip_check",
      "test_the_prefetched_base_reuses_restored_blobs_for_its_sparse_worktree",
      "test_a_push_of_changelog_md_alone_plans_nothing_and_starts_every_slow_job",
      "test_a_merge_queue_group_that_changes_one_unit_plans_that_unit",
      "test_a_merge_group_checks_controls_inputs_against_its_entry_ahead_not_main",
      "test_a_push_with_no_base_to_compare_with_plans_every_part",
      "test_a_merge_queue_group_whose_base_cannot_be_fetched_fails")
class PlanStep(PlanCase, unittest.TestCase):
    """pr.yml's keys job's plan step alone (run_step), its lint job's base step, and its plan job for a push to main
    and a merge queue group, with the keys job's plan step, run as GitHub runs them (pr_job)."""


@runs("test_unread_legs_pack_the_fuzz_targets_a_change_touches")
class PlanUnreadLegs(PlanCase, unittest.TestCase):
    """The unread-tables legs pr.yml's reach step packs for the fuzz targets a change touches."""


@runs("test_unread_legs_pack_the_fuzz_targets_of_a_wide_change")
class PlanUnreadLegsWide(PlanCase, unittest.TestCase):
    """The unread-tables legs pr.yml's reach step packs for a change that touches thousands of fuzz targets."""


@runs("test_every_cluster_leg_runs_in_a_push_and_a_merge_queue_group_whatever_the_change",
      "test_a_cluster_suite_whose_file_the_tree_does_not_hold_runs_nothing")
class PlanCluster(PlanCase, unittest.TestCase):
    """The cluster suites of pr.yml's reach step: every leg of each file of its table, in a push and a merge queue group
    whatever the change, and the legs of a tree that holds one file of the table, or none."""


@runs("test_on_a_pull_request_each_cluster_suite_runs_for_a_file_its_row_reads_and_only_then")
class PlanClusterPullRequest(PlanCase, unittest.TestCase):
    """The cluster suites of pr.yml's reach step on a pull request of this repository: each file's legs by the paths of
    its row, and every row's for a change to the cluster_tests job."""


@runs("test_a_run_that_starts_every_slow_job_hands_stream_tools_the_rows_under_dev_stream_alone",
      "test_a_tree_without_dev_stream_runs_no_stream_tools_job")
class PlanStreamTools(PlanCase, unittest.TestCase):
    """The stream_tools job pr.yml's reach step starts in a push and a merge queue group, with the rows under
    dev/stream/ alone, and does not start in a tree without dev/stream/."""


@runs("test_the_gateway_model_jobs_run_in_a_merge_queue_group_that_touches_what_they_read_and_only_there",
      "test_a_change_to_the_gateway_model_inputs_alone_runs_the_gateway_model_jobs",
      "test_the_route_step_fails_where_a_row_of_the_gateway_model_inputs_does_not_compile",
      "test_a_change_to_pr_yml_runs_the_gateway_model_jobs_only_when_it_changes_them",
      "test_a_checker_repin_runs_the_gateway_model_jobs_and_a_runner_repin_alone_does_not",
      "test_the_gateway_model_jobs_are_skipped_on_every_event_in_a_tree_without_the_model",
      "test_the_route_step_fails_where_the_tree_holds_the_gateway_model_and_no_row_of_its_inputs",
      "test_a_base_blob_the_remote_lost_fails_the_route_job_at_its_one_fetch",
      "test_the_route_step_runs_the_group_s_base_s_route_script",
      "test_the_gateway_model_route_installs_the_base_s_pins_and_only_where_it_runs_the_base_s_script",
      "test_the_route_step_runs_the_gateway_model_jobs_where_the_group_s_base_has_no_route_script")
class PlanGateway(PlanCase, unittest.TestCase):
    """gateway-model-group.yml's route job, run as GitHub runs it (gateway_answer): which changes of a merge queue
    group run the model gateway's jobs, a change to pr.yml and a repin of an image among them; where the tree holds
    no model, and where the base's rows are missing or hold none; the one fetch of the base's blobs; and the group's
    base's route script it runs, the base's pins it installs, and the jobs it runs where the base holds no route
    script."""


@runs("test_the_release_check_plan_step_checks_every_part_of_each_harness_with_a_proof_or_a_finding",
      "test_the_release_check_plan_step_plans_findings_in_a_tree_with_no_proofs",
      "test_the_release_check_plan_step_plans_nothing_for_a_changelog_or_docs_only_commit",
      "test_the_release_check_plan_step_checks_the_one_unit_whose_proof_changed",
      "test_the_release_check_plan_step_leaves_a_change_through_shared_files_to_the_release_gate",
      "test_the_release_check_plan_step_leaves_a_unit_of_the_build_cluster_to_the_marker_on_its_commit",
      "test_the_release_check_verdict_reads_no_answer_it_cannot_read")
class PlanReleaseCheck(PlanCase, unittest.TestCase):
    """release-check.yml's plan step, run as GitHub runs it (release_check): what a push, and a dispatch, check
    here, and a unit of the build cluster, which it leaves to the marker on its commit; and the verdict of its
    required check."""


@runs("test_the_release_check_plan_step_plans_nothing_for_a_release_version_and_date",
      "test_the_release_check_plan_step_defers_a_new_checker_pin",
      "test_the_release_check_plan_step_runs_no_check_for_a_push_that_changes_shared_tooling",
      "test_the_release_check_plan_step_checks_its_own_harness_in_full_beside_shared_tooling",
      "test_the_release_check_plan_step_checks_a_project_in_full_beside_shared_tooling_for_a_file_a_key_reads",
      "test_the_release_check_plan_step_owns_no_harness_for_a_project_file_no_key_reads",
      "test_the_release_check_plan_step_fails_when_it_cannot_ask_which_projects_a_push_owns",
      "test_the_release_check_plan_step_plans_by_key_for_a_change_to_tools_no_check_opens",
      "test_the_release_check_plan_step_defers_when_the_checker_id_cannot_be_computed",
      "test_the_release_check_plan_step_defers_when_neither_checker_id_can_be_computed",
      "test_the_release_check_plan_step_plans_no_proof_for_a_workflow_only_commit")
class PlanReleaseCheckDefer(PlanCase, unittest.TestCase):
    """release-check.yml's plan step for a push that changes what every key holds and no harness's own file: the
    release's version and date, the checker pin and shared tooling; beside shared tooling, for a harness's own file
    and for a project's file that a key reads, which it checks in full, and for a project's file that no key reads,
    which it defers, and where it cannot ask which projects a push owns; and for a change to tools/ that no check
    opens, where the checker id cannot be computed, and for a commit of workflows alone."""


@runs("test_release_check_defers_the_pinned_tree_push_on_its_merge_queue_runs",
      "test_release_check_does_not_defer_the_pinned_tree_push_on_the_pin_alone",
      "test_release_check_does_not_defer_another_tree", "test_release_check_fails_a_deferred_pin_of_another_word",
      "test_release_check_fails_when_the_base_s_pin_cannot_be_read",
      "test_the_release_check_plan_step_plans_nothing_for_a_push_the_merge_queue_checked_with_these_tools",
      "test_a_push_that_drops_plan_py_from_the_planner_and_changes_it_loses_the_queue_credit")
class PlanReleaseCheckPin(PlanCase, unittest.TestCase):
    """release-check.yml's plan step for the tree a migration pin defers, and for a pin it cannot read or whose check
    is another word; and for a push the merge queue checked, and for one whose plan.py takes itself out of the
    planner."""


@runs("test_a_push_the_merge_queue_checked_keeps_its_credit_only_for_tools_no_plan_opens")
class PlanReleaseCheckQueueCredit(PlanCase, unittest.TestCase):
    """release-check.yml's plan step for a push the merge queue checked that changes tools/ outside the checker."""


@runs("test_release_check_defers_the_pinned_tree_push_on_the_pin_s_line_where_the_base_lists_no_corpus_table",
      "test_release_check_defers_nothing_on_the_pin_s_line_where_the_base_lists_the_corpus_table",
      "test_release_check_fails_when_the_base_s_tree_cannot_be_read_for_the_corpus_check_table")
class PlanReleaseCheckPinTable(PlanCase, unittest.TestCase):
    """release-check.yml's plan step for the tree a migration pin defers, where the base's tree lists no corpus check
    table, where it lists one, and where git cannot list that tree."""


@runs("test_a_plan_on_the_plan_job_s_sparse_checkout_lists_the_same_lemma_units",
      "test_a_lemma_library_is_packed_and_sized_as_a_proof_library",
      "test_a_job_lists_its_whole_programs_with_a_list_of_top_lemmas",
      "test_the_plan_lists_a_whole_program_with_no_statement_as_a_build_part",
      "test_a_lemma_library_with_a_long_cluster_reading_is_routed_to_the_cluster",
      "test_a_job_of_two_checker_images_names_each_sorted_by_image",
      "test_a_harness_at_its_own_checker_changes_no_job_but_its_checkers",
      "test_a_job_holding_paintcmap_gets_the_8_cpus_the_table_gives_it",
      "test_the_plan_names_each_planned_unit_whose_verdict_comes_from_the_build_cluster",
      "test_a_job_with_no_build_unit_names_no_checker",
      "test_a_job_of_one_checker_image_names_it_with_its_check_units",
      "test_each_job_lists_its_units_with_a_proof",
      "test_a_limited_unit_without_a_proof_leaves_its_job_at_every_cpu")
class PlanJobs(PlanCase, unittest.TestCase):
    """The jobs of a plan, in this process: each job's units, checkers and CPUs, the lemma units it lists and packs, and
    the units it leaves to the build cluster.  With them Plan took over the 60 s a class has alone on the pool's 16-CPU
    runner (Dispatch issue OSSV-1395; class-times.tsv's header has the seconds)."""


@runs(*sorted(name for name in dir(PlanCase) if name.startswith("test") and name not in RUNS))
class Plan(PlanCase, unittest.TestCase):
    """The tests of PlanCase that no class above runs: the plan itself, in this process, and plan-drop."""


class PlanDeferredCase:
    """The tables, plans and runs of PlanDeferred's and PlanDeferredRunCommits' tests.  It is no test class itself."""

    RUN = "qc-test-r1"
    # the job of each row of RUN: a build-cluster run, cluster/<run>, as the table's writer names one
    JOB = "cluster/20261120t092614z-64cf2f"
    # the rows the table held when the corpus_rows job came, which that job never recomputed
    BEFORE = (("old/fuzz_old", "d" * 64, "pass"),)

    @classmethod
    def table(cls, rows, commit, before=BEFORE, before_commit=None, job=JOB):
        """The corpus check table's text: a comment, the header, the rows `before`, then one row of RUN for each
        (unit, key, result) of `rows`, each with `commit` as its run_commit (the rows `before` with `before_commit`,
        unless None) and `job` as its job (the rows `before` with JOB), or `-` for a row that is not-attempted, as the
        writer writes it."""
        return "# a stand-in corpus check table\n" + "\t".join(plan.CORPUS_COLUMNS) + "\n" + "".join(
            "\t".join((cls.RUN, at, unit, key, "-" if result == "not-attempted" else named, result)) + "\n"
            for at, named, (unit, key, result) in [(before_commit or commit, cls.JOB, row) for row in before]
            + [(commit, job, row) for row in rows])

    @classmethod
    def before_job(cls, commit, before=BEFORE):
        """The count and the sha256 of the rows `before` as table() writes them at `commit`, in the form of
        plan.CORPUS_BEFORE_JOB: each row's cells joined by tabs and ended by a newline, in table order, as UTF-8."""
        rows = "".join(cls.table((), commit, before).splitlines(True)[2:])
        return len(before), hashlib.sha256(rows.encode("utf-8")).hexdigest()

    def planned(self, t, head, rows, base=None, kind="release", before=BEFORE, table_before=None):
        """The plan of head (against base) with a table of `rows` after `table_before` (`before` unless given), each
        with head as its run_commit, read with `before` as the rows the table held when the corpus_rows job came."""
        passes, _unheld, _no_run = plan.corpus_passes(
            self.table(rows, head, before if table_before is None else table_before), self.before_job(head, before),
            plan.CORPUS_TABLE, t.root)
        return Plan.plan(self, t, change=head, base=base, kind=kind, deferred=passes)

    @staticmethod
    def builds(p):
        """{unit: its build part's row} of plan p."""
        return {r["unit"]: r for r in p["parts"] if r["part"] == "build"}

    def passes_of(self, p, result="pass"):
        """A row of each build part of plan p at its own key, with `result`."""
        return [(u, r["key"], result) for u, r in sorted(self.builds(p).items())]

    def assertDeferred(self, p, deferred):
        """Exactly the units `deferred` of plan p's build parts are deferred, with the why that names the run, and in
        no job; every other build part is checked."""
        builds = self.builds(p)
        self.assertEqual(sorted(u for u, r in builds.items() if not r["check"]), sorted(deferred))
        for u in deferred:
            self.assertEqual(builds[u]["why"], plan.DEFERRED_WHY + self.RUN)
        in_jobs = {u for j in p["jobs"] for u in j["check_units"].split()}
        self.assertEqual(in_jobs & set(deferred), set())
        self.assertEqual(sorted(in_jobs), sorted(u for u, r in builds.items() if r["check"]))

    def oft(self, *args, before=None):
        """`oft ARGS` in a process of its own, with plan.CORPUS_BEFORE_JOB the count and sha256 `before`
        (before_job), unless None, in place of those of the rows the real table held when the corpus_rows job came."""
        code = "import sys\nfrom oft import plan\n"
        if before is not None:
            code += "plan.CORPUS_BEFORE_JOB = (%d, %r)\n" % before
        code += "from oft.__main__ import run\nsys.exit(run(sys.argv[1:]))\n"
        return subprocess.run([sys.executable, "-B", "-c", code, *args], capture_output=True, text=True,
                              env=dict(os.environ, PYTHONPATH=TOOLS))

    def plans_at_run_commits(self, t, head, run_commits):
        """{name: the `oft plan --corpus-checks` run of head} for each {name: run_commit} of run_commits: a table whose
        one row after the rows from before the corpus_rows job is a `pass` of UNIT at the key its build has here, with
        that run_commit."""
        key = self.builds(Plan.plan(self, t, change=head))[UNIT]["key"]
        out = {}
        with tempfile.TemporaryDirectory() as d:
            table = os.path.join(d, "table.tsv")
            for name, run_commit in run_commits.items():
                with open(table, "w") as f:
                    f.write(self.table([(UNIT, key, "pass")], run_commit, before_commit=head))
                out[name] = self.oft("--root", t.root, "plan", "--change", head, "--corpus-checks", table,
                                     before=self.before_job(head))
        return out

    def assertOnlyTheCommitDefers(self, runs, run_commits):
        """Of runs (plans_at_run_commits'), the one named `control: ...` defers UNIT's build; each other checks it, and
        oft plan names that run's run_commit as one that is no commit here."""
        self.assertEqual(len([name for name in runs if name.startswith("control: ")]), 1)
        for name, run in runs.items():
            with self.subTest(run_commit=name):
                self.assertEqual(run.returncode, 0, run.stderr)
                # the table was read: it begins with its rows from before the corpus_rows job
                self.assertNotIn("%s defers nothing" % plan.CORPUS_TABLE, run.stderr)
                row = self.builds(json.loads(run.stdout))[UNIT]
                if name.startswith("control: "):
                    self.assertEqual(row["why"], plan.DEFERRED_WHY + self.RUN)
                    self.assertNotIn(plan.UNHELD_WHY, run.stderr)
                    continue
                self.assertTrue(row["check"], row["why"])
                self.assertRegex(run.stderr, r"(?m)^plan: %s: .*%s: %s$" % (
                    re.escape(plan.CORPUS_TABLE), re.escape(plan.UNHELD_WHY), re.escape(run_commits[name])))

    def two_commit_origin(self, d):
        """(run, origin, first): run(where, *args) runs git in where and gives its output, stripped, and a failure
        fails the test; origin is a repository at d/origin whose branch main holds a commit "first" and after it a
        commit "main"; first is the first one's id."""
        def run(where, *args):
            done = subprocess.run(GIT + ["-C", where, *args], env=GIT_ENV, capture_output=True, text=True)
            self.assertEqual(done.returncode, 0, done.stderr)
            return done.stdout.strip()
        origin = os.path.join(d, "origin")
        os.mkdir(origin)
        run(origin, "init", "-q", "-b", "main")
        run(origin, "commit", "-q", "--allow-empty", "-m", "first")
        first = run(origin, "rev-parse", "HEAD")
        run(origin, "commit", "-q", "--allow-empty", "-m", "main")
        return run, origin, first


class PlanDeferred(PlanDeferredCase, unittest.TestCase):
    """`oft plan --corpus-checks FILE` (plan.corpus_passes, and rows' `deferred`), on synthetic tables: a build part
    with a `pass` row at its own key, among the rows after those the table held when the corpus_rows job came
    (plan.CORPUS_BEFORE_JOB), is not checked and is in no job; every other part is checked as it would be."""

    def test_a_pass_row_at_each_planned_key_defers_every_build_and_without_one_row_that_unit_is_checked(self):
        """Every build part with a pass row at its key is deferred; with one row taken out, exactly that unit is
        checked."""
        with tree() as t:
            head = repo(t)
            first = Plan.plan(self, t, change=head)
            units = sorted(self.builds(first))
            self.assertGreater(len(units), 1)
            self.assertTrue(all(r["check"] for r in first["parts"]))
            every = self.planned(t, head, self.passes_of(first))
            self.assertDeferred(every, units)
            but_one = self.planned(t, head, [row for row in self.passes_of(first) if row[0] != UNIT])
            self.assertDeferred(but_one, [u for u in units if u != UNIT])

    def test_a_moved_key_is_checked_and_only_it(self):
        """Rows written at one tree, and a later tree that moved one unit's key: that unit alone is checked."""
        with tree() as t:
            first_head = repo(t)
            first = Plan.plan(self, t, change=first_head)
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "Theorem x : True. Proof. exact I. Qed.\n")
            head = commit(t)
            p = self.planned(t, head, self.passes_of(first))
        self.assertNotEqual(self.builds(p)[UNIT]["key"], self.builds(first)[UNIT]["key"])
        self.assertDeferred(p, [u for u in self.builds(first) if u != UNIT])

    def test_a_moved_checker_leaves_every_build_checked(self):
        """A change to a checker file moves keys.checker, which every key holds, so no row of the tree before it is at
        any key after it.  The control: rows at the keys after it defer every build."""
        with tree() as t:
            first_head = repo(t)
            first = Plan.plan(self, t, change=first_head)
            t.write("tools/oft/check.py", "check, changed\n")
            head = commit(t)
            p = self.planned(t, head, self.passes_of(first))
            control = self.planned(t, head, self.passes_of(Plan.plan(self, t, change=head)))
        self.assertNotEqual({r["components"]["checker"] for r in p["parts"]},
                            {r["components"]["checker"] for r in first["parts"]})
        self.assertDeferred(p, [])
        self.assertDeferred(control, sorted(self.builds(first)))

    def test_a_build_no_row_records_is_checked(self):
        """A unit the table has no row for (one added after the run, say) is checked, whatever the other rows say.  The
        control: the same table with a row at the unit's key defers it."""
        with tree() as t:
            head = repo(t)
            first = Plan.plan(self, t, change=head)
            other = ("other/fuzz_other", "e" * 64, "pass")
            p = self.planned(t, head, [other])
            control = self.planned(t, head, [other, (UNIT, self.builds(first)[UNIT]["key"], "pass")])
        self.assertDeferred(p, [])
        self.assertDeferred(control, [UNIT])

    def test_a_row_at_an_equal_key_that_is_no_pass_is_checked(self):
        """A `fail` row, and a `not-attempted` one, which the writer writes, with `-` for its job, for a pass whose
        ledger copy could not be made; and a result in another case.  The control: `pass` defers."""
        for result, deferred in (("fail", False), ("not-attempted", False), ("PASS", False), ("pass", True)):
            with self.subTest(result=result), tree() as t:
                head = repo(t)
                first = Plan.plan(self, t, change=head)
                self.assertDeferred(self.planned(t, head, self.passes_of(first, result)),
                                    sorted(self.builds(first)) if deferred else [])

    def test_a_pass_row_under_another_checker_image_is_checked(self):
        """The build key holds the checker image the base names for the unit (its `image` component), so a pass under
        another image is at another key.  The control: a pass at the key of the base's image defers."""
        with tree() as t:
            head = repo(t)
            first = Plan.plan(self, t, change=head)
            row = self.builds(first)[UNIT]
            self.assertEqual(keys.key_of(row["components"]), row["key"])
            other = keys.key_of(dict(row["components"], image=row["components"]["image"] + "-other"))
            self.assertNotEqual(other, row["key"])
            p = self.planned(t, head, [(UNIT, other, "pass")])
            control = self.planned(t, head, [(UNIT, row["key"], "pass")])
        self.assertDeferred(p, [])
        self.assertDeferred(control, [UNIT])

    def test_only_a_row_after_the_corpus_rows_job_counts(self):
        """A pass row from before the corpus_rows job, which no tool read back, defers nothing, and a table that does
        not begin with exactly those rows counts none (plan.NotRecomputed).  The control: the same rows after those
        defer."""
        with tree() as t:
            head = repo(t)
            first = Plan.plan(self, t, change=head)
            self.assertDeferred(self.planned(t, head, [], before=self.passes_of(first)), [])
            self.assertDeferred(self.planned(t, head, self.passes_of(first)), sorted(self.builds(first)))
            with self.assertRaisesRegex(plan.NotRecomputed, "does not begin with the 1 row"):
                self.planned(t, head, self.passes_of(first), table_before=[("old/fuzz_old", "e" * 64, "pass")])

    def test_only_a_build_part_is_deferred(self):
        """No row of the table records a counterexamples or findings part: one at a row's key is still checked."""
        with tree() as t:
            head = repo(t)
            first = Plan.plan(self, t, change=head)
            rows = [(r["unit"], r["key"], "pass") for r in first["parts"]]
            p = self.planned(t, head, rows)
        self.assertEqual({r["part"] for r in p["parts"] if r["check"]} - {"build"}, {"counterexamples", "findings"})
        self.assertFalse(any(r["check"] for r in p["parts"] if r["part"] == "build"))

    def test_against_a_base_only_a_changed_build_is_deferred(self):
        """A merge queue group is planned against its base: a part unchanged from the base is not checked anyway, and
        a changed build with a pass row at its new key is deferred.  A deferred part is no part to check, so a unit
        whose only part to check is deferred is not chosen, and is in no job and not in `cluster`; the control, with
        the pass row at another key, is in a job and in `cluster`."""
        said = {UNIT: "a made-up reason"}
        with tree() as t:
            base = repo(t)
            t.write("proofs/%s/plain_halts/Proof.v" % UNIT, "Theorem x : True. Proof. exact I. Qed.\n")
            head = commit(t)
            before = Plan.plan(self, t, change=head, base=base, kind="maintainer")
            self.assertEqual([(r["unit"], r["part"]) for r in before["parts"] if r["check"]], [(UNIT, "build")])
            with mock.patch.object(plan.pack, "cluster_units", return_value=said):
                p = self.planned(t, head, [(UNIT, self.builds(before)[UNIT]["key"], "pass")], base=base,
                                 kind="maintainer")
                control = self.planned(t, head, [(UNIT, "e" * 64, "pass")], base=base, kind="maintainer")
        self.assertEqual(self.builds(p)[UNIT]["why"], plan.DEFERRED_WHY + self.RUN)
        self.assertEqual((p["units"], p["jobs"]), ([], []))
        self.assertEqual(p["cluster"], {})
        self.assertEqual(control["cluster"], {UNIT: said[UNIT]})
        self.assertIn(UNIT, control["units"])
        self.assertEqual(len([j for j in control["jobs"] if UNIT in j["units"].split()]), 1)

    def test_explain_says_a_build_the_table_defers_is_not_checked(self):
        """`oft plan --explain U` with the table says what the plan does with U's parts: cmd_plan hands explain the
        same deferral as the plan, so a build part with a `pass` row at its own key is not checked, and its why names
        the run.  U's other parts are checked.  The control: the same command with the row at another key leaves the
        build checked."""
        with tree() as t, tempfile.TemporaryDirectory() as d:
            head = repo(t)
            key = self.builds(Plan.plan(self, t, change=head))[UNIT]["key"]
            table = os.path.join(d, "table.tsv")
            runs = {}
            for name, at in (("at its key", key), ("control: at another key", "e" * 64)):
                with open(table, "w") as f:
                    f.write(self.table([(UNIT, at, "pass")], head))
                runs[name] = self.oft("--root", t.root, "plan", "--change", head, "--explain", UNIT,
                                      "--corpus-checks", table, before=self.before_job(head))
        said = {}
        for name, run in runs.items():
            self.assertEqual(run.returncode, 0, run.stderr)
            # the table was read: it begins with its rows from before the corpus_rows job
            self.assertNotIn("%s defers nothing" % plan.CORPUS_TABLE, run.stderr)
            # "<unit> <part> <key>: checked or not checked, <why>", one line for each part of UNIT
            heads = [line for line in run.stdout.splitlines() if not line.startswith(" ")]
            said[name] = {line.split()[1]: (line.split()[2], line.split(": ", 1)[1]) for line in heads}
            self.assertEqual({line.split()[0] for line in heads}, {UNIT})
            self.assertEqual(said[name]["build"][0], key + ":")
            self.assertEqual([part for part, (_key, what) in said[name].items()
                              if part != "build" and not what.startswith("checked, ")], [])
        self.assertEqual(said["at its key"]["build"][1], "not checked, " + plan.DEFERRED_WHY + self.RUN)
        self.assertEqual(said["control: at another key"]["build"][1], "checked, no recorded pass")


class PlanDeferredRunCommits(PlanDeferredCase, unittest.TestCase):
    """PlanDeferred's command line, and its cases of a `pass` row's run_commit and of the fetches from origin
    (plan.held_commits), in a class of their own for their time: with them PlanDeferred took over the 60 s a class has
    alone on the pool's 16-CPU runner (Dispatch issue OSSV-1395; class-times.tsv's header has the seconds)."""

    def test_the_command_line(self):
        """A table that cannot be read, or does not begin with the rows from before the job, defers nothing, says so,
        and the plan goes on: one whose first rows are not those the count and sha256 name, and one with fewer rows
        than plan.CORPUS_BEFORE_JOB's own count, which oft plan holds a table to unless told otherwise.  The control:
        a table that begins with the rows they name defers its part."""
        with tree() as t, tempfile.TemporaryDirectory() as d:
            head = repo(t)
            first = Plan.plan(self, t, change=head)
            table = os.path.join(d, "table.tsv")
            with open(table, "w") as f:
                f.write(self.table([(UNIT, self.builds(first)[UNIT]["key"], "pass")], head))
            common = ("--root", t.root, "plan", "--change", head, "--corpus-checks")
            done = self.oft(*common, table, before=self.before_job(head))
            unread = self.oft(*common, table + ".missing", before=self.before_job(head))
            moved = self.oft(*common, table, before=self.before_job(head, [("old/fuzz_old", "e" * 64, "pass")]))
            real = self.oft(*common, table)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(self.builds(json.loads(done.stdout))[UNIT]["why"], plan.DEFERRED_WHY + self.RUN)
        for run, says in ((unread, "No such file"), (moved, "does not begin with the 1 row"),
                          (real, "does not begin with the %d row" % plan.CORPUS_BEFORE_JOB[0])):
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertTrue(self.builds(json.loads(run.stdout))[UNIT]["check"])
            self.assertIn("plan: %s defers nothing: " % plan.CORPUS_TABLE, run.stderr)
            self.assertIn(says, run.stderr)

    def test_a_pass_row_whose_run_commit_names_no_commit_is_checked(self):
        """A `pass` row at the part's own key, after the rows from before the corpus_rows job, counts only when its
        run_commit is the full id of a commit of the repository the plan reads (one its origin gives counts too; this
        one has no origin).  A run_commit that no object has, forty zeroes, leaves the part checked, and oft plan says
        which commit; so does a short id or a ref name, which git resolves, but which neither the table's writer nor
        the check-of-record tool takes as a run_commit.  The control: the commit's own id defers the part."""
        with tree() as t:
            head = repo(t)
            run_commits = {"forty zeroes": "0" * 40, "a short id of the commit": head[:12], "a ref name": "HEAD",
                           "control: the commit": head}
            runs = self.plans_at_run_commits(t, head, run_commits)
        self.assertOnlyTheCommitDefers(runs, run_commits)

    def test_a_pass_row_whose_run_commit_is_an_object_but_no_commit_is_checked(self):
        """A run_commit that names an object of the repository that is no commit (the commit's tree, a file of it, an
        annotated tag of it) names no run: the part is checked, and oft plan says which id.  The control: the
        commit's own id defers the part."""
        with tree() as t:
            head = repo(t)
            git(t, "tag", "-a", "-m", "a tag", "a-tag", head)
            run_commits = {"its tree": git(t, "rev-parse", head + "^{tree}"),
                           "a file of it": git(t, "rev-parse", head + ":tools/oft/check.py"),
                           "an annotated tag of it": git(t, "rev-parse", "refs/tags/a-tag"),
                           "control: the commit": head}
            self.assertEqual(git(t, "cat-file", "-t", run_commits["an annotated tag of it"]), "tag")
            runs = self.plans_at_run_commits(t, head, run_commits)
        self.assertOnlyTheCommitDefers(runs, run_commits)

    def test_a_pass_row_whose_job_is_no_build_cluster_run_is_checked(self):
        """A part is deferred only on a `pass` row of a build-cluster run, whose job is `cluster/<run>`, or the build
        cluster's old word and its run in a row recorded before the rename (pack.RUN_ID): the check-of-record tool reads
        a row's check of record from no other, and the table's writer refuses any other.
        A `pass` row at the part's own key, after the rows from before the corpus_rows job, at the full id of a commit
        of the repository, whose job is `-` (the writer's job of a not-attempted row), an empty cell, a run name that is
        not one (`cluster/latest`), a run with more after it, or a job of another service (`gha/<run>`, the run's own
        stamp under another word), leaves the part checked, and oft plan names that job.  A row with no job cell is no
        row: pack.table_lines refuses the table, which defers nothing.  The controls: the build-cluster run defers the
        part under either prefix."""
        jobs = {"`-`": "-", "an empty cell": "", "cluster/latest": "cluster/latest", "a run with more after it":
                self.JOB + "/x", "a job of another service": "gha/" + self.JOB[len("cluster/"):],
                "control: the build-cluster run": self.JOB,
                "control: the run recorded under the old word": pack.OLD_PREFIX + self.JOB[len("cluster"):]}
        with tree() as t, tempfile.TemporaryDirectory() as d:
            head = repo(t)
            key = self.builds(Plan.plan(self, t, change=head))[UNIT]["key"]
            table = os.path.join(d, "table.tsv")
            runs = {}
            for name, job in jobs.items():
                with open(table, "w") as f:
                    f.write(self.table([(UNIT, key, "pass")], head, job=job))
                runs[name] = self.oft("--root", t.root, "plan", "--change", head, "--corpus-checks", table,
                                      before=self.before_job(head))
            lines = self.table([(UNIT, key, "pass")], head).splitlines(True)
            cells = lines[-1].rstrip("\n").split("\t")
            del cells[plan.CORPUS_COLUMNS.index("job")]
            with open(table, "w") as f:
                f.write("".join(lines[:-1]) + "\t".join(cells) + "\n")
            no_cell = self.oft("--root", t.root, "plan", "--change", head, "--corpus-checks", table,
                               before=self.before_job(head))
        for name, run in runs.items():
            with self.subTest(job=name):
                self.assertEqual(run.returncode, 0, run.stderr)
                # the table was read: it begins with its rows from before the corpus_rows job
                self.assertNotIn("%s defers nothing" % plan.CORPUS_TABLE, run.stderr)
                row = self.builds(json.loads(run.stdout))[UNIT]
                if name.startswith("control: "):
                    self.assertEqual(row["why"], plan.DEFERRED_WHY + self.RUN)
                    self.assertNotIn(plan.NO_RUN_WHY, run.stderr)
                    continue
                self.assertTrue(row["check"], row["why"])
                self.assertRegex(run.stderr, r"(?m)^plan: %s: .*%s: %s$" % (
                    re.escape(plan.CORPUS_TABLE), re.escape(plan.NO_RUN_WHY), re.escape(repr(jobs[name]))))
        with self.subTest(job="no job cell"):
            self.assertEqual(no_cell.returncode, 0, no_cell.stderr)
            self.assertTrue(self.builds(json.loads(no_cell.stdout))[UNIT]["check"])
            self.assertIn("plan: %s defers nothing: " % plan.CORPUS_TABLE, no_cell.stderr)
            self.assertIn("5 tab-separated field(s), not the header's 6", no_cell.stderr)

    def test_a_run_commit_the_clone_lacks_is_fetched_from_origin_by_its_id(self):
        """plan.held_commits asks origin by its id for a commit the clone lacks, as a rows pull request's commit is on
        no branch but a queue-check ref: one commit deep in a clone one commit deep, as pr.yml's plan job checks out
        head/, and with its history in a whole clone, which stays whole.  An id origin has not got stays unheld, and
        does not keep the commit origin has from being fetched (the fetch of both fails, then each is fetched alone).
        A cell that is an option of `git fetch` is no id, and git never sees it.  The control: before the call,
        neither clone holds the commit."""
        with tempfile.TemporaryDirectory() as d:
            def run(where, *args):
                done = subprocess.run(GIT + ["-C", where, *args], env=GIT_ENV, capture_output=True, text=True)
                self.assertEqual(done.returncode, 0, done.stderr)
                return done.stdout.strip()

            def holds(clone, rev):
                return subprocess.run(GIT + ["-C", clone, "cat-file", "-e", rev + "^{commit}"], env=GIT_ENV,
                                      capture_output=True).returncode == 0
            origin = os.path.join(d, "origin")
            os.mkdir(origin)
            run(origin, "init", "-q", "-b", "main")
            run(origin, "commit", "-q", "--allow-empty", "-m", "first")
            first = run(origin, "rev-parse", "HEAD")
            run(origin, "commit", "-q", "--allow-empty", "-m", "main")
            # the queue's test merge of a rows pull request: a commit after `first` that only a queue-check ref holds
            run(origin, "checkout", "-q", "-b", "side", first)
            run(origin, "commit", "-q", "--allow-empty", "-m", "the queue's test merge")
            side = run(origin, "rev-parse", "HEAD")
            run(origin, "update-ref", "refs/ossv/queue-check/1/" + side, side)
            run(origin, "checkout", "-q", "main")
            run(origin, "branch", "-q", "-D", "side")
            run(origin, "config", "uploadpack.allowAnySHA1InWant", "true")
            for case, depth, shallow in (("a clone one commit deep", ["--depth=1"], "true"),
                                         ("a whole clone", [], "false")):
                with self.subTest(case=case):
                    clone = os.path.join(d, case.replace(" ", "-"))
                    run(d, "clone", "-q", *depth, "file://" + origin, clone)
                    self.assertFalse(holds(clone, side))
                    self.assertEqual(holds(clone, first), shallow == "false")
                    marker = os.path.join(d, "upload-pack-ran")
                    option = "--upload-pack=touch " + marker
                    self.assertEqual(plan.held_commits(clone, ["0" * 40, option, side]), {side})
                    self.assertFalse(os.path.exists(marker))
                    self.assertTrue(holds(clone, side))
                    # one commit deep: the commit came without its parent, and a whole clone stays whole
                    self.assertEqual(holds(clone, first), shallow == "false")
                    self.assertEqual(run(clone, "rev-parse", "--is-shallow-repository"), shallow)

    def test_a_blobless_clone_looks_a_commit_up_without_fetching_it(self):
        """plan.held_commits looks each id up with git's lazy fetch off (GIT_NO_LAZY_FETCH), as pr.yml's plan job checks
        out head/ blobless (--filter=blob:none): in such a partial clone, git fetches an object it lacks from origin the
        moment it is looked up, with the commit's history and with no time limit, so the lookup alone would hold a
        commit held_commits never fetched.  With no time left for its own fetch (FETCH_SECONDS 0), a commit the clone
        lacks and origin holds is not held.  The controls: before the call the clone lacks the commit, and after it
        the same lookup with the lazy fetch on fetches it, so without the guard held_commits would say it is held."""
        with tempfile.TemporaryDirectory() as d:
            run, origin, first = self.two_commit_origin(d)

            def lookup(clone, rev, lazy):
                """What `git cat-file --batch-check` says of rev in clone, with git's lazy fetch on when lazy."""
                env = {k: v for k, v in GIT_ENV.items() if k != "GIT_NO_LAZY_FETCH"}
                if not lazy:
                    env["GIT_NO_LAZY_FETCH"] = "1"
                done = subprocess.run(GIT + ["-C", clone, "cat-file", "--batch-check=%(objectname) %(objecttype)"],
                                      input=rev + "\n", env=env, capture_output=True, text=True)
                self.assertEqual(done.returncode, 0, done.stderr)
                return done.stdout.strip()
            # GitHub serves a filter; git's own upload-pack serves one only when told to
            run(origin, "config", "uploadpack.allowFilter", "true")
            clone = os.path.join(d, "head")
            run(d, "clone", "-q", "--no-checkout", "--depth=1", "--filter=blob:none", "file://" + origin, clone)
            self.assertEqual(lookup(clone, first, lazy=False), first + " missing")
            # an inherited GIT_NO_LAZY_FETCH would turn the lazy fetch off whatever held_commits sets
            with mock.patch.object(plan, "FETCH_SECONDS", 0), mock.patch.dict(os.environ):
                os.environ.pop("GIT_NO_LAZY_FETCH", None)
                self.assertEqual(plan.held_commits(clone, [first]), set())
            self.assertEqual(lookup(clone, first, lazy=True), first + " commit")

    def test_a_fetch_from_an_origin_that_never_answers_ends_within_fetch_seconds(self):
        """plan.held_commits gives its fetches from origin FETCH_SECONDS in all, and a commit not fetched by then is
        not held: without the bound, an origin that takes the connection and never answers would hold the plan with
        no time limit.  FETCH_SECONDS is 120 s, more than 44 times the 2.7 s that held_commits took to fetch the two
        run_commits of main's corpus check table by id from GitHub, in a clone of the plan job's shape (one commit
        deep, blobless; three readings, 1.6 to 2.7 s).  These fetches run inside pr.yml's `oft plan` call, whose own
        bound of 600 s (`timeout -k 10 600` in .github/scripts/pr/plan.sh) the plan job's time budget already counts,
        so FETCH_SECONDS adds nothing to that budget.  The origin here is silent_git_origin's.  The control is the two
        bounds: with FETCH_SECONDS 2 the call takes at least 2 s and less than 5 s, and with 5 at least 5 s and less
        than 10 s; the two ranges do not meet, so the bound alone ended the fetch (a fetch refused at once would end
        well before 2 s)."""
        with tempfile.TemporaryDirectory() as d:
            run, origin, first = self.two_commit_origin(d)
            clone = os.path.join(d, "head")
            run(d, "clone", "-q", "--depth=1", "file://" + origin, clone)
            with silent_git_origin() as origin_url:
                run(clone, "remote", "set-url", "origin", origin_url)
                for seconds, under in ((2, 5), (5, 10)):
                    with self.subTest(fetch_seconds=seconds):
                        with mock.patch.object(plan, "FETCH_SECONDS", seconds):
                            start = time.monotonic()
                            held = plan.held_commits(clone, [first])
                            took = time.monotonic() - start
                        self.assertEqual(held, set())
                        self.assertGreaterEqual(took, seconds)
                        self.assertLess(took, under)


def layout_repo(t, new=True):
    """t as repo() makes it, from the fixture with a proof, a proof library, build records, a counterexample and a
    finding (test_layout.old_layout_tree), ported to the per-project layout when new, and rendered; its first
    commit."""
    from oft import port
    from oft.tests.test_layout import old_layout_tree
    old_layout_tree(t)
    if new:
        assert port.port_worktree(t.root, out=io.StringIO()) == 0
    assert t.generate() == 0, t.last_output
    t.write("tools/oft/check.py", "check\n")
    t.write("tools/oft/lint.py", "lint\n")
    t.write(".gitattributes", "* text=auto eol=lf\n")
    git(t, "init", "-q")
    return commit(t)


def files_under(root):
    """{path relative to root: bytes} of every file under root."""
    out = {}
    for dp, _dns, fns in os.walk(root):
        for f in fns:
            with open(os.path.join(dp, f), "rb") as fh:
                out[os.path.relpath(os.path.join(dp, f), root)] = fh.read()
    return out


class LayoutWorkflows(PreparedTrees, unittest.TestCase):
    """pr.yml's and release-check.yml's steps over a tree in either layout: a change's proofs, counterexamples and
    findings are its folders proofs/, counterexamples/ and findings/ (the old layout) or projects/<p>/<h>/proofs/,
    projects/<p>/<h>/counterexamples/, projects/<p>/<h>/findings/ and projects/<p>/unpatched.yaml (the new)."""

    workflow, run_step, release_check = Plan.workflow, Plan.run_step, Plan.release_check
    # and what those call: the parse of the workflows (workflow_with_scripts), and this tools/ for the steps with its
    # bytecode cache (scratch)
    workflow_doc = PlanCase.workflow_doc
    tools_at, child_env, plan_trees = PlanCase.tools_at, PlanCase.child_env, PlanCase.plan_trees

    def work_step(self, t, d, base, script=None):
        """pr.yml's check-job step 'statements from the base; proofs, counterexamples and findings from this change',
        run as GitHub runs it for a maintainer's change in the workspace d: head/ a clone of t's last commit, `base`
        the plan job's base.  With script, a file of the repository that holds the step's text after its worktree of
        the base (check_route's .github/scripts/pr/check-work.sh), the step's lines up to that worktree run first, and
        then the script, as check_route's work step runs it.  (its exit status, its output); d/base is the tree the
        check reads."""
        path = os.path.join(REPO, ".github", "workflows", "pr.yml")
        if not os.path.exists(path):
            self.skipTest("no .github/workflows/pr.yml beside tools/oft")
        step = next(s for s in yamlio.load_file(path)["jobs"]["check"]["steps"] if s.get("id") == "work")
        self.assertEqual(step["env"], {"BASE": "${{ needs.plan.outputs.base }}"})
        self.assertNotIn("${{", step["run"])
        texts = [step["run"]]
        if script is not None:
            lines = step["run"].splitlines(keepends=True)
            cut = [i for i, line in enumerate(lines) if line.startswith("git -C head worktree add ")]
            self.assertEqual(len(cut), 1, step["run"])
            with open(os.path.join(REPO, script)) as f:
                texts = ["".join(lines[:cut[0] + 1]), f.read()]
        self.workflow(t, d)
        runner = tempfile.mkdtemp(dir=d)
        env = dict(GIT_ENV, GITHUB_WORKSPACE=d, GITHUB_OUTPUT=os.path.join(runner, "output"), KIND="maintainer",
                   BASE=base)
        out = ""
        for i, text in enumerate(texts):
            sh = os.path.join(runner, "work%d.sh" % i)
            with open(sh, "w") as f:
                f.write(text)
            r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", sh],
                               cwd=d, env=env, capture_output=True, text=True)
            out += r.stdout + r.stderr
            if r.returncode:
                break
        return r.returncode, out

    def test_a_pull_request_that_changes_only_new_layout_proofs_is_checked_against_the_base_statements(self):
        """D6.  Base: the ported fixture.  Head: Statements.v of zlib/checksum_fuzzer edited and a Proof.v under
        projects/zlib/checksum_fuzzer/proofs/ edited.  The check job's work step leaves the base's Statements.v and
        takes the head's proofs folder; the plan step (KIND maintainer) plans zlib/checksum_fuzzer build with
        'changed: proofs' and no harness change."""
        statements = "projects/%s/Statements.v" % UNIT
        with tree() as t, tempfile.TemporaryDirectory() as d:
            base = layout_repo(t)
            was = t.read(statements)
            t.write(statements, was + "(* a statement this change may not make *)\n")
            t.write("projects/%s/proofs/plain_halts/Proof.v" % UNIT, "Theorem x : True. Proof. exact I. Qed.\n")
            commit(t)
            work = os.path.join(d, "work")
            os.mkdir(work)
            rc, out = self.work_step(t, work, base)
            self.assertEqual(rc, 0, out)
            with open(os.path.join(work, "base", statements)) as f:
                self.assertEqual(f.read(), was)
            proofs = os.path.join("projects", UNIT, "proofs")
            self.assertEqual(files_under(os.path.join(work, "base", proofs)),
                             files_under(os.path.join(work, "head", proofs)))
            self.assertIn(b"exact I", files_under(os.path.join(work, "base", proofs))["plain_halts/Proof.v"])
            planned = os.path.join(d, "plan")
            os.mkdir(planned)
            self.workflow(t, planned)
            self.plan_trees(planned, base)
            got, output = self.run_step(planned, "pr.yml", planned, KIND="maintainer", BASE=base, ROUTED="true")
            self.assertEqual([(r["unit"], r["part"], r["why"]) for r in got["parts"] if r["check"]],
                             [(UNIT, "build", "changed: proofs")], output)

    def test_the_overlay_deletes_a_proof_the_change_deleted_in_either_layout(self):
        """The change's folder replaces the base's, so a proof the change deleted is not checked from the base's copy:
        the change's last old-layout proof (no proofs/ left at all), a statement folder of the per-project layout, and
        a fuzz target's whole per-project proofs folder.  The statements stay the base's."""
        for name, new, gone in (("old", False, "proofs"),
                                ("new statement", True, "projects/%s/proofs/plain_halts" % UNIT),
                                ("new proofs folder", True, "projects/zlib/api-driver/proofs")):
            with self.subTest(name), tree() as t, tempfile.TemporaryDirectory() as d:
                base = layout_repo(t, new)
                self.assertTrue(os.path.isdir(t.path(gone)))
                shutil.rmtree(t.path(gone))
                commit(t)
                rc, out = self.work_step(t, d, base)
                self.assertEqual(rc, 0, out)
                self.assertFalse(os.path.exists(os.path.join(d, "base", gone)), out)
                self.assertTrue(os.path.isfile(os.path.join(d, "base", "projects", UNIT, "Statements.v")))
                for top in ("proofs", "projects/%s/proofs" % UNIT, "projects/zlib/api-driver/proofs"):
                    self.assertEqual(files_under(os.path.join(d, "base", top)),
                                     files_under(os.path.join(d, "head", top)), top)

    def test_the_overlay_takes_the_change_s_findings_and_unpatched_pins_in_the_new_layout(self):
        """projects/<p>/unpatched.yaml is a file, not a folder: a change that edits it or deletes a fuzz target's
        findings folder has the check read that, not the base's."""
        with tree() as t, tempfile.TemporaryDirectory() as d:
            base = layout_repo(t)
            t.write("projects/zlib/unpatched.yaml", t.read("projects/zlib/unpatched.yaml") + "# edited\n")
            shutil.rmtree(t.path("projects/%s/findings" % UNIT))
            commit(t)
            rc, out = self.work_step(t, d, base)
            self.assertEqual(rc, 0, out)
            with open(os.path.join(d, "base", "projects", "zlib", "unpatched.yaml")) as f:
                self.assertTrue(f.read().endswith("# edited\n"))
            self.assertFalse(os.path.exists(os.path.join(d, "base", "projects", UNIT, "findings")))

    def test_the_overlay_takes_the_change_s_shared_proof_library(self):
        """common/ is a file a change brings (layout.is_change), so the check reads the change's: a new
        file of it, at any depth, and a file the change deleted is gone, in either layout."""
        for new in (True, False):
            with self.subTest(new=new), tree() as t, tempfile.TemporaryDirectory() as d:
                t.write("common/Gone.v", "Definition gone := 0.\n")
                base = layout_repo(t, new)
                os.remove(t.path("common/Gone.v"))
                t.write("common/A/Lemmas.v", "Definition one := 1.\n")
                commit(t)
                rc, out = self.work_step(t, d, base)
                self.assertEqual(rc, 0, out)
                self.assertEqual(files_under(os.path.join(d, "base", "common")),
                                 files_under(os.path.join(d, "head", "common")))
                self.assertIn("A/Lemmas.v", files_under(os.path.join(d, "base", "common")))
                self.assertNotIn("Gone.v", files_under(os.path.join(d, "base", "common")))

    def test_check_route_s_work_step_takes_the_change_s_shared_proof_library_too(self):
        """check_route runs .github/scripts/pr/check-work.sh, the text of check's work step after its worktree of the
        base: there too the check reads the change's common/, a new file of it in and a file the change deleted gone,
        in either layout."""
        for new in (True, False):
            with self.subTest(new=new), tree() as t, tempfile.TemporaryDirectory() as d:
                t.write("common/Gone.v", "Definition gone := 0.\n")
                base = layout_repo(t, new)
                os.remove(t.path("common/Gone.v"))
                t.write("common/A/Lemmas.v", "Definition one := 1.\n")
                commit(t)
                rc, out = self.work_step(t, d, base, script=os.path.join(".github", "scripts", "pr", "check-work.sh"))
                self.assertEqual(rc, 0, out)
                got = files_under(os.path.join(d, "base", "common"))
                self.assertEqual(got, files_under(os.path.join(d, "head", "common")))
                self.assertIn("A/Lemmas.v", got)
                self.assertNotIn("Gone.v", got)

    def test_the_overlay_refuses_a_symbolic_link_in_or_as_the_shared_proof_library(self):
        for link, target in (("common/Link.v", "../theories/Shapes.v"), ("common", "theories")):
            with self.subTest(link), tree() as t, tempfile.TemporaryDirectory() as d:
                # a library of one file, which layout_repo renders (common/dune)
                t.write("common/Tiny.v", "Definition tiny := 0.\n")
                base = layout_repo(t)
                self.assertTrue(os.path.isfile(t.path("common", "dune")))
                if os.path.isdir(t.path(link)) and not os.path.islink(t.path(link)):
                    shutil.rmtree(t.path(link))
                os.symlink(target, t.path(link))
                commit(t)
                rc, out = self.work_step(t, d, base)
                self.assertEqual(rc, 1, out)
                self.assertIn("::error::symbolic links", out)
                self.assertIn("head/" + link, out)

    def test_the_overlay_refuses_a_symbolic_link_in_or_on_the_way_to_a_new_layout_folder(self):
        """The next step writes the tree's generated files, and a link would carry a write out of the tree; a link at
        projects/<p>/<h> would lead the overlay to copy what it points at.  A link in a proofs folder, a proofs
        folder or an unpatched.yaml that is one, and a fuzz target's folder that is one."""
        links = (("projects/%s/proofs/plain_halts/Link.v" % UNIT, "Proof.v"),
                 ("projects/zlib/api-driver/proofs", "../checksum_fuzzer/proofs"),
                 ("projects/zlib/unpatched.yaml", "README.md"),
                 ("projects/zlib/linked", "checksum_fuzzer"))
        for link, target in links:
            with self.subTest(link), tree() as t, tempfile.TemporaryDirectory() as d:
                base = layout_repo(t)
                if os.path.isdir(t.path(link)):
                    shutil.rmtree(t.path(link))
                elif os.path.exists(t.path(link)):
                    os.remove(t.path(link))
                os.symlink(target, t.path(link))
                commit(t)
                rc, out = self.work_step(t, d, base)
                self.assertEqual(rc, 1, out)
                self.assertIn("::error::symbolic links", out)
                self.assertIn("head/" + link, out)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_the_release_check_plan_step_plans_every_new_layout_harness_with_a_proof_or_a_finding(self):
        """As the old-layout test of this name: a harness with a committed finding is planned, also when it withholds
        every build and has no proof, and only the harnesses with published builds are built."""
        with tree() as t, tempfile.TemporaryDirectory() as d:
            self.new_layout_release(t)
            got, output = self.release_check(t, d)
            self.assertEqual(got["units"], [CX_UNIT, UNIT])
            self.assertEqual(got["check_units"], [CX_UNIT])
            self.assertEqual(" ".join(j["findings"] for j in got["jobs"]).split(), [UNIT])
            self.assertIn("units=2\n", output)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_a_release_check_dispatch_for_named_harnesses_plans_them_in_the_new_layout(self):
        """workflow_dispatch's units are PROJECT/HARNESS names, compared with each committed proof's and finding's."""
        for units, want in ((CX_UNIT, [CX_UNIT]), (UNIT, [UNIT]), ("%s %s" % (UNIT, CX_UNIT), [CX_UNIT, UNIT])):
            with self.subTest(units), tree() as t, tempfile.TemporaryDirectory() as d:
                self.new_layout_release(t)
                got, output = self.release_check(t, d, UNITS=units, GITHUB_REF="refs/heads/topic")
                self.assertEqual(got["units"], want, output)

    def new_layout_release(self, t):
        """The fixture with a committed proof of CX_UNIT, its finding on UNIT, and every checksum_fuzzer build
        withheld, as the old-layout test has it, ported to the per-project layout: its first commit.  (Not rendered:
        the proof is of a statement with a counterexample, an error of the facts that generate stops on and plan
        does not.)"""
        from oft import port
        from oft.tests.test_release_tree import add_proof
        add_proof(t, "%s/plain_halts" % CX_UNIT)
        withhold_checksum_fuzzer(t)
        add_findings(t)
        self.assertEqual(port.port_worktree(t.root, out=io.StringIO()), 0)
        self.assertFalse([p for p in ("proofs", "counterexamples", "findings") if os.path.exists(t.path(p))])
        t.write("tools/oft/check.py", "check\n")
        t.write(".gitattributes", "* text=auto eol=lf\n")
        git(t, "init", "-q")
        return commit(t)


class VmEvidence(unittest.TestCase):
    """plan.paths_a_check_reads and plan.vm_evidence_keys, which pr.yml's vm_evidence step runs with the base's
    tools: whether a merge queue group's change can move a verdict, and whether every part the plan marks for
    checking carries the key its check of record ran on.  They are in plan.py, which keys.NOT_THE_CHECKER names, so
    a change to them re-checks no fuzz target (test_a_change_to_the_planner_changes_no_key)."""

    HARMLESS = ["projects/zlib/checksum_fuzzer/proofs/sum/Proof.v", "projects/zlib/checksum_fuzzer/proofs/lib/Lib.v",
                "proofs/json/fuzzer-parse_bjdata/parse/Proof.v", "CHANGELOG.md", "tools/oft/lint.py",
                "tools/oft/tests/test_lint.py", "tools/oft/README.md", "tools/enroll/upload",
                "tools/publish/release.py", "dev/enroll/upload", "dev/licence/made_from.py",
                "dev/licence/test_made_from.py", "dev/gateway-model/theories/Json.v",
                ".github/workflows/gateway-model.yml", "dev/evals/paired-run/runner.py",
                ".github/workflows/paired-run.yml", ".github/workflows/rocq-release.yml",
                "dev/stream/bin/x.py", "dev/stream/README.md",
                # the generated pages a proof re-renders with its statement's new status: no key holds either
                "projects/zlib/checksum_fuzzer/README.md", "projects/zlib/README.md"]

    def test_a_unit_s_own_proofs_and_the_files_no_check_opens_move_no_verdict(self):
        self.assertEqual(plan.paths_a_check_reads(self.HARMLESS), [])

    def test_every_other_path_can_move_a_verdict(self):
        """A statement, the facts' rows, the theories, the toolchain, the workflows, release.yaml, dune-project and
        the checker; and the parts no evidence line records, a counterexample, a finding and an unpatched.yaml."""
        for path in ("projects/zlib/checksum_fuzzer/harness.yaml", "projects/zlib/project.yaml",
                     "projects/zlib/checksum_fuzzer/Statements.v", "theories/Premises.v",
                     "toolchain/allowed-axioms.txt", ".github/workflows/pr.yml", "release.yaml", "dune-project",
                     "tools/oft/check.py", "tools/oft/keys.py", "tools/oft/unitpaths.py",
                     "projects/zlib/unpatched.yaml", "projects/zlib/checksum_fuzzer/findings/f/finding.yaml",
                     "projects/zlib/patches/README.md", "docs/README.md",
                     "findings/zlib/checksum_fuzzer/f/finding.yaml",
                     "projects/zlib/checksum_fuzzer/counterexamples/sum/x.bin",
                     "counterexamples/zlib/checksum_fuzzer/sum/x.bin", "proofs/lib/Shared.v", "dev/licences/x.py",
                     "dev/evalsx/x.py", ".github/workflows/paired-run.yml.bak",
                     ".github/workflows/rocq-release.yml.bak", ".github/workflows/rocq-release.yaml",
                     "dev/streamx/x.py", "dev/stream", "tools/stream/x.py",
                     # the memory-class table of an earlier OSSV-299 design, never added: no list names it now
                     ".github/theorem-rule-classes.tsv"):
            with self.subTest(path=path):
                self.assertEqual(plan.paths_a_check_reads(self.HARMLESS + [path]), [path])

    def comp(self, unit, **moved):
        out = {"version": keys.VERSION, "unit": unit, "part": "build", "checker": plan.ONLY_CHECKER[1],
               "project": "p0", "image": "i0", "harness": "h0", "proofs": "pf0", "theories": "th0",
               "allowed-axioms": "ax0", "dune-project": "dp0", "rocqchk": "no"}
        out.update(moved)
        return out

    @staticmethod
    def key_of(comp):
        return keys.digest("%s=%s" % kv for kv in comp.items())

    def part(self, comp, check=True, part="build"):
        return {"unit": comp["unit"], "part": part, "key": self.key_of(comp), "check": check,
                "why": "changed: proofs", "components": comp}

    def line(self, comp):
        return "%s %s" % (comp["unit"], self.key_of(comp))

    def part_line(self, comp, part):
        """The evidence line PART of this unit carries, under the name plan.evidence_unit gives it: the unit
        alone for its build, `<unit>:<part>` for any other handled part."""
        return "%s %s" % (plan.evidence_unit(comp["unit"], part), self.key_of(comp))

    # keys.checker of the tree a group checks, and the id its pull requests' markers name.  Every call that is
    # not about the checker takes these, so that what each of those tests measures is the key rules alone.
    CHECKER = "e" * 64

    def keys_of(self, planned, lines, checker=None, checker_lines=None):
        """plan.vm_evidence_keys over a group of one pull request, whose marker names the checker of the tree the
        group checks unless the arguments change it."""
        return plan.vm_evidence_keys(planned, lines, self.CHECKER if checker is None else checker,
                                     ["1 " + self.CHECKER] if checker_lines is None else checker_lines)

    def test_every_planned_part_with_the_key_its_check_of_record_ran_on(self):
        a, b = self.comp("zlib/checksum_fuzzer"), self.comp("json/fuzzer-parse_bjdata")
        ok, why = self.keys_of([self.part(a), self.part(b), self.part(self.comp("x/y"), check=False)],
                               [self.line(a), self.line(b)])
        self.assertEqual((ok, why), (True, "2 part(s), each with the key its check of record ran on"))

    def test_a_component_that_moved_is_a_key_that_differs(self):
        """A proof library another pull request changed reaches this unit's check only through its own proofs
        folder (tools/oft/unitpaths.py), and theories/ is a component of its own: either moves the key."""
        for moved in ({"proofs": "pf1"}, {"theories": "th1"}, {"harness": "h1"}, {"image": "i1"}):
            with self.subTest(**moved):
                a = self.comp("zlib/checksum_fuzzer")
                ok, why = self.keys_of([self.part(self.comp("zlib/checksum_fuzzer", **moved))], [self.line(a)])
                self.assertFalse(ok)
                self.assertIn("zlib/checksum_fuzzer: its key at this group head is", why)

    def test_a_unit_with_no_line_or_two_that_disagree(self):
        a = self.comp("zlib/checksum_fuzzer")
        ok, why = self.keys_of([self.part(a)], [])
        self.assertEqual((ok, why), (False, "zlib/checksum_fuzzer has no key line in its pull request's evidence "
                                            "comment"))
        # two pull requests of one group touching one unit: each recorded its own key
        ok, why = self.keys_of([self.part(a)],
                               [self.line(a), self.line(self.comp("zlib/checksum_fuzzer", proofs="pf1"))])
        self.assertFalse(ok)
        self.assertIn("two evidence lines of its own", why)

    def test_a_part_that_is_not_a_build_or_no_part_at_all(self):
        a = self.comp("zlib/checksum_fuzzer")
        ok, why = self.keys_of([self.part(a), self.part(a, part="findings")], [self.line(a)])
        self.assertEqual((ok, why), (False, "the plan marks findings to check, which no evidence line records"))
        self.assertEqual(self.keys_of([], []), (False, "the plan marks no part to check"))
        self.assertEqual(self.keys_of([self.part(a, check=False)], [self.line(a)]),
                         (False, "the plan marks no part to check"))

    UNIT_WITH_COUNTEREXAMPLES = "ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_VIMA_fuzzer"

    def test_a_counterexamples_part_carries_its_own_evidence_line(self):
        """OSSV-373: the eight FFmpeg decoder targets of OSSV-367 are planned [build,
        counterexamples].  Until 2026-11-11 a plan with such a part left the group its checks whatever the
        marker said, and #2479's queue check was refused after 41,043 s and 2,042 build-cluster jobs.  Each planned part
        now carries a line of its own, and both must match."""
        a = self.comp(self.UNIT_WITH_COUNTEREXAMPLES)
        cx = self.comp(self.UNIT_WITH_COUNTEREXAMPLES, part="counterexamples")
        ok, why = self.keys_of([self.part(a), self.part(cx, part="counterexamples")],
                               [self.line(a), self.part_line(cx, "counterexamples")])
        self.assertEqual((ok, why), (True, "2 part(s), each with the key its check of record ran on"))

    def test_a_counterexamples_part_with_no_line_of_its_own_is_refused_by_name(self):
        """The over-correction the fix above must not make: accepting the part because the UNIT has a line.  The
        build's line says nothing about the counterexamples part's key, and the refusal names the part."""
        a = self.comp(self.UNIT_WITH_COUNTEREXAMPLES)
        cx = self.comp(self.UNIT_WITH_COUNTEREXAMPLES, part="counterexamples")
        ok, why = self.keys_of([self.part(a), self.part(cx, part="counterexamples")], [self.line(a)])
        self.assertEqual((ok, why), (False, "%s:counterexamples has no key line in its pull request's evidence "
                                            "comment" % self.UNIT_WITH_COUNTEREXAMPLES))

    def test_a_counterexamples_key_that_differs_is_refused_by_name(self):
        """A line for the part whose key is not the one at this head: the part's content key holds what its
        check reads, so this says the counterexamples moved between the two trees."""
        a = self.comp(self.UNIT_WITH_COUNTEREXAMPLES)
        cx = self.comp(self.UNIT_WITH_COUNTEREXAMPLES, part="counterexamples")
        was = self.comp(self.UNIT_WITH_COUNTEREXAMPLES, part="counterexamples", harness="h1")
        ok, why = self.keys_of([self.part(a), self.part(cx, part="counterexamples")],
                               [self.line(a), self.part_line(was, "counterexamples")])
        self.assertFalse(ok)
        self.assertIn("%s:counterexamples: its key at this group head is" % self.UNIT_WITH_COUNTEREXAMPLES, why)

    def test_the_checker_the_marker_names_is_the_one_the_tree_holds(self):
        """A key says nothing about the tools that computed it: on 2026-11-06 a lane posted markers whose keys
        were computed with main's tools while its build-cluster runs had executed the pull request heads' older tools,
        from before #2109 moved keys.checker, and the keys matched although no run had used main's checker.  So
        the marker names the checker its run used, and the group compares it with its own tree's (the OSS Verify
        lead, 2026-11-06 18:10Z)."""
        a = self.comp("zlib/checksum_fuzzer")
        planned, lines = [self.part(a)], [self.line(a)]
        self.assertEqual(self.keys_of(planned, lines),
                         (True, "1 part(s), each with the key its check of record ran on"))
        # no checker line, two of them, and another checker's id: each leaves the group its checks
        ok, why = self.keys_of(planned, lines, checker_lines=["1"])
        self.assertEqual((ok, why), (False, "pull request 1's evidence comment names 0 checker ids, and the tree "
                                            "this group checks has checker " + self.CHECKER))
        ok, why = self.keys_of(planned, lines, checker_lines=["1 %s %s" % (self.CHECKER, self.CHECKER)])
        self.assertEqual((ok, why), (False, "pull request 1's evidence comment names 2 checker ids: %s %s, and "
                                            "the tree this group checks has checker %s"
                                     % (self.CHECKER, self.CHECKER, self.CHECKER)))
        ok, why = self.keys_of(planned, lines, checker_lines=["1 " + "d" * 64])
        self.assertEqual((ok, why), (False, "pull request 1's evidence comment names checker %s and the tree this "
                                            "group checks has checker %s" % ("d" * 64, self.CHECKER)))
        # one pull request of the group names it and another does not: the group is refused for that one
        ok, why = self.keys_of(planned, lines, checker_lines=["1 " + self.CHECKER, "2 " + "d" * 64])
        self.assertEqual((ok, why), (False, "pull request 2's evidence comment names checker %s and the tree this "
                                            "group checks has checker %s" % ("d" * 64, self.CHECKER)))

    def test_a_checker_that_was_not_read_and_a_line_that_is_no_checker_line(self):
        """Fail closed: a group whose markers were read for no checker at all, and a tree whose own checker id
        could not be computed, are refused before any key is compared."""
        a = self.comp("zlib/checksum_fuzzer")
        planned, lines = [self.part(a)], [self.line(a)]
        self.assertEqual(self.keys_of(planned, lines, checker_lines=[]),
                         (False, "no pull request of this group was read for the checker its marker names"))
        for checker in ("", "not a checker", "E" * 64, "e" * 63):
            with self.subTest(checker=checker):
                ok, why = self.keys_of(planned, lines, checker=checker)
                self.assertFalse(ok)
                self.assertIn("the checker of the tree this group checks is no checker id", why)
        for line in ("", "the checker", "1 zz", "x " + self.CHECKER):
            with self.subTest(line=line):
                ok, why = self.keys_of(planned, lines, checker_lines=[line])
                self.assertFalse(ok)
                self.assertIn("a checker line is not one pull request and the ids its marker named", why)

    def test_a_line_that_is_not_one_unit_and_one_key(self):
        for line in ("zlib/checksum_fuzzer", "zlib/checksum_fuzzer " + "z" * 64, "a b c", "unit " + "a" * 63):
            with self.subTest(line=line):
                ok, why = self.keys_of([self.part(self.comp("zlib/checksum_fuzzer"))], [line])
                self.assertFalse(ok)
                self.assertIn("is not one unit and one key", why)

    def test_ruling_16_lets_the_checker_differ_between_exactly_those_two_ids(self):
        """Until the VM corpus run N6 passes: a key recorded under main's checker at pull request 449's merge and this
        group's under its checker, main's at pull request 549's commit, differ in that component alone, and the group
        still skips."""
        old, new = plan.ONLY_CHECKER
        a = self.comp("zlib/checksum_fuzzer")
        ok, why = self.keys_of([self.part(a)], [self.line(self.comp(a["unit"], checker=old))])
        self.assertTrue(ok, why)
        self.assertIn("1 by ruling 16's checker pair: zlib/checksum_fuzzer", why)
        for case, here, recorded in (("another recorded checker", a, self.comp(a["unit"], checker="c" * 64)),
                                     ("another checker here", self.comp(a["unit"], checker="d" * 64),
                                      self.comp(a["unit"], checker=old)),
                                     ("the pair and another component", self.comp(a["unit"], theories="th1"),
                                      self.comp(a["unit"], checker=old)),
                                     ("the pair the other way round", self.comp(a["unit"], checker=old),
                                      self.comp(a["unit"], checker=new))):
            with self.subTest(case=case):
                self.assertFalse(self.keys_of([self.part(here)], [self.line(recorded)])[0])

    def train(self, unit="zlib/checksum_fuzzer", **moved):
        """A build part's components as the train's own tools write them for a unit the train does not touch: the
        two ids ruling 20 pins, a dune-path component and keys.VERSION."""
        return self.comp(unit, **dict({"checker": plan.AFTER_THE_TRAIN_CHECKER,
                                       "theories": plan.AFTER_THE_TRAIN_THEORIES,
                                       "dune-path": "dp-path0"}, **moved))

    def test_ruling_20_lets_a_marker_of_the_pre_train_formula_stand(self):
        """Until N6 passes: a check of record that ran before the W2 train recorded the key of the same tree as it
        stood then -- keys.VERSION 2 with no dune-path component, main's checker id and main's theories id.  Every
        other component is this group's own, so the marker is accepted for a unit the train does not touch and for
        nothing else."""
        a = self.train()
        before = keys.key_of(plan._before_the_train(a))   # noqa: SLF001
        self.assertNotEqual(before, self.key_of(a))
        ok, why = self.keys_of([self.part(a)], ["%s %s" % (a["unit"], before)])
        self.assertTrue(ok, why)
        self.assertIn("1 by ruling 20's pre-train tree: zlib/checksum_fuzzer", why)
        # the same marker, and this group's tree is not the one it measured
        for case, moved in (("a proof file", {"proofs": "pf1"}), ("a statement", {"harness": "h1"}),
                           ("the image", {"image": "i1"}), ("the axiom list", {"allowed-axioms": "ax1"}),
                           ("the project's rows", {"project": "p1"}),
                           ("dune-project", {"dune-project": "dp1"})):
            with self.subTest(case=case):
                ok, why = self.keys_of([self.part(self.train(**moved))], ["%s %s" % (a["unit"], before)])
                self.assertFalse(ok, why)
                self.assertIn("its evidence comment recorded", why)

    def test_ruling_20_reads_back_the_two_ids_it_pins_and_no_others(self):
        """The checker and theories ids are pinned exactly: a third checker, or a theories id that is neither the
        train's nor what the train's maps back to, is a part this ruling does not know."""
        a = self.train()
        before = keys.key_of(plan._before_the_train(a))   # noqa: SLF001
        for case, moved in (("a third checker", {"checker": "d" * 64}),
                           ("main's checker, not the train's", {"checker": plan.ONLY_CHECKER[1]}),
                           ("a third theories id", {"theories": "th9"}),
                           ("main's theories, not the train's", {"theories": plan.BEFORE_THE_TRAIN_THEORIES})):
            with self.subTest(case=case):
                here = self.train(**moved)
                self.assertIsNone(plan._before_the_train(here))   # noqa: SLF001
                self.assertFalse(plan.ruling_20_allows(here, before))
                self.assertFalse(self.keys_of([self.part(here)], ["%s %s" % (a["unit"], before)])[0])

    def test_ruling_20_holds_ruling_16_s_checker_pair_inside_it(self):
        """A check of record that ran before the train and under main's older checker: all the train's differences
        at once and ruling 16's, and no other."""
        old, new = plan.ONLY_CHECKER
        a = self.train()
        before = keys.key_of(dict(plan._before_the_train(a), checker=old))   # noqa: SLF001
        self.assertEqual(plan._before_the_train(a)["checker"], new)   # noqa: SLF001
        ok, why = self.keys_of([self.part(a)], ["%s %s" % (a["unit"], before)])
        self.assertTrue(ok, why)
        self.assertIn("1 by ruling 20's pre-train tree: zlib/checksum_fuzzer", why)
        self.assertFalse(self.keys_of([self.part(self.train(proofs="pf1"))],
                                      ["%s %s" % (a["unit"], before)])[0])

    def test_the_two_ids_ruling_20_pins_are_the_tree_that_wrote_them(self):
        """The pins are the checker and theories ids of the commit that wrote them, not of this head: a later pull
        request may change a file of the checker or theories/, and must not fail here for it.  Such a change ends
        the ruling on its own, since its part's ids are then neither pinned and _before_the_train gives None.

        Skipped where git cannot read this checkout, or where it holds too little history to find that commit: in
        a clone one commit deep (pr.yml's tests job makes one) `git log -S` answers with the only commit it has,
        this head, whose ids are the very thing this test must not compare; so a shallow clone, and a commit whose
        parent the clone lacks, skip rather than measure the wrong tree, as the test of ruling 16's two ids skips
        a commit the clone does not hold."""
        shallow = subprocess.run(GIT + ["-C", REPO, "rev-parse", "--is-shallow-repository"],
                                 env=GIT_ENV, capture_output=True)
        if shallow.returncode or shallow.stdout.decode().strip() != "false":
            self.skipTest("this checkout is shallow, so `git log -S` would answer with its only commit")
        done = subprocess.run(GIT + ["-C", REPO, "log", "-1", "--format=%H",
                                     "-S", 'AFTER_THE_TRAIN_CHECKER = "%s"' % plan.AFTER_THE_TRAIN_CHECKER,
                                     "--", "tools/oft/plan.py"], env=GIT_ENV, capture_output=True)
        wrote = done.stdout.decode().strip()
        if done.returncode or not wrote:
            self.skipTest("this checkout holds no commit that wrote the pins")
        if subprocess.run(GIT + ["-C", REPO, "rev-parse", "--verify", "--quiet", wrote + "^"],
                          env=GIT_ENV, capture_output=True).returncode:
            self.skipTest("the commit that wrote the pins has no parent here: this clone holds too little history")
        said = ("a later checker or theories/ change ends ruling 20 by itself (_before_the_train returns None); "
                "never re-pin these to extend it: a new pair needs the OSS Verify lead's ruling")
        self.assertEqual(keys.checker(REPO, wrote), plan.AFTER_THE_TRAIN_CHECKER, said)
        at = keys.Attributes(REPO, wrote, keys.FACTS_PATHS)
        self.assertEqual(at.id("theories"), plan.AFTER_THE_TRAIN_THEORIES, said)
        self.assertNotEqual(plan.BEFORE_THE_TRAIN_THEORIES, plan.AFTER_THE_TRAIN_THEORIES)

    def test_key_of_is_the_one_formula_every_key_is_computed_by(self):
        """keys.key_of knows one formula, today's, and keys() computes a key with it; an older formula is a caller's
        components, which plan._before_the_train names for ruling 20 alone."""
        a = self.train()
        self.assertEqual(keys.key_of(a), self.key_of(a))
        pre = plan._before_the_train(a)   # noqa: SLF001
        self.assertEqual(pre, {k: {"version": "2", "checker": plan.ONLY_CHECKER[1],
                                   "theories": plan.BEFORE_THE_TRAIN_THEORIES}.get(k, v)
                               for k, v in a.items() if k != "dune-path"})
        self.assertEqual(keys.key_of(pre), self.key_of(pre))
        self.assertNotEqual(keys.key_of(pre), keys.key_of(a))

    def test_the_two_checker_ids_are_the_ones_main_had(self):
        """keys.checker of main at pull request 449's merge (2026-10-31), under which the VM checks of record ran,
        and at pull request 549's commit (2026-11-01), the base this change was written on: the commits RULING_16_OLD
        and RULING_16_NEW of TEST_COMMITS.  The pair goes when N6 passes.  Skipped where that file is absent (a
        released tree, which the cut leaves without dev/stream/; the runner image's tools/oft) and in a clone that has
        neither commit (a shallow checkout)."""
        if not os.path.isfile(TEST_COMMITS):
            self.skipTest("%s is not here, and it alone names the two commits" % TEST_COMMITS)
        ids = {}
        with open(TEST_COMMITS, encoding="utf-8") as f:
            for line in f:
                name, eq, value = line.strip().partition("=")
                if eq and not name.startswith("#"):
                    ids[name] = value
        for name, want in zip(("RULING_16_OLD", "RULING_16_NEW"), plan.ONLY_CHECKER):
            with self.subTest(commit=name):
                self.assertIn(name, ids, "%s names no %s" % (TEST_COMMITS, name))
                commit = ids[name]
                if subprocess.run(["git", "-C", REPO, "rev-parse", "--verify", "--quiet", commit + "^{commit}"],
                                  capture_output=True).returncode != 0:
                    self.skipTest("%s (%s) is not in this clone" % (name, commit))
                self.assertEqual(keys.checker(REPO, commit), want)


# Each builder of a unit's view under tools/ and .github/ (those under dev/stream/bin/ are classified in
# dev/stream/bin/test_ossv_n6.py, STREAM_VIEW_BUILDERS), among them each step that lays a change's folders over the
# base's worktree for a check of CI to read (`<file> work`: pr.yml's check job and check_route's check-work.sh), with
# the tests that run it on the toy whose dependency file names the model and on a unit that names none (OSSV-980, R5;
# plan section 7): each test is (its file, from the repository root, its class, its name).  A builder this table does
# not name fails Dependencies.test_every_builder_of_a_view_gives_the_model_to_a_reading_unit_alone until it is
# classified here.
VIEW_BUILDERS = {
    "tools/oft/unitpaths.py view": [
        ("tools/oft/tests/test_keys.py", "View",
         "test_the_view_of_a_reading_unit_holds_the_model_and_no_other_unit_does")],
    "tools/oft/ci/check-units.sh make_view": [
        ("tools/oft/tests/test_fetch_check.py", "CheckUnitsWholeProgram",
         "test_check_units_mounts_the_model_for_a_reading_unit_alone"),
        ("tools/oft/tests/test_fetch_check.py", "CheckUnitsWholeProgram",
         "test_check_units_writes_the_model_dune_before_the_view")],
    "tools/publish/gate-job make_view": [
        ("tools/publish/tests/test_gate_job_proof_split.py", "MakeView",
         "test_the_view_of_a_reading_unit_holds_the_model")],
    ".github/workflows/pr.yml work": [
        ("tools/oft/tests/test_workflow_verdicts.py", "CheckTreeTest",
         "test_the_check_job_gives_the_change_s_model_to_the_work_tree"),
        ("tools/oft/tests/test_workflow_verdicts.py", "CheckTreeTest",
         "test_the_check_job_refuses_a_link_under_the_model")],
    ".github/scripts/pr/check-work.sh work": [
        ("tools/oft/tests/test_workflow_verdicts.py", "CheckTreeTest",
         "test_check_work_sh_gives_the_change_s_model_to_the_work_tree"),
        ("tools/oft/tests/test_workflow_verdicts.py", "CheckTreeTest",
         "test_check_work_sh_refuses_a_link_under_the_model")],
}


def view_builders(root):
    """The builders of a view of the tree under root, as VIEW_BUILDERS names them: each script of tools/ and .github/
    but tests that defines a shell function make_view (`<file> make_view`) or runs `python3 -m oft.unitpaths` outside
    one, on a line that is no comment (`<file> view`), unitpaths.view itself, and each such script that, on a line that
    is no comment, copies a change's folder over the base's worktree, `cp -a -- "head/<folder>" "base/<folder>"`, as
    pr.yml's check job and check_route's check-work.sh make the work tree their check reads (`<file> work`)."""
    out = {"tools/oft/unitpaths.py view"}
    for top in ("tools", ".github"):
        for dp, dns, fns in os.walk(os.path.join(root, top)):
            dns[:] = [d for d in dns if d not in ("tests", "__pycache__", "fixtures")]
            for f in fns:
                rel = os.path.relpath(os.path.join(dp, f), root)
                if f.startswith("test_") or f.endswith((".md", ".py", ".pyc")):
                    continue
                try:
                    with open(os.path.join(root, rel), encoding="utf-8") as fh:
                        text = fh.read()
                except (UnicodeDecodeError, OSError):
                    continue
                if re.search(r"(?m)^make_view\(\) \{", text):
                    out.add(rel + " make_view")
                elif re.search(r"(?m)^(?!\s*#).*python3 -m oft\.unitpaths", text):
                    out.add(rel + " view")
                if re.search(r'(?m)^(?!\s*#).*\bcp -a -- "head/.*"base/', text):
                    out.add(rel + " work")
    return out


class Dependencies(unittest.TestCase):
    """The model gateway's formal model as a dependency of a whole program's proofs (OSSV-980, R5): the dependency file
    (proofs/lib/dependencies.yaml) names it from the closed registry (dependencies.REGISTRY), the build key of the unit
    that names it holds its theories/ read at the change, and no other unit's key, view or archive holds any of it."""

    MODEL = helpers.PROGRAM_MODEL
    COMPONENT = "dependency:dev/gateway-model"

    def toy(self, t, variant="shapes"):
        """t with the toy of variant and the fixture's fuzz targets, as a repository: its first commit."""
        program_tree(t, variant)
        return repo(t)

    def test_every_builder_of_a_view_gives_the_model_to_a_reading_unit_alone(self):
        """The inventory of R5's "the plan, the view, check-units.sh and the build cluster's unit driver give the
        directory to that unit and to no other", for the builders under tools/ and .github/ (those under dev/stream/bin/
        are classified in dev/stream/bin/test_ossv_n6.py, STREAM_VIEW_BUILDERS): every builder of a view of the tree is
        classified (VIEW_BUILDERS), and each has its tests, which run it on a reading unit and on one that names
        nothing.  unitpaths.view, the one every view of CI and of the unit driver is made of, is run here."""
        for rel in (".github/workflows/pr.yml", "tools/publish/gate-job"):
            if not os.path.exists(os.path.join(REPO, rel)):
                self.skipTest("no %s beside tools/oft" % rel)
        found = view_builders(REPO)
        self.assertEqual(sorted(found - set(VIEW_BUILDERS)), [], "a builder no row classifies")
        self.assertEqual(sorted(set(VIEW_BUILDERS) - found), [], "a row that names no builder")
        defined = {}
        for builder, tests in sorted(VIEW_BUILDERS.items()):
            for path, cls, name in tests:
                with self.subTest(builder=builder, test="%s %s.%s" % (path, cls, name)):
                    if path not in defined:
                        with open(os.path.join(REPO, path), encoding="utf-8") as f:
                            module = ast.parse(f.read())
                        defined[path] = {(c.name, m.name) for c in module.body if isinstance(c, ast.ClassDef)
                                         for m in c.body if isinstance(m, ast.FunctionDef)}
                    self.assertIn((cls, name), defined[path])
        with tree() as t:
            program_tree(t, "shapes")
            views = {up: unitpaths.view(t.root, *up) for up in keys.wanted(facts.load(t.root))}
            self.assertEqual({up for up, v in views.items() if any(p.startswith("dev/") for p in v)},
                             {(PROGRAM_UNIT, "build")})

    def test_the_dependency_file_parses_and_names_only_the_registry(self):
        """The toy's file names dev/gateway-model, the registry's one entry, which dev/gateway-model/build.sh gives:
        the theory GatewayModel of theories/, its flags, Flocq beside Stdlib, and Extract.v, which runs Extraction,
        left out.  A file of any other shape is refused, naming the file."""
        self.assertEqual(dependencies.REGISTRY, {"dev/gateway-model": {
            "theory": "GatewayModel", "dir": "theories", "theories": ("Stdlib", "Flocq"),
            "flags": "-w -register-all,+comment-terminator-in-string", "exclude": ("Extract",)}})
        with open(os.path.join(helpers.PROGRAM, "proofs", "lib", dependencies.FILE), encoding="utf-8") as f:
            self.assertEqual(dependencies.parse(f.read(), "toy"), ("dev/gateway-model",))
        self.assertEqual(dependencies.parse("schema: %s\ndependencies: []\n" % dependencies.SCHEMA, "x"), ())
        for text, why in (("schema: %s\n" % dependencies.SCHEMA, "a dependency file is the mapping"),
                          ("dependencies: [dev/gateway-model]\n", "a dependency file is the mapping"),
                          ("schema: %s\ndependencies: [dev/gateway-model]\nextra: 1\n" % dependencies.SCHEMA,
                           "and nothing else"),
                          ("schema: oss-fuzz-theorems/dependencies/2\ndependencies: [dev/gateway-model]\n",
                           "schema is 'oss-fuzz-theorems/dependencies/2'"),
                          ("schema: %s\ndependencies: dev/gateway-model\n" % dependencies.SCHEMA,
                           "dependencies is a list of paths"),
                          ("schema: %s\ndependencies: [dev/gateway-model, dev/gateway-model]\n" % dependencies.SCHEMA,
                           "names dev/gateway-model twice"),
                          ("schema: [\n", "not YAML")):
            with self.subTest(text=text):
                with self.assertRaisesRegex(dependencies.DependencyError,
                                            "^lib/dependencies.yaml: .*" + re.escape(why)):
                    dependencies.parse(text, "lib/dependencies.yaml")

    def test_an_alias_bomb_is_refused_quickly_with_a_short_message(self):
        """The file is read as the facts files are (yamlio, the deep review's M1): an alias, which repeats a node the
        file gives once, is refused before anything is built, so a few hundred bytes of aliases of aliases (each level
        nine of the one below, here six levels: some 3 MB of text when each is expanded, nine times that for each level
        more) take no time and no memory, and the refusal is short.  A value of the file that a refusal shows is cut to
        dependencies.SHOWN characters."""
        levels = ["a0: &a0 [x, x, x, x, x, x, x, x, x]"]
        for i in range(1, 6):
            levels.append("a%d: &a%d [%s]" % (i, i, ", ".join(["*a%d" % (i - 1)] * 9)))
        for text in ("schema: %s\ndependencies: *a5\n" % dependencies.SCHEMA, "schema: *a5\ndependencies: []\n"):
            with self.subTest(text=text[:20]):
                started = time.monotonic()
                with self.assertRaises(dependencies.DependencyError) as raised:
                    dependencies.parse("bomb:\n" + "".join("  %s\n" % line for line in levels) + text, "f")
                self.assertLess(time.monotonic() - started, 1)
                self.assertLess(len(str(raised.exception)), 300)
                self.assertIn("an alias (*a0)", str(raised.exception))
        long = "x" * 10000
        for text, shown in (("schema: %s\ndependencies: []\n" % long, "schema is 'xxx"),
                            ("schema: %s\ndependencies: [%s]\n" % (dependencies.SCHEMA, long), "names 'xxx")):
            with self.subTest(shown=shown):
                with self.assertRaisesRegex(dependencies.DependencyError, re.escape(shown)) as raised:
                    dependencies.parse(text, "f")
                self.assertLess(len(str(raised.exception)), 400)

    def test_a_path_outside_the_registry_is_refused(self):
        """A proof pull request names no other directory of the tree: the parse refuses it, and so do the key and the
        view of a unit whose file names one, so no check reads it."""
        for path in ("docs", "theories", "dev/gateway-model/theories", "dev/gateway-model/", "../x", "/etc"):
            with self.subTest(path=path):
                with self.assertRaisesRegex(dependencies.DependencyError,
                                            "names %s, which is no dependency a proof may read"
                                            % re.escape(repr(path))):
                    dependencies.parse("schema: %s\ndependencies: [%s]\n" % (dependencies.SCHEMA, path), "f")
        with tree() as t:
            program_tree(t, "shapes")
            rel = helpers.program_lib(t) + "/" + dependencies.FILE
            t.write(rel, "schema: %s\ndependencies: [docs]\n" % dependencies.SCHEMA)
            head = repo(t)
            with self.assertRaisesRegex(keys.NoKey, "^%s at %s does not read: .*'docs'" % (re.escape(rel), head)):
                all_keys(t, head)
            with self.assertRaisesRegex(ValueError, "'docs', which is no dependency a proof may read"):
                unitpaths.view(t.root, PROGRAM_UNIT, "build")

    def test_a_unit_that_names_the_model_holds_its_theories_in_its_key(self):
        """The toy's build key holds the component dependency:dev/gateway-model, the id of dev/gateway-model/theories/
        (its entries and attributes, as every component's), and a plan row shows it."""
        with tree() as t:
            head = self.toy(t)
            comp = all_comps(t, head)[(PROGRAM_UNIT, "build")]
            want = keys.Attributes(t.root, head, (self.MODEL,)).id(self.MODEL)
            self.assertNotEqual(want, "-")
            self.assertEqual(comp[self.COMPONENT], want)
            row = next(r for r, _c, _o in plan.rows(t.root, [(PROGRAM_UNIT, "build")], head)
                       if r["unit"] == PROGRAM_UNIT)
            self.assertEqual(row["key"], keys.key_of(comp))

    def test_a_unit_that_names_the_model_and_opts_in_to_the_shared_proof_library_holds_both(self):
        """The toy with the marker layout.COMMON_MARKER too: its build key holds the model's component and `common`,
        each the id of its folder at the change, and its view holds both folders."""
        with tree() as t:
            program_tree(t, "shapes")
            t.write("common/Base.v", "Definition zero := 0.\n")
            t.write(layout.common_marker(*PROGRAM_UNIT.split("/"), facts.load(t.root).unit_layout(PROGRAM_UNIT)), "")
            head = repo(t)
            comp = all_comps(t, head)[(PROGRAM_UNIT, "build")]
            view = unitpaths.view(t.root, PROGRAM_UNIT, "build")
            for name, rel in ((self.COMPONENT, self.MODEL), ("common", layout.COMMON_DIR)):
                with self.subTest(component=name):
                    self.assertNotEqual(comp[name], "-")
                    self.assertEqual(comp[name], keys.Attributes(t.root, head, (rel,)).id(rel))
                    self.assertIn(rel, view)

    def test_a_unit_that_does_not_name_it_holds_nothing_of_it(self):
        """No component of any other part holds the model, whether the tree has it or not: a fuzz target's keys are
        those of the tree without the model, and the toy with no dependency file (lemmas) holds nothing of it."""
        with tree() as t:
            plain = all_comps(t, repo(t))
        with tree() as t:
            program_tree(t, "lemmas")
            helpers.program_model_files(t)
            first = repo(t)
            comps = all_comps(t, first)
            self.assertEqual([(up, n) for up, c in comps.items() for n in c if n.startswith("dependency:")], [])
            self.assertEqual({up: c for up, c in comps.items() if up[0] != PROGRAM_UNIT}, plain)
            t.write(self.MODEL + "/Trace.v", t.read(self.MODEL + "/Trace.v") + "(* changed *)\n")
            self.assertEqual(changed(all_keys(t, first), all_keys(t, commit(t))), [])

    def test_a_model_definition_edit_moves_the_reading_unit_s_key_alone(self):
        with tree() as t:
            first = self.toy(t)
            before = all_keys(t, first)
            rel = self.MODEL + "/TraceProps.v"
            t.write(rel, t.read(rel).replace("Prop := True.", "Prop := t = t."))
            self.assertEqual(changed(before, all_keys(t, commit(t))), [(PROGRAM_UNIT, "build")])

    def test_a_model_tests_edit_moves_no_key(self):
        """Only dev/gateway-model/theories/ is in the key: its tests, its build script and its CI move none."""
        rest = ("dev/gateway-model/tests/run.sh", "dev/gateway-model/build.sh", "dev/gateway-model/README.md",
                "dev/gateway-model/ci/route.sh")
        with tree() as t:
            for rel in rest:
                t.write(rel, "# as the model has it\n")
            first = self.toy(t)
            for rel in rest:
                t.write(rel, "# changed\n")
            self.assertEqual(changed(all_keys(t, first), all_keys(t, commit(t))), [])

    def model_change(self, t, variant="shapes"):
        """(the base: the toy of variant, a change: the model's TraceProps.v edited) of t."""
        base = self.toy(t, variant)
        rel = self.MODEL + "/TraceProps.v"
        t.write(rel, t.read(rel).replace("Prop := True.", "Prop := t = t."))
        return base, commit(t)

    def model_row(self, t, kind, base, head):
        return next(x for x in plan.rows(t.root, [(PROGRAM_UNIT, "build")], head, base, kind)
                    if x[0]["unit"] == PROGRAM_UNIT)

    def test_a_maintainer_kind_plan_reads_the_change_s_model(self):
        """A pull request's own run (kind maintainer: the base's statements, the change's proofs) keys the toy with the
        change's model, so a change to the model alone moves its build part, and a change that adds the dependency
        file names the new component; the base's model is no part of the change's key."""
        with tree() as t:
            base, head = self.model_change(t)
            row, comp, old = self.model_row(t, "maintainer", base, head)
            self.assertEqual((row["check"], row["why"]), (True, "changed: %s" % self.COMPONENT))
            self.assertEqual(comp[self.COMPONENT], keys.Attributes(t.root, head, (self.MODEL,)).id(self.MODEL))
            self.assertNotEqual(comp[self.COMPONENT], old[self.COMPONENT])
        with tree() as t:
            program_tree(t, "lemmas")
            helpers.program_model_files(t)
            base = repo(t)
            with open(os.path.join(helpers.PROGRAM, "proofs", "lib", dependencies.FILE), encoding="utf-8") as f:
                t.write(helpers.program_lib(t) + "/" + dependencies.FILE, f.read())
            row, comp, old = self.model_row(t, "maintainer", base, commit(t))
            self.assertEqual((row["check"], row["why"]), (True, "changed: %s, proofs" % self.COMPONENT))
            self.assertNotIn(self.COMPONENT, old)

    def test_the_release_kind_plan_reads_the_change_s_model(self):
        """A release (statements and proofs both the change's) keys the toy with the change's model too."""
        with tree() as t:
            base, head = self.model_change(t)
            row, comp, _old = self.model_row(t, "release", base, head)
            self.assertEqual((row["check"], row["why"]), (True, "changed: %s" % self.COMPONENT))
            self.assertEqual(comp[self.COMPONENT], keys.Attributes(t.root, head, (self.MODEL,)).id(self.MODEL))

    def test_a_shape_edit_of_a_unit_with_no_statement_moves_its_key_alone(self):
        """The toy with shape files and no statement (shapes; OSSV-980, D13), beside the fixture's fuzz targets: one
        definition of shape/Shape.v changed, `oft plan --base <tree> --change <tree with the change>` (a release, the
        one kind of pull request that changes a fact) gives the toy's build part `changed` and every other part
        `unchanged from the base`: the statement folder is in the unit's key at the facts commit, shape/ with it, with
        no component of its own."""
        with tree() as t:
            base = self.toy(t, "shapes")
            rel = helpers.PROGRAM_SHAPE + "/Shape.v"
            text = t.read(rel)
            self.assertEqual(text.count("Image) : Prop := True."), 4)
            t.write(rel, text.replace("Image) : Prop := True.", "Image) : Prop := False.", 1))
            head = commit(t)
            buf = io.StringIO()
            plan.plan(t.root, change=head, base=base, out=buf)
            parts = json.loads(buf.getvalue())["parts"]
        self.assertGreater(len({p["unit"] for p in parts}), 1)
        rows = {(p["unit"], p["part"]): (p["check"], p["why"].split(":")[0]) for p in parts}
        self.assertEqual(rows.pop((PROGRAM_UNIT, "build")), (True, "changed"))
        self.assertEqual(set(rows.values()), {(False, "unchanged from the base")})

    def test_paths_a_check_reads_leaves_the_model_out(self):
        """The model's files stay out of the paths that leave a group its checks, as before: the key of each unit
        that reads theories/ holds them, so the plan checks that unit and a marker must carry its new key
        (test_vm_evidence_keys_asks_a_marker_for_the_reading_unit_s_new_key)."""
        model = [self.MODEL + "/Json.v", self.MODEL + "/Extract.v", "dev/gateway-model/tests/run.sh",
                 "dev/gateway-model/build.sh", "dev/gateway-model/theories/dune"]
        self.assertEqual(plan.paths_a_check_reads(model), [])
        self.assertEqual(plan.paths_a_check_reads(model + ["dev/gateway-models/x.v"]), ["dev/gateway-models/x.v"])

    def test_vm_evidence_keys_asks_a_marker_for_the_reading_unit_s_new_key(self):
        """A group that changes the model alone plans the toy's build part, with its new key: a marker that carries the
        key of the base's model leaves the group its checks, and one that carries the new key stands for it."""
        checker = "e" * 64
        with tree() as t:
            base, head = self.model_change(t)
            buf = io.StringIO()
            plan.plan(t.root, change=head, base=base, kind="maintainer", out=buf)
            parts = json.loads(buf.getvalue())["parts"]
            self.assertEqual([(p["unit"], p["part"]) for p in parts if p["check"]], [(PROGRAM_UNIT, "build")])
            new = next(p["key"] for p in parts if p["unit"] == PROGRAM_UNIT)
            old = all_keys(t, base)[(PROGRAM_UNIT, "build")]
            ok, why = plan.vm_evidence_keys(parts, ["%s %s" % (PROGRAM_UNIT, old)], checker, ["1 " + checker])
            self.assertFalse(ok)
            self.assertEqual(why, "%s: its key at this group head is %s and its evidence comment recorded %s"
                             % (PROGRAM_UNIT, new, old))
            self.assertEqual(plan.vm_evidence_keys(parts, ["%s %s" % (PROGRAM_UNIT, new)], checker, ["1 " + checker]),
                             (True, "1 part(s), each with the key its check of record ran on"))


class VmEvidenceUnits(unittest.TestCase):
    """plan.vm_evidence_units, the reader release-check.yml's release-check job runs, in the internal repository and
    with the commit's own tools, over the marker the queue check's `--commit` run posts on the commit, for the units of
    the plan's `cluster` alone: for each unit the plan marks a part of to check, whether a marker's check of record
    stands for it here, so that no check job of the run checks it, and when none does, why and whose marker falls
    short.  A pull request's run and a merge queue group are judged by plan.vm_evidence_keys, one answer for the whole
    run (VmEvidence).  It is in plan.py, which keys.NOT_THE_CHECKER names, so a change to it re-checks no fuzz target
    (test_a_change_to_the_planner_changes_no_key)."""

    # VmEvidence's parts: a build part's components, their key, a planned part and the components the W2 train
    # writes; and the checker of the tree the run checks, which a marker names
    comp = VmEvidence.comp
    key_of = staticmethod(VmEvidence.key_of)
    part = VmEvidence.part
    train = VmEvidence.train
    CHECKER = VmEvidence.CHECKER

    def line(self, comp, part="build"):
        """The (name, key) of the key line PART of this unit carries, under the name plan.evidence_unit gives it:
        the unit alone for its build, `<unit>:<part>` for any other handled part."""
        return (plan.evidence_unit(comp["unit"], part), self.key_of(comp))

    def marker(self, pr, *comps, keys=None, checkers=None, why=None):
        """Pull request PR's marker as the comment reader hands it over: a key line for the build of each of COMPS,
        or the (name, key) lines KEYS, and one checker line naming the checker of the tree the run checks unless
        CHECKERS gives its ids.  With WHY the reader found no marker, and that is its reason."""
        head = "%040x" % pr
        if why is not None:
            return {"pr": pr, "head": head, "url": None, "mode": None, "keys": [], "checkers": [], "why": why}
        return {"pr": pr, "head": head, "url": "https://example.com/acme/proofs/pull/%d#issuecomment-%d" % (pr, pr),
                "mode": "checklog", "keys": [self.line(c) for c in comps] if keys is None else keys,
                "checkers": [self.CHECKER] if checkers is None else checkers, "why": ""}

    def units_of(self, planned, markers, checker=None, base_checker=None):
        """plan.vm_evidence_units, with the checker of the tree and of its base this class's unless given."""
        checker = self.CHECKER if checker is None else checker
        return plan.vm_evidence_units(planned, markers, checker, checker if base_checker is None else base_checker)

    def verdict(self, planned, markers, unit=UNIT, **kw):
        return self.units_of(planned, markers, **kw)["units"][unit]

    COVERED = {"covered": True, "by": [0], "reason": "", "short": []}

    def uncovered(self, reason, short):
        return {"covered": False, "by": [], "reason": reason, "short": short}

    def test_every_planned_part_with_the_key_its_check_of_record_ran_on(self):
        a, b = self.comp(UNIT), self.comp("zlib/api-driver")
        got = self.units_of([self.part(a), self.part(b), self.part(self.comp("x/y"), check=False)],
                            [self.marker(1, a, b)])
        self.assertEqual(got, {"units": {UNIT: self.COVERED, "zlib/api-driver": self.COVERED},
                               "parts_line": "2 part(s), each with the key its check of record ran on"})

    def test_a_component_that_moved_is_a_key_that_differs(self):
        """A proof library another pull request changed reaches this unit's check only through its own proofs
        folder (tools/oft/unitpaths.py), and theories/ is a component of its own: either moves the key.  The reason
        names both keys, and the pull request whose marker recorded the other."""
        for moved in ({"proofs": "pf1"}, {"theories": "th1"}, {"harness": "h1"}, {"image": "i1"}):
            with self.subTest(**moved):
                a, here = self.comp(UNIT), self.comp(UNIT, **moved)
                self.assertEqual(self.verdict([self.part(here)], [self.marker(1, a)]), self.uncovered(
                    "%s has a key that differs: its key here is %s and pull request 1's marker recorded %s"
                    % (UNIT, self.key_of(here), self.key_of(a)), [1]))

    def test_a_unit_with_no_key_line_and_one_two_markers_recorded(self):
        a, other, third = self.comp(UNIT), self.comp(UNIT, proofs="pf1"), self.comp(UNIT, proofs="pf2")
        self.assertEqual(self.verdict([self.part(a)], [self.marker(1)]),
                         self.uncovered("%s has no key line in the marker of pull request 1" % UNIT, [1]))
        # in no marker of two: which one's change moved it is not known here, so both are short
        self.assertEqual(self.verdict([self.part(a)], [self.marker(1), self.marker(2)]), self.uncovered(
            "%s has no key line in the markers of pull request 1, pull request 2" % UNIT, [1, 2]))
        # two markers with a key line for one unit, each with its own key: the one whose key is this tree's covers
        # it, and when neither is, each is named with the key it recorded
        self.assertEqual(self.verdict([self.part(a)], [self.marker(1, other), self.marker(2, a)]),
                         dict(self.COVERED, by=[1]))
        self.assertEqual(self.verdict([self.part(a)], [self.marker(1, other), self.marker(2, third)]), self.uncovered(
            "%s has a key that differs: its key here is %s and pull request 1's marker recorded %s; pull request "
            "2's marker recorded %s" % (UNIT, self.key_of(a), self.key_of(other), self.key_of(third)), [1, 2]))

    def test_a_part_of_a_kind_no_marker_records_and_no_part_at_all(self):
        """A findings part is no kind of plan.HANDLED_PARTS: a key line for it covers nothing, even with its key."""
        a = self.comp(UNIT)
        marker = self.marker(1, keys=[self.line(a), self.line(a, "findings")])
        self.assertEqual(self.verdict([self.part(a), self.part(a, part="findings")], [marker]), self.uncovered(
            "the plan marks %s:findings to check, a part no marker records" % UNIT, [1]))
        self.assertEqual(self.units_of([], []), {"units": {}, "parts_line": ""})
        self.assertEqual(self.units_of([self.part(a, check=False)], [self.marker(1, a)]),
                         {"units": {}, "parts_line": ""})

    def test_a_counterexamples_part_carries_its_own_key_line(self):
        """OSSV-373: a unit with counterexamples is planned [build, counterexamples], and until 2026-11-11 a plan
        with such a part left the group its checks whatever the marker said.  Each planned part carries a line of
        its own, and both must match."""
        a, cx = self.comp(CX_UNIT), self.comp(CX_UNIT, part="counterexamples")
        got = self.units_of([self.part(a), self.part(cx, part="counterexamples")],
                            [self.marker(1, keys=[self.line(a), self.line(cx, "counterexamples")])])
        self.assertEqual(got, {"units": {CX_UNIT: self.COVERED},
                               "parts_line": "2 part(s), each with the key its check of record ran on"})

    def test_a_counterexamples_part_with_no_line_of_its_own_is_named(self):
        """The over-correction the rule above must not make: covering the part because the UNIT has a line.  The
        build's line says nothing about the counterexamples part's key, and the reason names the part."""
        a, cx = self.comp(CX_UNIT), self.comp(CX_UNIT, part="counterexamples")
        self.assertEqual(self.verdict([self.part(a), self.part(cx, part="counterexamples")], [self.marker(1, a)],
                                      unit=CX_UNIT),
                         self.uncovered("%s:counterexamples has no key line in the marker of pull request 1" % CX_UNIT,
                                        [1]))

    def test_a_counterexamples_key_that_differs_is_named(self):
        """A line for the part whose key is not the one here: the part's content key holds what its check reads, so
        this says the counterexamples moved between the two trees."""
        a, cx = self.comp(CX_UNIT), self.comp(CX_UNIT, part="counterexamples")
        was = self.comp(CX_UNIT, part="counterexamples", harness="h1")
        marker = self.marker(1, keys=[self.line(a), self.line(was, "counterexamples")])
        self.assertEqual(self.verdict([self.part(a), self.part(cx, part="counterexamples")], [marker], unit=CX_UNIT),
                         self.uncovered("%s:counterexamples has a key that differs: its key here is %s and pull "
                                        "request 1's marker recorded %s" % (CX_UNIT, self.key_of(cx),
                                                                            self.key_of(was)), [1]))

    def test_a_unit_whose_two_parts_two_markers_cover(self):
        """Each part may be covered by another marker: the unit is covered, and `by` names both."""
        a, cx = self.comp(CX_UNIT), self.comp(CX_UNIT, part="counterexamples")
        got = self.units_of([self.part(a), self.part(cx, part="counterexamples")],
                            [self.marker(1, a), self.marker(2, keys=[self.line(cx, "counterexamples")])])
        self.assertEqual(got, {"units": {CX_UNIT: dict(self.COVERED, by=[0, 1])},
                               "parts_line": "2 part(s), each with the key its check of record ran on"})

    def test_the_reason_is_its_first_class_and_short_names_each_marker_at_fault(self):
        """Of a unit's uncovered parts, the one whose class comes first gives the reason, whatever the plan's order;
        a marker not read comes first of all, and `short` still names the pull request whose key line differs."""
        a, cx, moved = self.comp(CX_UNIT), self.comp(CX_UNIT, part="counterexamples"), self.comp(CX_UNIT, proofs="pf1")
        planned = [self.part(cx, part="counterexamples"), self.part(a)]
        self.assertEqual(self.verdict(planned, [self.marker(1, moved)], unit=CX_UNIT), self.uncovered(
            "%s has a key that differs: its key here is %s and pull request 1's marker recorded %s"
            % (CX_UNIT, self.key_of(a), self.key_of(moved)), [1]))
        unread = self.marker(2, why="the comments could not be read")
        self.assertEqual(self.verdict(planned, [self.marker(1, moved), unread], unit=CX_UNIT), self.uncovered(
            "no marker was read for pull request 2 (the comments could not be read)", [1, 2]))

    def test_a_release_check_reads_the_marker_of_its_commit(self):
        """A release check's one marker is its commit's, with no pull request: a reason names the commit, and no
        pull request is short."""
        a, sha = self.comp(UNIT), "c" * 40
        self.assertEqual(self.verdict([self.part(a)], [dict(self.marker(1, a), pr=None, head=sha)]), self.COVERED)
        missing = dict(self.marker(1, why="no comment of the App for the commit"), pr=None, head=sha)
        self.assertEqual(self.verdict([self.part(a)], [missing]), self.uncovered(
            "no marker was read for commit %s (no comment of the App for the commit)" % sha, []))

    def test_a_marker_of_another_checker_covers_nothing(self):
        """A key says nothing about the tools that computed it (VmEvidence's
        test_the_checker_the_marker_names_is_the_one_the_tree_holds), so the marker names the checker its run used,
        and the run compares it with its own tree's (the OSS Verify lead, 2026-11-06 18:10Z)."""
        a = self.comp(UNIT)
        planned = [self.part(a)]
        self.assertEqual(self.verdict(planned, [self.marker(1, a)]), self.COVERED)
        said = "%s has its key only in a marker of another checker than this tree's %s: " % (UNIT, self.CHECKER)
        # no checker line, two of them, and another checker's id: none covers
        for checkers, why in (([], "pull request 1's marker names 0 checker ids"),
                              ([self.CHECKER] * 2, "pull request 1's marker names 2 checker ids: %s %s"
                               % (self.CHECKER, self.CHECKER)),
                              (["d" * 64], "pull request 1's marker names checker " + "d" * 64)):
            with self.subTest(checkers=checkers):
                self.assertEqual(self.verdict(planned, [self.marker(1, a, checkers=checkers)]),
                                 self.uncovered(said + why, [1]))
        # of two markers, one names it and the other names another: the first's key line covers the unit, and a
        # key line in the second's alone does not
        self.assertEqual(self.verdict(planned, [self.marker(1, a), self.marker(2, a, checkers=["d" * 64])]),
                         self.COVERED)
        self.assertEqual(self.verdict(planned, [self.marker(1), self.marker(2, a, checkers=["d" * 64])]),
                         self.uncovered(said + "pull request 2's marker names checker " + "d" * 64, [2]))

    def test_a_change_that_moves_the_checker_is_not_judged_by_its_own_checker(self):
        """A tree whose keys.checker is not its base's: its markers' runs ran the change's own checker, so no unit is
        covered, however its marker's checker line reads, and the reason names both checkers."""
        a, base = self.comp(UNIT), "d" * 64
        said = ("the change moves keys.checker from %s to %s; a change is not judged by its own checker, and its "
                "route is the migration pin" % ("d" * 12, "e" * 12))
        for checkers in ([self.CHECKER], [base]):
            with self.subTest(checkers=checkers):
                self.assertEqual(self.units_of([self.part(a)], [self.marker(1, a, checkers=checkers)],
                                               base_checker=base),
                                 {"units": {UNIT: self.uncovered(said, [])}, "parts_line": ""})

    def test_no_marker_read_and_a_checker_that_is_no_checker_id(self):
        """Fail closed: a run that read no marker, and a tree or a base whose checker id could not be computed,
        cover nothing."""
        a = self.comp(UNIT)
        planned = [self.part(a)]
        self.assertEqual(self.verdict(planned, []), self.uncovered("no marker was read", []))
        for checker in ("", "not a checker", "E" * 64, "e" * 63):
            with self.subTest(checker=checker):
                self.assertEqual(self.units_of(planned, [self.marker(1, a, checkers=[checker])], checker=checker),
                                 {"units": {UNIT: self.uncovered("the checker of the tree this run checks is no "
                                                                 "checker id: %r" % checker, [])}, "parts_line": ""})
        self.assertEqual(self.verdict(planned, [self.marker(1, a)], base_checker=""),
                         self.uncovered("the checker of its base is no checker id: ''", []))

    def test_a_key_line_whose_key_is_no_key_covers_nothing(self):
        a = self.comp(UNIT)
        for key in ("z" * 64, "a" * 63, ""):
            with self.subTest(key=key):
                got = self.verdict([self.part(a)], [self.marker(1, keys=[(UNIT, key)])])
                self.assertFalse(got["covered"])
                self.assertIn("%s has a key that differs" % UNIT, got["reason"])

    def check_of_record_readers(self):
        """KEYS_LINE and RULING_PART of the stream's check-of-record tool, by which it reads the parts line of a
        plan log and of a release check's log (helpers.check_of_record_readers)."""
        return check_of_record_readers(self, "KEYS_LINE", "RULING_PART")

    def test_the_parts_line_is_the_one_the_check_of_record_reads(self):
        """parts_line counts the parts of the covered units, with one `; k by <ruling>: <names>` for each ruling
        that let a part stand, in vm_evidence_keys' words: the check-of-record tool finds it with KEYS_LINE and reads
        the units a ruling let stand with RULING_PART, as that tool splits them.  A unit not covered is in neither."""
        keys_line, ruling_part = self.check_of_record_readers()

        def ruled(line):
            m = keys_line.match(line)
            self.assertIsNotNone(m, line)
            return {u for part in ruling_part.findall(m.group(1) or "") for u in re.split(r"[,\s]+", part) if u}

        a, b, c = self.comp(UNIT), self.train("zlib/api-driver"), self.comp(CX_UNIT)
        line = self.units_of([self.part(a), self.part(c)], [self.marker(1, a, c)])["parts_line"]
        self.assertEqual(line, "2 part(s), each with the key its check of record ran on")
        self.assertEqual(ruled(line), set())
        # UNIT recorded under ruling 16's older checker, zlib/api-driver before the train, CX_UNIT with no key line
        recorded = [(UNIT, self.key_of(self.comp(UNIT, checker=plan.ONLY_CHECKER[0]))),
                    ("zlib/api-driver", keys.key_of(plan._before_the_train(b)))]   # noqa: SLF001
        got = self.units_of([self.part(a), self.part(b), self.part(c)], [self.marker(1, keys=recorded)])
        self.assertEqual([u for u, v in got["units"].items() if v["covered"]], [UNIT, "zlib/api-driver"])
        self.assertEqual(got["parts_line"], "2 part(s), each with the key its check of record ran on; 1 by ruling "
                                            "16's checker pair: %s; 1 by ruling 20's pre-train tree: zlib/api-driver"
                         % UNIT)
        self.assertEqual(ruled(got["parts_line"]), {UNIT, "zlib/api-driver"})


class LpsImpactIsNotTheChecker(unittest.TestCase):
    def test_the_lps_impact_tool_is_not_the_checker(self):
        """tools/oft/lps_impact.py is run by hand on a clone, and starts a container that runs `python3 -m oft.check`
        in an image of its own, so no check loads it (keys.NOT_THE_CHECKER): a fix to it leaves keys.checker as it was
        and re-checks no fuzz target.  A change to a file of the checker still moves the key."""
        self.assertTrue(keys.not_the_checker("tools/oft/lps_impact.py"))
        with tree() as t:
            t.write("tools/oft/lps_impact.py", "impact\n")
            first = repo(t)
            t.write("tools/oft/lps_impact.py", "impact, with a fix\n")
            second = commit(t)
            self.assertEqual(keys.checker(t.root, first), keys.checker(t.root, second))
            t.write("tools/oft/check.py", "check, with a fix\n")
            third = commit(t)
            self.assertNotEqual(keys.checker(t.root, first), keys.checker(t.root, third))
