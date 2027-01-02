"""Tests of buck2/gen/generators.bzl, the registration of each generator that CI's comparison of the generated files
runs: the entries of buck2/checker_files.bzl that the projects' generator's row names are exactly those that give a
file that buck2/gen/audit.py records it to load or open of its own checkout over every mode of planted trees, so that a
file that a render newly loads fails the audit until an entry gives it; each file that it writes is no checker file;
and the run of //buck2/gen:generators_audit checks a planted tree's generated files under the audit."""

import ast
import json
import os
import shutil
import subprocess
import sys
import tempfile
import types
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
GEN = os.path.dirname(HERE)
ROOT = os.path.dirname(os.path.dirname(GEN))
TOOLS = os.path.join(ROOT, "tools")
sys.path[:0] = [HERE, GEN, TOOLS, os.path.join(ROOT, "buck2", "internal", "ci")]

import test_projects as tp  # noqa: E402
import yaml  # noqa: E402
from oft import facts, port  # noqa: E402
from oft.tests import helpers, test_scripted_split  # noqa: E402

checker_files = tp.checker_files

GENERATOR = "buck2/gen/projects.py"
WHEELS = os.path.dirname(os.path.dirname(yaml.__file__))


def setUpModule():
    if checker_files is None:
        raise unittest.SkipTest(tp.NO_CHECKER_FILES)


def row():
    return next(r for r in checker_files.registered(ROOT) if r["generator"] == GENERATOR)


def planted(t):
    """Lays into t, a test_projects tree of the toy whole program, what reaches each branch of a whole render:
    buck2/gen/BUCK with images.bzl, a proof that approvals.yaml lists, a marker of common/, a unit at another model and
    halts statements split at a scripted driver's counting bit."""
    helpers.name_harness_model(t, tp.UNIT)
    tp.with_build(t, [tp.release_checker(t), helpers.B_CHECKER])
    tp.add_proof(t, "plain_halts")
    t.put_yaml("approvals.yaml", {"schema": "oss-fuzz-theorems/approvals/1", "fuzz_targets": [
        {"fuzz_target": tp.UNIT, "statements": ["plain_halts"], "approved_by": "approver", "date": "2026-11-20",
         "origin": "this-repository"}]})
    tp.lay_common(t, marked=[tp.UNIT])
    helpers.edit(t, test_scripted_split.DSL, test_scripted_split.with_split)


def lay_code(out):
    """Lays the row's code and audit.py alone at out, as golden.bzl lays them for the action, with a facts loader that
    takes its process pool from two files on, as the real one does over the whole repository's facts."""
    for rel in [*checker_files.code(ROOT, GENERATOR), "buck2/gen/audit.py"]:
        os.makedirs(os.path.dirname(os.path.join(out, rel)), exist_ok=True)
        shutil.copyfile(os.path.join(ROOT, rel), os.path.join(out, rel))
    path = os.path.join(out, "tools", "oft", "facts.py")
    with open(path, encoding="utf-8") as f:
        text = f.read()
    line = "POOL_MIN_FILES = %d\n" % facts.POOL_MIN_FILES
    assert text.count(line) == 1
    with open(path, "w", encoding="utf-8") as f:
        f.write(text.replace(line, "POOL_MIN_FILES = 2\n"))
    return out


def code_file(out):
    with open(out, "w", encoding="utf-8") as f:
        f.writelines(p + "\n" for p in checker_files.code(ROOT, GENERATOR))
    return out


def audit_argv(own, tree, code):
    """The arguments of generators_audit's action after its interpreter, as golden.bzl's rule gives them to run_check:
    the folder of its own code at own, its tree of facts at tree, its file of the code's paths at code and its wheels at
    WHEELS."""
    given = []
    anything = tp._Anything()
    impl = tp.bzl_function(os.path.join(GEN, "golden.bzl"), "_generators_audit_impl", {
        **{name: anything for name in ("AnalysisContext", "ArtifactGroupInfo", "PydepsInfo", "ProjectBuildInfo",
                                       "ProjectFactsInfo", "Provider", "TreeFilesInfo", "_prefix")},
        "cmd_args": lambda arg, format="{}": format.format(arg), "_facts_tree": lambda *_: tree,
        "shared_python": lambda ctx, program, args: [program, *args],
        "run_check": lambda ctx, argv: given.append(argv)})
    attrs = types.SimpleNamespace(
        audit=None, code={anything: types.SimpleNamespace(files={GENERATOR: None})}, common=anything, facts=[],
        generator=GENERATOR, groups=[], pydeps={anything: types.SimpleNamespace(dir=WHEELS)}, root=anything, srcs={})
    actions = types.SimpleNamespace(copied_dir=lambda name, files: own, write=lambda name, text: code)
    impl(types.SimpleNamespace(actions=actions, attrs=attrs, label="generators_audit"))
    (argv,) = given
    return argv


def recorded(data, *args, generator=GENERATOR):
    """The files of ROOT that the generator loaded or opened over data with args, as audit.py records them, and its
    run."""
    with tempfile.TemporaryDirectory() as tmp:
        out = os.path.join(tmp, "record.json")
        r = subprocess.run([sys.executable, "-I", "-B", os.path.join(GEN, "audit.py"), "--root", ROOT, "--generator",
                            generator, "--code", code_file(os.path.join(tmp, "code")), "--data", data, "--wheels",
                            WHEELS, "--record", out, "--", *args],
                           capture_output=True, text=True, timeout=170)
        with open(out) as f:
            return set(json.load(f)), r


def given(item, cl):
    """The files of ROOT that one item of a row's code gives (checker_files.code): an entry of its own or of
    GENERATOR_CODE each file that it matches, a CHECKER_EXTRA entry the file that it names, a list's name alone each of
    its entries."""
    if isinstance(item, str) and item not in checker_files.NAMES:
        name, entries = None, [item]
    elif isinstance(item, str):
        name, entries = item, list(getattr(cl, item))
    else:
        name, entries = item[0], [item[1]]
    if name == "CHECKER_EXTRA":
        found = [p for p in entries if os.path.isfile(os.path.join(ROOT, p))]
    else:
        found = checker_files.matching(ROOT, entries)
    gen = checker_files._any(tuple(cl.generated))
    return {p for p in found if gen.fullmatch(p) is None}


def findings_tree(f):
    """f laid as a tree whose unit holds an open finding of a statement that splits its parts, as the findings' render
    takes it."""
    helpers.add_findings(f)
    helpers.align_unpatched_pins(f)
    assert port.port_worktree(f.root, out=tp.io.StringIO()) == 0
    helpers.rename_namespace(f)
    helpers.edit(f, "projects/zlib/project.yaml", lambda y: y.update(enrolled=True))
    rel = "projects/zlib/checksum_fuzzer/findings/stand-in-abort/finding.yaml"
    y = f.yaml(rel)
    normal = y["control"]["plain"]
    y.update(state="open", statements=["asan_agrees"], control={"plain": dict(normal), "asan": dict(normal)},
             input={"plain": dict(normal), "asan": dict(normal, stdout_sha256="c0" * 32)})
    f.put_yaml(rel, y)
    f.write(tp.layout.series_path("zlib", "checksum_fuzzer", tp.layout.NEW), "")
    assert f.generate() == 0, f.last_output


class CodeList(unittest.TestCase):
    """The projects' generator's row: the entries that name its code, its files and its writes."""

    def test_the_entries_are_those_that_give_a_file_that_a_render_loads(self):
        """The union of what audit.py records over the generator's write and --check of the whole planted tree, its
        --check of one project over that project's golden tree, --compare, its texts of a unit that a release keeps and,
        in a tree with the release's rules, of its rebuild, and its write and --check of a tree of findings: each file of
        it is given by an entry of the row, and each entry of the row gives one of them."""
        seen = set()
        with tp.program_copy() as t, helpers.Tree(render=False) as f, tempfile.TemporaryDirectory() as tmp:
            planted(t)
            assert t.generate() == 0, t.last_output
            own = os.path.join(tmp, "golden-zlib")
            findings_tree(f)

            def run(data, *args, **kwargs):
                found, r = recorded(data, *args, **kwargs)
                self.assertIn(r.returncode, (0, 1), "%s: %s" % (args, r.stderr))
                seen.update(found)

            run(t.root, "--root", t.root, "--tools", TOOLS)
            run(t.root, "--root", t.root, "--tools", TOOLS, "--check")
            run(t.root, "--root", t.root, generator="buck2/gen/rendered.py")
            tp.projects.lay_golden(t.root, "zlib", own, True)
            shutil.copyfile(t.path("projects/zlib/BUCK"), os.path.join(own, "projects/zlib/BUCK"))
            run(own, "--root", own, "--tools", TOOLS, "--check", "--project", "zlib")
            run(t.root, "--root", t.root, "--tools", TOOLS, "--compare")
            if os.path.isdir(os.path.join(ROOT, "buck2/rules/release")):
                kept, texts = "zlib/checksum_fuzzer", os.path.join(t.root, "texts.json")
                asset = {k: v for k, v in t.yaml("projects/zlib/project.yaml")["assets"]["port"].items() if k != "release"}
                t.put_yaml("projects/%s/proofs/provenance/PROVENANCE.yaml" % kept, {"port": {"asset": asset}})
                run(t.root, "--root", t.root, "--tools", TOOLS, "--out", texts, "--retained", kept, "--rebuilds", kept)
                self.assertTrue(os.path.exists(texts))
            run(f.root, "--root", f.root, "--tools", TOOLS)
            run(f.root, "--root", f.root, "--tools", TOOLS, "--check")
        cl = checker_files.load(ROOT)
        items = [item for item in row()["code"]]
        self.assertEqual(sorted(seen - set(checker_files.code(ROOT, GENERATOR))), [])
        self.assertEqual([item for item in items if not given(item, cl) & seen], [])

    def test_each_file_of_the_code_is_a_checker_file_and_each_file_that_it_writes_is_none(self):
        cl = checker_files.load(ROOT)
        code = checker_files.code(ROOT, GENERATOR)
        self.assertIn(GENERATOR, code)
        self.assertEqual([p for p in code if not cl.is_checker(p)], [])
        for path in ("projects/zlib/BUCK", "buck2/gen/projects.bzl", "buck2/gen/common_units.bzl",
                     "buck2/gen/release_files.bzl"):
            with self.subTest(path=path):
                self.assertFalse(cl.is_checker(path))
                self.assertNotIn(path, code)
        self.assertTrue(cl.is_checker("buck2/gen/generators.bzl"))
        self.assertTrue(cl.is_checker("buck2/gen/checker.bzl"))

    def test_the_code_stays_the_checker_s_without_the_globs_of_tools(self):
        """Each file of each registered generator's code is a checker file by the list that load computes with
        tools/** gone from its globs, as a later pin move drops it, since the rows' own entries are checker paths in
        their own right (code_globs); the control: that list without them leaves the projects' code out."""
        full = checker_files.load(ROOT)
        cut = full._replace(CHECKER_GLOBS=tuple(g for g in full.CHECKER_GLOBS if g != "tools/**"))
        for found in checker_files.registered(ROOT):
            with self.subTest(generator=found["generator"]):
                code = checker_files.code(ROOT, found["generator"], cut)
                self.assertEqual([p for p in code if not cut.is_checker(p)], [])
        left = [p for p in checker_files.code(ROOT, GENERATOR, cut) if not cut._replace(code_globs=()).is_checker(p)]
        self.assertIn("tools/oft/generate.py", left)

    def test_a_file_that_a_registered_generator_writes_whole_is_no_checker_file_and_one_that_it_writes_in_part_is(self):
        cl = checker_files.load(ROOT)
        for path in ("tools/oft/tests/BUCK", "tests/zlib/BUCK", "buck2/python/BUCK"):
            with self.subTest(path=path):
                self.assertFalse(cl.is_checker(path))
        for path in ("BUCK", "tests/zlib_controls/BUCK", "buck2/python/gen.py"):
            with self.subTest(path=path):
                self.assertTrue(cl.is_checker(path))

    def test_each_written_file_names_the_checks_that_hold_it(self):
        """Each file that a registered generator writes is held, in a change that touches no checker file, by the
        comparison and, in a checker change, by the second build, which writes the file itself."""
        for found in checker_files.registered(ROOT):
            for glob, holders in found["writes"].items():
                with self.subTest(glob=glob):
                    self.assertEqual(sorted(holders), ["compare.py", "second_render.py"])


class AuditTargets(unittest.TestCase):
    def test_the_build_file_beside_each_whole_generator_audits_it(self):
        """compare.py leaves the files of a generator whose code the change touches to this target alone."""
        for path in (r["generator"] for r in checker_files.registered(ROOT) if r["form"] == "whole"):
            with self.subTest(generator=path), open(os.path.join(ROOT, os.path.dirname(path), "BUCK")) as f:
                calls = [n for n in ast.walk(ast.parse(f.read())) if isinstance(n, ast.Call)
                         and isinstance(n.func, ast.Name) and n.func.id == "generators_audit"]
                self.assertIn(path, [k.value.value for n in calls for k in n.keywords if k.arg == "generator"])


class AuditAction(unittest.TestCase):
    """//buck2/gen:generators_audit's run, by the arguments of its rule (audit_argv), from a folder of the generator's
    code alone, over a read-only tree's files with an empty buck2/gen/BUCK, as golden.bzl lays them."""

    @unittest.skipIf(facts.cpus() < 2, "the facts loader starts no pool on one CPU")
    def test_a_check_of_the_planted_tree_passes_the_audit_and_names_each_stale_list(self):
        """The tree's own files pass; then a project list, a list of common/'s units and a list of upstream files that
        a change left behind each fail it, by name, as no golden check takes any of them."""
        with tp.program_copy() as t, tempfile.TemporaryDirectory() as tmp:
            planted(t)
            t.write("tools/publish/upstream-sources/zlib.tsv", "kind\tsource\tcommit\tsha256\tsize\n"
                    "file\thttps://example.org/a\t-\t%s\t1\n" % ("a" * 64))
            written = tp.cli("--root", t.root, "--tools", TOOLS)
            self.assertEqual(written.returncode, 0, written.stderr)
            open(t.path("buck2", "gen", "BUCK"), "w").close()
            laid = os.path.join(tmp, "laid")
            shutil.copytree(t.root, laid, ignore=shutil.ignore_patterns(".git"))
            code = code_file(os.path.join(tmp, "code.txt"))
            own = lay_code(os.path.join(tmp, "code"))

            def read_only(mode_of_folder, mode_of_file):
                for folder, _, names in os.walk(laid):
                    os.chmod(folder, mode_of_folder)
                    for name in names:
                        os.chmod(os.path.join(folder, name), mode_of_file)

            def check():
                read_only(0o555, 0o444)
                try:
                    return subprocess.run([sys.executable, "-I", "-B", *audit_argv(own, laid, code)],
                                          capture_output=True, text=True, timeout=170)
                finally:
                    read_only(0o755, 0o644)

            r = check()
            self.assertEqual((r.returncode, r.stdout, r.stderr), (0, "", ""))
            for rel in ("buck2/gen/common_units.bzl", "buck2/gen/projects.bzl", "buck2/gen/release_files.bzl"):
                with self.subTest(stale=rel):
                    path = os.path.join(laid, rel)
                    with open(path, encoding="utf-8") as f:
                        text = f.read()
                    with open(path, "w", encoding="utf-8") as f:
                        f.write(text.replace("zlib", "gone"))
                    r = check()
                    self.assertEqual((r.returncode, r.stdout), tp.refused(rel + ": differs"))
                    self.assertEqual(r.stderr, "")
                    with open(path, "w", encoding="utf-8") as f:
                        f.write(text)


if __name__ == "__main__":
    unittest.main()
