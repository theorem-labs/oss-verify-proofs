"""Tests of projects.py, the generator of each project's build file, over a copy of oft's fixture tree in the
per-project layout that main has, under main's namespace, whose core theory is the root BUCK's CORE, rendered (oft
port-layout, then oft generate).

The first cases decide the golden target's form: each project's text over a tree of its own folder and the files of no
project (facts_inputs.root_inputs) equals its text over the whole tree, and `--compare` names a planted project whose
text reads a file that its golden check does not take.
"""

import ast
import builtins
import contextlib
import functools
import io
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
GEN = os.path.dirname(HERE)
ROOT = os.path.dirname(os.path.dirname(GEN))
TOOLS = os.path.join(ROOT, "tools")
UNIT_BZL = os.path.join(ROOT, "buck2", "rules", "rocq", "unit.bzl")
sys.path[:0] = [GEN, TOOLS, os.path.join(ROOT, "buck2", "internal", "ci")]

try:
    import checker_files  # noqa: E402
except ModuleNotFoundError:
    checker_files = None
import facts_inputs  # noqa: E402
import projects  # noqa: E402
from oft import facts, generate, keys, layout, port, release_tree, unitpaths  # noqa: E402
from oft.tests import helpers  # noqa: E402

NO_CHECKER_FILES = "no module checker_files: a release's tree, whose cut removes the CI commands"

PYTHON = sys.executable
MARKERS = ("BEGIN-" + "INTERNAL", "END-" + "INTERNAL")
WRITE_AGAIN = projects._assigned(os.path.join(GEN, "golden.bzl"), "WRITE_AGAIN")
_BASE, _PROGRAM = [], []


def base():
    """The rendered fixture in the per-project layout, made once: each test takes a copy (copy)."""
    if not _BASE:
        t = helpers.Tree()
        assert port.port_worktree(t.root, out=io.StringIO()) == 0
        helpers.rename_namespace(t)
        assert t.generate() == 0, t.last_output
        _BASE.append(t)
    return _BASE[0]


def copy():
    return helpers.TreeCopy(base().root)


def program_copy():
    """The rendered fixture in the per-project layout, as base makes it, with oft's toy whole program laid in it whole
    (helpers.program_tree, "full"), made once: each test takes a copy. The toy goes in before the rename of the
    namespace, which then states its theory in the tree's namespace as it does each other harness.yaml's."""
    if not _PROGRAM:
        t = helpers.Tree()
        assert port.port_worktree(t.root, out=io.StringIO()) == 0
        helpers.program_tree(t, "full")
        helpers.rename_namespace(t)
        assert t.generate() == 0, t.last_output
        _PROGRAM.append(t)
    return helpers.TreeCopy(_PROGRAM[0].root)


def texts(root):
    return projects.render_all(facts.load(root))


def cli(*args, gen=GEN):
    return subprocess.run([PYTHON, "-I", os.path.join(gen, "projects.py"), *args], capture_output=True, text=True)


def refused(*lines):
    """(status, stdout) of a --check that names lines, one for each stale file."""
    return 1, "".join(line + "\n" for line in lines) + "To write each of them again, run: %s\n" % WRITE_AGAIN


def calls(text):
    """[(kind, keywords)] of each call of a build file's text, run as Python over recording stand-ins."""
    found = []

    def recorder(kind):
        return lambda **kw: found.append((kind, kw))

    scope = {"load": lambda *a: None, "glob": lambda include, exclude=(): ("glob", tuple(include), tuple(exclude))}
    for kind in ("project_facts", "golden", "filegroup", "ossv_unit", "ossv_archive", "checks", "archive_result",
                 "release_files"):
        scope[kind] = recorder(kind)
    exec(compile(text, "BUCK", "exec"), scope)
    return found


def units_of(text):
    """The keywords of each ossv_unit call of a build file's text by the unit's name, with what the units of a project
    share (proofs, parts) under the unit's own name, as unit.bzl reads it, and its proofs' theories among its theories."""
    given = {"UNIT": projects.UNIT}
    proofs, parts = (bzl_function(UNIT_BZL, name, given) for name in ("_unit_proofs", "_unit_parts"))
    out = {}
    for kind, kw in calls(text):
        if kind == "ossv_unit":
            h = kw["name"]
            theories = {**kw["theories"], **proofs(kw.pop("proofs"), h, kw["theories"][h]["name"])}
            out[h] = dict(kw, theories=theories, parts=parts(kw["parts"], h))
    return out


class _Anything:
    """A stand-in of a name that a build file loads or that Buck2 gives it: a call, a sum and an index give it again,
    and it holds nothing, so that a dict's union with it gives the dict."""

    def __call__(self, *args, **kwargs):
        return self

    def __add__(self, other):
        return self

    __radd__ = __add__

    def __ror__(self, other):
        return other

    def __getitem__(self, key):
        return self

    def __iter__(self):
        return iter(())


def build_calls(text, kind, given=None):
    """The keywords of each call of kind in the build file text, run as Python with each name of given ({name: value})
    bound to its value, Python's builtins as themselves (they do what Starlark's of the same names do), and each other
    name that it uses and does not bind standing for anything (_Anything)."""
    tree = ast.parse(text)
    found = []
    scope = {n.id: _Anything() for n in ast.walk(tree) if isinstance(n, ast.Name) and not hasattr(builtins, n.id)}
    scope.update(given or {})
    scope[kind] = lambda **kw: found.append(kw)
    exec(compile(tree, "BUCK", "exec"), scope)
    return found


def bzl_function(path, name, given=None):
    """The function name of the Starlark file at path, its def run as Python, which runs the subset of Starlark that
    such a def is written in alike, with each name of given ({name: value}) bound to its value."""
    with open(path, encoding="utf-8") as f:
        tree = ast.parse(f.read(), path)
    defs = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name]
    assert len(defs) == 1, "%s defines no one %s" % (path, name)
    scope = dict(given or {})
    exec(compile(ast.Module(body=defs, type_ignores=[]), path, "exec"), scope)
    return scope[name]


def lay(src, dest, rels, empty=()):
    for rel in rels:
        os.makedirs(os.path.dirname(os.path.join(dest, rel)), exist_ok=True)
        shutil.copyfile(os.path.join(src, rel), os.path.join(dest, rel))
    for rel in empty:
        os.makedirs(os.path.dirname(os.path.join(dest, rel)), exist_ok=True)
        open(os.path.join(dest, rel), "w").close()


def golden_common(text):
    """Whether the golden call of a build file's text takes the shared proof library's stand-ins (golden.bzl)."""
    (kw,) = [kw for kind, kw in calls(text) if kind == "golden"]
    return kw.get("common", False)


def lay_proof(t, s, unit):
    """A proof of unit's statement s, in the per-project layout."""
    st = next(x for x in facts.load(t.root).statements() if x.id == "%s/%s" % (unit, s))
    p, h = unit.split("/")
    folder = layout.proof_dir(p, h, s, layout.NEW)
    t.put_yaml(folder + "/proof.yaml", {"schema": "oss-fuzz-theorems/proof/1", "proves": st.id,
                                        "fingerprint": st.fingerprint})
    t.write(folder + "/Proof.v", "Theorem %s_holds : True. Proof. exact I. Qed.\n" % s)


def add_proof(t, s, unit="zlib/checksum_fuzzer"):
    """A proof of unit's statement s, in the per-project layout, rendered."""
    lay_proof(t, s, unit)
    assert t.generate() == 0, t.last_output


def lay_counterexample(t, s, unit):
    """A counterexample of unit's statement s, in the per-project layout, with the fixture's runs, on s's build."""
    dest = layout.counterexample_dir(*unit.split("/"), s, layout.NEW)
    shutil.copytree(base().path("projects", "json", "fuzzer-parse_bjdata", "counterexamples", "plain_halts"),
                    t.path(dest))
    y = t.yaml(dest + "/expect.yaml")
    (build,) = t.yaml("projects/%s/harness.yaml" % unit)["statements"][s]["builds"]
    t.put_yaml(dest + "/expect.yaml", dict(y, statement="%s/%s" % (unit, s), observed=dict(y["observed"], build=build)))


def copied_gen(tmp):
    """A copy of buck2/gen's generator under tmp/buck2/gen."""
    gen = os.path.join(tmp, "buck2", "gen")
    os.makedirs(gen)
    for name in ("projects.py", "dune.py", "facts_inputs.py", "golden.bzl"):
        shutil.copyfile(os.path.join(GEN, name), os.path.join(gen, name))
    shutil.copyfile(os.path.join(ROOT, "BUCK"), os.path.join(tmp, "BUCK"))
    return gen


def release_checker(t):
    from oft import unitmodel
    return unitmodel.resolve(facts.load(t.root).release).checker


def with_build(t, checkers):
    """buck2/gen/BUCK in t, and an images.bzl of checkers."""
    os.makedirs(t.path("buck2", "gen"), exist_ok=True)
    shutil.copyfile(os.path.join(GEN, "BUCK"), t.path("buck2", "gen", "BUCK"))
    images = {c: {"role": "checker", "interface": False} for c in checkers}
    os.makedirs(t.path("buck2", "toolchains", "rocq"), exist_ok=True)
    with open(t.path("buck2", "toolchains", "rocq", "images.bzl"), "w") as f:
        f.write("IMAGES = %r\n" % images)


class Golden(unittest.TestCase):
    """The comparison that decides the golden target's form."""

    def test_each_text_over_its_golden_inputs_equals_its_text_over_the_tree(self):
        """The golden action's tree (projects.lay_golden): the project's facts files, an empty file for each stand-in,
        and the files of no project."""
        with program_copy() as t:
            add_proof(t, "plain_halts")
            whole = texts(t.root)
            for rel, text in sorted(whole.items()):
                with tempfile.TemporaryDirectory() as own:
                    projects.lay_golden(t.root, rel.split("/")[1], own, golden_common(text))
                    self.assertEqual(texts(own), {rel: text}, rel)

    def test_compare_names_a_project_whose_text_reads_a_file_that_its_golden_check_does_not_take(self):
        """The marker of a zlib unit whose proofs use common/, by a generator whose stand-in globs leave the marker
        out."""
        with copy() as t, tempfile.TemporaryDirectory() as tmp:
            lay_common(t, marked=[UNIT])
            gen = copied_gen(tmp)
            path, glob = os.path.join(gen, "facts_inputs.py"), '    "*/proofs/" + layout.COMMON_MARKER,\n'
            with open(path) as f:
                text = f.read()
            self.assertEqual(text.count(glob), 1)
            with open(path, "w") as f:
                f.write(text.replace(glob, ""))
            r = cli("--root", t.root, "--tools", TOOLS, "--compare", gen=gen)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("projects/zlib/BUCK", r.stdout)
            self.assertNotIn("projects/json/BUCK", r.stdout)
            self.assertFalse(os.path.lexists(t.path("projects", "zlib", "BUCK")))


class Texts(unittest.TestCase):
    def test_the_keys_are_the_projects_with_a_unit_that_builds(self):
        with copy() as t:
            tree = facts.load(t.root)
            built = {"projects/%s/BUCK" % p.name for p in tree.projects.values()
                     if any(h.builds() for h in p.harnesses.values())}
            self.assertEqual(set(texts(t.root)), built)
            self.assertEqual(built, {"projects/json/BUCK", "projects/zlib/BUCK"})

    def test_project_checks_take_each_unit_that_builds(self):
        with copy() as t:
            for text in texts(t.root).values():
                aggregate = [kw for kind, kw in calls(text) if kind == "checks"]
                self.assertEqual(len(aggregate), 1)
                self.assertEqual(aggregate[0], {"name": "checks", "srcs": [":" + n for n in units_of(text)],
                                                "visibility": ["PUBLIC"]})

    def test_each_text_names_the_release_files_of_its_project(self):
        """The check of a release's files takes them from there."""
        with copy() as t:
            archives = {p: {kind: [asset["file"], asset["sha256"], asset["bytes"]] for kind, asset in
                            t.yaml("projects/%s/project.yaml" % p)["assets"].items()} for p in ("json", "zlib")}
            self.assertEqual(set(archives["zlib"]), {"bin", "src", "src_manifest", "port"})
            named = {rel.split("/")[1]: [kw for kind, kw in calls(text) if kind == "release_files"]
                     for rel, text in texts(t.root).items()}
            self.assertEqual(named, {p: [{"name": "release_files", "archives": archives[p]}] for p in archives})

    def test_a_project_with_an_archive_and_no_unit_that_builds_has_a_build_file(self):
        """The check of the archives needs one for each project that a user can fetch an archive of."""
        with copy() as t:
            tree = facts.load(t.root)
            zlib = tree.projects["zlib"]
            self.assertEqual(zlib.data["status"], "available")
            builds = facts.Harness.builds
            with mock.patch.object(facts.Harness, "builds", lambda h, **kw: [] if h.project is zlib else builds(h, **kw)):
                got = projects.render_all(tree)
                self.assertEqual(sorted(got), ["projects/json/BUCK", "projects/zlib/BUCK"])
                kinds = [kind for kind, _ in calls(got["projects/zlib/BUCK"])]
                self.assertNotIn("ossv_unit", kinds)
                self.assertEqual((kinds.count("ossv_archive"), kinds.count("archive_result")), (1, 1))
                pin = zlib.data["assets"].pop("bin")
                zlib.data["assets"]["port"] = pin
                with self.assertRaisesRegex(projects.GeneratorError, "projects/zlib/project.yaml: .*no assets.bin"):
                    projects.render_all(tree)
                zlib.data.update(status="withdrawn", reason="other", reason_args={"release": "1", "text": "a reason"})
                self.assertEqual(sorted(projects.render_all(tree)), ["projects/json/BUCK"])

    def test_a_private_harness_and_a_held_statement_appear_and_no_text_holds_a_marker(self):
        with copy() as t:
            helpers.edit(t, "projects/zlib/project.yaml", lambda y: y.update(private_harnesses=["api-driver"]))
            add_proof(t, "asan_agrees")
            tree = facts.load(t.root)
            self.assertEqual(facts.hold(tree).entries, {"zlib/api-driver"})
            out = texts(t.root)
            units = units_of(out["projects/zlib/BUCK"])
            self.assertEqual(sorted(units), ["api-driver", "checksum_fuzzer"])
            self.assertIn("checksum_fuzzer/proofs/*", units["checksum_fuzzer"]["theories"])
            for rel, text in out.items():
                for marker in MARKERS:
                    self.assertNotIn(marker, text, rel)

    def test_a_statement_that_an_open_finding_holds_keeps_its_unit(self):
        t = helpers.Tree(render=False)
        with t:
            helpers.add_findings(t)
            helpers.align_unpatched_pins(t)
            assert port.port_worktree(t.root, out=io.StringIO()) == 0
            helpers.rename_namespace(t)
            helpers.edit(t, "projects/zlib/project.yaml", lambda y: y.update(enrolled=True))
            rel = "projects/zlib/checksum_fuzzer/findings/stand-in-abort/finding.yaml"
            y = t.yaml(rel)
            normal = y["control"]["plain"]
            different = dict(normal, stdout_sha256="c0595f8938f4c1b33f96d71df39e76f1dc58784e820217db6dbc0797eeecde70")
            y.update(state="open", statements=["asan_agrees"], input={"plain": dict(normal), "asan": different},
                     control={"plain": dict(normal), "asan": dict(normal)})
            t.put_yaml(rel, y)
            t.write(layout.series_path("zlib", "checksum_fuzzer", layout.NEW), "")
            self.assertEqual(t.generate(), 0, t.last_output)
            held = facts.hold(facts.load(t.root)).statements
            self.assertIn("checksum_fuzzer/asan_agrees", held.get("zlib", set()))
            units = units_of(texts(t.root)["projects/zlib/BUCK"])
            self.assertIn("checksum_fuzzer", units)
            self.assertEqual(units["checksum_fuzzer"]["parts"]["findings"]["binaries"], [":unpatched-bin"])

    def test_a_target_with_every_statement_withdrawn_gets_no_build_check(self):
        """A published fuzz target that has withdrawn each of its statements, as the rules allow, leaves a check of its
        build nothing to check, so keys.wanted asks for none and its text holds none. A whole program keeps its check,
        which compiles its images."""
        def checked(out):
            return {"%s/%s" % (rel.split("/")[1], h) for rel, text in out.items()
                    for h, unit in units_of(text).items() if "build" in unit["parts"]}

        with program_copy() as t:
            before = checked(texts(t.root))
            self.assertLessEqual({UNIT, "toy/prog"}, before)
            for unit in (UNIT, "toy/prog"):
                withdraw(t, unit)
            self.assertEqual(helpers.errors(t), [])
            out = texts(t.root)
            self.assertEqual(checked(out), before - {UNIT})
            self.assertEqual(checked(out), {unit for unit, part in keys.wanted(facts.load(t.root)) if part == "build"})
            self.assertEqual(list(units_of(out["projects/zlib/BUCK"])["checksum_fuzzer"]["parts"]), ["counterexamples"])

    def test_the_texts_of_oft_generate_that_a_caller_gives_are_the_ones_that_the_build_files_follow(self):
        import dune
        rel = "projects/json/fuzzer-parse_bjdata/dune"
        with copy() as t:
            tree = facts.load(t.root)
            given = generate.render_all(tree)
            self.assertEqual(projects.render_all(tree, given), texts(t.root))
            with self.assertRaises(dune.DuneError) as e:
                projects.render_all(tree, {**given, rel: "(planted)\n"})
            self.assertIn(rel, str(e.exception))


# Every file of a package: Buck2's glob `**` matches no file or folder whose name starts with `.`.
EVERY_FILE = ("**", "**/.*", "**/.*/**")


def exports_of(text):
    return [kw for kind, kw in calls(text) if kind == "filegroup" and kw["name"] == "export"]


class Export(unittest.TestCase):
    """Each text's filegroup export: every file of the project's package, by globs and excludes that read no file."""

    def want(self):
        return {"name": "export", "srcs": ("glob", EVERY_FILE, projects.EXPORT_EXCLUDES), "visibility": ["PUBLIC"]}

    def test_the_export_reads_no_file(self):
        """Over the golden action's tree, the project's facts files, an empty file for each stand-in and the files of
        no project, beside a .gitignore of planted patterns alone, each text holds the export as over the whole tree,
        and the planted patterns in the whole tree's .gitignore change no text."""
        with copy() as t:
            whole = texts(t.root)
            planted = "*.planted\nplanted/\n/projects/*/planted/\n"
            t.write(".gitignore", planted, mode="a")
            self.assertEqual(texts(t.root), whole)
            for rel, text in sorted(whole.items()):
                self.assertEqual(exports_of(text), [self.want()], rel)
                mine = "projects/%s/" % rel.split("/")[1]
                with tempfile.TemporaryDirectory() as own:
                    lay(t.root, own, [r for r in facts_inputs.tree_inputs(t.root) if r.startswith(mine)]
                        + facts_inputs.root_inputs(t.root),
                        [r for r in facts_inputs.stand_ins(t.root) if r.startswith(mine)])
                    with open(os.path.join(own, ".gitignore"), "w") as f:
                        f.write(planted)
                    self.assertEqual(texts(own), {rel: text}, rel)


class Inputs(unittest.TestCase):
    """What changes a text and what does not."""

    def test_a_planted_change_of_the_theories_in_harness_dune_tmpl_changes_the_build_file(self):
        with copy() as t, tempfile.TemporaryDirectory() as tmp:
            before = texts(t.root)
            tools = os.path.join(tmp, "tools")
            shutil.copytree(os.path.join(TOOLS, "oft"), os.path.join(tools, "oft"),
                            ignore=shutil.ignore_patterns("tests", "__pycache__"))
            tmpl = os.path.join(tools, "oft", "templates", "harness-dune.tmpl")
            with open(tmpl) as f:
                text = f.read()
            self.assertEqual(text.count("(theories $theories)"), 1)
            with open(tmpl, "w") as f:
                f.write(text.replace("(theories $theories)", "(theories $theories Planted)"))
            r = cli("--root", t.root, "--tools", tools)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            for rel, old in before.items():
                with open(t.path(rel)) as f:
                    new = f.read()
                self.assertNotEqual(new, old, rel)
                self.assertIn('"Planted"', new, rel)

    def test_an_unknown_dune_field_fails_naming_the_file(self):
        with copy() as t, tempfile.TemporaryDirectory() as tmp:
            tools = os.path.join(tmp, "tools")
            shutil.copytree(os.path.join(TOOLS, "oft"), os.path.join(tools, "oft"),
                            ignore=shutil.ignore_patterns("tests", "__pycache__"))
            tmpl = os.path.join(tools, "oft", "templates", "harness-dune.tmpl")
            with open(tmpl) as f:
                text = f.read()
            with open(tmpl, "w") as f:
                f.write(text.replace("(theories $theories)", "(theories $theories)\n (planted field)"))
            r = cli("--root", t.root, "--tools", tools)
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("projects/json/fuzzer-parse_bjdata/dune", r.stdout + r.stderr)
            self.assertIn("planted", r.stdout + r.stderr)
            self.assertFalse(os.path.lexists(t.path("projects", "json", "BUCK")))

    def test_a_template_that_renders_a_refused_dune_project_or_images_rule_stops_the_generator(self):
        """dune-project.tmpl's accept_alternative_dune_file_name, which each build view's dune-project would hold, and
        an images/dune rule with an argument that the tree's shape lacks stop the generator, naming the file."""
        with copy() as t, tempfile.TemporaryDirectory() as tmp:
            tools = os.path.join(tmp, "tools")
            shutil.copytree(os.path.join(TOOLS, "oft"), os.path.join(tools, "oft"),
                            ignore=shutil.ignore_patterns("tests", "__pycache__"))
            for name, old, new, said in (
                    ("dune-project.tmpl", "(name $opam_stem)\n", "(name $opam_stem)\n(accept_alternative_dune_file_name)\n",
                     "projects.py: dune-project: the stanza (accept_alternative_dune_file_name ...)"),
                    ("images-dune.tmpl", "--namespace $namespace)", "--namespace $namespace --prelude Planted.v)",
                     "/images/dune: an elf-snapshot rule: (action (run elf-snapshot %{elf} ")):
                with self.subTest(name):
                    tmpl = os.path.join(tools, "oft", "templates", name)
                    with open(tmpl) as f:
                        text = f.read()
                    self.assertEqual(text.count(old), 1)
                    with open(tmpl, "w") as f:
                        f.write(text.replace(old, new))
                    r = cli("--root", t.root, "--tools", tools)
                    with open(tmpl, "w") as f:
                        f.write(text)
                    self.assertNotEqual(r.returncode, 0)
                    self.assertIn(said, r.stderr)
                    self.assertFalse(os.path.lexists(t.path("projects", "json", "BUCK")))

    def test_the_reader_fails_naming_the_file_on_a_form_it_does_not_read(self):
        import dune
        for text in ("(rocq.theory (name A) (planted x))", "(planted)", "(include_subdirs unqualified)",
                     "(rule (targets A.v) (deps (:elf %{project_root}/x)) (action (run other %{elf} A.v)))"):
            with self.assertRaises(dune.DuneError) as e:
                dune.theory(text, "projects/p/h/dune") if "rule" not in text else dune.images(text, "p/images/dune")
            self.assertIn("dune", str(e.exception))

    def test_a_dependencies_yaml_edit_changes_the_output(self):
        with program_copy() as t:
            before = texts(t.root)["projects/toy/BUCK"]
            self.assertIn("GatewayModel", before)
            lib = layout.proof_lib_dir("toy", "prog", layout.NEW)
            t.write(lib + "/dependencies.yaml", "schema: oss-fuzz-theorems/dependencies/1\ndependencies: []\n")
            self.assertNotEqual(texts(t.root)["projects/toy/BUCK"], before)

    def test_a_new_proof_folder_of_a_unit_leaves_the_output_unchanged(self):
        with copy() as t:
            add_proof(t, "plain_halts")
            before = texts(t.root)
            self.assertIn("checksum_fuzzer/proofs/*", units_of(before["projects/zlib/BUCK"])["checksum_fuzzer"]["theories"])
            add_proof(t, "asan_halts")
            self.assertEqual(texts(t.root), before)


class FirstFiles(unittest.TestCase):
    """A unit's build file names its proof folders, its proof library and its counterexamples before the first of them
    exists, so the first of each leaves --check with nothing to report: in a whole tree, the fixture's, and in the
    tree of ada-url's golden check, where this checkout holds ada-url."""

    def nothing_to_report(self, add):
        """--check's answer after add(t, unit), of a unit that holds no proof, no library and no counterexample."""
        with copy() as t:
            with_build(t, [release_checker(t)])
            r = cli("--root", t.root, "--tools", TOOLS)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertNotIn(UNIT, facts.load(t.root).unit_kinds)
            add(t, UNIT)
            self.assertEqual(t.generate(), 0, t.last_output)
            r = cli("--root", t.root, "--tools", TOOLS, "--check")
            self.assertEqual((r.returncode, r.stdout), (0, ""), r.stderr)
        if not os.path.isfile(os.path.join(ROOT, "projects", "ada-url", "project.yaml")):
            return
        with tempfile.TemporaryDirectory() as laid:
            projects.lay_golden(ROOT, "ada-url", laid, False)
            for kind in layout.CHANGE_NAMES:
                shutil.rmtree(os.path.join(laid, "projects", "ada-url", "can_parse", kind), ignore_errors=True)
            with helpers.TreeCopy(laid) as t:
                args = ("--root", t.root, "--tools", TOOLS, "--project", "ada-url")
                r = cli(*args)
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                add(t, "ada-url/can_parse")
                self.assertTrue(facts.load(t.root).unit_kinds["ada-url/can_parse"])
                r = cli(*args, "--check")
                self.assertEqual((r.returncode, r.stdout), (0, ""), r.stderr)

    def test_a_unit_s_first_proof(self):
        self.nothing_to_report(lambda t, unit: lay_proof(t, "plain_halts", unit))

    def test_a_first_proof_folder_with_no_proof_yaml_still_stops_the_run(self):
        """The build file names a unit's proof folders before it holds one, and takes no folder for a proof that the
        facts do not."""
        folder = layout.proof_dir(*UNIT.split("/"), "plain_halts", layout.NEW)
        with copy() as t:
            with_build(t, [release_checker(t)])
            self.assertEqual(cli("--root", t.root, "--tools", TOOLS).returncode, 0)
            t.write(folder + "/Proof.v", "(* *)\n")
            r = cli("--root", t.root, "--tools", TOOLS, "--check")
            self.assertEqual((r.returncode, r.stdout), (1, ""))
            self.assertIn("the facts do not load: %s: a proof directory without proof.yaml" % folder, r.stderr)

    def test_a_whole_program_s_list_of_top_lemmas(self):
        """The build file names the list's path for a whole program, and for no fuzz target, whose build part checks
        no lemmas."""
        rel = layout.proof_lib_dir("toy", "prog", layout.NEW) + "/top-lemmas.txt"
        with program_copy() as t:
            before = texts(t.root)
            lemmas = {h: unit["parts"]["build"].get("lemmas") for text in before.values()
                      for h, unit in units_of(text).items()}
            self.assertEqual(lemmas, {"prog": rel.removeprefix("projects/toy/"), "api-driver": None,
                                      "checksum_fuzzer": None, "fuzzer-parse_bjdata": None})
            os.remove(t.path(rel))
            self.assertEqual(texts(t.root), before)


class OldLayout(unittest.TestCase):
    """A file of a unit or a project's unpatched.yaml in the old layout, which facts.load reads as it reads one in the
    per-project layout, and which no glob of a build file reaches: the generator stops, naming where it is, in place of
    a build file that leaves it out."""

    def refused(self, t, *old):
        """In t, a tree that --check passes, each path of old, one of layout's of a layout, moves from the per-project
        layout to the old one: the facts still load, and a run with --check exits 1, naming each, and so does one
        without, which writes nothing."""
        with_build(t, [release_checker(t)])
        args = ("--root", t.root, "--tools", TOOLS)
        self.assertEqual(cli(*args).returncode, 0)
        for path in old:
            os.renames(t.path(path(layout.NEW)), t.path(path(layout.OLD)))
        self.assertEqual(facts.load(t.root).errors, [])
        names = ", ".join(sorted(path(layout.OLD) + ("/" if os.path.isdir(t.path(path(layout.OLD))) else "")
                                 for path in old))
        for more in (("--check",), ("--check", "--project", "zlib"), ()):
            if not more:
                os.remove(t.path("projects/json/BUCK"))
            with self.subTest(args=more):
                r = cli(*args, *more)
                self.assertEqual((r.returncode, r.stdout), (1, ""), r.stderr)
                self.assertIn("projects.py: %s: in the old layout" % names, r.stderr)
        self.assertFalse(os.path.lexists(t.path("projects/json/BUCK")))

    def test_a_counterexample(self):
        with copy() as t:
            lay_counterexample(t, "plain_halts", UNIT)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.refused(t, functools.partial(layout.counterexamples_dir, *UNIT.split("/")))


class Command(unittest.TestCase):
    def test_it_writes_each_build_file_and_removes_one_with_no_text(self):
        with copy() as t:
            t.write("projects/tcmalloc/BUCK", "stale\n")
            r = cli("--root", t.root, "--tools", TOOLS)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            for rel, text in texts(t.root).items():
                with open(t.path(rel)) as f:
                    self.assertEqual(f.read(), text)
            self.assertFalse(os.path.lexists(t.path("projects", "tcmalloc", "BUCK")))

    def test_a_whole_tree_whose_facts_do_not_load_stops_it_before_any_write(self):
        with copy() as t:
            with_build(t, [release_checker(t)])
            rel = "projects/zlib/checksum_fuzzer/harness.yaml"
            t.write(rel, "no_such_field: 1\n", "a")
            for more in ((), ("--check",)):
                with self.subTest(args=more):
                    r = cli("--root", t.root, "--tools", TOOLS, *more)
                    self.assertEqual((r.returncode, r.stdout), (1, ""), r.stderr)
                    self.assertIn("projects.py: the facts do not load: %s: " % rel, r.stderr)
            self.assertFalse(os.path.lexists(t.path("projects", "zlib", "BUCK")))

    def test_check_exits_1_on_a_differing_a_missing_and_an_extra_build_file(self):
        with copy() as t:
            self.assertEqual(cli("--root", t.root, "--tools", TOOLS).returncode, 0)
            r = cli("--root", t.root, "--tools", TOOLS, "--check")
            self.assertEqual((r.returncode, r.stdout), (0, ""), r.stderr)
            with open(t.path("projects/zlib/BUCK"), "a") as f:
                f.write(" ")
            os.remove(t.path("projects/json/BUCK"))
            t.write("projects/tcmalloc/BUCK", "extra\n")
            r = cli("--root", t.root, "--tools", TOOLS, "--check")
            self.assertEqual((r.returncode, r.stdout), refused(
                "projects/json/BUCK: missing", "projects/tcmalloc/BUCK: not rendered", "projects/zlib/BUCK: differs"))
            with open(t.path("projects/tcmalloc/BUCK")) as f:
                self.assertEqual(f.read(), "extra\n")

    TABLE = "# manifest: %s\nkind\tsource\tcommit\tsha256\tsize\n" % ("e" * 64)

    def rows(self, t, name, *rows):
        t.write("%s/%s.tsv" % (projects.UPSTREAM_ROWS, name), self.TABLE + "".join(
            "%s\thttps://example.org/a\t-\t%s\t%d\n" % row for row in rows))

    def release_files(self, t):
        return [projects._assigned(t.path(projects.RELEASE_FILES), n) for n in ("RELEASE_FILES", "UPSTREAM")]

    def test_it_writes_and_checks_the_release_files_of_no_project_and_the_upstream_files(self):
        """A rule names a stored file by its SHA-256 and its size, and a Starlark file reads no table."""
        def pin(name, digit):
            return {"file": name, "sha256": digit * 64, "bytes": int(digit)}

        args = ("--tools", TOOLS)
        with copy() as t:
            with_build(t, [release_checker(t)])
            helpers.edit(t, "release.yaml", lambda y: y.update(
                recipes=[dict(pin("recipe.tar.zst", "1"), release="v2026.11.0"),
                         dict(pin("recipe.tar.zst", "2"), release="v2026.10.0")],
                sources={"release": "sources-v1", "toolchain": pin("toolchain-src.tar.zst", "3"),
                         "sysroot": pin("sysroot-src.tar.zst", "4")}))
            a, b, c = "a" * 64, "b" * 64, "c" * 64
            self.rows(t, "zlib", ("git", b, 2), ("file", a, 1), ("file", a, 1), ("git-blobs", c, 3))
            self.rows(t, "json", ("git-blobs", c, 3))
            r = cli("--root", t.root, *args)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertEqual(self.release_files(t), [
                {"recipe": ["recipe.tar.zst", "1" * 64, 1], "recipe-2": ["recipe.tar.zst", "2" * 64, 2],
                 "toolchain-src": ["toolchain-src.tar.zst", "3" * 64, 3],
                 "sysroot-src": ["sysroot-src.tar.zst", "4" * 64, 4]},
                {"zlib": [a + ":1", b + ":2"]}])
            text = t.read(projects.RELEASE_FILES)
            self.assertEqual([line for line in release_tree.strip_internal_blocks(text).splitlines()
                              if not line.startswith("#")], ["RELEASE_FILES = {", "}", "", "UPSTREAM = {", "}"])
            self.rows(t, "zlib", ("git", b, 2))
            r = cli("--root", t.root, *args, "--check")
            self.assertEqual((r.returncode, r.stdout), refused(projects.RELEASE_FILES + ": differs"), r.stderr)

    def test_project_files_is_each_text_that_the_projects_give_a_whole_tree(self):
        """project_files gives the build file of each project with a unit that builds and the two lists, as the command
        writes them, and unit_images the checker of each unit that these files name."""
        with copy() as t:
            with_build(t, [release_checker(t)])
            helpers.name_harness_model(t, UNIT)
            withhold(t, "zlib/api-driver")
            add_proof(t, "plain_halts")
            lay_common(t, marked=[UNIT])
            r = cli("--root", t.root, "--tools", TOOLS)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            tree = facts.load(t.root)
            made = projects.project_files(tree)
            self.assertEqual(sorted(made), [projects.COMMON_UNITS, projects.LIST, "projects/json/BUCK",
                                            "projects/zlib/BUCK"])
            for rel, text in made.items():
                with open(t.path(rel)) as f:
                    self.assertEqual(f.read(), text, rel)
            images = projects.unit_images(tree)
            self.assertEqual({u.split("/")[0] for u in images}, {"json", "zlib"})
            self.assertEqual(images.pop(UNIT), helpers.B_CHECKER)
            self.assertEqual(set(images.values()), {release_checker(t)})
            self.assertNotIn("zlib/api-driver", images)


class Shared(unittest.TestCase):
    def test_the_build_view_s_drops_are_unitpaths(self):
        """The build part's view leaves out what unitpaths leaves out of the statement folder and the proofs folder,
        each glob of the view with its own excludes."""
        with copy() as t:
            add_proof(t, "plain_halts")
            unit = units_of(texts(t.root)["projects/zlib/BUCK"])["checksum_fuzzer"]
            view = unit["parts"]["build"]["view"]
            for name in unitpaths.HARNESS_DROP:
                self.assertLessEqual({"checksum_fuzzer/" + name, "checksum_fuzzer/%s/**" % name},
                                     set(view["checksum_fuzzer/**"]), name)
            for name in unitpaths.PROOFS_DROP:
                self.assertLessEqual({"checksum_fuzzer/proofs/" + name, "checksum_fuzzer/proofs/%s/**" % name},
                                     set(view["checksum_fuzzer/proofs/**"]), name)
            self.assertEqual(view["project.yaml"], [])

    def test_the_facts_of_a_project_of_which_no_unit_builds_are_read(self):
        """Such a project has no build file, and the facts' rules ask for the files of its units all the same: the facts
        action gets them from the root's facts_root, and gives the facts of the unit that builds as they are over the
        whole tree."""
        with copy() as t, tempfile.TemporaryDirectory() as own:
            helpers.edit(t, "projects/zlib/project.yaml", lambda y: y.pop("assets"))
            for unit in ("zlib/api-driver", UNIT):
                withhold(t, unit)
            self.assertEqual(list(texts(t.root)), ["projects/json/BUCK"])
            lay_facts_action(t.root, own)
            built = ["json/fuzzer-parse_bjdata"]
            self.assertEqual(written_facts(own, built), written_facts(t.root, built))

    def test_the_root_theories_take_theories_dune_s_stanza_and_the_files_of_every_model(self):
        """The root BUCK's theory of theories/ is the stanza of theories/dune, and its every-model theory the files
        that compile at every model."""
        import dune
        from oft import unitmodel
        constants = {}
        with open(os.path.join(ROOT, "BUCK")) as f:
            for node in ast.parse(f.read()).body:
                if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name):
                    with contextlib.suppress(ValueError):
                        constants[node.targets[0].id] = ast.literal_eval(node.value)
        with open(os.path.join(ROOT, "theories", "dune")) as f:
            stanza = dune.theory(f.read(), "theories/dune")
        self.assertEqual((constants["CORE"], constants["CORE_THEORIES"]), (stanza["name"], stanza["theories"]))
        self.assertEqual((stanza["flags"], stanza["exclude"], stanza["subdirs"]), (["-q"], [], False))
        self.assertEqual(["theories/" + f for f in constants["EVERY_MODEL"]], list(unitmodel.CORE_AT_EVERY_MODEL))

    def test_the_root_compiles_all_of_theories_in_release_yaml_s_checker_alone(self):
        """A unit at another model than release.yaml's builds, keys and views of theories/ only the files that compile
        at every model, and every other unit is at release.yaml's checker (unitmodel.at_another_model), the one checker
        that all of theories/ compiles in. So the root BUCK declares the theory of all of theories/, its normal forms
        and its view in release.yaml's checker alone, and those of the files of every model in each checker; each
        view's normal forms are those of a target that it declares in the view's checker. The BUCK runs here with glob
        giving its patterns in place of the files that they match: all of theories/ is {"*.v": "theories/*.v"}."""
        from oft import unitmodel
        images = projects._assigned(os.path.join(ROOT, projects.IMAGES), "IMAGES")
        toolchain_name = bzl_function(os.path.join(ROOT, "buck2", "toolchains", "rocq", "defs.bzl"), "toolchain_name")
        # The def reads images.bzl's IMAGES, which defs.bzl loads.
        toolchain_name.__globals__["IMAGES"] = images
        release_checker = projects._assigned(os.path.join(ROOT, projects.CHECKER), "RELEASE_CHECKER")
        release = toolchain_name(release_checker)
        checkers = sorted(toolchain_name(image) for image in images if images[image]["role"] == "checker")
        self.assertIn(release, checkers)
        given = {"IMAGES": images, "RELEASE_CHECKER": release_checker, "toolchain_name": toolchain_name,
                 "FACTS_TOOLCHAIN": release, "COMMON_UNITS": {}, "glob": lambda include, exclude=(): list(include)}
        with open(os.path.join(ROOT, "BUCK")) as f:
            text = f.read()
        declared = {kind: {kw["name"]: kw for kw in build_calls(text, kind, given) if kw["name"].startswith("theories")}
                    for kind in ("rocq_theory", "rocq_code", "filegroup")}
        every = {f.removeprefix("theories/"): f for f in unitmodel.CORE_AT_EVERY_MODEL}
        whole = {"*.v": "theories/*.v"}
        self.assertEqual(
            {name: (kw["toolchain"], kw["srcs"]) for name, kw in declared["rocq_theory"].items()},
            {"theories-every-model-" + tc: ("toolchains//rocq:" + tc, every) for tc in checkers}
            | {"theories-" + release: ("toolchains//rocq:" + release, whole)})

        def held(src):
            """A view's source: a file, or the toolchain and the file of the normal form of a declared target."""
            if not src.startswith(":"):
                return src
            target, _, path = src[1:-1].partition("[")
            code = declared["rocq_code"].get(target, {"toolchain": None, "srcs": {}})
            return code["toolchain"], code["srcs"].get(path)

        def view(tc, files):
            return {"dune": "theories/dune"} | {f: ("toolchains//rocq:" + tc, src) for f, src in files.items()}

        self.assertEqual(
            {name: {path: held(src) for path, src in kw["srcs"].items()} for name, kw in declared["filegroup"].items()},
            {"theories-every-model-view-" + tc: view(tc, every) for tc in checkers}
            | {"theories-view-" + release: view(release, whole)})
        for name, kw in declared["rocq_code"].items():
            if kw["srcs"].keys() - every.keys():
                self.assertEqual(kw["toolchain"], "toolchains//rocq:" + release, name)


UNIT = "zlib/checksum_fuzzer"
# A file of the shared proof library below its top folder, which dune's (include_subdirs qualified) takes.
COMMON_FILE = ("common/Lib/Base.v", "Definition zero := 0.\n")


def lay_common(t, marked=()):
    """COMMON_FILE and the marker layout.COMMON_MARKER in the proofs folder of each unit of marked, in t, rendered."""
    t.write(*COMMON_FILE)
    for unit in marked:
        t.write(layout.common_marker(*unit.split("/"), layout.NEW), "")
    assert t.generate() == 0, t.last_output


def restate(statement, status, **why):
    """Give statement, one of a harness.yaml, the status status with why, in place of its status and what goes with
    that."""
    for key in ("basis", "reason", "witness"):
        statement.pop(key, None)
    statement.update(status=status, **why)


def settle(t):
    """Recount release.yaml's counts in t, and remove each generated file that the facts no longer produce."""
    helpers.recount(t)
    for rel in set(generate.existing_generated(t.root)) - set(generate.render_all(facts.load(t.root))):
        os.remove(t.path(rel))


def withhold(t, unit):
    """Withhold each build and statement of unit's harness.yaml in t, settled: the unit builds nothing."""
    def withheld(y):
        for build in y["builds"].values():
            build["withheld"] = "not-yet-published"
        for statement in y["statements"].values():
            restate(statement, "withheld", withheld="not-yet-published")

    helpers.edit(t, "projects/%s/harness.yaml" % unit, withheld)
    settle(t)


def withdraw(t, unit):
    """Withdraw each statement of unit's harness.yaml in t, whose builds stay published, settled."""
    def withdrawn(y):
        for statement in y["statements"].values():
            restate(statement, "withdrawn", reason="A stand-in reason.")

    helpers.edit(t, "projects/%s/harness.yaml" % unit, withdrawn)
    settle(t)


def files_under(root, top=""):
    """The files under root/top, by their paths from root."""
    return sorted(os.path.relpath(os.path.join(dp, f), root)
                  for dp, _dns, fns in os.walk(os.path.join(root, top)) for f in fns)


def lay_facts_action(root, dest):
    """Lay at dest the tree that the facts action (//buck2/gen:facts) reads of the tree at root: what project_facts
    gives of each project that has a build file, and what the root BUCK's project_facts calls that the action names give
    of the rest, since no glob takes a file of a folder that holds a build file of its own."""
    built = [rel.split("/")[1] for rel in texts(root)]
    packages = tuple("projects/%s/" % p for p in built)
    files = [f for f in files_under(root) if not f.startswith(packages)]

    def glob(include, exclude=()):
        return [f for f in files if facts_inputs.matches(f, include) and not facts_inputs.matches(f, exclude)]

    with open(os.path.join(GEN, "BUCK")) as f:
        (action,) = build_calls(f.read(), "oft_unit_facts")
    with open(os.path.join(ROOT, "BUCK")) as f:
        for kw in build_calls(f.read(), "project_facts", {"COMMON_UNITS": {}, "glob": glob}):
            if "//:" + kw["name"] in action["projects"]:
                lay(root, dest, kw.get("srcs", ()), kw.get("stand_ins", ()))
    for p in built:
        lay(root, dest, facts_inputs.project_inputs(root, p), facts_inputs.project_stand_ins(root, p))


def written_facts(root, units):
    """{path: text} of the facts of units that `oft check --facts-to` writes over the tree at root, whose rules pass."""
    from oft import check
    written, out = {}, io.StringIO()
    with tempfile.TemporaryDirectory() as to:
        assert check.run(root, units, facts_to=to, out=out) == 0, out.getvalue()
        for rel in files_under(to):
            with open(os.path.join(to, rel), encoding="utf-8") as f:
                written[rel] = f.read()
    return written


def common_units_of(tree):
    """COMMON_UNITS of the generator's buck2/gen/common_units.bzl of tree, run as Python."""
    scope = {}
    exec(compile(projects.common_text(projects.common_units(tree)), projects.COMMON_UNITS, "exec"), scope)
    return scope["COMMON_UNITS"]


def root_targets(units, files, release, images=None):
    """{kind: {name: keywords}} of each rocq_theory, rocq_code and filegroup call of the root BUCK whose name starts
    with common or theories, run as Python (build_calls) with COMMON_UNITS units, release.yaml's checker release,
    images.bzl's IMAGES images (the repository's by default) with release a checker among them, defs.bzl's
    toolchain_name, unit.bzl's FACTS_TOOLCHAIN, LEFT_BY_RUNS and DUNE_SKIPPED, and glob over files, paths from the root, as Buck2 reads
    a pattern (facts_inputs.matches)."""
    images = dict(images or projects._assigned(os.path.join(ROOT, projects.IMAGES), "IMAGES"))
    images.setdefault(release, {"role": "checker", "interface": False})
    toolchain_name = bzl_function(os.path.join(ROOT, "buck2", "toolchains", "rocq", "defs.bzl"), "toolchain_name")
    toolchain_name.__globals__["IMAGES"] = images
    unit_bzl = os.path.join(ROOT, "buck2", "rules", "rocq", "unit.bzl")

    def glob(include, exclude=()):
        return [f for f in files if facts_inputs.matches(f, include) and not facts_inputs.matches(f, exclude)]

    given = {"IMAGES": images, "RELEASE_CHECKER": release, "toolchain_name": toolchain_name, "COMMON_UNITS": units,
             "FACTS_TOOLCHAIN": toolchain_name(release), "LEFT_BY_RUNS": projects._assigned(unit_bzl, "LEFT_BY_RUNS"),
             "DUNE_SKIPPED": projects._assigned(unit_bzl, "DUNE_SKIPPED"), "glob": glob}
    with open(os.path.join(ROOT, "BUCK")) as f:
        text = f.read()
    return {kind: {kw["name"]: kw for kw in build_calls(text, kind, given)
                   if kw["name"].startswith(("common", "theories"))}
            for kind in ("rocq_theory", "rocq_code", "filegroup")}


def toolchain_of(image):
    """defs.bzl's toolchain_name of a checker image."""
    return "checker-" + image.split("@sha256:")[1][:8]


class Common(unittest.TestCase):
    """The shared proof library common/: a unit's part whose key holds it (unitpaths.uses_common) mounts the root's
    view of it, a unit whose theories name it builds against the root's theory of it, and the root compiles it, while
    it holds a .v file, under the checker and model of each unit that opts in alone (buck2/gen/common_units.bzl, which
    is no checker file)."""

    def builds_against_common(self, out):
        """The units of the texts out whose requires or whose views name a root target of common/."""
        found = []
        for rel, text in out.items():
            for name, unit in units_of(text).items():
                stems = list(unit["requires"].values()) + [
                    stem for entry in unit["parts"].values() for stem in entry.get("root", {}).values()]
                if any(stem.startswith("common") for stem in stems):
                    found.append("%s/%s" % (rel.split("/")[1], name))
        return sorted(found)

    def test_a_unit_with_the_marker_builds_against_the_root_s_theory_and_view_of_common(self):
        """The marked unit's build requires the root's theory of common/ by the name that its proof theories load, the
        name that the theory compiles common/ as, from the folder common/, as main's check binds it with -Q
        (check._common_loadpath), on the theory of theories/ that the unit builds against; its build view mounts the
        root's view of common/; no other unit holds either."""
        from oft import check, names
        with copy() as t:
            add_proof(t, "plain_halts")
            lay_common(t, marked=[UNIT])
            tree = facts.load(t.root)
            common = names.rocq_common(tree.namespace)
            out = texts(t.root)
            unit = units_of(out["projects/zlib/BUCK"])["checksum_fuzzer"]
            self.assertEqual(unit["requires"][common], "common")
            self.assertIn(common, unit["theories"]["checksum_fuzzer/proofs/*"]["theories"])
            self.assertEqual(unit["parts"]["build"]["root"][layout.COMMON_DIR], "common-view")
            self.assertEqual(self.builds_against_common(out), [UNIT])
            tc = toolchain_of(release_checker(t))
            declared = root_targets(common_units_of(tree), files_under(t.root, layout.COMMON_DIR), release_checker(t))
            theory = declared["rocq_theory"]["common-" + tc]
            self.assertEqual((theory["logical"], theory["root"], theory["deps"]),
                             (common, layout.COMMON_DIR, [":theories-" + tc]))
            self.assertEqual(unit["requires"][names.rocq_core(tree.namespace)], "theories")
            self.assertIn("theories-" + tc, declared["rocq_theory"])
            h = tree.projects["zlib"].harnesses["checksum_fuzzer"]
            self.assertEqual(check._common_loadpath(t.root, h), ["-Q", t.path(layout.COMMON_DIR), common])

    def test_a_change_under_common_reaches_the_units_that_keys_keys_re_keys(self):
        """The units whose builds take a root target of common/ are the units whose build key keys.keys gives the
        component common, the units of common_units.bzl, and the units whose keys a new file at any depth under common/
        moves; that change moves no build file, whose globs take it."""
        from oft import keys
        with copy() as t:
            add_proof(t, "plain_halts")
            lay_common(t, marked=[UNIT])
            t.write("tools/oft/check.py", "check\n")
            head = helpers.git_repo(t.root)
            tree = facts.load(t.root)
            wanted = keys.wanted(tree)
            before = keys.keys(t.root, wanted, head, head, head)
            out = texts(t.root)
            self.assertEqual(sorted(u for (u, _part), (_key, comps) in before.items() if "common" in comps), [UNIT])
            self.assertEqual(self.builds_against_common(out), [UNIT])
            self.assertEqual(sorted(common_units_of(tree)), [UNIT])
            t.write("common/Lib/Deep/More.v", "Definition one := 1.\n")
            head = helpers.git_commit(t.root)
            after = keys.keys(t.root, wanted, head, head, head)
            self.assertEqual(sorted(u for (u, part), (key, _comps) in after.items() if before[(u, part)][0] != key),
                             [UNIT])
            self.assertEqual(texts(t.root), out)

    def test_a_stale_common_units_bzl_fails_the_check(self):
        with copy() as t:
            with_build(t, [release_checker(t)])
            add_proof(t, "plain_halts")
            lay_common(t, marked=[UNIT])
            r = cli("--root", t.root, "--tools", TOOLS)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            path = t.path(projects.COMMON_UNITS)
            with open(path) as f:
                text = f.read()
            self.assertEqual(text, projects.common_text({UNIT: (release_checker(t), "")}))
            r = cli("--root", t.root, "--tools", TOOLS, "--check")
            self.assertEqual((r.returncode, r.stdout), (0, ""), r.stderr)
            for stale in (projects.common_text({}), text.replace(UNIT, "zlib/api-driver")):
                with open(path, "w") as f:
                    f.write(stale)
                r = cli("--root", t.root, "--tools", TOOLS, "--check")
                self.assertEqual((r.returncode, r.stdout), refused(projects.COMMON_UNITS + ": differs"), r.stderr)
            os.remove(path)
            r = cli("--root", t.root, "--tools", TOOLS, "--check")
            self.assertEqual((r.returncode, r.stdout), refused(projects.COMMON_UNITS + ": missing"), r.stderr)

    def test_a_marked_unit_at_another_model_builds_against_the_every_model_targets(self):
        """A marked unit at another model than release.yaml's (unitmodel.at_another_model) is listed with its own
        checker and the infix -every-model, and requires the root's theory of common/ of that infix, which the root
        compiles under that checker on the theory of theories/ of the same infix, as the unit requires and views it."""
        from oft import names
        with copy() as t:
            helpers.name_harness_model(t, UNIT)
            add_proof(t, "plain_halts")
            lay_common(t, marked=[UNIT])
            tree = facts.load(t.root)
            self.assertTrue(tree.projects["zlib"].harnesses["checksum_fuzzer"].at_another_model())
            self.assertEqual(common_units_of(tree), {UNIT: [helpers.B_CHECKER, "-every-model"]})
            unit = units_of(texts(t.root)["projects/zlib/BUCK"])["checksum_fuzzer"]
            self.assertEqual(unit["requires"], {names.rocq_common(tree.namespace): "common-every-model",
                                                names.rocq_core(tree.namespace): "theories-every-model"})
            self.assertEqual(unit["parts"]["build"]["root"]["theories"], "theories-every-model-view")
            tc = toolchain_of(helpers.B_CHECKER)
            declared = root_targets(common_units_of(tree), files_under(t.root, layout.COMMON_DIR), release_checker(t),
                                    {helpers.B_CHECKER: {"role": "checker", "interface": False}})
            self.assertEqual(sorted(n for n in declared["rocq_theory"] if n.startswith("common")),
                             ["common-every-model-" + tc])
            self.assertEqual(declared["rocq_theory"]["common-every-model-" + tc]["deps"],
                             [":theories-every-model-" + tc])


if __name__ == "__main__":
    unittest.main()
