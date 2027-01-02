"""Tests of buck2/python/gen.py over planted trees in a temporary folder: the test files that it finds, each test's
declarations and input lists, the build files that it renders with their marked blocks, the split of a long file, the
check mode in both of its layouts (the whole tree and a package laid out as its check action lays it), the check of
the tree's layout and the cut of a release (tools/oft/release_tree.py).

No line of this file starts with the cut's marker words: each marked block that a test plants is built from gen.py's
BEGIN and END, as the generator builds its own."""

import ast
import fnmatch
import hashlib
import importlib.machinery
import io
import json
import os
import posixpath
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
PYDIR = os.path.dirname(HERE)
ROOT = os.path.dirname(os.path.dirname(PYDIR))
sys.path[:0] = [PYDIR, os.path.join(ROOT, "tools")]

import gen  # noqa: E402
from oft import release_tree  # noqa: E402

TEST_DATA = (
    "../gen.py",
    "../wheels.py",
    "/tools/oft/__init__.py",
    "/tools/oft/lint.py",
    "/tools/oft/paths.py",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/release_tree.py",
    "/tools/oft/schemas/third-party-proofs.yaml",
    "../case_key.py",
)
TEST_NAMED = (
    ".",
    "..",
    "../bounds.bzl",
    "../declarations.bzl",
    "../groups.bzl",
    "/buck2/checker_files.bzl",
    "../commit_inputs.bzl",
    "../outside.bzl",
    "../proofgen",
    "../script_case.py",
    "/.gitignore",
    "/BUCK",
    "/buck2/gen/projects.bzl",
    "/buck2/gen/tests",
    "/buck2/memory_classes.bzl",
    "/buck2/python/checker_tests",
    "/buck2/rules/rocq/tests",
    "/buck2/rules/rocq/unit.bzl",
    "/dev",
    "/projects",
    "/tests",
    "/tools",
    "/tools/oft",
    "/tools/oft/facts.py",
    "/tools/oft/layout.py",
    "/tools/oft/tests",
    "/tools/oft/tests/BUCK",
    "/tools/oft/tests/__init__.py",
    "/tools/oft/tests/test-times.tsv",
)
CUT_SKIP_REASONS = (
    "the cut tree holds no buck2/internal/ci, whose readers gen.py loads here",
)

B, E = gen.BEGIN, gen.END
UNITTEST = ("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name")
# A cut tree holds no table of run inputs and no client row, so its gen.py never loads the readers of the two.
with_readers = unittest.skipUnless(
    all(os.path.exists(os.path.join(ROOT, rel)) for rel in (gen.RUN_INPUT_TABLE_PY, gen.CLIENT_PINS_PY)),
    "the cut tree holds no buck2/internal/ci, whose readers gen.py loads here")
LOADSCOPE = ("-n", "4", "--dist", "loadscope")
STREAM = ("-c", "pyproject.toml")
STREAM_ALWAYS = ("dev/stream/conftest.py", "dev/stream/pyproject.toml")


def oft_row(**kw):
    fields = dict(path="tools/oft/tests", package="tools/oft/tests", cwd="tools", pythonpath=("tools",),
                  options=UNITTEST, group="tools", always=())
    fields.update(kw)
    return gen.Folder(**fields)


def stream_row(path, **kw):
    fields = dict(path=path, package=path, cwd="dev/stream", pythonpath=("dev/stream/src",), options=STREAM,
                  group="stream", always=STREAM_ALWAYS)
    fields.update(kw)
    return gen.Folder(**fields)


OFT = oft_row()
STREAM_TESTS = stream_row("dev/stream/tests")
PROOFGEN = stream_row("dev/stream/proofgen", package="buck2/python/proofgen", subfolders=True)
DEEP = gen.Folder(path="dev/enroll/tool/tests", package="dev/enroll/tool/tests", cwd="dev/enroll/tool",
                  pythonpath=("dev/enroll/tool",), options=UNITTEST, group="tools", always=())
GEN_TESTS = gen.Folder(path="buck2/gen/tests", package="buck2/python/checker_tests", cwd=".",
                       pythonpath=("buck2/gen/tests",), options=UNITTEST, group="tools", always=())
ROCQ_TESTS = GEN_TESTS._replace(path="buck2/rules/rocq/tests", pythonpath=("buck2/rules/rocq/tests",))
OFT_SCOPE = oft_row(options=UNITTEST + LOADSCOPE)


def rows(*folders, extra_tests=()):
    return gen.Rows(folders=folders or (OFT,), extra_tests=extra_tests, kept_records={})


ROWS = rows()

SHARED_BLOCK = release_tree.GITIGNORE_MARKER + "\n" + "".join(p + "\n" for p in release_tree.SHARED_IGNORES)
GITIGNORE = ("_build/\n/buck-out/\nprojects/*/bin/\n__pycache__/\n*.pyc\n/dev/gateway-model/theories/dune\n"
             + SHARED_BLOCK)
TEST_A = ("import unittest\n\nimport helper\nfrom oft import facts\n\n\n"
          "class A(unittest.TestCase):\n    def test_x(self):\n        self.assertEqual(helper.VALUE, 1)\n")
# With a second class, so that a row of the run inputs' table that names A leaves the file's own target a case.
TEST_AZ = TEST_A + "\n\nclass Z(unittest.TestCase):\n    def test_z(self):\n        pass\n"


def marked(*lines, indent="    "):
    return "".join("%s%s\n" % (indent, line) for line in ("# " + B,) + lines + ("# " + E,))


def script_sha256(files):
    """The table SCRIPT_SHA256 of declarations.bzl over files, {path: text}."""
    return "SCRIPT_SHA256 = %r\n" % {path: hashlib.sha256(text.encode()).hexdigest() for path, text in files.items()}


def marked_rows(rows):
    """The text of a declarations.bzl whose rows, {test file: row}, each sit in a marked block."""
    return "DECLARATIONS = {\n%s}\n" % "".join(marked("%r: %r," % kv) for kv in rows.items())


BASE = {
    ".gitignore": GITIGNORE,
    "BUCK": "# The root's build file, which a person writes.\n\n%s\n%s\n" % (gen.BEGIN_GEN, gen.END_GEN),
    "buck2/python/bounds.bzl": "BOUND_S = 180\nCEILING_S = 720\nTIMEOUT_S = 4 * BOUND_S\n",
    "buck2/python/groups.bzl": 'GROUPS = {"stream": [], "tools": []}\n',
    "buck2/python/declarations.bzl": "DECLARATIONS = {\n}\n",
    "buck2/checker_files.bzl": 'CHECKER_GLOBS = ["buck2/gen/**"]\nNOT_CHECKER_GLOBS = ["buck2/gen/projects.bzl"]\n',
    "buck2/gen/projects.bzl": 'PROJECTS = [\n%s]\n' % marked('"zlib",'),
    gen.REGISTRY: "REGISTERED = []\n",
    "projects/zlib/BUCK": "",
    "projects/zlib/project.yaml": "name: zlib\n",
    "projects/zlib/checksum/harness.yaml": "name: checksum\n",
    "projects/zlib/checksum/proofs/lib/Lib.v": "(* a proof library *)\n",
    "tools/oft/__init__.py": "",
    "tools/oft/facts.py": "import os\n\nfrom oft import layout\n",
    "tools/oft/layout.py": "import re\n",
    "tools/oft/unused.py": "",
    "tools/oft/tests/__init__.py": "",
    "tools/oft/tests/helper.py": "VALUE = 1\n",
    "tools/oft/tests/test_a.py": TEST_A,
}


def write(root, files):
    for rel, text in files.items():
        path = os.path.join(root, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def rewrite(path, edit):
    text = edit(read(path))
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def targets(text):
    """{name: {attribute: value}} of each call of text, a build file, that has a name: each literal as Python reads it,
    any other value as its source."""
    out = {}
    for node in ast.walk(ast.parse(text)):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            attrs = {"rule": node.func.id}
            for k in node.keywords:
                try:
                    attrs[k.arg] = ast.literal_eval(gen._summed(k.value))
                except ValueError:
                    attrs[k.arg] = ast.unparse(k.value)
            if isinstance(attrs.get("name"), str):
                out[attrs["name"]] = attrs
    return out


def block_lines(text):
    """The lines of text inside its marked blocks."""
    out, inside = [], False
    for line in text.splitlines():
        if B in line:
            inside = True
        elif E in line:
            inside = False
        elif inside:
            out.append(line.strip())
    return out


class Planted(unittest.TestCase):
    rows = ROWS
    # whether each package of the planted tree gets its table of times, one with no row
    tables = True
    registry = BASE[gen.REGISTRY]

    def setUp(self):
        self.root = tempfile.mkdtemp(prefix="test-gen-")
        self.addCleanup(shutil.rmtree, self.root)
        write(self.root, BASE)

    def plant(self, files, root=None):
        write(root or self.root, files)

    def remove(self, rel, root=None):
        path = os.path.join(root or self.root, rel)
        if os.path.isdir(path):
            shutil.rmtree(path)
        else:
            os.remove(path)

    def give_tables(self, rows, root):
        """An empty table of times for each package of rows in the tree at root, self.root for None, that lacks one."""
        for row in rows.folders if self.tables and root in (None, self.root) else ():
            table = os.path.join(row.package, gen.TIMES)
            if os.path.isdir(os.path.join(self.root, row.path)) and not os.path.exists(os.path.join(self.root, table)):
                self.plant({table: ""})

    def tree(self, rows=None, root=None, **kw):
        self.give_tables(rows or self.rows, root)
        return gen.Tree(root or self.root, rows=rows or self.rows, **kw)

    def gen(self, *argv, rows=None, root=None):
        self.give_tables(rows or self.rows, root)
        out = io.StringIO()
        code = gen.main(["--root", root or self.root, *argv], out=out, rows=rows or self.rows)
        return code, out.getvalue()

    def written(self, rows=None, root=None):
        code, out = self.gen(rows=rows, root=root)
        self.assertEqual(code, 0, out)
        if root in (None, self.root):
            self.register(rows)
        return out

    def register(self, rows):
        """The registry with a row of gen.py for the files that it wrote whole, each that the cut removes in a marked
        block, in place of BASE's or of the one that this planted before."""
        path = os.path.join(self.root, gen.REGISTRY)
        if os.path.isfile(path) and read(path) == self.registry:
            tree = self.tree(rows=rows)
            lines = ["%r: [],\n" % rel for rel in gen._header_files(tree)]
            lines = [marked(line) if tree.cut_removes(rel) else line
                     for rel, line in zip(gen._header_files(tree), lines)]
            self.registry = 'REGISTERED = [{"generator": "buck2/python/gen.py", "writes": {\n%s}}]\n' % "".join(lines)
            self.plant({gen.REGISTRY: self.registry})

    def git(self, *args, root=None):
        return subprocess.run(["git", "-C", root or self.root, *args], check=True, capture_output=True, text=True,
                              env=dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
                                       GIT_COMMITTER_EMAIL="t@t")).stdout

    def commit(self, root=None):
        self.git("init", "-q", root=root)
        self.git("add", "-A", root=root)
        self.git("commit", "-q", "-m", "planted", root=root)

    def lay_check(self, package, root=None):
        """A copy of the tree as the check action of package lays it, with the --paths file that its analysis writes:
        the package's BUCK and test-times.tsv, the generator's files, the content of each test, module and program and
        of each file that a test lays and the check's texts name, and the paths under each root and declared folder,
        each declared file, each file that a pattern or a scan takes and each existence-only path."""
        root = root or self.root
        dest = tempfile.mkdtemp(prefix="test-gen-check-")
        self.addCleanup(shutil.rmtree, dest)
        text = read(os.path.join(root, package, "BUCK"))
        found = targets(text)
        content = {"%s/BUCK" % package, "%s/test-times.tsv" % package, ".gitignore", "buck2/python/declarations.bzl",
                   "buck2/python/bounds.bzl", "buck2/python/groups.bzl", "buck2/python/outside.bzl",
                   "buck2/python/commit_inputs.bzl", gen.LOCAL_CONFIG, gen.CHECKER_FILES_BZL,
                   "buck2/internal/ci/container_cases.py", gen.RUN_INPUTS_TABLE, gen.RUN_INPUT_TABLE_PY}
        listed, roots, folders, walked, takes, texts = {}, [], [], [], [], []
        for t in found.values():
            if t["rule"] == "ossv_py_test":
                content.add(t["test"])
                content.update(t.get("modules", []))
                content.update(t.get("programs", []))
                for f in t["files"]:
                    listed[f] = None
                folders += t.get("folders", [])
                takes += [gen._pattern_regex(p).fullmatch for p in t.get("patterns", {})]
                takes += [gen._scan_takes("" if top == "." else top, kinds, left)
                          for top, (_, kinds, left) in t.get("scans", {}).items()]
                for path in t.get("exists", {}):
                    listed[path] = "dir" if os.path.isdir(os.path.join(root, path)) else "file"
            elif t["rule"] == "ossv_py_check":
                roots += t["roots"]
                walked += t.get("walked", [])
                texts += t.get("texts", [])

        def under(top):
            for d, dirs, files in os.walk(os.path.join(root, top)):
                dirs[:] = [x for x in dirs if x not in ("__pycache__", ".git")]
                yield from (os.path.relpath(os.path.join(d, f), root) for f in files)
        taken = [rel for top in folders for rel in under(top)]
        taken += [rel for rel in under("") if any(take(rel) for take in takes)]
        for rel in taken:
            listed.setdefault(rel, None)
        content.update(rel for rel, kind in listed.items()
                       if kind is None and any(fnmatch.fnmatchcase(posixpath.basename(rel), t) for t in texts))
        for rel in content:
            src = os.path.join(root, rel)
            if os.path.isfile(src):
                os.makedirs(os.path.dirname(os.path.join(dest, rel)), exist_ok=True)
                shutil.copyfile(src, os.path.join(dest, rel))
        for top in roots:
            for rel in under(top):
                listed.setdefault(rel, None)
        for w in walked:
            w = "" if w == "." else w
            for name in os.listdir(os.path.join(root, w)):
                if name not in ("__pycache__", ".git"):
                    rel = posixpath.join(w, name)
                    listed.setdefault(rel, "dir" if os.path.isdir(os.path.join(root, rel)) else None)
        paths = os.path.join(dest, "..", os.path.basename(dest) + ".paths")
        self.addCleanup(lambda: os.path.exists(paths) and os.remove(paths))
        with open(paths, "w") as f:
            f.write("".join(p + "\n" if k is None else "%s\t%s\n" % (p, k) for p, k in sorted(listed.items())))
        return dest, paths

    def check_laid(self, package, *argv, root=None, rows=None):
        dest, paths = self.lay_check(package, root=root)
        return self.gen("--check", "--package", package, "--paths", paths, *argv, root=dest, rows=rows)


class Discover(Planted):
    def test_a_test_file_under_a_row_is_found_and_a_helper_is_not(self):
        self.assertEqual(gen.discover(self.tree()), ["tools/oft/tests/test_a.py"])

    def test_a_test_file_under_no_row_is_refused_naming_it(self):
        self.plant({"foo/test_x.py": ""})
        with self.assertRaisesRegex(gen.GenError, "foo/test_x.py"):
            gen.discover(self.tree())

    def test_a_file_that_pytest_collects_by_its_name_and_no_target_runs_is_refused_under_a_row(self):
        self.plant({"tools/oft/lib_test.py": "", "tools/oft/tests/test_of_test.py": ""})
        self.assertIn("tools/oft/tests/test_of_test.py", gen.discover(self.tree()))
        self.plant({"tools/oft/tests/lib_test.py": ""})
        with self.assertRaisesRegex(gen.GenError, "tools/oft/tests/lib_test.py: a file that pytest collects by its"):
            gen.discover(self.tree())


class Inputs(Planted):
    def test_a_test_lists_its_sibling_helper_its_oft_imports_and_their_package_files(self):
        got = gen.inputs(self.tree(), "tools/oft/tests/test_a.py")
        self.assertEqual(got.files, ["tools/oft/__init__.py", "tools/oft/facts.py", "tools/oft/layout.py",
                                     "tools/oft/tests/__init__.py", "tools/oft/tests/helper.py",
                                     "tools/oft/tests/test_a.py"])
        self.assertEqual(got.modules, got.files)
        self.assertNotIn("tools/oft/unused.py", got.files)

    def test_refusals_name_the_file_and_the_entry(self):
        cases = {
            'TEST_DATA = ("../../../../x",)\n': "../../../../x",
            'X = "a"\nTEST_DATA = (X,)\n': "TEST_DATA",
            'TEST_DATA = ("data/x.json",)\nTEST_NAMED = ("data/x.json",)\n': "data/x.json",
            'TEST_DATA = ("data/missing.json",)\n': "data/missing.json",
            'TEST_FOLDERS = ("/projects",)\n': "TEST_FOLDERS names /projects, a folder that spans packages",
            'TEST_FOLDERS = ("/tools/oft",)\n': "TEST_FOLDERS names /tools/oft, a folder that spans packages",
        }
        self.plant({"tools/oft/tests/data/x.json": "{}"})
        for text, entry in cases.items():
            with self.subTest(entry=entry):
                self.plant({"tools/oft/tests/test_r.py": text})
                with self.assertRaises(gen.GenError) as e:
                    gen.inputs(self.tree(), "tools/oft/tests/test_r.py")
                self.assertIn("tools/oft/tests/test_r.py", str(e.exception))
                self.assertIn(entry, str(e.exception))

    def test_a_module_that_puts_a_folder_on_the_path_finds_its_own_imports_there_and_the_check_lists_it(self):
        self.plant({"tools/oft/tests/test_c.py": "from oft import cas\n",
                    "tools/oft/cas.py": "import pathlib\nimport sys\n\n"
                                        "sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / 'proxy'))\n"
                                        "import route\nimport layout\n",
                    "proxy/route.py": "import hop\n", "proxy/hop.py": ""})
        got = gen.inputs(self.tree(), "tools/oft/tests/test_c.py")
        for f in ("tools/oft/cas.py", "proxy/route.py", "proxy/hop.py"):
            self.assertIn(f, got.modules)
        self.assertNotIn("tools/oft/layout.py", got.files)
        self.written()
        self.assertIn("proxy", targets(read(os.path.join(self.root, "tools/oft/tests/BUCK")))["check"]["roots"])
        self.assertEqual(self.check_laid("tools/oft/tests"), (0, ""))
        self.plant({"proxy/route.py": "import hop\nimport dial\n", "proxy/dial.py": ""})
        for code, out in (self.gen("--check"), self.check_laid("tools/oft/tests")):
            self.assertEqual(code, 1)
            self.assertIn("proxy/dial.py", out)

    def test_a_path_that_an_imported_test_module_asks_for_at_import_is_laid_and_one_it_cannot_read_is_refused(self):
        root = "import os\n\nROOT = os.path.join(os.path.dirname(__file__), '..', '..', '..')\n"
        helper = ("from oft.tests.roots import ROOT\nfrom oft import outside\nfrom publish.tests import cut\n"
                  "import os\n\nVALUE = 1\n"
                  "PROJECTS = os.path.join(ROOT, 'projects')\n"
                  "HERE = os.path.isdir(PROJECTS), os.path.isdir(os.path.join(ROOT, 'dev', 'stream'))\n"
                  "GONE = os.path.exists(os.path.join(ROOT, 'gone'))\n\n\n"
                  "def later():\n    from oft.tests import late\n"
                  "    return os.path.isfile(os.path.join(ROOT, 'BUCK'))\n")
        self.plant({"tools/oft/tests/roots.py": root, "tools/oft/tests/helper.py": helper,
                    "tools/oft/tests/late.py": root + "LATE = os.path.isdir(os.path.join(ROOT, 'late'))\n",
                    "tools/oft/outside.py": "from oft.tests.roots import ROOT\nimport os\n\n"
                                            "HERE = os.path.isdir(os.path.join(ROOT, 'outside'))\n",
                    "tools/publish/tests/cut.py": root + "HERE = os.path.isdir(os.path.join(ROOT, 'kept'))\n",
                    "dev/stream/x.txt": "", "kept/x.txt": "", "late/x.txt": "", "outside/x.txt": ""})
        self.assertEqual(gen.analyse(self.tree(), "tools/oft/tests/test_a.py").exists,
                         {"projects": ("dir", 0), "dev/stream": ("dir", gen.CUT), "kept": ("dir", gen.CUT)})
        self.plant({"tools/oft/tests/helper.py": helper + "ASKED = os.path.isfile(str(VALUE) + '.txt')\n"})
        with self.assertRaisesRegex(gen.GenError, "tools/oft/tests/helper.py, line 15: "):
            gen.inputs(self.tree(), "tools/oft/tests/test_a.py")


class Declarations(Planted):
    def test_each_literal_is_read_and_nothing_is_imported(self):
        text = ('raise SystemExit("imported")\nTEST_DATA = ("a",)\nTEST_FOLDERS = ("b",)\nTEST_PATTERNS = ("/c/*",)\n'
                'TEST_EXISTS = ("d",)\nTEST_PATHS = {"/": "e"}\nTEST_OUTSIDE = {"go": "f"}\n'
                'IMAGE_CASES = {"tests": ("A",)}\nSKIP_REASONS = ("g",)\nCUT_SKIP_REASONS = ("h",)\n'
                'TEST_NAMED = ("i",)\nTEST_FACTS = True\nTEST_CONTAINER_CASES = ("A",)\nTEST_INNER = ("j",)\n'
                'TEST_MADE_CASES = ("A::test_k",)\n\n\n'
                'class A:\n    def test_a(self):\n        pass\n')
        d = gen.declaration("tools/oft/tests/test_x.py", text)
        self.assertEqual((d.data, d.folders, d.patterns, d.exists, d.paths, d.outside, d.image_cases, d.skip_reasons,
                          d.cut_skip_reasons, d.named, d.facts, d.container_cases, d.inner, d.made_cases),
                         (("a",), ("b",), ("/c/*",), ("d",), {"/": "e"}, {"go": "f"}, {"tests": ("A",)}, ("g",),
                          ("h",), ("i",), True, ("A",), ("j",), ("A::test_k",)))

    def test_a_script_file_of_other_bytes_than_its_sha256_is_refused_and_the_table_names_scripts_alone(self):
        path, text = "dev/stream/proofgen/w/test_gates.py", "import sys\n\nsys.exit(1)\n"
        own = hashlib.sha256(text.encode()).hexdigest()
        for given, row, hashes, said in (
                ("\n", {"script": ()}, {path: "\n"}, "an empty script"),
                ("import sys\n", {"script": ()}, {path: text}, "write %s there" % hashlib.sha256(b"import sys\n").hexdigest()),
                (text, {"script": ()}, {}, "write %s there" % own),
                (text, {}, {path: text}, "SCRIPT_SHA256 of .* names it, and its row holds no script")):
            with self.subTest(said):
                self.plant({path: given, "buck2/python/declarations.bzl": marked_rows({path: {"reason": "r", **row}})
                            + script_sha256(hashes)})
                with self.assertRaisesRegex(gen.GenError, "test_gates.py: .*" + said):
                    gen.render(self.tree(rows(OFT, PROOFGEN)), "buck2/python/proofgen")

    def test_a_row_that_names_no_test_file_and_a_row_of_another_field_are_refused(self):
        self.plant({"tools/oft/tests/check_me.py": "import helper\n"})
        for path, row in (("tools/oft/tests/check_me.py", {"reason": "r", "script": ()}),
                          ("tools/oft/tests/test_gone.py", {"reason": "r", "script_case": ("run_me.py",)})):
            with self.subTest(path):
                self.plant({"buck2/python/declarations.bzl": marked_rows({path: row})})
                said = "%s: a row of buck2/python/declarations.bzl names it, and it is no test file of the tree" % path
                for argv in (("--check",), ("--packages",), ()):
                    code, out = self.gen(*argv)
                    self.assertEqual((code, said in out), (1, True), argv)
        self.plant({"tools/oft/tests/test_g.py": "def test_g():\n    pass\n"})
        for field, value in (("globs", ("/projects/zlib/checksum/proofs/lib",)), ("part", ("-", "-")),
                             ("cases", ("test_g",)), ("image", "tests")):
            with self.subTest(field):
                self.plant({"buck2/python/declarations.bzl": marked_rows({"tools/oft/tests/test_g.py": {
                    "reason": "r", field: value}})})
                with self.assertRaisesRegex(gen.GenError, "test_g.py: its row of buck2/python/declarations.bzl holds "
                                                          "%s, no field of a declaration" % field):
                    gen.render(self.tree(), "tools/oft/tests")


class _FakeTree:
    def __init__(self, root):
        self.root = root

    def path(self, rel):
        return os.path.join(self.root, rel)


class Render(Planted):

    def test_a_long_file_is_split_by_its_table_and_a_new_test_joins_one_part(self):
        self.plant({"buck2/python/bounds.bzl": "BOUND_S = 10\nCEILING_S = 40\nTIMEOUT_S = 4 * BOUND_S\n"})
        ids = ["oft/tests/test_l.py::A::test_%d" % i for i in range(4)] + \
              ["oft/tests/test_l.py::B::test_%d" % i for i in range(6)]
        table = {i: 3.0 for i in ids}
        table["oft/tests/test_l.py::overhead"] = 1.0
        table["oft/tests/test_l.py::B::setup"] = 2.0
        scope = gen.Xdist("loadscope", 4, {}, {})
        parts = gen.split(ids, table, 10, scope)
        self.assertGreater(len(parts), 1)
        self.assertEqual(parts[0].lo, "-")
        self.assertEqual(parts[-1].hi, "-")
        self.assertEqual([p.lo for p in parts[1:]], [p.hi for p in parts[:-1]])
        for p in parts:
            self.assertLessEqual(p.seconds, 10, p)
            if any("::B::" in i for i in p.ids):
                self.assertGreaterEqual(p.seconds, 2.0 + 1.0)
        joined = gen.split(sorted(ids + ["oft/tests/test_l.py::A::test_1b"]), table, 10, scope)
        self.assertEqual([(p.lo, p.hi) for p in joined], [(p.lo, p.hi) for p in parts])
        body = "import unittest\n\nclass A(unittest.TestCase):\n%s\nclass B(unittest.TestCase):\n%s" % (
            "".join("    def test_%d(self):\n        pass\n" % i for i in range(4)),
            "".join("    def test_%d(self):\n        pass\n" % i for i in range(6)))
        self.plant({"tools/oft/tests/test_l.py": body, "tools/oft/tests/test-times.tsv": "".join(
            "%s\t%s\n" % kv for kv in sorted(table.items()))})
        found = targets(gen.render(self.tree(rows(OFT_SCOPE)), "tools/oft/tests"))
        names = sorted(n for n in found if n.startswith("test_l-"))
        self.assertEqual(len(names), len(parts))
        self.assertEqual(found[names[0]]["part"], ("-", parts[0].hi))

    def test_a_row_of_a_gone_case_parts_nothing_and_goes_when_gen_py_writes_and_one_that_may_be_inherited_stays(self):
        here, table = "tools/oft/tests/", "tools/oft/tests/" + gen.TIMES
        self.plant({here + "test_a.py": "import unittest\n\nfrom base_a import Base\n\n\nclass A(unittest.TestCase):\n"
                                        "    def test_here(self):\n        pass\n\n\nclass B(A):\n    pass\n\n\n"
                                        "class C(Base):\n    pass\n", here + "base_a.py": "class Base:\n    pass\n",
                    "buck2/python/script_case.py": TEST_A.replace("class A(", "class ScriptCase(")})
        rows_of = lambda *cases: ["oft/tests/%s\t%s\n" % (c, 200 if "gone" in c else 1) for c in cases]
        kept = rows_of("test_a.py::A::setup", "test_a.py::A::test_here", "test_a.py::B::test_here",
                       "test_a.py::C::test_of_base", "test_a.py::overhead") + [
            "buck2/python/script_case.py::ScriptCase::test_x\t1\n", "//tools/oft/tests:test_a\t1\n"]
        gone = rows_of("test_a.py::A::test_gone", "test_a.py::B::test_gone[1]", "test_a.py::Gone::setup",
                       "test_a.py::test_gone", "test_gone.py::A::test_x", "test_gone.py::overhead")
        self.plant({table: "# times\n" + "".join(kept)})
        text = gen.render(self.tree(), "tools/oft/tests")
        self.plant({table: "# times\n" + "".join(gone + kept)})
        self.assertEqual(gen.render(self.tree(), "tools/oft/tests"), text)
        self.assertEqual(self.gen("--package", "tools/oft/tests"), (0, ""))
        self.assertEqual(read(os.path.join(self.root, table)), "# times\n" + "".join(kept))
        # a folder whose files are another package's gets no build file, which would take them from it
        self.assertEqual(self.gen("--package", "tools/oft")[0], 2)
        self.assertFalse(os.path.exists(os.path.join(self.root, "tools/oft/BUCK")))


class Check(Planted):
    def test_a_test_that_unittests_options_collect_nowhere_is_refused_naming_it(self):
        """The planted row collects unittest's classes alone; a row without those options takes each form."""
        self.assertIn("python_functions=ossv_never_a_name", OFT.options)
        self.plant({"tools/oft/tests/test_u.py": TEST_A + "\n\ndef test_plain():\n    assert False\n\n\n"
                    "class TestPlain:\n    def test_x(self):\n        assert False\n\n\n"
                    "class TestHelper:\n    value = 1\n\n\ndef a_test_run():\n    pass\n"})
        self.written()
        code, out = self.gen("--check", "--package", "tools/oft/tests")
        self.assertEqual((code, [line.split(" is named as ")[0] for line in out.splitlines()]), (
            1, ["tools/oft/tests/test_u.py: test_plain", "tools/oft/tests/test_u.py: TestPlain"]))
        plain = OFT._replace(options=tuple(o for o in OFT.options if "never_a_name" not in o and o != "-o"))
        self.written(rows=rows(plain))
        self.assertEqual(self.gen("--check", "--package", "tools/oft/tests", rows=rows(plain)), (0, ""))

    def test_the_check_passes_over_a_tree_it_wrote_and_names_a_differing_or_missing_file(self):
        self.written()
        self.assertEqual(self.gen("--check"), (0, ""))
        path = os.path.join(self.root, "tools/oft/tests/BUCK")
        text = read(path)
        with open(path, "w") as f:
            f.write(text.replace('        "tools/oft/layout.py",\n', ""))
        code, out = self.gen("--check")
        self.assertEqual(code, 1)
        self.assertIn("tools/oft/tests/BUCK: differs", out)
        self.assertIn("test_a", out)
        self.assertIn("tools/oft/layout.py", out)
        command = "To write each of them again, run: python3 -I buck2/python/gen.py --package tools/oft/tests"
        self.assertEqual(out.splitlines()[-1], command)
        os.remove(path)
        code, out = self.gen("--check")
        self.assertIn("tools/oft/tests/BUCK: missing", out)
        self.assertEqual(out.splitlines()[-1], command)
        self.assertEqual(self.gen(*command.rpartition("gen.py ")[2].split())[0], 0)
        self.assertEqual((self.gen("--check"), read(path)), ((0, ""), text))

    def test_a_file_with_the_header_that_no_row_renders_is_named_and_removed_and_no_other_file_is(self):
        self.written()
        self.plant({"old/BUCK": gen.HEADER + "\n", "hand/BUCK": "# a person's\n"})
        code, out = self.gen("--check")
        self.assertIn("old/BUCK: not rendered", out)
        self.assertNotIn("hand/BUCK", out)
        self.written()
        self.assertFalse(os.path.exists(os.path.join(self.root, "old/BUCK")))
        self.assertTrue(os.path.exists(os.path.join(self.root, "hand/BUCK")))

    def test_a_pytest_file_that_no_row_names_is_refused_where_it_stands_above_a_test(self):
        self.written()
        for path, refused in (("tools/oft/tests/conftest.py", True), ("conftest.py", True), ("tools/pytest.ini", True),
                              ("tools/oft/setup.cfg", True), ("tools/tox.ini", True), ("pyproject.toml", True),
                              ("tools/oft/tests/fixtures/conftest.py", False), ("dev/setup.cfg", False)):
            with self.subTest(path):
                self.plant({path: ""})
                answers = [self.gen("--packages")]
                if "/" in path:  # the check of a package reads no name of the root for this alone
                    answers.append(self.check_laid("tools/oft/tests"))
                for code, out in answers:
                    self.assertEqual((code, "%s: pytest reads it for the tests of tools/oft/tests, " % path in out),
                                     (1, True) if refused else (0, False), out)
                self.remove(path)
        named = OFT._replace(always=("tools/oft/tests/conftest.py",))
        self.plant({"tools/oft/tests/conftest.py": ""})
        self.assertEqual(self.gen("--packages", rows=rows(named))[0], 0)

    def test_the_check_of_a_package_sees_a_new_pytest_file_in_each_folder_above_its_tests(self):
        self.plant({"dev/enroll/tool/tests/test_e.py": "import unittest\n\n\nclass E(unittest.TestCase):\n"
                                                     "    def test_e(self):\n        pass\n"})
        r = rows(OFT, DEEP)
        self.written(rows=r)
        self.assertEqual(self.check_laid("dev/enroll/tool/tests", rows=r), (0, ""))
        for path in ("dev/enroll/tool/tests/setup.cfg", "dev/enroll/setup.cfg", "dev/conftest.py"):
            with self.subTest(path):
                self.plant({path: ""})
                code, out = self.check_laid("dev/enroll/tool/tests", rows=r)
                self.assertEqual((code, path + ": pytest reads it" in out), (1, True), out)
                self.remove(path)

    def test_a_file_of_no_pytest_table_is_refused_once_it_holds_one(self):
        path = "tools/oft/pyproject.toml"
        with mock.patch.object(gen, "NO_PYTEST_TABLE", (path,)):
            for text, code in (('[project]\nname = "pytest"\n\n[tool.uv]\n', 0), ('[tool.pytest.ini_options]\n', 1),
                               ('[ tool . "pytest" . ini_options ]\n', 1), ("['tool'.pytest]\n", 1),
                               ('[tool]\npytest.ini_options.addopts = "-x"\n', 1), ('tool.pytest.x = 1\n', 1),
                               ('tool = {pytest = {}}\n', 1), ('[tool:pytest]\n', 1), ('[pytest]\n', 1)):
                with self.subTest(text):
                    self.plant({path: text})
                    self.assertEqual(self.gen("--packages")[0], code)

    def test_a_module_that_a_test_s_program_finds_before_python_s_own_is_refused(self):
        hides, starts = "it can hide Python's own module ", "Python runs it at the start of each program "
        self.plant({"buck2/python/declarations.bzl": 'DECLARATIONS = {"tools/oft/tests/test_a.py": {"reason": "r", '
                                                     '"pythonpath": ["tools", "extra/lib"]}}\n'})
        for path, said in (("tools/textwrap.py", hides), ("tools/oft/queue.py", hides), ("json.py", hides),
                           ("tools/oft/tests/queue/__init__.py", hides), ("extra/lib/json.py", hides),
                           ("tools/queue" + importlib.machinery.EXTENSION_SUFFIXES[0], hides),
                           ("tools/sitecustomize.py", starts),
                           ("tools/oft/usercustomize.py", starts), ("tools/oft/tests/queue/data.txt", None),
                           ("tools/oft/tests/fixtures/queue.py", None), ("dev/sitecustomize.py", None)):
            with self.subTest(path):
                self.plant({path: ""})
                code, out = self.gen("--packages")
                self.assertEqual((code, "%s: %s" % (path, said) in out), (1, True) if said else (0, False), out)
                self.remove(path)

    def test_an_undeclared_path_in_a_test_file_fails_the_check_of_literals_naming_both(self):
        self.plant({"tools/oft/tests/test_a.py": TEST_A + '\nPLANTED = "tools/oft/unused.py"\n'})
        self.written()
        self.assertEqual(self.gen("--check"), (0, ""))
        self.assertEqual(self.gen("--check", "--literals"), (
            1, "tools/oft/tests/test_a.py: the string 'tools/oft/unused.py' names a path of the tree that its "
               "declarations do not cover\n"))

    def test_a_question_of_a_test_file_for_a_path_that_its_action_lacks_fails_the_check_of_literals(self):
        asks = ("import os\nimport pathlib\n\nOFT = pathlib.Path(__file__).parents[1]\n"
                "TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(__file__)))\n\n\ndef asks():\n"
                "    yield (OFT / 'facts.py').is_file()\n    yield os.path.isdir(os.path.join(TOOLS, 'kit'))\n"
                "    yield (OFT / 'unused.py').is_file()\n    yield (OFT / 'gone').is_file()\n")
        lacks = "".join("tools/oft/tests/test_a.py, line %d: asks whether %s is there, which its action lacks: "
                        "declare it in TEST_EXISTS, or in TEST_DATA if the test reads it\n" % question
                        for question in ((19, "tools/kit"), (20, "tools/oft/unused.py")))
        for given, answer in (("", (1, lacks)),
                              ("TEST_EXISTS = ('/tools/kit', '/tools/oft/unused.py')\n", (0, ""))):
            with self.subTest(given):
                self.plant({"tools/kit/x.txt": "", "tools/oft/tests/test_a.py": TEST_A + asks + given})
                self.written()
                self.assertEqual(self.gen("--check", "--literals"), answer)

    def test_a_declared_folder_answers_for_its_parents_and_not_for_a_build_file_in_it(self):
        self.plant({"shelf/more/x.txt": "", "shelf/more/BUCK": "", "tools/oft/tests/test_a.py": TEST_A + (
            "import os\n\nTEST_FOLDERS = ('/shelf/more',)\n"
            "ROOT = os.path.join(os.path.dirname(__file__), '..', '..', '..')\n\n\ndef asks():\n"
            "    yield os.path.isdir(os.path.join(ROOT, 'shelf'))\n"
            "    yield os.path.isfile(os.path.join(ROOT, 'shelf', 'more', 'x.txt'))\n"
            "    yield os.path.isfile(os.path.join(ROOT, 'shelf', 'more', 'BUCK'))\n")})
        self.written()
        _, out = self.gen("--check", "--literals")
        self.assertEqual(re.findall("asks whether (.*) is there", out), ["shelf/more/BUCK"], out)

    def test_a_literal_skip_reason_must_be_declared(self):
        reasons = ("an importorskip", "a skipIf", "a skipUnless", "a unittest.SkipTest", "a SkipTest", "a skipTest",
                   "a skipif", "a pytest.skip")
        text = ('import unittest\nfrom unittest import SkipTest\n\nimport pytest\n\n'
                'yaml = pytest.importorskip("yaml", reason="%s")\n\n\n'
                '@unittest.skipIf(True, "%s")\n'
                '@unittest.skipUnless(False, "%s")\nclass K(unittest.TestCase):\n    @classmethod\n'
                '    def setUpClass(cls):\n        raise unittest.SkipTest("%s")\n\n    def setUp(self):\n'
                '        raise SkipTest("%s")\n\n    def test_k(self):\n        self.skipTest("%s")\n\n\n'
                '@pytest.mark.skipif(True, reason="%s")\ndef made():\n    pytest.skip("%s")\n' % reasons)
        self.plant({"tools/oft/tests/test_k.py": text})
        self.written()
        self.assertEqual(self.gen("--check"), (1, "".join(
            "tools/oft/tests/test_k.py: the skip reason %r, which none of SKIP_REASONS, CUT_SKIP_REASONS, "
            "NO_ACTION_SKIP_REASONS declares\n" % reason for reason in sorted(reasons))))
        self.plant({"tools/oft/tests/test_k.py": text + "SKIP_REASONS = %r\nCUT_SKIP_REASONS = %r\n" % (
            reasons[:4], reasons[4:])})
        self.written()
        self.assertEqual(self.gen("--check"), (0, ""))


class Cut(Planted):
    """A cut fixture: the internal fixture with what the release cut removes taken out and its build files without
    their marked blocks."""

    def internal_fixture(self):
        self.plant({
            # asks.py asks for a folder that a release keeps, and of test_i's entries the cut keeps none that brings it
            "tools/oft/tests/test_i.py": 'from oft.tests import asks\n\nTEST_DATA = ("helper.py",)\n',
            "tools/oft/tests/asks.py": "import os\n\nHERE = os.path.isdir(os.path.join(os.path.dirname(__file__), "
                                       "'..', '..', '..', '.github', 'workflows'))\n",
            ".github/workflows/kept.yml": "",
            "buck2/python/declarations.bzl": marked_rows({"tools/oft/tests/test_i.py": {
                "reason": "r", "data": ("/.github/workflows/rocq-dev.yml",), "named": ("/.github/CODEOWNERS",),
                "inner": ("/dev/stream/tests/test_s.py",)}}),
            ".github/workflows/rocq-dev.yml": "", ".github/CODEOWNERS": "",
            "tools/oft/tests/test_held_match.py": "import os\n",
            "dev/stream/proofgen/w/test_p.py": "def test_p():\n    pass\n",
            "dev/stream/tests/test_s.py": "def test_s():\n    pass\n",
            gen.LOCAL_CONFIG: "[ossv_tests]\n  whole_tree = true\n",
        })
        self.rows = rows(OFT, STREAM_TESTS, PROOFGEN)
        self.written()

    def cut_fixture(self, git=False):
        dest = tempfile.mkdtemp(prefix="test-gen-cut-")
        self.addCleanup(shutil.rmtree, dest)
        shutil.copytree(self.root, dest, dirs_exist_ok=True)
        for gone in ("dev", ".github/workflows/rocq-dev.yml", ".github/CODEOWNERS", ".github/proof-index.py",
                     gen.LOCAL_CONFIG, "buck2/internal", "tools/oft/tests/test_held_match.py", "projects/zlib/BUCK",
                     "tools/publish"):
            if not os.path.exists(os.path.join(dest, gone)):
                continue
            self.remove(gone, root=dest)
        for d, _, files in os.walk(dest):
            for name in files:
                rel = os.path.relpath(os.path.join(d, name), dest)
                if release_tree.is_build_file(rel):
                    text = read(os.path.join(d, name))
                    with open(os.path.join(d, name), "w") as f:
                        f.write(release_tree.strip_internal_blocks(text))
        cut = release_tree.cut_gitignore(_FakeTree(dest))
        if cut is not None:
            with open(os.path.join(dest, ".gitignore"), "w") as f:
                f.write(cut)
        if git:
            self.commit(root=dest)
        return dest

    def test_the_cut_of_each_shipped_file_equals_the_render_over_the_cut_tree(self):
        self.internal_fixture()
        dest = self.cut_fixture()
        internal = gen.render_all(self.tree())
        over_cut = gen.render_all(self.tree(root=dest, cut=True))
        for rel, text in internal.items():
            if rel.startswith("dev/"):
                continue
            with self.subTest(file=rel):
                self.assertEqual(release_tree.strip_internal_blocks(over_cut.get(rel, "")),
                                 release_tree.strip_internal_blocks(text))
        self.assertIn("test_i", targets(over_cut["tools/oft/tests/BUCK"]))

    def test_check_with_cut_passes_over_the_cut_fixture_in_both_layouts_and_names_an_entry_written_back(self):
        self.internal_fixture()
        for git in (False, True):
            with self.subTest(git=git):
                dest = self.cut_fixture(git=git)
                self.assertEqual(self.gen("--check", "--cut", root=dest), (0, ""))
                self.assertEqual(self.check_laid("tools/oft/tests", "--cut", root=dest), (0, ""))
        path = os.path.join(dest, "tools/oft/tests/BUCK")
        rewrite(path, lambda t: t.replace('        "tools/oft/tests/helper.py",\n',
                                          '        "tools/oft/tests/helper.py",\n        "dev/stream/x.tsv",\n', 1))
        code, out = self.gen("--check", "--cut", root=dest)
        self.assertEqual(code, 1)
        self.assertIn("dev/stream/x.tsv", out)

    def test_a_folder_that_only_the_scan_of_a_removed_test_lays_stands_in_the_release(self):
        """test_i names test_s, which the cut removes, and asks.py asks for the folder that test_s scans."""
        self.internal_fixture()
        self.plant({"dev/stream/tests/test_s.py": 'TEST_SCANS = {"/.github/workflows": {"kinds": ("*.yml",)}}\n'})
        self.written()
        self.assertEqual(self.gen("--check", "--cut", root=self.cut_fixture()), (0, ""))

    def test_a_file_that_only_a_removed_test_lays_and_a_kept_module_asks_for_must_be_declared(self):
        self.internal_fixture()
        kept, asks = ".github/workflows/kept.yml", "tools/oft/tests/asks.py"
        text = read(os.path.join(self.root, asks))
        self.plant({asks: text.replace("isdir", "isfile").replace("'workflows'", "'workflows', 'kept.yml'"),
                    "dev/stream/tests/test_s.py": 'TEST_DATA = ("/%s",)\n' % kept})
        code, out = self.gen()
        self.assertEqual(code, 1)
        self.assertIn(kept, out)
        self.assertIn(asks, out)
        self.plant({"tools/oft/tests/test_i.py":
                    'from oft.tests import asks\n\nTEST_DATA = ("helper.py", "/%s")\n' % kept})
        self.written()
        self.assertEqual(self.gen("--check", "--cut", root=self.cut_fixture()), (0, ""))

    def test_a_release_s_own_build_files_are_held_to_stage_1_s_list_as_it_stands(self):
        """A release writes the build files of its projects and stage 1's list again after the cut, so in a released
        tree the block of that list holds its projects, while the aggregates of buck2/python/BUCK stay empty."""
        self.internal_fixture()
        dest = self.cut_fixture()
        self.plant({"projects/zlib/BUCK": "", "buck2/gen/projects.bzl": 'PROJECTS = [\n%s]\n' % marked('"zlib",')},
                   root=dest)
        for argv in (("--check", "--cut"), ("--check", "--rest", "--cut"), ("--check-layout", "--cut")):
            with self.subTest(argv=argv):
                self.assertEqual(self.gen(*argv, root=dest), (0, ""))
        self.plant({"projects/yaml/BUCK": "", "projects/yaml/project.yaml": ""}, root=dest)
        self.remove("projects/zlib/BUCK", root=dest)
        what = "buck2/gen/projects.bzl's PROJECTS"
        self.assertEqual(self.gen("--check", "--rest", "--cut", root=dest), (
            1, "projects/yaml: a project folder with a build file that %s leave out\n"
               "projects/zlib: named by %s, and the tree holds no projects/zlib/BUCK\n" % (what, what)))


class CutTargets(Planted):
    """The targets that run public main's own tests over the release cut, in one marked block of their build file."""

    internal_fixture, cut_fixture = Cut.internal_fixture, Cut.cut_fixture

    def fixture(self):
        """test_i declares an internal file, test_a no file that the cut can change, test_f the facts, test_n a list of
        paths, test_z two files of a project, one of them internal, with patterns and a scan, and the cut removes
        test_held_match."""
        self.internal_fixture()
        table = read(os.path.join(self.root, "buck2/python/declarations.bzl"))
        self.plant({
            gen.RUN_INPUTS_PY: "", gen.RUN_INPUT_TABLE_PY: "", "dev/stream/x.yaml": "", "x.yaml": "",
            "tools/oft/tests/test_f.py": "TEST_FACTS = True\n",
            "tools/oft/tests/test_n.py": 'TEST_PATHS = {"/tools/oft": "oft.paths"}\n',
            "tools/oft/tests/test_z.py": (
                'TEST_PATTERNS = ("/projects/*/*/harness.yaml", "/projects/*/BUCK")\n'
                'TEST_SCANS = {"/": {"kinds": ("*.yaml",), "except": {"/projects": "reads none"}}}\n'),
            "buck2/python/declarations.bzl": table.replace("{\n", "{\n" + marked('"tools/oft/tests/test_z.py": %r,' % {
                "reason": "r", "data": ("/projects/zlib/project.yaml", "/projects/zlib/BUCK"),
                "scans": {"/": {"except": {"/dev/stream": "reads none"}}}}), 1)})
        self.written()
        return read(os.path.join(self.root, "tools/oft/tests/BUCK"))

    def test_each_test_that_the_cut_can_change_gets_a_target_over_it_and_each_other_shipped_one_stands_as_equal(self):
        found = targets(self.fixture())
        over = {name: t for name, t in found.items() if t["rule"] == "ossv_py_cut_test"}
        self.assertEqual(sorted(over), ["test_f-cut", "test_i-cut", "test_n-cut", "test_z-cut"])
        self.assertEqual({t["cut"] for t in over.values()}, {gen.CUT_TARGET})
        listed = found["cut_lists"]
        self.assertEqual((listed["rule"], listed["folder"], listed["same"]),
                         ("ossv_cut_lists", "tools/oft/tests", [":test_a"]))
        self.assertEqual(listed["over"], ["tools/oft/tests/test_%s.py" % k for k in "finz"])
        self.assertIn("test_held_match", found)
        self.assertEqual([label for label in found["check"]["tests"] if "cut" in label], [])
        self.assertEqual(self.gen("--check", "--cut", "--package", "tools/oft/tests", root=self.cut_fixture()), (0, ""))

    def test_a_target_that_reads_a_file_which_the_cut_changes_runs_over_the_cut(self):
        """Each reads a kept file, in no marked block of its own, whose blocks the cut takes out or whose rows it
        writes again."""
        agents, table = gen.CUT_STRIPS[0], max(gen.CUT_WRITES)
        data = {"launch": "/BUCK", "rule_inputs": "/buck2/memory_classes.bzl", "statement_requires": "/BUCK",
                "rule_theory_srcs": "/buck2/rules/rocq/unit.bzl", "unit_outputs": "/buck2/rules/rocq/unit.bzl",
                "agents": "/" + agents, "table": "/" + table, "words": "/words.py"}
        tests = {name: "TEST_DATA = (%r,)\n" % path for name, path in data.items()}
        tests.update({"folder": 'TEST_FOLDERS = ("/lib",)\n', "pattern": 'TEST_PATTERNS = ("/lib/*.bzl",)\n',
                      "scan": 'TEST_SCANS = {"/lib": {"kinds": ("*.bzl",)}}\n'})
        block = marked("# internal")
        changed = {path: "# kept\n" + block for path in (
            "BUCK", "buck2/memory_classes.bzl", "buck2/rules/rocq/unit.bzl", agents, "lib/a.bzl")}
        self.plant({gen.RUN_INPUTS_PY: "", gen.RUN_INPUT_TABLE_PY: "", "words.py": block,
                    table: "", **changed,
                    **{"buck2/rules/rocq/tests/test_%s.py" % name: text for name, text in tests.items()}})

        package, self.rows = "buck2/python/checker_tests", rows(OFT, GEN_TESTS, ROCQ_TESTS)

        def over():
            found = targets(gen.render(self.tree(), package))
            names = {name.rpartition(".test_")[2][:-len("-cut")] for name, t in found.items()
                     if t["rule"] == "ossv_py_cut_test"}
            self.assertEqual({label.rpartition(".test_")[2] for label in found["cut_lists"]["same"]},
                             set(tests) - names)
            return names

        self.assertEqual(over(), set(tests) - {"words"})
        self.written()
        self.assertEqual(self.check_laid(package), (0, ""))
        for lost in changed:
            with self.subTest(lost=lost):
                dest, paths = self.lay_check(package)
                self.remove(lost, root=dest)
                code, out = self.gen("--check", "--package", package, "--paths", paths, root=dest)
                self.assertEqual((code, out.partition(": ")[0]), (1, lost))
                self.assertIn("sparse checkout", out)
        self.plant({path: "# kept\n" for path in changed})
        self.assertEqual(over(), {"table"})


class Layout(Planted):
    def layout_file(self, exports, tests):
        path = os.path.join(self.root, "layout.json")
        with open(path, "w") as f:
            json.dump({"exports": exports, "tests": tests}, f)
        return path

    def test_a_planted_layout_file_passes_a_pattern_and_an_exists_folder_that_span_packages(self):
        layout = self.layout_file(
            {"tools/oft/tests/test_a.py": "tools/oft/tests", "buck2/toolchains/rocq/x.py": "toolchains//rocq"},
            [{"target": "//tools/oft/tests:test_a", "test": "tools/oft/tests/test_a.py",
              "declared": [{"path": "projects", "kind": "pattern", "package": "", "now": ["", "projects/zlib"]},
                           {"path": "dev", "kind": "exists", "package": "", "now": ["", "dev/stream/tests"]}]}])
        self.assertEqual(self.gen("--check-layout", "--layout", layout), (0, ""))
        layout = self.layout_file({"tools/oft/tests/test_a.py": "tools/oft/tests",
                                   "tools/oft/tests/test_b.py": "tools/oft/tests", "newtop/test_x.py": ""},
                                  [{"target": "//tools/oft/tests:test_a", "test": "tools/oft/tests/test_a.py",
                                    "declared": []}])
        code, out = self.gen("--check-layout", "--layout", layout)
        self.assertEqual(code, 1)
        self.assertIn("tools/oft/tests/test_b.py: a test file that no target names", out)
        self.assertIn("test files under no row of gen.py's FOLDERS: newtop/test_x.py", out)

    @with_readers
    def test_a_lost_extra_test_and_a_lost_test_of_a_run_input_fail_the_layout_and_the_list_of_packages(self):
        """The two checks whose lists hold every test file of the tree; one that the release cut removes is none."""
        layout = self.layout_file({"tools/oft/tests/test_a.py": "tools/oft/tests"},
                                  [{"target": "//tools/oft/tests:test_a", "test": "tools/oft/tests/test_a.py",
                                    "declared": []}])
        self.written()
        listing = os.path.join(self.root, "tracked")
        with open(listing, "w") as f:
            f.write("".join(p + "\0" for p in self.tree().files()))
        gone = "dev/stream/tests/extra.py"
        table = run_input_table(("dev/stream/tests/test_gone.py::A", "tree_oft", "tree", "tools/oft"))
        for what, r, files, said in (
                ("an extra test", rows(OFT, extra_tests=(gone,)), {}, gone + " (of EXTRA_TESTS, which the tree lacks)"),
                ("a run input's test", rows(OFT), {gen.RUN_INPUTS_TABLE: table},
                 "dev/stream/tests/test_gone.py is no test file that gen.py finds")):
            for argv in (("--check-layout", "--layout", layout), ("--packages", "--paths", listing)):
                with self.subTest(what=what, argv=argv[0]):
                    self.plant(files)
                    code, out = self.gen(*argv, rows=r)
                    self.assertEqual(code, 1, out)
                    self.assertIn(said, out)
        self.remove(gen.RUN_INPUTS_TABLE)
        for argv in (("--check-layout", "--layout", layout), ("--packages", "--paths", listing)):
            self.assertEqual(self.gen(*argv, "--cut", rows=rows(OFT, extra_tests=(gone,)))[0], 0, argv)
        self.assertEqual(self.gen("--check-layout", "--layout", layout), (0, ""))


class ImageCases(Planted):
    TEXT = ("import unittest\nIMAGE_CASES = %s\n\n"
            "class Rocq(unittest.TestCase):\n    def test_r(self):\n        pass\n\n"
            "class Plain(unittest.TestCase):\n    def test_p(self):\n        pass\n")

    def test_a_case_that_a_class_inherits_in_the_file_has_a_target_where_every_other_case_is_an_image_case(self):
        body = ("import unittest\n\nIMAGE_CASES = {'%s': (%s,)}\n\n\nclass Shared(unittest.TestCase):\n"
                "    def test_r(self):\n        pass\n\n\nclass B(Shared):\n    pass\n\n\nclass C(B):\n    pass\n")
        for platform, named, own in (("tests", "'Shared'", True), ("tests", "'Shared', 'B'", True),
                                     ("tests", "'Shared', 'B', 'C'", False), ("checker", "'Shared', 'B'", True),
                                     ("checker", "'Shared', 'B', 'C'", False)):
            with self.subTest(platform=platform, named=named):
                self.plant({"tools/oft/tests/test_w.py": body % (platform, named)})
                self.written()
                found = targets(read(os.path.join(self.root, "tools/oft/tests/BUCK")))
                part = "test_w" + gen.CASE_PLATFORMS[platform]
                self.assertEqual(sorted(n for n in found if n.startswith("test_w")), ["test_w"] * own + [part])
                self.assertEqual({n: found[n].get("platform", "tests") for n in found if n.startswith("test_w")},
                                 {**{"test_w": "tests" for _ in range(own)}, part: platform})
                # alone, that target runs the whole file, so a case that gen.py does not see too
                self.assertEqual("cases" in found[part], own)
                self.assertEqual(self.gen("--check-layout"), (0, ""))

    def test_a_file_whose_every_case_is_an_image_case_of_two_platforms_has_a_target_on_each(self):
        self.plant({"tools/oft/tests/test_w.py": self.TEXT % "{'checker': ('Rocq',), 'tests': ('Plain',)}"})
        self.written()
        found = targets(read(os.path.join(self.root, "tools/oft/tests/BUCK")))
        rocq = ["oft/tests/test_w.py::Rocq"]
        self.assertEqual({n: (found[n].get("platform", "tests"), found[n]["cases"]) for n in found
                          if n.startswith("test_w")},
                         {"test_w-checker": ("checker", ("only", rocq)), "test_w-cases": ("tests", ("without", rocq))})
        self.assertEqual(self.gen("--check-layout"), (0, ""))

    def test_image_cases_of_no_platform_are_refused_naming_it(self):
        self.plant({"tools/oft/tests/test_w.py": self.TEXT % "{'checker@sha256:aa': ('Rocq',)}"})
        with self.assertRaisesRegex(gen.GenError, "test_w.py: IMAGE_CASES names the platform checker@sha256:aa, none "
                                                  "of checker, tests"):
            gen.render(self.tree(), "tools/oft/tests")

    def test_the_layout_names_each_file_whose_declarations_are_refused(self):
        test = "tools/oft/tests/test_w.py"
        self.plant({test: self.TEXT % "{'tests': ('Rocq',)}"})
        self.written()
        self.assertEqual(self.gen("--check-layout"), (0, ""))
        for text in (self.TEXT % "{'checker@sha256:aa': ('Rocq',)}", self.TEXT % "{}" + "TEST_DATA = 7\n"):
            with self.subTest(text=text):
                self.plant({test: text})
                code, out = self.gen("--check-layout")
                self.assertEqual(code, 1)
                self.assertRegex(out, "^%s: [^\n]+\n$" % re.escape(test))


def run_input_table(*rows):
    """The text of tools/publish/tests/tool-test-run-inputs.tsv of rows, each (action, name, kind, what)."""
    return "# action\tname\tkind\twhat\n" + "".join("\t".join(r) + "\n" for r in rows)


@with_readers
class RunInputs(Planted):
    """The actions of the named cases of tools/publish/tests/tool-test-run-inputs.tsv: each case an action of its own
    with its run inputs, left out of its file's own target, both in marked blocks of a shipped file."""

    SHIPPED = "tools/oft/tests/test_a.py"
    TREE_ROW = (SHIPPED + "::A", "tree_oft", "tree", "tools/oft")
    MODES_ROW = (SHIPPED + "::A", "tree_modes", "modes", "")
    CASE = "oft/tests/test_a.py::A"

    def setUp(self):
        super().setUp()
        self.plant({"tools/oft/tests/test_a.py": TEST_AZ})

    def test_a_row_gives_its_case_an_action_of_its_own_with_its_inputs_and_takes_it_out_of_the_files_target(self):
        self.plant({gen.RUN_INPUTS_TABLE: run_input_table(self.TREE_ROW, self.MODES_ROW)})
        text = gen.render(self.tree(), "tools/oft/tests")
        found = targets(text)
        own, rest = found["test_a.A"], found["test_a"]
        self.assertEqual((own["test"], own["cases"]), ("tools/oft/tests/test_a.py", ("only", [self.CASE])))
        self.assertEqual(own["run_inputs"], {"tree_oft": "run-inputs/tree_oft",
                                             "tree_modes": "run-inputs/tree_modes"})
        self.assertEqual(own["run_input_kinds"], {"tree_oft": "tree", "tree_modes": "modes"})
        self.assertEqual(own["files"], rest["files"])
        self.assertEqual(rest["run_input_cases"], [self.CASE])
        self.assertNotIn("cases", rest)
        self.assertNotIn("run_inputs", rest)
        stripped = targets(release_tree.strip_internal_blocks(text))
        self.assertNotIn("test_a.A", stripped)
        self.assertNotIn("run_input_cases", stripped["test_a"])
        self.assertIn(":test_a.A" + gen.LISTS, found["check"]["tests"])
        self.assertIn('":test_a.A%s",' % gen.LISTS, block_lines(text))
        code, out = self.gen("--list", "tools/oft/tests/test_a.py")
        self.assertEqual(code, 0, out)
        listed = {o["target"]: o for o in map(json.loads, out.splitlines())}
        self.assertEqual(set(listed), {"//tools/oft/tests:test_a", "//tools/oft/tests:test_a.A"})
        self.assertEqual(listed["//tools/oft/tests:test_a.A"]["cases"], ["only", [self.CASE]])
        self.assertEqual(listed["//tools/oft/tests:test_a.A"]["run_inputs"],
                         {"tree_oft": ["tree", "run-inputs/tree_oft"],
                          "tree_modes": ["modes", "run-inputs/tree_modes"]})
        self.assertEqual(listed["//tools/oft/tests:test_a"]["cases"], ["without", [self.CASE]])
        self.written()
        self.assertEqual(self.gen("--check"), (0, ""))
        self.assertEqual(self.check_laid("tools/oft/tests"), (0, ""))
        self.assertEqual(self.gen("--check-layout"), (0, ""))

    def test_a_row_whose_test_file_does_not_define_its_case_is_refused_naming_the_row(self):
        for action, word in (("tools/oft/tests/test_a.py::B", "B"), ("tools/oft/tests/test_a.py::A::test_y", "test_y"),
                             ("tools/oft/tests/test_gone.py::A", "test_gone.py")):
            with self.subTest(action=action):
                self.plant({gen.RUN_INPUTS_TABLE: run_input_table((action, "tree_oft", "tree", "tools/oft"))})
                with self.assertRaisesRegex(gen.GenError, "tool-test-run-inputs.tsv line 2.*" + re.escape(word)):
                    gen.render(self.tree(), "tools/oft/tests")


# A driver of gen.py in a process of its own: it runs gen.py's source with each (old, new) of "edits" made, a mutant
# where there are any, calls main over "root" with the rows of "folders" for each argv of "runs", and prints one JSON
# object: the exit code of each run, and each file of code that the process ran, by the "exec" audit event.
DRIVER = """
import io, json, os, sys, types
args = json.loads(sys.argv[1])
ran = set()


def note(event, a):
    if event == "exec" and hasattr(a[0], "co_filename"):
        ran.add(a[0].co_filename)


sys.addaudithook(note)
path = os.path.join(args["pydir"], "gen.py")
with open(path, encoding="utf-8") as f:
    source = f.read()
for old, new in args["edits"]:
    assert source.count(old) == 1, old
    source = source.replace(old, new)
gen = sys.modules["gen"] = types.ModuleType("gen")
gen.__file__ = path
exec(compile(source, path, "exec"), gen.__dict__)
rows = gen.Rows(folders=tuple(gen.Folder(**{k: tuple(v) if isinstance(v, list) else v for k, v in f.items()})
                              for f in args["folders"]))
codes = [gen.main(["--root", args["root"]] + argv, out=io.StringIO(), rows=rows) for argv in args["runs"]]
print(json.dumps({"codes": codes, "ran": sorted(ran)}))
"""


LOADER_ROWS = rows(OFT, STREAM_TESTS)


@with_readers
class OwnCode(Planted):
    """gen.py runs no code but its own checkout's, never a copy in the tree that it renders, and that code is the
    checker's: a check runs gen.py over a change's tree. The tree here makes each of its loaders run: check_rows takes
    paths.py, a run inputs' table run_input_table.py, a client row client_pins.py."""

    rows = LOADER_ROWS
    # gen.py's code is what it loads or runs in the three modes that a step and the check actions run: --packages,
    # --check --package P and the render of P (--list stays out), here over each package of the rows
    MODES = [["--packages"], ["--package"] + [f.package for f in LOADER_ROWS.folders],
             ["--check", "--package"] + [f.package for f in LOADER_ROWS.folders]]
    ANCHOR = "anchor HEAD %s %s %s:12 tools/publish/tests/a-anchor.json" % ("1" * 40, "2" * 40, "c" * 64)

    def setUp(self):
        super().setUp()
        self.plant({"tools/oft/tests/test_a.py": TEST_AZ,
                    gen.RUN_INPUTS_TABLE: run_input_table(
                        ("tools/oft/tests/test_a.py::A", "a_history", "history", self.ANCHOR),
                        ("tools/oft/tests/test_a.py::A", "a_refs", "refs", "a_history HEAD")),
                    "tools/publish/tests/a-anchor.json": "{}\n",
                    gen.CLIENT_PINS_PY: read(os.path.join(ROOT, gen.CLIENT_PINS_PY)),
                    "buck2/python/outside.bzl": 'OUTSIDE = {"remotetool": ("client", 7)}\n',
                    "dev/stream/tests/test_c.py": 'TEST_OUTSIDE = {"remotetool": "clients"}\n'})
        self.give_tables(self.rows, None)

    def drive(self, runs, edits=(), root=None):
        args = {"pydir": PYDIR, "root": root or self.root, "edits": list(edits), "runs": runs,
                "folders": [f._asdict() for f in self.rows.folders]}
        return subprocess.run([sys.executable, "-I", "-B", "-c", DRIVER, json.dumps(args)], capture_output=True,
                              text=True, timeout=150)

    def ran(self, runs, edits=()):
        """The files of code, from the root, that a process of gen.py runs over the tree for runs: code compiled from
        a string or frozen in the interpreter names no file."""
        r = self.drive(runs, edits)
        self.assertEqual(r.returncode, 0, r.stderr)
        found = json.loads(r.stdout)
        self.assertEqual(found["codes"], [0] * len(runs))
        top = os.path.realpath(ROOT)
        return {os.path.relpath(os.path.realpath(p), top).replace(os.sep, "/") for p in found["ran"]
                if os.path.isabs(p) and os.path.realpath(p).startswith(top + os.sep)}

    def test_the_code_that_it_runs_is_gen_py_and_its_code_list(self):
        own = {posixpath.join(gen.PY, "gen.py")} | set(gen.CODE) | set(gen.SHARED_CODE)
        self.assertEqual(self.ran(self.MODES), own)
        extra = ("    if _own_module(PATHS_PY).classify(rel):",
                 "    _own_module(WHEELS_PY)\n    if _own_module(PATHS_PY).classify(rel):")
        self.assertEqual(self.ran([[]], [extra]), own | {gen.WHEELS_PY})


if __name__ == "__main__":
    unittest.main()
