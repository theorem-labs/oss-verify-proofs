"""Tests of buck2/gen/audit.py, the audit that CI's comparison, the second build's render and
//buck2/gen:generators_audit run each registered generator under: planted generators, each run by audit.py over a tree
of data, that load or run anything but their code, the interpreter's own library and the wheels each fail with exit 3
and a line `audit: <event>: <what>`, and those that only parse their data pass."""

import json
import os
import subprocess
import sys
import tempfile
import textwrap
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
AUDIT = os.path.join(os.path.dirname(HERE), "audit.py")


# The first line of each planted generator: it imports its own modules as projects.py does, from its own folder, which
# `python3 -I` leaves off sys.path.
HEAD = "import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))\n"


class Planted:
    """A checkout at root that holds gen.py, HEAD and then the text given, a module helper.py on its code and a module
    unlisted.py off it, and a tree of data at data that holds data.py and data.yaml."""

    def __init__(self, tmp, text):
        self.root, self.data = os.path.join(tmp, "root"), os.path.join(tmp, "data")
        for folder in (self.root, self.data):
            os.makedirs(folder)
        self.put(self.root, "gen.py", HEAD + textwrap.dedent(text))
        self.put(self.root, "helper.py", "VALUE = 1\n")
        self.put(self.root, "unlisted.py", "VALUE = 2\n")
        self.put(self.data, "data.py", "print('ran data.py')\n")
        self.put(self.data, "data.yaml", "{'a': 1}\n")
        self.code = self.put(tmp, "code", "gen.py\nhelper.py\n")
        self.outside = self.put(tmp, "outside.txt", "outside\n")

    @staticmethod
    def put(folder, name, text):
        path = os.path.join(folder, name)
        with open(path, "w") as f:
            f.write(text)
        return path

    def run(self, *more):
        return subprocess.run([sys.executable, "-I", "-B", AUDIT, "--root", self.root, "--generator", "gen.py",
                               "--code", self.code, "--data", self.data, *more, "--", self.data, self.outside],
                              capture_output=True, text=True, cwd=self.root, timeout=60)


def run(text, *more):
    with tempfile.TemporaryDirectory() as tmp:
        return Planted(tmp, text).run(*more)


class Fails(unittest.TestCase):
    """Each planted generator that loads or runs what is not its code fails at that event, before it goes on."""

    def assert_fails(self, text, event):
        r = run(text)
        self.assertEqual(r.returncode, 3, r.stdout + r.stderr)
        self.assertTrue(r.stderr.startswith("audit: %s: " % event), r.stderr)
        self.assertNotIn("ran data.py", r.stdout)
        self.assertNotIn("went on", r.stdout)

    def test_opening_a_data_file_and_exec_ing_it(self):
        self.assert_fails("""
            import os, sys
            exec(open(os.path.join(sys.argv[1], "data.py")).read())
            print("went on")
            """, "compile")

    def test_runpy_run_path_of_a_file_of_the_tree(self):
        self.assert_fails("""
            import os, runpy, sys
            runpy.run_path(os.path.join(sys.argv[1], "data.py"))
            print("went on")
            """, "compile")

    def test_subprocess(self):
        self.assert_fails("""
            import subprocess
            subprocess.run(["true"])
            print("went on")
            """, "subprocess.Popen")

    def test_reading_a_file_outside_the_data(self):
        self.assert_fails("""
            import sys
            open(sys.argv[2]).read()
            print("went on")
            """, "open")

    def test_writing_a_file_of_the_data_without_writes(self):
        self.assert_fails("""
            import os, sys
            open(os.path.join(sys.argv[1], "out.txt"), "w").write("x")
            print("went on")
            """, "open for writing")

    def test_a_handler_of_the_generator_does_not_catch_it(self):
        self.assert_fails("""
            try:
                exec("1")
            except BaseException:
                pass
            print("went on")
            """, "compile")


class Passes(unittest.TestCase):
    """A generator that loads only its code and the interpreter's library and parses its data with parsers that run
    nothing passes, exiting as it does."""

    def test_a_render_that_parses_its_data(self):
        r = run("""
            import ast, collections, dataclasses, json, os, sys
            import helper

            @dataclasses.dataclass(frozen=True)
            class Row:
                name: str

            Pair = collections.namedtuple("Pair", "a b")
            text = open(os.path.join(sys.argv[1], "data.yaml")).read()
            ast.parse(open(os.path.join(sys.argv[1], "data.py")).read(), "data.py")
            print(json.dumps([ast.literal_eval(text), Row("x").name, Pair(1, 2).b, helper.VALUE]))
            sys.exit(1)
            """)
        self.assertEqual((r.returncode, r.stdout, r.stderr), (1, '[{"a": 1}, "x", 2, 1]\n', ""))

    def test_writes_under_the_data_with_writes(self):
        r = run("""
            import os, shutil, sys
            open(os.path.join(sys.argv[1], "out.txt"), "w").write("x")
            os.makedirs(os.path.join(sys.argv[1], "sub", "deeper"))
            shutil.rmtree(os.path.join(sys.argv[1], "sub"))
            print(sorted(os.listdir(sys.argv[1])))
            """, "--writes")
        self.assertEqual((r.returncode, r.stdout, r.stderr), (0, "['data.py', 'data.yaml', 'out.txt']\n", ""))

    def test_record_fails_nothing_and_names_each_file_of_the_checkout_that_it_loaded(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Planted(tmp, "import helper, unlisted\nexec('1')\n")
            out = os.path.join(tmp, "record.json")
            r = p.run("--record", out)
            with open(out) as f:
                self.assertEqual((r.returncode, f.read()), (0, '["gen.py", "helper.py", "unlisted.py"]'))

    def test_a_generator_off_its_own_code_is_refused_before_it_runs(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Planted(tmp, "print('ran')\n")
            p.put(tmp, "code", "helper.py\n")
            r = p.run()
        self.assertEqual(r.returncode, 2)
        self.assertNotIn("ran", r.stdout)


class PackageBoundary(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        tmp = self.tmp.name
        self.paths = {"stdlib": os.path.join(tmp, "lib"), "platstdlib": os.path.join(tmp, "venv", "lib")}
        self.paths["purelib"] = os.path.join(self.paths["stdlib"], "site-packages")
        self.paths["platlib"] = os.path.join(self.paths["platstdlib"], "site-packages")
        self.system_site = os.path.join(self.paths["stdlib"], "system-site")
        self.user_site = os.path.join(self.paths["stdlib"], "user-site")
        self.dist = os.path.join(self.paths["stdlib"], "dist-packages")
        self.debian = os.path.join(tmp, "python3", "dist-packages")
        self.dynload = os.path.join(self.paths["stdlib"], "lib-dynload")
        self.nested_wheel = os.path.join(self.paths["purelib"], "pinned")
        self.wheel = os.path.join(tmp, "wheels")
        self.root, self.data = os.path.join(tmp, "root"), os.path.join(tmp, "data")
        for folder in {self.root, self.data, *self.paths.values(), self.system_site, self.user_site,
                       self.dist, self.debian, self.dynload, self.nested_wheel, self.wheel}:
            os.makedirs(folder, exist_ok=True)
            Planted.put(folder, "boundary_probe.py", "print('ran boundary module')\n")
            os.makedirs(os.path.join(folder, "__pycache__"))
            Planted.put(folder, "__pycache__/boundary_probe.cpython-313.pyc", "compiled module\n")
            Planted.put(folder, "extension_probe.so", "extension module\n")
        self.link = os.path.join(self.paths["stdlib"], "package-link")
        os.symlink(self.paths["purelib"], self.link)

    def probe(self, folder, wheels=(), mode="import", mutant=False):
        program = textwrap.dedent("""
            import json, site, sys
            from unittest import mock
            sys.path.insert(0, sys.argv[1])
            import audit
            with mock.patch.object(site, "getsitepackages", return_value=[sys.argv[3]]), \\
                 mock.patch.object(site, "getusersitepackages", return_value=sys.argv[4]):
                hook = audit.Audit(sys.argv[5], (), sys.argv[6], wheels=json.loads(sys.argv[7]),
                                   paths=json.loads(sys.argv[2]))
            folder, mode, mutant = sys.argv[8:]
            filename = folder + "/boundary_probe.py"
            payload = compile("print('ran boundary module')", filename, "exec")
            loader = compile("compile(b'pass', filename, 'exec')", "<frozen importlib._bootstrap_external>", "exec")
            if mode == "bytecode":
                filename = folder + "/__pycache__/boundary_probe.cpython-313.pyc"
            elif mode == "extension":
                filename = folder + "/extension_probe.so"
            if mutant == "True":
                hook.packages = []
            sys.path.insert(0, folder)
            sys.addaudithook(hook)
            if mode == "import":
                import boundary_probe
            elif mode in ("open", "bytecode", "extension"):
                open(filename).read()
            elif mode == "compile":
                exec(loader, {"__name__": "importlib._bootstrap_external", "filename": filename})
            elif mode == "exec":
                exec(payload)
            elif mode == "import-file":
                sys.audit("import", "boundary_probe", filename, None, None, None)
            """)
        return subprocess.run(
            [sys.executable, "-I", "-B", "-c", program, os.path.dirname(AUDIT), json.dumps(self.paths),
             self.system_site, self.user_site, self.root, self.data, json.dumps(wheels), folder, mode, str(mutant)],
            capture_output=True, text=True, timeout=60)

    def test_package_roots_under_stdlib_require_explicit_wheels(self):
        for folder in (self.paths["purelib"], self.paths["platlib"], self.system_site, self.user_site,
                       self.dist, self.debian, self.nested_wheel, self.link):
            with self.subTest(folder=folder):
                r = self.probe(folder)
                self.assertEqual(r.returncode, 3, r.stdout + r.stderr)
                self.assertTrue(r.stderr.startswith("audit: open: "), r.stderr)
                self.assertEqual(r.stdout, "")

    def test_stdlib_lib_dynload_and_pinned_wheels_pass(self):
        for folder, wheels in ((self.paths["stdlib"], ()), (self.paths["platstdlib"], ()), (self.dynload, ()),
                               (self.nested_wheel, (self.nested_wheel,)), (self.wheel, (self.wheel,))):
            with self.subTest(folder=folder):
                r = self.probe(folder, wheels)
                self.assertEqual((r.returncode, r.stdout, r.stderr), (0, "ran boundary module\n", ""))

    def test_each_file_load_event_refuses_packages_but_allows_stdlib_and_pinned_wheels(self):
        for mode in ("open", "compile", "exec", "import-file", "bytecode", "extension"):
            for folder, wheels, status in ((self.paths["purelib"], (), 3), (self.link, (), 3),
                                          (self.paths["stdlib"], (), 0),
                                          (self.nested_wheel, (self.nested_wheel,), 0)):
                with self.subTest(mode=mode, folder=folder):
                    r = self.probe(folder, wheels, mode)
                    self.assertEqual(r.returncode, status, r.stdout + r.stderr)
                    if status:
                        self.assertTrue(r.stderr.startswith("audit: "), r.stderr)
                        self.assertEqual(r.stdout, "")
                    else:
                        self.assertEqual(r.stderr, "")

    def test_without_package_precedence_an_unpinned_module_executes(self):
        r = self.probe(self.paths["purelib"], mutant=True)
        self.assertEqual((r.returncode, r.stdout, r.stderr), (0, "ran boundary module\n", ""))


if __name__ == "__main__":
    unittest.main()
