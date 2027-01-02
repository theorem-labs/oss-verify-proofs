"""Tests of pydeps.py, the PYDEPS action of rocq_pydeps, over planted wheels, and of the pins of
buck2/toolchains/rocq/wheels.bzl against tools/oft/requirements.txt."""

import ast
import hashlib
import io
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
import zipfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SCRIPT = HERE.parent / "pydeps.py"
WHEELS = ROOT / "buck2" / "toolchains" / "rocq" / "wheels.bzl"
REQUIREMENTS = ROOT / "tools" / "oft" / "requirements.txt"


def bzl_constant(path, name):
    """A top-level constant of a .bzl file that holds literals alone."""
    for node in ast.parse(path.read_text()).body:
        if isinstance(node, ast.Assign) and [t.id for t in node.targets if isinstance(t, ast.Name)] == [name]:
            return ast.literal_eval(node.value)
    raise AssertionError("%s defines no %s" % (path, name))


def requirement_hashes(text):
    """{normalized name: {sha256}} of a requirements file of `name==version` lines with --hash continuations."""
    pins, name = {}, None
    for line in text.splitlines():
        m = re.match(r"^([A-Za-z0-9_.-]+)==", line)
        if m:
            name = re.sub(r"[-_.]+", "_", m.group(1)).lower()
            pins[name] = set()
        hashes = re.findall(r"sha256:([0-9a-f]{64})", line)
        if hashes:
            pins[name].update(hashes)
    return pins


def wheel(members, symlink=None):
    """The bytes of a zip of members {name: text}, with symlink (name) a link member."""
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w") as z:
        for name, text in members.items():
            z.writestr(name, text)
        if symlink:
            info = zipfile.ZipInfo(symlink)
            info.external_attr = (0o120777 << 16)
            z.writestr(info, "target")
    return buf.getvalue()


YAML = {"yaml/__init__.py": "CSafeLoader = 'planted'\n__version__ = 'planted'\n"}
IDNA = {"idna/__init__.py": "__version__ = 'planted'\n"}


class Pydeps(unittest.TestCase):
    def setUp(self):
        self.tmp = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        self.files = {}

    def plant(self, name, data):
        path = self.tmp / "wheels" / name
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(data)
        self.files[name] = hashlib.sha256(data).hexdigest()
        return path

    def requirements(self, pins):
        """A requirements file of pins {requirement: [file names whose hashes it lists]}."""
        lines = []
        for req, names in pins.items():
            lines.append("%s==1.0 \\" % req)
            lines += ["    --hash=sha256:%s%s" % (self.files[n], " \\" if i < len(names) - 1 else "")
                      for i, n in enumerate(names)]
        path = self.tmp / "requirements.txt"
        path.write_text("\n".join(lines) + "\n")
        return path

    def run_pydeps(self, req, wheels):
        out = self.tmp / "out"
        run = subprocess.run([sys.executable, "-I", "-B", str(SCRIPT), "--requirements", str(req), "--python", "3.12",
                              "--out", str(out)] + [str(w) for w in wheels], capture_output=True, text=True)
        return run, out

    def good(self):
        y = self.plant("PyYAML-1.0-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", wheel(YAML))
        i = self.plant("idna-1.0-py3-none-any.whl", wheel(IDNA))
        return y, i

    def test_pinned_wheels_unpack_and_import_from_the_output(self):
        y, i = self.good()
        req = self.requirements({"PyYAML": [y.name], "idna": [i.name]})
        run, out = self.run_pydeps(req, [y, i])
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertTrue((out / "yaml" / "__init__.py").is_file())
        self.assertIn(str(out / "yaml"), run.stdout)
        self.assertIn(str(out / "idna"), run.stdout)

    def test_a_wheel_whose_hash_is_not_under_its_own_requirement_is_refused(self):
        y, i = self.good()
        req = self.requirements({"PyYAML": [i.name], "idna": [y.name]})
        run, _ = self.run_pydeps(req, [y, i])
        self.assertNotEqual(run.returncode, 0)
        self.assertIn(y.name, run.stderr)

    def test_a_member_that_leaves_the_output_is_refused(self):
        _, i = self.good()
        cases = {"dotdot": wheel(YAML | {"../x": ""}), "absolute": wheel(YAML | {"/etc/x": ""}),
                 "link": wheel(YAML, symlink="yaml/link")}
        for n, (case, data) in enumerate(cases.items()):
            with self.subTest(case=case):
                y = self.plant("PyYAML-%d-cp312-cp312-manylinux2014_x86_64.whl" % n, data)
                req = self.requirements({"PyYAML": [y.name], "idna": [i.name]})
                run, out = self.run_pydeps(req, [y, i])
                self.assertNotEqual(run.returncode, 0)
                self.assertIn(y.name, run.stderr)
                self.assertFalse((self.tmp / "x").exists())


class Pins(unittest.TestCase):
    def test_each_wheel_of_wheels_bzl_is_under_its_own_package_of_the_requirements(self):
        pins = requirement_hashes(REQUIREMENTS.read_text())
        wheels = bzl_constant(WHEELS, "WHEELS")
        owners = []
        for w in wheels:
            with self.subTest(wheel=w["file"]):
                name = re.sub(r"[-_.]+", "_", w["file"].split("-")[0]).lower()
                self.assertIn(w["sha256"], pins[name])
                self.assertGreater(w["size"], 0)
                owners.append(name)
        self.assertEqual(sorted(owners), sorted(pins))


if __name__ == "__main__":
    unittest.main()
