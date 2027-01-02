"""Tests of buck2/python/wheels.py over planted lock texts in uv's form: the wheel that each package gives CPython 3.12
on noble's x86_64 Linux, the walk of each group through the markers of its dependencies, the refusals, and the check
mode of its command over a planted tree."""

import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
PYDIR = os.path.dirname(HERE)
sys.path.insert(0, PYDIR)

import wheels  # noqa: E402

TEST_DATA = ("../wheels.py",)
TEST_NAMED = ("../groups.bzl", "../uv.lock", "/buck2", "/tools", "/tools/oft/requirements.txt")

PYPI = "https://files.pythonhosted.org/packages/00/aa/"
REGISTRY = 'source = { registry = "https://pypi.org/simple" }'
PROJECT = "ossv-tool-tests"


def sha(file):
    return hashlib.sha256(file.encode()).hexdigest()


def package(name, version, files=(), deps=(), sdist=False, host=PYPI):
    """The text of one [[package]] of the lock, each wheel of files at host with a SHA-256 and size made from its
    name."""
    text = '[[package]]\nname = "%s"\nversion = "%s"\n%s\n' % (name, version, REGISTRY)
    if deps:
        text += "dependencies = [\n%s]\n" % "".join("    %s,\n" % d for d in deps)
    if sdist:
        tar = "%s-%s.tar.gz" % (name, version)
        text += 'sdist = { url = "%s%s", hash = "sha256:%s", size = %d }\n' % (PYPI, tar, sha(tar), len(tar))
    if files:
        text += "wheels = [\n%s]\n" % "".join('    { url = "%s%s", hash = "sha256:%s", size = %d },\n'
                                              % (host, f, sha(f), len(f)) for f in files)
    return text


def lock(groups, packages, conflicts=()):
    """The text of a lock of the project, its groups {group: [dependency]} and its packages' texts, with each set of
    conflicts declared."""
    text = 'version = 1\nrevision = 5\nrequires-python = "==3.12.*"\n'
    if conflicts:
        text += "conflicts = [%s]\n" % ", ".join(
            "[%s]" % ", ".join('{ package = "%s", group = "%s" }' % (PROJECT, g) for g in c) for c in conflicts)
    text += '\n[[package]]\nname = "%s"\nversion = "0"\nsource = { virtual = "." }\n' % PROJECT
    text += "\n[package.dev-dependencies]\n"
    for group, deps in groups.items():
        text += "%s = [\n%s]\n" % (group, "".join("    %s,\n" % d for d in deps))
    return text + "".join("\n" + p for p in packages)


def dep(name, version=None, marker=None):
    fields = ['name = "%s"' % name]
    if version:
        fields.append('version = "%s", %s' % (version, REGISTRY))
    if marker:
        fields.append('marker = "%s"' % marker)
    return "{ %s }" % ", ".join(fields)


CP312 = "pyyaml-6.0.3-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.whl"
ABI3 = "pyyaml-6.0.3-cp38-abi3-manylinux_2_28_x86_64.whl"
OLD = "pyyaml-6.0.2-cp312-cp312-manylinux_2_17_x86_64.manylinux2014_x86_64.whl"
PURE = "idna-3.20-py3-none-any.whl"


class Refusals(unittest.TestCase):
    def assertRefused(self, text, *names):
        with self.assertRaises(wheels.LockError) as caught:
            wheels.render(text)
        for name in names:
            self.assertIn(name, str(caught.exception))

    def test_a_package_with_only_a_cp313_wheel_is_refused_by_name(self):
        text = lock({"tools": [dep("pyyaml")]},
                    [package("pyyaml", "6.0.3", ["pyyaml-6.0.3-cp313-cp313-manylinux_2_17_x86_64.whl"], sdist=True)])
        self.assertRefused(text, "pyyaml 6.0.3")

    def test_two_versions_that_no_declared_conflict_separates_are_refused_by_name(self):
        text = lock({"tools": [dep("pyyaml", "6.0.3")], "gateway-proofs": [dep("pyyaml", "6.0.2")]},
                    [package("pyyaml", "6.0.2", [OLD]), package("pyyaml", "6.0.3", [CP312])])
        self.assertRefused(text, "pyyaml", "6.0.2", "6.0.3")

    def test_two_versions_in_one_groups_closure_are_refused_by_name(self):
        text = lock({"tools": [dep("pyyaml", "6.0.3"), dep("pyyaml", "6.0.2")]},
                    [package("pyyaml", "6.0.2", [OLD]), package("pyyaml", "6.0.3", [CP312])])
        self.assertRefused(text, "tools", "pyyaml")

    def test_a_wheel_on_another_host_is_refused_by_name(self):
        text = lock({"tools": [dep("pyyaml")]},
                    [package("pyyaml", "6.0.3", [CP312], host="https://mirror.example.org/pypi/")])
        self.assertRefused(text, "pyyaml", "https://mirror.example.org/pypi/" + CP312)

    def test_a_dependency_with_a_marker_it_cannot_read_is_refused_by_name(self):
        for marker in ("platform_release >= '6'", "python_full_version >= '3.12.4'", "extra == 'docs'",
                       "sys_platform ~= 'linux'", "python_version >= '3.12' and"):
            with self.subTest(marker=marker):
                text = lock({"tools": [dep("idna", marker=marker)]}, [package("idna", "3.20", [PURE])])
                self.assertRefused(text, "idna", marker)

    def test_a_wheel_with_no_sha_256_or_no_size_is_refused_by_name(self):
        text = lock({"tools": [dep("idna")]}, [package("idna", "3.20", [PURE])])
        for old, new in (("sha256:" + sha(PURE), "md5:0"), (", size = %d" % len(PURE), "")):
            with self.subTest(old=old):
                self.assertIn(old, text)
                self.assertRefused(text.replace(old, new), "idna 3.20: the wheel %s has no SHA-256 and size" % PURE)


class OtherHosts(unittest.TestCase):
    def test_each_wheel_url_on_another_host_is_listed(self):
        other = "https://mirror.example.org/pypi/" + PURE
        plain = "http://files.pythonhosted.org/packages/" + OLD
        text = lock({"tools": [dep("idna")]},
                    [package("idna", "3.20", [PURE], host="https://mirror.example.org/pypi/"),
                     package("pyyaml", "6.0.3", [CP312], sdist=True),
                     package("pyyaml", "6.0.2", [OLD], host="http://files.pythonhosted.org/packages/")])
        self.assertEqual(wheels.other_hosts(text), [other, plain])


TOOLS_LOCK = lock({"tools": [dep("idna"), dep("pytest"), dep("pyyaml")]},
                  [package("idna", "3.20", [PURE]), package("pytest", "9.1.1", ["pytest-9.1.1-py3-none-any.whl"]),
                   package("pyyaml", "6.0.3", [CP312, ABI3], sdist=True)])
REQUIREMENTS = "# planted\nidna==3.20 \\\n    --hash=sha256:%s\nPyYAML==6.0.3 \\\n    --hash=sha256:%s \\\n" \
               "    --hash=sha256:%s\n" % (sha(PURE), sha(ABI3), sha(CP312))


class CheckMode(unittest.TestCase):
    """wheels.py run as its command in a planted tree that holds a copy of it, a lock beside it and of the files of
    PINS only tools/oft/requirements.txt, as a release's tree does: its check there takes --cut."""

    def setUp(self):
        self.root = tempfile.mkdtemp(prefix="wheels-check-")
        self.addCleanup(shutil.rmtree, self.root)
        self.pydir = os.path.join(self.root, "buck2", "python")
        os.makedirs(self.pydir)
        shutil.copy(os.path.join(PYDIR, "wheels.py"), self.pydir)
        self.write("buck2/python/uv.lock", TOOLS_LOCK)
        self.write("tools/oft/requirements.txt", REQUIREMENTS)
        self.assertEqual(self.run_wheels().returncode, 0)

    def write(self, rel, text):
        path = os.path.join(self.root, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)

    def read(self, rel):
        with open(os.path.join(self.root, rel), encoding="utf-8") as f:
            return f.read()

    def run_wheels(self, *args):
        return subprocess.run([sys.executable, "-I", "-B", os.path.join(self.pydir, "wheels.py"), *args],
                              capture_output=True, text=True, cwd=self.root)

    def check(self):
        return self.run_wheels("--check", "--cut")

    def test_check_fails_on_a_stale_file_naming_it_and_writes_nothing(self):
        stale = self.read("buck2/python/groups.bzl").replace(PURE, "idna-3.19-py3-none-any.whl")
        self.write("buck2/python/groups.bzl", stale)
        run = self.check()
        self.assertEqual((run.returncode, run.stdout), (1, "buck2/python/groups.bzl: differs\n"))
        self.assertEqual(self.read("buck2/python/groups.bzl"), stale)
        os.remove(os.path.join(self.pydir, "groups.bzl"))
        run = self.check()
        self.assertEqual((run.returncode, run.stdout), (1, "buck2/python/groups.bzl: missing\n"))

    def test_check_fails_on_a_version_that_differs_from_the_requirements_naming_it(self):
        self.write("tools/oft/requirements.txt", REQUIREMENTS.replace("PyYAML==6.0.3", "PyYAML==6.0.2"))
        run = self.check()
        self.assertEqual(run.returncode, 1)
        (line,) = run.stdout.splitlines()
        self.assertIn("pyyaml", line)
        self.assertIn("6.0.2", line)


if __name__ == "__main__":
    unittest.main()
