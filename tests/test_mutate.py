#!/usr/bin/env python3
"""tests/test_mutate.py: tests/mutate.py's own harness, with a stand-in dune.

    python3 tests/test_mutate.py        (from the repository root; tests/check.sh runs it, before tests/mutate.py)

The tests hold that mutate.py:

  - builds each copy's theories/ first and then its tests/, each build stopping at its first error
    (`dune build --root . --stop-on-first-error -j N <target>`), and builds no tests/ after theories/ failed;
  - names the files of the first error dune reports, from the build that failed;
  - takes its width as oft check does (tools/oft/check.py, _jobs: OFT_JOBS, else the cgroup's CPU quota, at most the
    CPUs it may run on), written out so that it runs with no PyYAML to import, and equal to _jobs wherever PyYAML is
    there to load oft.check; plans up to four copies at once that together run no more dune jobs than that width;
    and main() builds at that plan (as many copies at once, and that many jobs each);
  - with --part K/M, builds the unmutated copy and the mutations whose index in MUTATIONS is K modulo M, and no
    other, so that the parts of each M share the mutations out once each; closes with its share's count
    (`mutations caught: c of n kinds (part K/M)`); holds that a part with no mutation builds nothing and exits 0,
    that with no --part it builds every mutation and closes with the count of them all (`mutations caught: c of n
    kinds`), and that any other argument is a usage error (exit status 2).

The stand-in dune runs no build: it appends its arguments to a log and fails, printing a `File "./<path>"` line, only
for the target the test names.  So each test takes milliseconds and depends on no Rocq, no image and no clock.

The tests of the parts fail against a mutate.py that takes no argument and builds every mutation whatever it is
given; the one of the run with no --part passes there.
"""
import contextlib
import importlib.util
import io
import os
import shutil
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)

DUNE = r'''#!/usr/bin/env python3
import os, sys
with open(os.environ["MUTATE_STUB_LOG"], "a") as log:
    log.write(" ".join(sys.argv[1:]) + "\n")
fail = dict(x.split("=", 1) for x in os.environ.get("MUTATE_STUB_FAIL", "").split(",") if x)
if sys.argv[-1] in fail:
    print('File "./%s", line 1, characters 0-1:' % fail[sys.argv[-1]])
    print("Error: the stand-in dune fails here")
    sys.exit(1)
'''


def load():
    spec = importlib.util.spec_from_file_location("mutate_under_test", os.path.join(HERE, "mutate.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def stand_in(test):
    """A root for mutate.py (theories/, tests/, toolchain/ and dune-project), removed when test ends, and the stand-in
    dune: (root, the environment that puts the stand-in first on PATH, the stand-in's log)."""
    tmp = tempfile.mkdtemp(prefix="test-mutate-")
    test.addCleanup(shutil.rmtree, tmp, True)
    root = os.path.join(tmp, "root")
    for d in ("theories", "tests", "toolchain"):
        os.makedirs(os.path.join(root, d))
    with open(os.path.join(root, "dune-project"), "w") as f:
        f.write("(lang dune 3.0)\n")
    bin_dir = os.path.join(tmp, "bin")
    os.makedirs(bin_dir)
    with open(os.path.join(bin_dir, "dune"), "w") as f:
        f.write(DUNE)
    os.chmod(os.path.join(bin_dir, "dune"), 0o755)
    log = os.path.join(tmp, "dune.log")
    return root, {"PATH": bin_dir + os.pathsep + os.environ.get("PATH", ""), "MUTATE_STUB_LOG": log}, log


class Build(unittest.TestCase):
    def setUp(self):
        root, self.env, self.log = stand_in(self)
        self.mutate = load()
        self.mutate.ROOT = root

    def build(self, fail=""):
        saved = {k: os.environ.get(k) for k in list(self.env) + ["MUTATE_STUB_FAIL"]}
        os.environ.update(self.env, MUTATE_STUB_FAIL=fail)
        try:
            result = self.mutate.build("t", {"theories/Shapes.v": "(* mutated *)\n"}, 3)
        finally:
            for k, v in saved.items():
                if v is None:
                    os.environ.pop(k, None)
                else:
                    os.environ[k] = v
        with open(self.log) as f:
            return result, f.read().splitlines()

    def test_theories_then_tests_each_stopping_at_its_first_error(self):
        (ok, files, _out), calls = self.build()
        self.assertTrue(ok)
        self.assertEqual(files, [])
        self.assertEqual(calls, ["build --root . --stop-on-first-error -j 3 theories",
                                 "build --root . --stop-on-first-error -j 3 tests"])

    def test_no_tests_build_after_theories_failed(self):
        (ok, files, out), calls = self.build("theories=theories/Premises.v")
        self.assertFalse(ok)
        self.assertEqual(files, ["theories/Premises.v"])
        self.assertIn("the stand-in dune fails here", out)
        self.assertEqual(calls, ["build --root . --stop-on-first-error -j 3 theories"])

    def test_a_tests_failure_names_its_file(self):
        (ok, files, _out), calls = self.build("tests=tests/toy/Controls.v")
        self.assertFalse(ok)
        self.assertEqual(files, ["tests/toy/Controls.v"])
        self.assertEqual(len(calls), 2)


class Width(unittest.TestCase):
    def test_plan_never_runs_more_jobs_than_the_width(self):
        mutate = load()
        for cores in range(1, 97):
            parallel, jobs = mutate.plan(cores)
            with self.subTest(cores=cores):
                self.assertGreaterEqual(jobs, 1)
                self.assertEqual(parallel, min(4, cores))
                self.assertLessEqual(parallel * jobs, cores)

    def env(self, value):
        """Set OFT_JOBS to value (None: unset) for this test."""
        saved = os.environ.get("OFT_JOBS")
        self.addCleanup(lambda: os.environ.__setitem__("OFT_JOBS", saved) if saved is not None
                        else os.environ.pop("OFT_JOBS", None))
        if value is None:
            os.environ.pop("OFT_JOBS", None)
        else:
            os.environ["OFT_JOBS"] = value

    def test_width_follows_oft_jobs(self):
        mutate = load()
        self.env("1")
        self.assertEqual(mutate.width(), 1)

    def test_width_runs_with_no_yaml_to_import(self):
        # The checker image holds no PyYAML (only the controls job adds it, for oft check): run as its usage line
        # says, mutate.py must read its width without it.  A finder that refuses `yaml` stands for that image.
        code = ("import importlib.abc, importlib.util, sys\n"
                "class NoYaml(importlib.abc.MetaPathFinder):\n"
                "    def find_spec(self, name, path=None, target=None):\n"
                "        if name == 'yaml' or name.startswith('yaml.'):\n"
                "            raise ModuleNotFoundError(\"No module named 'yaml'\", name=name)\n"
                "sys.meta_path.insert(0, NoYaml())\n"
                "spec = importlib.util.spec_from_file_location('m', sys.argv[1])\n"
                "m = importlib.util.module_from_spec(spec)\n"
                "spec.loader.exec_module(m)\n"
                "print(m.width())\n")
        r = subprocess.run([sys.executable, "-I", "-c", code, os.path.join(HERE, "mutate.py")], cwd=REPO,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=60,
                           env=dict(os.environ, OFT_JOBS="2"))
        self.assertEqual(r.returncode, 0, r.stdout)
        self.assertEqual(r.stdout.strip(), str(min(2, len(os.sched_getaffinity(0)))), r.stdout)

    @unittest.skipUnless(importlib.util.find_spec("yaml"), "PyYAML is not importable here, so oft.check cannot load")
    def test_width_reads_as_oft_check_does(self):
        # width() and cpu_quota() are tools/oft/check.py's _jobs and _cpu_quota written out: the same answer for each
        # OFT_JOBS and each cgroup layout (v2 cpu.max, v1 quota and period, none, malformed).
        sys.path.insert(0, os.path.join(REPO, "tools"))
        self.addCleanup(sys.path.remove, os.path.join(REPO, "tools"))
        from oft import check
        mutate = load()
        layouts = {"none": {}, "v2-max": {"cpu.max": "max 100000\n"}, "v2-2": {"cpu.max": "200000 100000\n"},
                   "v2-1.5": {"cpu.max": "150000 100000\n"}, "v2-bad": {"cpu.max": "lots\n"},
                   "v1-3": {"cpu/cpu.cfs_quota_us": "300000\n", "cpu/cpu.cfs_period_us": "100000\n"},
                   "v1-none": {"cpu,cpuacct/cpu.cfs_quota_us": "-1\n", "cpu,cpuacct/cpu.cfs_period_us": "100000\n"}}
        tmp = tempfile.mkdtemp(prefix="test-mutate-cgroup-")
        self.addCleanup(shutil.rmtree, tmp, True)
        for name, files in layouts.items():
            root = os.path.join(tmp, name)
            os.makedirs(root)
            for rel, text in files.items():
                os.makedirs(os.path.dirname(os.path.join(root, rel)), exist_ok=True)
                with open(os.path.join(root, rel), "w") as f:
                    f.write(text)
            for value in (None, "1", "3", " 2 ", "0", "-1", "four", "100000"):
                self.env(value)
                with self.subTest(layout=name, OFT_JOBS=value), \
                        mock.patch.object(check, "CGROUP_ROOT", root), mock.patch.object(mutate, "CGROUP_ROOT", root):
                    self.assertEqual(mutate.cpu_quota(root), check._cpu_quota(root))
                    self.assertEqual(mutate.width(), check._jobs())

    def test_main_builds_at_the_width_it_takes(self):
        # main() must pass plan(width())'s answer on: as many copies at once as plan gives, and that many jobs each.
        # OFT_JOBS=1 makes the width 1 on any machine, where a count of the machine's CPUs would give more.
        mutate = load()
        mutate.ROOT = REPO   # main() reads theories/Shapes.v and ClassifierShapes.v
        seen = {"jobs": set(), "workers": []}

        def build(label, texts, jobs):
            seen["jobs"].add(jobs)
            return (True, [], "") if label == "base" else (False, ["theories/Premises.v"], "")

        real = mutate.concurrent.futures.ThreadPoolExecutor

        def pool(workers):
            seen["workers"].append(workers)
            return real(workers)

        saved = os.environ.get("OFT_JOBS")
        os.environ["OFT_JOBS"] = "1"
        try:
            with mock.patch.object(mutate, "build", build), \
                    mock.patch.object(mutate.concurrent.futures, "ThreadPoolExecutor", pool), \
                    contextlib.redirect_stdout(io.StringIO()) as out:
                rc = mutate.main()
        finally:
            if saved is None:
                os.environ.pop("OFT_JOBS")
            else:
                os.environ["OFT_JOBS"] = saved
        self.assertEqual(rc, 0, out.getvalue())
        self.assertEqual(seen["workers"], [1])
        self.assertEqual(seen["jobs"], {1})


class Parts(unittest.TestCase):
    def setUp(self):
        # mutate.py run as its usage line says, from a root that holds this repository's Shapes.v and
        # ClassifierShapes.v, with the stand-in dune: every copy builds, so each mutation is MISSED and names its kind
        self.root, self.env, self.log = stand_in(self)
        for path in ("theories/Shapes.v", "theories/ClassifierShapes.v"):
            shutil.copy2(os.path.join(REPO, path), os.path.join(self.root, path))
        self.kinds = [kind for _, kind, _, _ in load().MUTATIONS]

    def run_mutate(self, *args):
        env = dict(os.environ, OFT_JOBS="2", **self.env)
        env.pop("MUTATE_STUB_FAIL", None)
        r = subprocess.run([sys.executable, os.path.join(HERE, "mutate.py"), *args], cwd=self.root, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=300)
        calls = []
        if os.path.exists(self.log):
            with open(self.log) as f:
                calls = f.read().splitlines()
        return r.returncode, r.stdout.splitlines(), calls

    def missed(self, lines):
        return [l.split()[1] for l in lines if l.startswith("MISSED  ")]

    def test_the_parts_of_m_share_the_mutations_out_once_each(self):
        # For every M from 1 to one more than there are mutations: part K builds the base and the mutations whose index
        # is K modulo M, and the M parts together build each mutation once.
        mutate = load()
        mutate.ROOT = REPO   # main() reads theories/Shapes.v and ClassifierShapes.v
        self.assertEqual(len(set(self.kinds)), len(self.kinds), "a kind names its mutation")
        lock = threading.Lock()

        def build(label, texts, jobs):
            with lock:
                built.append(label)
            return (True, [], "") if label == "base" else (False, ["theories/Premises.v"], "")

        for m in range(1, len(self.kinds) + 2):
            every = []
            for k in range(m):
                built = []
                with mock.patch.object(mutate, "build", build), contextlib.redirect_stdout(io.StringIO()) as out:
                    rc = mutate.main(["--part", "%d/%d" % (k, m)])
                share = [kind for i, kind in enumerate(self.kinds) if i % m == k]
                with self.subTest(part="%d/%d" % (k, m)):
                    self.assertEqual(rc, 0, out.getvalue())
                    self.assertCountEqual(built, (["base"] if share else []) + share)
                every += [label for label in built if label != "base"]
            with self.subTest(M=m):
                self.assertCountEqual(every, self.kinds)

    def test_a_part_builds_only_its_share_and_counts_it(self):
        rc, lines, calls = self.run_mutate("--part", "1/3")
        share = self.kinds[1::3]
        self.assertEqual(rc, 1, lines)
        self.assertEqual(lines[0], "PASS    unmutated copy builds", lines)
        self.assertEqual(self.missed(lines), share, lines)
        self.assertEqual(lines[-1], "mutations caught: 0 of %d kinds (part 1/3)" % len(share), lines)
        # the unmutated copy and each of the share: theories/, then tests/
        self.assertEqual(len(calls), 2 * (1 + len(share)), calls)

    def test_no_part_builds_every_mutation_and_closes_with_the_count_of_them_all(self):
        rc, lines, calls = self.run_mutate()
        self.assertEqual(rc, 1, lines)
        self.assertEqual(self.missed(lines), self.kinds, lines)
        self.assertEqual(lines[-1], "mutations caught: 0 of %d kinds" % len(self.kinds), lines)
        self.assertEqual(len(calls), 2 * (1 + len(self.kinds)), calls)

    def test_a_part_with_no_mutation_builds_nothing(self):
        n = len(self.kinds)
        rc, lines, calls = self.run_mutate("--part", "%d/%d" % (n, n + 1))
        self.assertEqual(rc, 0, lines)
        self.assertEqual(lines, ["part %d/%d holds no mutation: there are %d kinds" % (n, n + 1, n)])
        self.assertEqual(calls, [])

    def test_any_other_argument_is_a_usage_error(self):
        # main(argv) is what the script gives its arguments (sys.exit(main(sys.argv[1:]))): argparse ends it with exit
        # status 2 before any build, here in this process, and once as the script, which then runs no dune
        mutate = load()
        mutate.ROOT = REPO   # where a main() that took the argument would read theories/ and go on to build
        built = []

        def build(label, texts, jobs):
            built.append(label)
            return True, [], ""

        for args in (["--part"], ["--part", ""], ["--part", "3/3"], ["--part", "4/3"], ["--part", "0/0"],
                     ["--part", "-1/3"], ["--part", "01/3"], ["--part", "1/03"], ["--part", "1/3x"], ["--part", "a/b"],
                     ["--part", "1"], ["--parts", "0/1"], ["--par", "0/1"], ["0/1"]):
            with self.subTest(args=args):
                with mock.patch.object(mutate, "build", build), contextlib.redirect_stdout(io.StringIO()), \
                        contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as stopped:
                    mutate.main(args)
                self.assertEqual(stopped.exception.code, 2)
                self.assertEqual(built, [])
        rc, lines, calls = self.run_mutate("--part", "3/3")
        self.assertEqual(rc, 2, lines)
        self.assertEqual(calls, [])


if __name__ == "__main__":
    unittest.main()
