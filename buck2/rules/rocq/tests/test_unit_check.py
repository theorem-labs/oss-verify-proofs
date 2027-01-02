"""The unit check's driver, unit_check.py: oft check's steps over a view of one part of one unit and the outputs that
Buck2 built for it, with the stand-ins of oft check's tests for dune, rocq, rocqchk and qemu
(oft.tests.test_fetch_check.Tools)."""
import ast
import contextlib
import functools
import hashlib
import io
import json
import os
import re
import resource
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import yaml

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(HERE))))
TOOLS = os.path.join(REPO, "tools")
sys.path.insert(0, TOOLS)
sys.path.insert(0, HERE)

from oft import check, facts, generate, layout, unitpaths  # noqa: E402
from oft.tests import helpers  # noqa: E402
from oft.tests import test_fetch_check as tfc  # noqa: E402
from oft.tests import test_scripted_split as split  # noqa: E402
from test_rule_inputs import RULES, Bzl  # noqa: E402
from test_rule_theory_srcs import matches  # noqa: E402
from test_unit_jobs import DRIVER, GIB, SERVICE, driver, planted_cgroups  # noqa: E402

ZLIB, JSON = "zlib/checksum_fuzzer", "json/fuzzer-parse_bjdata"
# What a compile's flags output holds before its own theory's load path: rocq_theory's -q, the flags that dune passes
# for a switch with no native compiler, and the image's Corelib.
COMPILE_FLAGS = ["-q", "-w", "-deprecated-native-compiler-option", "-w", "-native-compiler-disabled",
                 "-native-compiler", "ondemand", "-boot", "-R", "tree/home/opam/.opam/4.14/lib/coq/theories", "Corelib"]
PROOF_V = "proofs/zlib/checksum_fuzzer/plain_halts/Proof.v"
PROOF_LINE = "proofs/zlib/checksum_fuzzer/plain_halts: proves zlib/checksum_fuzzer/plain_halts; assumptions: 1 axioms, " \
             "all allowed"
MAY_FAIL_LINE = "proofs/zlib/checksum_fuzzer/plain_halts_may_fail: proves zlib/checksum_fuzzer/plain_halts_may_fail; " \
                "assumptions: 1 axioms, all allowed"
# check.proofs_apart's line of the two proofs of the library tree (tfc.PREPARED) at two at a time
APART = "zlib/checksum_fuzzer: 2 statement(s) with a proof, each in a process of its own, 2 at a time"
LAST_LINE = re.compile(r"oft check: \d+ step\(s\) passed, 0 failed; work files in /\S+")
# A path that starts at the root: a `/` at the start of a line or after a blank, a bracket, a quote, `=`, `:` or `,`.
ABSOLUTE = re.compile(r"(?:^|[\s(\[\"'=:,])/", re.M)
# The image's loader of a stand-in image: the launcher runs it as `LOADER --argv0 NAME PROGRAM ARGUMENT...`.
LOADER = '#!/bin/sh\nshift 2\nexec "$@"\n'
# The image's Python of a stand-in image: a line of PYTHONHOME, PYTHONSAFEPATH, PYTHONNOUSERSITE (`-` for each that is
# unset) and its arguments in $PYTHON_STARTS, where that is set; then this process's Python, without PYTHONHOME, as its
# library is not under the stand-in's folder.
PYTHON = ('#!/bin/sh\n[ -z "$PYTHON_STARTS" ] || printf "%%s %%s %%s %%s\\n" "$PYTHONHOME" "${PYTHONSAFEPATH:--}" '
          '"${PYTHONNOUSERSITE:--}" "$*" >> "$PYTHON_STARTS"\nunset PYTHONHOME\nexec %s "$@"\n')


@functools.cache
def built_launcher():
    """The launcher, built once with `cc -static` from launch.c, in a folder that tearDownModule removes."""
    path = os.path.join(tempfile.mkdtemp(), "launch")
    subprocess.run(["cc", "-static", "-O2", "-Wall", "-Werror", "-o", path,
                    os.path.join(os.path.dirname(HERE), "launch", "launch.c")], check=True)
    return path


def tearDownModule():
    if built_launcher.cache_info().currsize:
        shutil.rmtree(os.path.dirname(built_launcher()))


def digests(top, skip=()):
    """{path under top: SHA-256} of each file under top, each path of skip and what is under it left out."""
    out = {}
    for dp, dn, fn in os.walk(top):
        for f in fn:
            path = os.path.join(dp, f)
            rel = os.path.relpath(path, top)
            if any(rel == s or rel.startswith(s + "/") for s in skip):
                continue
            with open(path, "rb") as g:
                out[rel] = hashlib.sha256(g.read()).hexdigest()
    return out


def write_json(path, value):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        json.dump(value, f)


def add_line(path, line):
    with open(path, "a") as f:
        f.write(line)


def lay_checker_oft(dest):
    """dest, the folder of the root BUCK's target checker_oft, which the facts action and each unit check run: the
    files of the target's srcs, evaluated as Python over this tree's tools/oft, at their paths from tools/."""
    held = [os.path.relpath(os.path.join(dp, f), REPO) for dp, _dn, fn in os.walk(os.path.join(TOOLS, "oft"))
            for f in fn]

    def glob(include, exclude=()):
        return [f for f in held if any(matches(p, f) for p in include) and not any(matches(p, f) for p in exclude)]

    with open(os.path.join(REPO, "BUCK")) as f:
        folders = [{k.arg: k.value for k in n.keywords} for n in ast.walk(ast.parse(f.read()))
                   if isinstance(n, ast.Call) and getattr(n.func, "id", None) == "tools_folder"]
    (srcs,) = [given["srcs"] for given in folders if given["name"].value == "checker_oft"]
    bzl = Bzl()
    names = {"glob": glob, "LEFT_BY_RUNS": bzl.module(RULES[2])["LEFT_BY_RUNS"],
             "NOT_CHECKER_GLOBS": bzl.module(os.path.join(REPO, "buck2", "checker_files.bzl"))["NOT_CHECKER_GLOBS"]}
    for rel in eval(compile(ast.Expression(srcs), "BUCK", "eval"), names):
        dst = os.path.join(dest, os.path.relpath(rel, "tools"))
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copyfile(os.path.join(REPO, rel), dst)
    return dest


class Unit:
    """One part of one unit of the tree t, laid in top as check.bzl gives it to the driver: view/, the copies of
    unitpaths.view's paths but the binaries; facts/, what `oft check --facts-to` wrote over t; archive/, the binaries
    as an archive tree of `oft fetch`'s members, <h>/<file>, beside another harness's folder; out/, a stand-in of each
    `.vo` and of each flags output that Buck2 writes, one of each for each `.v` of the view and for each image module;
    and in maps (top/maps unless given) vo.json, flags.json and bin.json, each path from the map's own folder,
    declared.json, the toolchain's declared flags, which each flags output holds too, and programs.json, which names as
    a stub toolchain's stand-in compiler the rocq that PATH finds, the stand-in of the case, the launcher built here,
    and image/'s stand-ins of the image's loader (LOADER) and Python (PYTHON)."""

    def __init__(self, t, unit, part, top, maps=None, declared=()):
        self.unit, self.part, self.top = unit, part, top
        os.makedirs(os.path.join(top, "pydeps"))
        p, h = unit.split("/")
        self.view = os.path.join(top, "view")
        self.facts = os.path.join(top, "facts")
        rc, out = tfc.run(check.run, t.root, [unit], facts_to=self.facts)
        assert rc == 0, out
        siblings = os.path.join(top, "siblings")
        argv = ["--root", t.root, "--part", part, "--siblings-to", siblings, unit]
        if part == "build":
            argv[:0] = ["--dune-project-to", os.path.join(self.view, "dune-project")]
            os.makedirs(self.view)
        listed = io.StringIO()
        with contextlib.redirect_stdout(listed):
            assert unitpaths.main(argv) == 0
        bins = unitpaths.binaries(unit, part)
        for rel in listed.getvalue().split():
            if rel == bins:
                continue
            src = os.path.join(siblings, rel) if os.path.isfile(os.path.join(siblings, rel)) else t.path(rel)
            dst = os.path.join(self.view, rel)
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            (shutil.copytree if os.path.isdir(src) else shutil.copy2)(src, dst)
        self.archive = os.path.join(top, "archive")
        shutil.copytree(t.path(bins), os.path.join(self.archive, h))
        os.makedirs(os.path.join(self.archive, "another"))
        with open(os.path.join(self.archive, "another", "another.plain"), "wb") as f:
            f.write(b"another harness's build")
        sources = sorted(os.path.relpath(os.path.join(dp, f), self.view)
                         for dp, _dn, fn in os.walk(self.view) for f in fn if f.endswith(".v"))
        if part == "build":
            images = layout.statement_dir(p, h) + "/images"
            sources += ["%s/Image_%s.v" % (images, b) for b in sorted(t.yaml(layout.statement_dir(p, h)
                                                                              + "/harness.yaml")["builds"])]
        self.vo, self.flags = {}, {}
        for rel in sources if part == "build" else []:
            vo = os.path.join(top, "out", "vo", rel[:-2] + ".vo")
            os.makedirs(os.path.dirname(vo), exist_ok=True)
            with open(vo, "w") as f:
                f.write("the .vo of %s\n" % rel)
            self.vo[rel[:-2] + ".vo"] = vo
            flags = os.path.join(top, "out", "flags", rel + ".flags")
            write_json(flags, COMPILE_FLAGS + list(declared) + ["-R", "src/L", "L", "src/L/" + os.path.basename(rel)])
            self.flags[rel] = flags
        self.maps = maps or os.path.join(top, "maps")
        self.declared = list(declared)
        self.out = os.path.join(top, "check.out")
        image = os.path.join(top, "image")
        self.loader, self.python = os.path.join(image, "loader"), os.path.join(image, "usr", "bin", "python3")
        for path, text in ((self.loader, LOADER), (self.python, PYTHON % shlex.quote(sys.executable))):
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w") as f:
                f.write(text)
            os.chmod(path, 0o755)
        self.write_maps()

    def write_maps(self):
        """The maps as check.bzl's write_json writes them: each path as a list of one argument."""
        write_json(os.path.join(self.maps, "vo.json"),
                   {k: [os.path.relpath(v, self.maps)] for k, v in self.vo.items()})
        write_json(os.path.join(self.maps, "flags.json"),
                   {k: [os.path.relpath(v, self.maps)] for k, v in self.flags.items()})
        write_json(os.path.join(self.maps, "bin.json"), [[os.path.relpath(self.archive, self.maps)]])
        write_json(os.path.join(self.maps, "declared.json"), self.declared)

        def rel(path):
            return [os.path.relpath(path, self.maps)]
        write_json(os.path.join(self.maps, "programs.json"), {
            "compile": rel(shutil.which("rocq")), "env": {}, "launcher": rel(built_launcher()),
            "loader": rel(self.loader), "python": rel(self.python)})

    def set_flags(self, rel, flags):
        write_json(self.flags[rel], flags)

    def args(self, cwd=None, *extra, tools=TOOLS):
        """The driver's arguments, each path from cwd where cwd is given (the action's working folder), else whole."""
        def path(p):
            return os.path.relpath(p, cwd) if cwd else p
        declared = ["--declared-flags", path(os.path.join(self.maps, "declared.json")),
                    "--programs", path(os.path.join(self.maps, "programs.json"))] if self.part == "build" else []
        return ["--root", path(self.view), "--tools", tools, "--pydeps", path(os.path.join(self.top, "pydeps")),
                "--facts", path(self.facts), "--unit", self.unit, "--part", self.part] + declared + [
                "--vo-map", path(os.path.join(self.maps, "vo.json")),
                "--flags-map", path(os.path.join(self.maps, "flags.json")),
                "--bin-map", path(os.path.join(self.maps, "bin.json")), "--out", path(self.out)] + list(extra)

    def record(self):
        with open(self.out) as f:
            return f.read()

    def again(self):
        """The view as the next action gets it: without the _build/ folder and the binaries' link that a run made."""
        shutil.rmtree(os.path.join(self.view, "_build"), ignore_errors=True)
        bins = os.path.join(self.view, unitpaths.binaries(self.unit, self.part))
        if os.path.islink(bins):
            os.remove(bins)


def run_driver(args, cwd=None, tmp=None):
    """The driver as the action runs it, `python3 -P -B unit_check.py ARGS`, with this process's environment and
    TMPDIR=tmp where tmp is given."""
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    if tmp:
        env["TMPDIR"] = tmp
    return subprocess.run([sys.executable, "-P", "-B", DRIVER] + args, cwd=cwd, env=env, capture_output=True,
                          text=True)


def no_core_filter_test(case):
    """Set this process's /proc/self/coredump_filter to 0x33, which each process it starts inherits, so that a run that
    reads 00000000 shows the driver's own write; skip, saying why, where the value does not hold."""
    try:
        with open("/proc/self/coredump_filter", "w") as f:
            f.write("0x33")
        with open("/proc/self/coredump_filter") as f:
            got = f.read().strip()
    except OSError as e:
        case.skipTest("/proc/self/coredump_filter cannot be set here: %s" % e)
    if got != "00000033":
        case.skipTest("/proc/self/coredump_filter reads %s after a write of 0x33" % got)


class BuildCase(tfc.CheckCase):
    """The build part of zlib/checksum_fuzzer over a tree of oft check's tests (tfc.PREPARED) and the stand-in .vo
    files of the map."""

    def unit(self, **kw):
        return Unit(self.t, ZLIB, "build", os.path.join(self.d.name, "top"), **kw)

    @contextlib.contextmanager
    def ready(self, tree="proof", **tools):
        """A copy of the prepared tree, with the stand-in tools on PATH, in a folder of its own, so that a case's
        subtests do not meet each other's files."""
        outer = self.d
        self.d = tempfile.TemporaryDirectory()
        try:
            with self.prepared(tree) as t:
                self.t = t
                self.tl = self.tools(**tools)
                yield t
        finally:
            os.environ["PATH"] = self.old_path
            self.d.cleanup()
            self.d = outer


class Build(BuildCase, unittest.TestCase):
    """The build part of zlib/checksum_fuzzer, with its proof of plain_halts (and, where a case says so, its proof
    library), over the stand-in .vo files of the map."""

    def test_a_pass_exits_0_with_the_passing_last_line_and_writes_the_fixed_record(self):
        with self.ready():
            u = self.unit()
            r = run_driver(u.args())
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertRegex(r.stdout.splitlines()[-1], LAST_LINE)
            self.assertIn(PROOF_LINE + "\n", r.stdout)
            rec = u.record()
            self.assertTrue(rec.startswith("unit: zlib/checksum_fuzzer\npart: build\nstatus: 0\n"), rec)
            self.assertIn(PROOF_LINE + "\n", rec)
            self.assertRegex(rec, r"(?m)^oft check: \d+ step\(s\) passed, 0 failed$")
            self.assertNotIn("stack:", rec)
            self.assertNotIn("work files in", rec)
            self.assertIsNone(ABSOLUTE.search(rec), rec)
            self.assertNotRegex(self.tl.calls(), r"(?m)^dune ")

    def test_two_runs_from_other_folders_give_byte_equal_records(self):
        """Each run's view lies under buck-out/iso-x/ of its own working folder, with its own TMPDIR, and its maps in a
        folder outside that working folder, whose paths the driver reads from the map's own folder; a third runs from
        a working folder under buck-out/iso-x/ itself."""
        with self.ready():
            records = []
            for i, inside in ((1, False), (2, False), (3, True)):
                work = os.path.join(self.d.name, "w%d" % i)
                top = os.path.join(work, "buck-out", "iso-x")
                u = Unit(self.t, ZLIB, "build", top, maps=os.path.join(self.d.name, "maps%d" % i))
                cwd = os.path.join(top, "work") if inside else work
                os.makedirs(cwd, exist_ok=True)
                tmp = os.path.join(self.d.name, "tmp%d" % i)
                os.makedirs(tmp)
                args = u.args(cwd)
                maps = os.path.relpath(u.maps, cwd)
                args = [os.path.join(cwd, a) if a.startswith(maps) else a for a in args]
                r = run_driver(args, cwd=cwd, tmp=tmp)
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                self.assertIn(tmp, r.stdout.splitlines()[-1])
                records.append(u.record())
            self.assertEqual(records[1], records[0])
            self.assertEqual(records[2], records[0])
            for absent in ("iso-x", "buck-out/"):
                self.assertNotIn(absent, records[0])
            self.assertIsNone(ABSOLUTE.search(records[0]), records[0])

    def test_no_write_reaches_an_input_file(self):
        """A lib/dune that differs from its rendering, hard-linked as a worker links an input file, is unlinked and
        written new: the linked file keeps its bytes, and so does every other input file."""
        with self.ready("library"):
            u = self.unit()
            lib = os.path.join(u.view, "proofs/zlib/checksum_fuzzer/lib/dune")
            with open(lib, "a") as f:
                f.write("; not as these tools render it\n")
            linked = os.path.join(self.d.name, "linked-dune")
            os.link(lib, linked)
            with open(linked, "rb") as f:
                planted = f.read()
            before = digests(u.top, skip=("view/_build", "view/proofs/zlib/checksum_fuzzer/lib/dune"))
            r = run_driver(u.args())
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            with open(linked, "rb") as f:
                self.assertEqual(f.read(), planted)
            with open(lib) as f:
                self.assertEqual(f.read(), generate.proof_lib_dune(*facts.read_release_names(u.view), "zlib",
                                                                   "checksum_fuzzer", ()))
            self.assertEqual(digests(u.top, skip=("view/_build", "view/proofs/zlib/checksum_fuzzer/lib/dune",
                                                  "check.out")), before)

    def test_a_declared_flag_outside_proof_flags_passes(self):
        with self.ready():
            r = run_driver(self.unit(declared=["-write-interface"]).args())
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_each_refused_compile_and_each_failed_step_exits_1(self):
        lib_v = "proofs/zlib/checksum_fuzzer/lib/Base.v"
        cases = {
            "-type-in-type in a proof folder's flags": (
                "proof", {}, lambda u: u.set_flags(PROOF_V, COMPILE_FLAGS + ["-type-in-type", "src/L/Proof.v"]),
                "FAIL %s: Buck2 compiled it with -type-in-type" % PROOF_V),
            "-type-in-type in a library compile's flags": (
                "library", {}, lambda u: u.set_flags(lib_v, COMPILE_FLAGS + ["-type-in-type", "src/L/Base.v"]),
                "FAIL %s: Buck2 compiled it with -type-in-type" % lib_v),
            "an undeclared flag outside PROOF_FLAGS": (
                "proof", {}, lambda u: u.set_flags(PROOF_V, COMPILE_FLAGS + ["-write-interface", "src/L/Proof.v"]),
                "FAIL %s: Buck2 compiled it with -write-interface" % PROOF_V),
            **{"a declared %s" % f: ("proof", {"declared": [f]}, lambda u: None,
                                     "FAIL %s: Buck2 compiled it with %s" % (PROOF_V, f))
               for f in ("-type-in-type", "-impredicative-set", "-allow-rewrite-rules", "-indices-matter", "-noinit")},
            "a declared -skip-qed-typecheck": (
                "proof", {"declared": ["-skip-qed-typecheck"]}, lambda u: None,
                "FAIL %s: Buck2 compiled it with -skip-qed-typecheck" % PROOF_V),
            "a declared -set of Skip Qed Typecheck": (
                "proof", {"declared": ["-set", "Skip Qed Typecheck"]}, lambda u: None,
                "FAIL %s: Buck2 compiled it with -set Skip Qed Typecheck" % PROOF_V),
            "a declared -set of Skip Qed Typecheck with a value, its words apart as Rocq splits them": (
                "proof", {"declared": ["-set", " Skip  Qed Typecheck=yes"]}, lambda u: None,
                "FAIL %s: Buck2 compiled it with -set  Skip  Qed Typecheck=yes" % PROOF_V),
            "an undeclared -set of Skip Qed Typecheck": (
                "proof", {}, lambda u: u.set_flags(PROOF_V, COMPILE_FLAGS + ["-set", "Skip Qed Typecheck=on",
                                                                             "src/L/Proof.v"]),
                "FAIL %s: Buck2 compiled it with -set Skip Qed Typecheck=on" % PROOF_V),
            "a proof .vo with no flags output": (
                "proof", {}, lambda u: (u.flags.pop(PROOF_V), u.write_maps()),
                "FAIL %s: Buck2 gave no flags output of its compile" % PROOF_V),
            "a library's .vo with no flags output": (
                "library", {}, lambda u: (u.flags.pop(lib_v), u.write_maps()),
                "FAIL %s: Buck2 gave no flags output of its compile" % lib_v),
            "a .vo missing from the map": (
                "proof", {}, lambda u: (u.vo.pop("projects/zlib/checksum_fuzzer/Statements.vo"), u.write_maps()),
                "Buck2 built no projects/zlib/checksum_fuzzer/Statements.vo"),
        }
        for name, (tree, kw, change, said) in cases.items():
            with self.subTest(name), self.ready(tree):
                u = self.unit(**kw)
                change(u)
                r = run_driver(u.args())
                self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
                self.assertIn(said, r.stdout)
                self.assertFalse(os.path.exists(u.out), "a failure writes no --out")
        with self.subTest("a wrapper that assumes another axiom"), self.ready(extra_axiom="Foo.bar"):
            u = self.unit()
            r = run_driver(u.args())
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("axioms outside the allowlist: Foo.bar", r.stdout)
            self.assertFalse(os.path.exists(u.out))

    def test_a_unit_file_that_differs_from_its_facts_and_a_part_that_compiles_nothing_are_void(self):
        cases = {
            "a unit file that differs from its facts": (
                "proof", "proofs/zlib/checksum_fuzzer/plain_halts/proof.yaml",
                lambda path: add_line(path, "# another line\n"), "differs from the file the facts were written"),
            "a part that compiles nothing": (
                "ready", "projects/zlib/checksum_fuzzer/Statements.v", os.remove, "COMPILED 0 file(s)"),
        }
        for name, (tree, rel, change, said) in cases.items():
            with self.subTest(name), self.ready(tree):
                u = self.unit()
                change(os.path.join(u.view, rel))
                r = run_driver(u.args())
                self.assertEqual(r.returncode, 7, r.stdout + r.stderr)
                self.assertRegex(r.stdout, r"(?m)^VOID: .*%s" % re.escape(said))
                self.assertFalse(os.path.exists(u.out))

    def test_rocqchk_runs_the_stand_in_rocqchk(self):
        with self.ready():
            u = self.unit()
            r = run_driver(u.args(None, "--rocqchk"))
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertRegex(self.tl.calls(), r"(?m)^rocqchk ")
            self.assertIn("rocqchk over the wrappers of 1 proof(s)", u.record())

    def test_the_binaries_come_from_the_archive_tree_by_their_harness_folder(self):
        with self.ready():
            u = self.unit()
            r = run_driver(u.args())
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            bins = os.path.join(u.view, "projects/zlib/bin")
            self.assertEqual(os.listdir(bins), ["checksum_fuzzer"])
            self.assertEqual(sorted(os.listdir(os.path.join(bins, "checksum_fuzzer"))),
                             sorted(os.listdir(os.path.join(u.archive, "checksum_fuzzer"))))
            shutil.rmtree(os.path.join(u.archive, "checksum_fuzzer"))
            u.again()
            r = run_driver(u.args())
            self.assertEqual(r.returncode, 7, r.stdout + r.stderr)
            self.assertIn("FAIL zlib/checksum_fuzzer: the binaries are missing or do not match", r.stdout)

    def test_compilation_is_restored_after_a_run_that_raises(self):
        with self.ready():
            u = self.unit()
            drv = driver()
            original = check.Compilation
            with mock.patch.object(check, "run", side_effect=RuntimeError("a planted fault")), \
                    contextlib.redirect_stdout(io.StringIO()):
                with self.assertRaisesRegex(RuntimeError, "a planted fault"):
                    drv.main(u.args())
            self.assertIs(check.Compilation, original)

    def test_a_step_that_run_adds_shows_in_the_output_and_the_record(self):
        with self.ready():
            u = self.unit()
            real = check.run

            def run(*a, **kw):
                print("a step that main adds: passed", file=kw["out"])
                return real(*a, **kw)

            said = io.StringIO()
            with mock.patch.object(check, "run", run), contextlib.redirect_stdout(said):
                self.assertEqual(driver().main(u.args()), 0, said.getvalue())
            self.assertIn("a step that main adds: passed\n", said.getvalue())
            self.assertIn("a step that main adds: passed\n", u.record())

    def test_the_facts_and_the_check_run_with_the_files_of_checker_oft_and_fail_without_a_template_of_them(self):
        """The facts of a tree with a scripted driver's split statements, by the facts action's program, and the build
        part of a unit in the per-project layout whose proofs use a library and common/, by the driver, each with the
        folder that Buck2 gives it. Without any one template of that folder, one of the two fails, names it and writes
        nothing."""
        with self.ready("ported") as t:
            t.write("common/Tiny.v", "Definition tiny := 0.\n")
            t.write(self.NEW_LIB + "/UsesCommon.v", "From %s Require Import Tiny.\n" % self.COMMON_MOD)
            t.write(layout.common_marker("zlib", "checksum_fuzzer", layout.NEW), "")
            helpers.edit(t, split.DSL, split.with_split)
            helpers.recount(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            u = self.unit()
            tools, out = os.path.join(self.d.name, "checker_oft"), os.path.join(self.d.name, "facts")
            lay_checker_oft(tools)

            def runs():
                """[(status, output, whether it wrote its output)] of the facts action's program and of the driver."""
                u.again()
                shutil.rmtree(out, ignore_errors=True)
                if os.path.exists(u.out):
                    os.remove(u.out)
                r = subprocess.run([sys.executable, "-B", os.path.join(os.path.dirname(HERE), "unit_facts.py"),
                                    "--root", t.root, "--facts-to", out, ZLIB],
                                   env=dict(os.environ, PYTHONPATH=tools, PYTHONSAFEPATH="1"), capture_output=True,
                                   text=True)
                d = run_driver(u.args(tools=tools))
                return [(r.returncode, r.stdout + r.stderr, os.path.exists(check.facts_file(out, ZLIB))),
                        (d.returncode, d.stdout + d.stderr, os.path.exists(u.out))]

            for status, said, wrote in runs():
                self.assertEqual((status, wrote), (0, True), said)
            with open(check.facts_file(out, ZLIB), "rb") as f, open(check.facts_file(u.facts, ZLIB), "rb") as g:
                self.assertEqual(f.read(), g.read())
            # A sign that only the program's own writer writes as an escape.
            helpers.edit(t, "projects/%s/harness.yaml" % ZLIB,
                         lambda harness: harness.update(summary="\U0001F600 " + harness["summary"]))
            (status, said, wrote), _ = runs()
            self.assertEqual((status, wrote), (0, True), said)
            with open(check.facts_file(out, ZLIB), encoding="utf-8") as f:
                self.assertIn("\\U0001F600", f.read())
            templates = os.path.join(tools, "oft", "templates")
            for name in sorted(os.listdir(templates)):
                with self.subTest(without=name):
                    os.rename(os.path.join(templates, name), os.path.join(self.d.name, name))
                    failed = [(said, wrote) for status, said, wrote in runs() if status]
                    os.rename(os.path.join(self.d.name, name), os.path.join(templates, name))
                    self.assertTrue(failed, "neither needs it")
                    for said, wrote in failed:
                        self.assertIn(name, said)
                        self.assertFalse(wrote, said)


class Through(io.StringIO):
    """What is written, kept, and written through to the file at path at once, where another process may read it."""

    def __init__(self, path):
        super().__init__()
        self.path = path

    def write(self, s):
        with open(self.path, "a") as f:
            f.write(s)
        return super().write(s)


class ProofsAtOnce(BuildCase, unittest.TestCase):
    """The build part of zlib/checksum_fuzzer with its proof library and its proofs of plain_halts and
    plain_halts_may_fail, the driver run in this process over planted cgroups of the service's form (SERVICE) whose
    folder allows 2 CPUs, with --proof-gib 1 where a case gives it."""

    def run_at(self, u, gib, *extra, through=None):
        """(status, stdout, record or None) of the driver over u, with extra, in a cgroup whose memory.max is gib GiB,
        after the view is laid again and the last record removed; its stdout is written through to the file through
        as it prints it, where through is given."""
        u.again()
        if os.path.exists(u.out):
            os.remove(u.out)
        drv = driver()
        drv.MOUNTINFO, drv.PROC_CGROUP = planted_cgroups(tempfile.mkdtemp(dir=self.d.name), *SERVICE, {
            "dev/cgroup/cpu.max": "200000 100000\n", "dev/cgroup/memory.max": "%d\n" % (gib * GIB)})
        said = Through(through) if through else io.StringIO()
        with contextlib.redirect_stdout(said), contextlib.redirect_stderr(io.StringIO()), \
                mock.patch.object(os, "sched_getaffinity", return_value={0, 1}):
            status = drv.main(u.args(None, *extra))
        return status, said.getvalue(), u.record() if os.path.exists(u.out) else None

    def test_the_record_the_verdict_and_the_flag_guards_reading_are_the_same_bytes_at_any_count(self):
        """Each case runs with no G in a cgroup that holds two proofs, and with G in one that holds one and in one that
        holds two. Two at a time, plain_halts's wrapper starts its compile only once the driver has printed
        plain_halts_may_fail's claim, so that their processes end out of statement order, and their claims come in the
        order in which they end."""
        two = "G, two at a time"
        runs = {"no G": (2, ()), "G, one at a time": (1, ("--proof-gib", "1")), two: (2, ("--proof-gib", "1"))}
        with self.subTest("a pass"), self.ready("library"):
            u = self.unit()
            got = {name: self.run_at(u, gib, *extra) for name, (gib, extra) in runs.items() if name != two}
            said = os.path.join(self.d.name, "said")
            with open(os.path.join(self.tl.bin, "rocq")) as f:
                body = f.read().split("\n", 1)[1]
            self.tl.put("rocq", 'case "$*" in *" Wrap.plain_halts "*) n=0\n'
                                '  until grep -qxF "%s" "%s" || [ $n -ge 600 ]; do n=$((n + 1)); sleep 0.1; done ;;\n'
                                'esac\n' % (MAY_FAIL_LINE, said) + body)
            gib, extra = runs[two]
            got[two] = self.run_at(u, gib, *extra, through=said)
            lines = got[two][1].splitlines()
            self.assertIn(APART, lines)
            self.assertLess(lines.index(MAY_FAIL_LINE), lines.index(PROOF_LINE), "the processes ended in order")
            for name in ("no G", "G, one at a time"):
                self.assertNotIn("each in a process of its own", got[name][1])
            self.assertEqual([status for status, _said, _record in got.values()], [0, 0, 0], got)
            records = [record for _status, _said, record in got.values()]
            self.assertEqual(records[1], records[0])
            self.assertEqual(records[2], records[0])
            self.assertLess(records[0].index(PROOF_LINE), records[0].index(MAY_FAIL_LINE))
        with self.subTest("a refusal of the flag guard"), self.ready("proof"):
            u = self.unit()
            u.set_flags(PROOF_V, COMPILE_FLAGS + ["-type-in-type", "src/L/Proof.v"])
            got = [self.run_at(u, gib, *extra) for gib, extra in runs.values()]
            self.assertEqual(got, [(1, "FAIL %s: Buck2 compiled it with -type-in-type\n" % PROOF_V, None)] * 3)

    def test_the_proofs_start_in_the_order_of_their_names_and_the_record_keeps_the_statement_order(self):
        """plain_halts_may_fail stands before plain_halts in harness.yaml, and so in the facts."""
        with self.ready("library") as t:
            helpers.edit(t, layout.statement_dir(*ZLIB.split("/")) + "/harness.yaml", lambda y: y.update(
                statements=dict(reversed(y["statements"].items()))))
            u = self.unit()
            started, popen, apart = [], subprocess.Popen, check.proofs_apart

            def start(cmd, *args, **kwargs):
                if "--statements" in cmd:
                    started.append(cmd[cmd.index("--statements") + 1])
                return popen(cmd, *args, **kwargs)
            alone = self.run_at(u, 1, "--proof-gib", "1")
            with mock.patch.object(subprocess, "Popen", start):
                two = self.run_at(u, 2, "--proof-gib", "1")
            self.assertEqual((alone[0], two[0]), (0, 0), (alone, two))
            self.assertEqual(started, ["plain_halts", "plain_halts_may_fail"])
            self.assertLess(two[2].index(MAY_FAIL_LINE), two[2].index(PROOF_LINE))
            self.assertEqual(two[2], alone[2])
            self.assertIs(check.proofs_apart, apart)

    def test_each_statement_process_takes_the_library_whose_sources_are_linked_beside_it(self):
        """Two at a time, each statement's process takes the library that the run's _build holds (--lib), which
        check.given_lib gives it only where the .v files there are the view's: each is linked there, in either
        layout, and both proofs pass."""
        for tree, lib in (("library", "proofs/zlib/checksum_fuzzer/lib"), ("ported", tfc.CheckCase.NEW_LIB)):
            with self.subTest(tree), self.ready(tree):
                u = self.unit()
                status, said, _record = self.run_at(u, 2, "--proof-gib", "1")
                self.assertEqual(status, 0, said)
                self.assertIn(APART, said.splitlines())
                for rel in ("Base.v", "Sub/Deep.v"):
                    with open(os.path.join(u.view, lib, rel), "rb") as f, \
                            open(os.path.join(u.view, "_build", "default", lib, rel), "rb") as g:
                        self.assertEqual(g.read(), f.read())

    def test_each_statement_process_imports_the_pydeps_and_nothing_of_its_working_folder(self):
        """oft.check's yaml is in the pydeps alone, as in an image whose Python lacks it: a yaml that refuses to load
        stands on the inherited PYTHONPATH and in the working folder. Two at a time, each statement's process
        passes."""
        with self.ready("library"):
            u = self.unit()
            os.symlink(os.path.dirname(yaml.__file__), os.path.join(u.top, "pydeps", "yaml"))
            planted = {}
            for name in ("inherited", "working"):
                planted[name] = os.path.join(self.d.name, name)
                os.makedirs(planted[name])
                with open(os.path.join(planted[name], "yaml.py"), "w") as f:
                    f.write("raise ImportError('the yaml of the %s folder')\n" % name)
            cwd = os.getcwd()
            os.chdir(planted["working"])
            try:
                with mock.patch.dict(os.environ, PYTHONPATH=planted["inherited"]):
                    status, said, record = self.run_at(u, 2, "--proof-gib", "1")
            finally:
                os.chdir(cwd)
            self.assertEqual(status, 0, said)
            self.assertIn(APART, said.splitlines())
            for line in (PROOF_LINE, MAY_FAIL_LINE):
                self.assertIn(line + "\n", record)

    def test_each_statement_process_starts_through_the_laid_python3(self):
        """On the service the image's Python starts only through the launcher and the image's loader, as bin/python3
        starts it: two at a time, each statement's process starts through bin/python3, with the stand-in Python's
        prefix as PYTHONHOME and with PYTHONSAFEPATH and PYTHONNOUSERSITE set, and the driver gives sys.executable and
        the environment back after the run."""
        with self.ready("library"):
            u = self.unit()
            starts, executable = os.path.join(self.d.name, "python-starts"), sys.executable
            with mock.patch.dict(os.environ, PYTHON_STARTS=starts):
                for name in ("PYTHONSAFEPATH", "PYTHONNOUSERSITE"):
                    os.environ.pop(name, None)
                status, said, _record = self.run_at(u, 2, "--proof-gib", "1")
                left = sorted({"PYTHONSAFEPATH", "PYTHONNOUSERSITE"} & set(os.environ))
            self.assertEqual(status, 0, said)
            self.assertEqual((sys.executable, left), (executable, []))
            with open(starts) as f:
                processes = [line for line in f.read().splitlines() if " -m oft.check " in line]
            self.assertEqual(len(processes), 2, processes)
            for line in processes:
                home, safe_path, no_user_site, argv = line.split(" ", 3)
                self.assertEqual(os.path.realpath(home), os.path.realpath(os.path.join(u.top, "image", "usr")))
                self.assertEqual((safe_path, no_user_site), ("1", "1"), line)
                self.assertTrue(argv.startswith("-m oft.check "), line)


class Lemmas(tfc.CheckCase, unittest.TestCase):
    """The build part with --lemmas, over the toy whole program with its statements, its proof library and the list
    of its top lemmas (helpers.program_tree, full)."""

    def test_the_lemmas_part_reads_the_vo_files_of_its_map(self):
        with helpers.tree() as t:
            helpers.program_tree(t, "full")
            t.write("toolchain/allowed-axioms.txt", "Corelib.Init.Something.prim\n")
            tfc.lemma_tools(self.d.name)
            u = Unit(t, helpers.PROGRAM_UNIT, "build", os.path.join(self.d.name, "top"))
            lib = helpers.program_lib(t)
            r = run_driver(u.args(None, "--lemmas"))
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("%s/top-lemmas.txt: %s: assumptions: closed under the global context\n"
                          % (lib, helpers.PROGRAM_LEMMA), r.stdout)
            built = os.path.join(u.view, "_build", "default")
            self.assertEqual(sorted(os.path.relpath(os.path.join(dp, f), built) for dp, _dn, fn in os.walk(built)
                                    for f in fn if f.endswith(".vo")), sorted(u.vo))
            closed = os.path.join(u.view, lib, "Closed.v")
            with open(closed) as f:
                text = f.read()
            with open(closed, "w") as f:
                f.write(text.replace("Qed.", "Admitted."))
            u.again()
            r = run_driver(u.args(None, "--lemmas"))
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("FAIL lemmas: ", r.stdout)
            with open(closed, "w") as f:
                f.write(text)
            u.vo.pop(lib + "/Closed.vo")
            u.write_maps()
            u.again()
            r = run_driver(u.args(None, "--lemmas"))
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("Buck2 built no %s/Closed.vo" % lib, r.stdout)

    def test_a_g_beside_lemmas_is_a_usage_error(self):
        """check.run checks the lemmas after the proofs one at a time and before them at more, so that with --lemmas
        the record would differ with the count that proof_jobs reads: --proof-gib does not go with --lemmas."""
        r = run_driver(["--root", "v", "--tools", TOOLS, "--pydeps", "p", "--facts", "f", "--unit", ZLIB, "--part",
                        "build", "--programs", "x", "--lemmas", "--proof-gib", "12", "--vo-map", "m", "--flags-map",
                        "m", "--bin-map", "m", "--out", "o"])
        self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
        self.assertIn("--lemmas and --proof-gib do not go together", r.stderr)


class Runs(unittest.TestCase):
    """The counterexamples part of json/fuzzer-parse_bjdata and the findings part of zlib/checksum_fuzzer, each
    under a stand-in qemu that logs the core-dump filter it was started with."""

    def setUp(self):
        self.d = tempfile.TemporaryDirectory()
        self.addCleanup(self.d.cleanup)
        self.tl = tfc.Tools(self.d.name)
        self.filters = os.path.join(self.d.name, "filters.log")
        path = os.environ["PATH"]
        self.addCleanup(os.environ.__setitem__, "PATH", path)
        os.environ["PATH"] = self.tl.bin + os.pathsep + path

    def qemu(self, body):
        self.tl.put("qemu-riscv64", 'cat /proc/self/coredump_filter >> "%s"\n%s' % (self.filters, body))

    def filters_read(self):
        with open(self.filters) as f:
            return set(f.read().split())

    def no_core_dumps(self, u, said):
        """The driver's run passes, with said in its output, and each qemu it started read 00000000; with the
        driver's write planted out, each read the 0x33 that this process set."""
        no_core_filter_test(self)
        r = run_driver(u.args())
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn(said, r.stdout)
        self.assertEqual(self.filters_read(), {"00000000"})
        os.remove(self.filters)
        u.again()
        no_core_filter_test(self)
        drv = driver()
        with mock.patch.object(drv, "no_core_dumps", lambda: None), contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(drv.main(u.args()), 0)
        self.assertEqual(self.filters_read(), {"00000033"})

    def test_counterexamples_run_with_no_core_dump_and_a_changed_control_fails(self):
        self.qemu('if [ "$(wc -c < "$2")" -gt 8 ]; then kill -ABRT $$; fi\nexit 0\n')
        with helpers.tree() as t:
            assets = os.path.join(self.d.name, "assets")
            os.makedirs(assets)
            tfc.fetched(t, assets)
            tfc.json_binary(t)
            u = Unit(t, JSON, "counterexamples", os.path.join(self.d.name, "top"))
            self.no_core_dumps(u, ": reproduces (exit 134 SIGABRT); control exits 0\n")
            self.assertTrue(u.record().startswith("unit: %s\npart: counterexamples\nstatus: 0\n" % JSON))
            os.remove(u.out)
            u.again()
            (control,) = [os.path.join(dp, "control.bin") for dp, _dn, fn in os.walk(u.view) if "control.bin" in fn]
            with open(control, "wb") as f:
                f.write(b"thirteen byte")
            r = run_driver(u.args())
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("the control input exited 134, expected 0", r.stdout)
            self.assertFalse(os.path.exists(u.out))

    @unittest.skipUnless(tfc.HAVE_ZSTD, "zstd is not installed")
    def test_findings_run_with_no_core_dump(self):
        self.qemu(tfc.QEMU_BY_BUILD)
        with helpers.tree() as t:
            assets = os.path.join(self.d.name, "assets")
            os.makedirs(assets)
            helpers.add_findings(t)
            tfc.unpatched_release(t, assets)
            rc, out = tfc.run(tfc.fetch.fetch, t.root, ["zlib"], source=assets, findings=True)
            self.assertEqual(rc, 0, out)
            u = Unit(t, ZLIB, "findings", os.path.join(self.d.name, "top"))
            self.no_core_dumps(u, "%s: 6 runs match the record" % helpers.FINDING)


# A program of the stand-in image: it records in $RECORDS/<its name>.json its arguments, its working folder, what the
# launchers set and its stack's soft limit; as rocq, it then starts its worker from ROCQLIB's ../rocq-runtime, as Rocq
# does, through the file system.
IMAGE_PROGRAM = """\
import json, os, resource, subprocess, sys
name = os.path.basename(sys.argv[0])
env = {k: os.environ.get(k) for k in ("LD_LIBRARY_PATH", "ROCQLIB", "ROCQRUNTIMELIB", "OCAMLPATH", "OCAMLFIND_CONF")}
prelude = os.path.isfile(os.path.join(os.environ["ROCQLIB"], "theories", "Init", "Prelude.vo"))
with open(os.path.join(os.environ["RECORDS"], name + ".json"), "w") as f:
    json.dump({"argv": sys.argv[1:], "cwd": os.getcwd(), "env": env, "prelude": prelude,
               "stack": resource.getrlimit(resource.RLIMIT_STACK)}, f)
if name == "rocq":
    sys.exit(subprocess.run([os.path.join(os.environ["ROCQLIB"], "..", "rocq-runtime", "rocqworker"), "-worker"]).returncode)
"""
STACK = 16 << 20
# The image's Python of the stand-in image: it records in $RECORDS/python3.json its arguments, its working folder and
# what its launcher sets.
IMAGE_PYTHON = ("#!/bin/sh\nprintf '"
                '{"argv": ["%s"], "cwd": "%s", "env": {"LD_LIBRARY_PATH": "%s", "OCAMLFIND_CONF": "%s", '
                '"OCAMLPATH": "%s", "PYTHONHOME": "%s"}}'
                "' \"$*\" \"$(pwd)\" \"$LD_LIBRARY_PATH\" \"$OCAMLFIND_CONF\" \"$OCAMLPATH\" \"$PYTHONHOME\""
                ' > "$RECORDS/python3.json"\n')


class Programs(unittest.TestCase):
    """lay_programs over a stand-in image tree and the launcher, built here with `cc -static` from launch.c, laid as
    Buck2 lays them under buck-out/<isolation dir>/, with programs.json as check.bzl's _programs writes it, each path
    from its own folder."""

    @classmethod
    def setUpClass(cls):
        cls.launcher = built_launcher()

    def setUp(self):
        self.d = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.d)

    def lay_buck_out(self, iso):
        """The tree and the launcher under d/buck-out/iso/, and programs.json: (its path, the tree)."""
        art = os.path.join(self.d, "buck-out", iso, "art")
        tree = os.path.join(art, "toolchains", "rocq", "__checker-tree__", "tree")
        for rel in ("usr/lib", "usr/local/lib", "lib/rocq-runtime/plugins/ltac", "lib/coq/user-contrib/Stdlib"):
            os.makedirs(os.path.join(tree, rel))
        for rel, text, mode in (("loader", LOADER, 0o755), ("usr/bin/python3", IMAGE_PYTHON, 0o755),
                                ("lib/coq/theories/Init/Prelude.vo", "", 0o644), ("lib/findlib.conf", "", 0o644),
                                ("lib/rocq-runtime/plugins/ltac/META", "", 0o644)) + tuple(
                (p, "#!%s\n%s" % (sys.executable, IMAGE_PROGRAM), 0o755)
                for p in ("bin/rocq", "bin/rocqchk", "lib/rocq-runtime/rocqworker")):
            os.makedirs(os.path.dirname(os.path.join(tree, rel)), exist_ok=True)
            with open(os.path.join(tree, rel), "w") as f:
                f.write(text)
            os.chmod(os.path.join(tree, rel), mode)
        launcher = os.path.join(art, "root", "buck2", "rules", "rocq", "__launch__", "launch")
        os.makedirs(os.path.dirname(launcher))
        shutil.copy(self.launcher, launcher)
        programs = os.path.join(art, "root", "projects", "p", "__h-build__", "programs.json")

        def path(p):
            return [os.path.relpath(p, os.path.dirname(programs))]
        libraries = [path(os.path.join(tree, "usr/lib")), path(os.path.join(tree, "usr/local/lib"))]
        write_json(programs, {
            "coqlib": path(os.path.join(tree, "lib/coq")),
            "env": {"LD_LIBRARY_PATH": libraries, "OCAMLFIND_CONF": [path(os.path.join(tree, "lib/findlib.conf"))],
                    "OCAMLPATH": [path(os.path.join(tree, "lib"))]},
            "findlib": path(os.path.join(tree, "lib")), "findlib_conf": path(os.path.join(tree, "lib/findlib.conf")),
            "launcher": path(launcher), "libraries": libraries, "loader": path(os.path.join(tree, "loader")),
            "python": path(os.path.join(tree, "usr/bin/python3")), "rocq": path(os.path.join(tree, "bin/rocq")),
            "rocqchk": path(os.path.join(tree, "bin/rocqchk")),
            "rocqworker": path(os.path.join(tree, "lib/rocq-runtime/rocqworker")), "stack": STACK})
        return programs, tree

    def records(self, bin_dir, *argvs):
        """Run each argv by its name from PATH, bin_dir alone, in a working folder of its own: {name: its record}."""
        records, work = os.path.join(self.d, "records"), os.path.join(self.d, "work")
        for d in (records, work):
            shutil.rmtree(d, ignore_errors=True)
            os.makedirs(d)
        for argv in argvs:
            r = subprocess.run(argv, cwd=work, env=dict(os.environ, PATH=bin_dir, RECORDS=records), capture_output=True,
                               text=True)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        out = {}
        for name in os.listdir(records):
            with open(os.path.join(records, name)) as f:
                out[name.removesuffix(".json")] = json.load(f)
        self.assertEqual({r["cwd"] for r in out.values()}, {work})
        return out

    def test_rocq_its_worker_and_rocqchk_run_the_images_programs_from_a_folder_of_their_own(self):
        texts = []
        for iso in ("iso-a", "iso-b"):
            with self.subTest(iso=iso):
                programs, tree = self.lay_buck_out(iso)
                with open(programs) as f:
                    texts.append(f.read())
                laid = os.path.join(self.d, "laid-" + iso)
                os.makedirs(laid)
                bin_dir = driver().lay_programs(programs, laid)
                self.assertEqual(sorted(os.listdir(bin_dir)),
                                 ["python3", "python3.launch", "rocq", "rocq.launch", "rocqchk", "rocqchk.launch"])
                got = self.records(bin_dir, ["rocq", "compile", "A.v"], ["rocqchk", "-o", "A.vo"])
                self.assertEqual(sorted(got), ["rocq", "rocqchk", "rocqworker"])
                self.assertEqual([got[n]["argv"] for n in ("rocq", "rocqworker", "rocqchk")],
                                 [["compile", "A.v"], ["-worker"], ["-o", "A.vo"]])
                shim = os.path.join(laid, "shim")

                def real(name, key):
                    return [os.path.realpath(p) for p in got[name]["env"][key].split(":")]
                self.assertEqual(got["rocq"]["env"]["ROCQLIB"], os.path.join(shim, "coq"))
                self.assertEqual(got["rocq"]["env"]["OCAMLPATH"], shim)
                self.assertEqual(real("rocq", "OCAMLFIND_CONF"), [os.path.join(tree, "lib/findlib.conf")])
                self.assertEqual(real("rocqworker", "ROCQLIB"), [os.path.join(tree, "lib/coq")])
                self.assertEqual(real("rocqworker", "ROCQRUNTIMELIB"), [os.path.join(tree, "lib/rocq-runtime")])
                self.assertEqual(real("rocqworker", "OCAMLPATH"), [os.path.join(tree, "lib")])
                self.assertEqual(real("rocqchk", "ROCQLIB"), [os.path.join(tree, "lib/coq")])
                for name in ("rocq", "rocqworker", "rocqchk"):
                    self.assertEqual(real(name, "LD_LIBRARY_PATH"),
                                     [os.path.join(tree, "usr/lib"), os.path.join(tree, "usr/local/lib")])
                    self.assertTrue(got[name]["prelude"], name)
                for name in ("rocq", "rocqchk"):
                    soft, hard = got[name]["stack"]
                    self.assertEqual(soft, STACK if hard == resource.RLIM_INFINITY else min(STACK, hard))
                self.assertTrue(os.path.isdir(os.path.join(shim, "coq")) and not os.path.islink(os.path.join(shim, "coq")))
        self.assertEqual(texts[1], texts[0])

    def test_python3_runs_the_images_python_with_its_environment_and_its_prefix_as_its_home(self):
        """bin/python3 runs the image's Python with the image's environment, as image_command gives it, and with
        PYTHONHOME the folder above the Python's bin/: the launcher hands the Python its copy's path as its argv[0]."""
        programs, tree = self.lay_buck_out("iso-a")
        got = self.records(driver().lay_programs(programs, os.path.join(self.d, "laid")), ["python3", "-c", "pass"])
        self.assertEqual(sorted(got), ["python3"])
        self.assertEqual(got["python3"]["argv"], ["-c pass"])
        self.assertEqual({k: [os.path.realpath(p) for p in v.split(":")] for k, v in got["python3"]["env"].items()}, {
            "LD_LIBRARY_PATH": [os.path.join(tree, "usr/lib"), os.path.join(tree, "usr/local/lib")],
            "OCAMLFIND_CONF": [os.path.join(tree, "lib/findlib.conf")], "OCAMLPATH": [os.path.join(tree, "lib")],
            "PYTHONHOME": [os.path.join(tree, "usr")]})

    def test_a_stub_toolchains_stand_in_is_laid_as_rocq_itself(self):
        stand_in = os.path.join(self.d, "standin")
        with open(stand_in, "w") as f:
            f.write("#!/bin/sh\necho stand-in \"$@\"\n")
        os.chmod(stand_in, 0o755)
        programs, _tree = self.lay_buck_out("iso-a")
        with open(programs) as f:
            spec = json.load(f)
        spec = {key: spec[key] for key in ("env", "launcher", "loader", "python")}
        write_json(programs, dict(spec, compile=[os.path.relpath(stand_in, os.path.dirname(programs))]))
        bin_dir = driver().lay_programs(programs, os.path.join(self.d, "laid"))
        self.assertEqual(sorted(os.listdir(bin_dir)), ["python3", "python3.launch", "rocq"])
        r = subprocess.run(["rocq", "compile", "A.v"], env=dict(os.environ, PATH=bin_dir), capture_output=True, text=True)
        self.assertEqual(r.stdout, "stand-in compile A.v\n")

    def test_programs_go_with_the_build_part_alone_and_name_files_that_are_there(self):
        common = ["--root", "v", "--tools", TOOLS, "--pydeps", "p", "--facts", "f", "--unit", ZLIB, "--vo-map", "m",
                  "--flags-map", "m", "--bin-map", "m", "--out", "o"]
        alone = "--lemmas, --rocqchk, --declared-flags, --programs and --proof-gib go with --part build"
        for extra, said in ((["--part", "build"], "--part build takes --programs"),
                            (["--part", "counterexamples", "--programs", "x"], alone),
                            (["--part", "findings", "--proof-gib", "8"], alone),
                            (["--part", "build", "--programs", "x", "--proof-gib", "0"],
                             "--proof-gib 0 is not a positive number of GiB")):
            with self.subTest(said=said):
                r = run_driver(common + extra)
                self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
                self.assertIn(said, r.stderr)
        programs, _tree = self.lay_buck_out("iso-a")
        os.remove(os.path.join(self.d, "buck-out", "iso-a", "art", "root", "buck2", "rules", "rocq", "__launch__",
                               "launch"))
        with self.assertRaises(FileNotFoundError):
            driver().lay_programs(programs, os.path.join(self.d, "laid"))


class Guard(unittest.TestCase):
    """The flag guard's own reading of a compile's recorded argv, which holds whatever the compile's launcher refuses
    before Rocq starts: records/cold.flags.json's flags output of a stock toolchain's compile of Demo's A.v, with each
    spelling of the option added after its -q, declared by the toolchain or not."""
    RECORDED = os.path.join(HERE, "records", "cold.flags.json")
    KEY = "art/root/a8ac7ec86a6bee54/__demo-stock__/flags/A.flags"
    SPELLINGS = {"-skip-qed-typecheck": ["-skip-qed-typecheck"], "-set": ["-set", "Skip Qed Typecheck"],
                 "-set with a value, its words apart by runs of spaces": ["-set", " Skip  Qed Typecheck=yes"]}

    def test_skips_qed_and_the_flag_guard_refuse_the_option_in_a_recorded_argv(self):
        drv = driver()
        with open(self.RECORDED) as f:
            recorded = json.load(f)[self.KEY]
        self.assertEqual(drv.skips_qed(recorded), [])
        for name, spelling in self.SPELLINGS.items():
            for declared in ([], spelling):
                with self.subTest(spelling=name, declared=bool(declared)), tempfile.TemporaryDirectory() as d:
                    argv = recorded[:1] + spelling + recorded[1:]
                    self.assertEqual(drv.skips_qed(argv), spelling)
                    write_json(os.path.join(d, "A.flags"), argv)
                    _argvs, refused = drv.guard_flags(check, {"src/Demo/A.vo": "A.vo"},
                                                      {"src/Demo/A.v": os.path.join(d, "A.flags")}, declared)
                    self.assertEqual(refused, ["FAIL src/Demo/A.v: Buck2 compiled it with %s" % " ".join(spelling)])


if __name__ == "__main__":
    unittest.main()
