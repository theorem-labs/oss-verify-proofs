"""Tests of rocq_dep.py, the dependency action of rocq_theory, over a stub `rocq dep`.

The stub reads the project file that `-f` names and the load path of its arguments, and for each `.v` file prints the
rule that `rocq dep` prints: its targets, then the file, each library that a `Require` names, each file that an
`Extra Dependency` names and the toolchain's worker. It finds a `Require` where Rocq 9.2's `rocq dep` finds one
(tools/coqdep/lib/lexer.mll at V9.2.0): at a sentence's start, with comments that nest and hold no string, and a
sentence that ends at a `.` and a blank, inside a string too. A file NoRule.v gets no rule, a file Fails.v ends the stub
with an error, and a `Require` of a library that no load path holds gives the warning of `rocq dep` (module-not-found).

RealRocqDep runs the checker image's own `rocq dep` (Rocq 9.2) and fails where that Rocq or boost-beast's file is
missing: pr.yml's tests job leaves it out (tools/oft/tests/parallel.py, LEFT_OUT_CLASSES), and the whole build of ci.yml
runs it in the checker image (image_cases in buck2/python/declarations.bzl).
"""

import errno
import importlib.util
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock

HERE = pathlib.Path(__file__).resolve().parent
SCRIPT = HERE.parent / "rocq_dep.py"
sys.path.insert(0, str(HERE.parents[3] / "tools"))

from oft import rocq  # noqa: E402

# A theory's name of several words, as a proof library's is.
LONG = "OSS.Tests.lib"

STUB = r'''
import os, re, sys, time
args = sys.argv[2:]
assert sys.argv[1] == "dep", sys.argv
paths, files, i = [], [], 0
while i < len(args):
    a = args[i]
    if a in ("-R", "-Q"):
        paths.append((args[i + 1], args[i + 2])); i += 3
    elif a == "-f":
        project = args[i + 1]; i += 2
        for line in open(project):
            files.extend(os.path.join(os.path.dirname(project), f) for f in line.split())
    elif a.startswith("-"):
        i += 1
    else:
        files.append(a); i += 1
worker = os.environ["STUB_WORKER"]
logs = os.environ.get("STUB_LOGS")
if logs:
    with open(os.path.join(logs, str(os.getpid())), "w") as log:
        log.write("cwd %s\n" % os.getcwd())
        log.writelines("own %s\n" % f for f in files)
        for d, name in paths:
            for folder, _, names in os.walk(d):
                for n in names:
                    p = os.path.join(folder, n)
                    log.write("%s %s %s %d\n" % (name, d, os.path.relpath(p, d), os.path.getsize(p)))

# The run waits for as many runs of the stub as STUB_TOGETHER says.
late = time.monotonic() + 60
while logs and len(os.listdir(logs)) < int(os.environ.get("STUB_TOGETHER", 0)):
    if time.monotonic() > late:
        sys.exit("no other rocq dep started within 60 s")
    time.sleep(0.01)

def find(logical, ext):
    for d, name in paths:
        if logical == name or logical.startswith(name + "."):
            rest = logical[len(name):].lstrip(".").replace(".", "/")
            cand = os.path.join(d, rest + ext) if rest else None
            if cand and os.path.exists(cand[: -len(ext)] + ".v" if ext == ".vo" else cand):
                return cand
    return None

REQUIRE = re.compile(r"(?:From ([\w.]+)\s+)?Require (?:Import |Export )?([\w. ]+?)\.(?=\s|$)")

def required(text):
    names, i, n = [], 0, len(text)
    def comment(i):
        depth = 1
        while i < n and depth:
            if text.startswith("(*", i):
                depth, i = depth + 1, i + 2
            elif text.startswith("*)", i):
                depth, i = depth - 1, i + 2
            else:
                i += 1
        return i
    while i < n:
        if text[i].isspace():
            i += 1
        elif text.startswith("(*", i):
            i = comment(i + 2)
        elif REQUIRE.match(text, i):
            m = REQUIRE.match(text, i)
            names += [(m.group(1) + "." if m.group(1) else "") + x for x in m.group(2).split()]
            i = m.end()
        else:
            while i < n:
                if text.startswith("(*", i):
                    i = comment(i + 2)
                elif text[i] == "." and (i + 1 == n or text[i + 1].isspace()):
                    i += 1
                    break
                else:
                    i += 1
    return names

out = []
for f in files:
    # A name may have blanks before its fields (coq_qual_id_tail).
    text = re.sub(r"(?<=\w)\s+(?=\.\w)", "", open(f).read())
    if f.endswith("/NoRule.v"):
        continue
    if f.endswith("/Fails.v"):
        sys.exit("File %s: syntax error" % f)
    if f.endswith("/Warns.v"):
        sys.stderr.writelines("found in %s; used the latter\n" % d for d, name in paths)
    base = f[:-2]
    deps = [f]
    for lib in required(text):
        hit = find(lib, ".vo")
        if hit is None:
            sys.stderr.write("Warning: in file %s, library %s is required and has not been found in the loadpath!"
                             " [module-not-found,filesystem,default]\n" % (f, lib))
        else:
            deps.append(hit)
    for m in re.finditer(r'From ([\w.]+)\s+Extra Dependency "([^"]+)"', text):
        for d, name in paths:
            if name == m.group(1):
                deps.append(os.path.join(d, m.group(2)))
    deps.append(worker)
    out.append("%s.vo %s.glob %s.v.beautified %s.required_vo: %s" % (base, base, base, base, " ".join(deps)))
    out.append("%s.vos %s.vok %s.required_vos: %s" % (base, base, base, " ".join(deps)))
print("\n".join(out))
'''

# `python -c OWN_MEMORY SCRIPT FOLDER PART ARGUMENT...` is `SCRIPT ARGUMENT...` with FOLDER as its MEMORY and PART.
OWN_MEMORY = """
import importlib.util, sys
spec = importlib.util.spec_from_file_location("rocq_dep", sys.argv[1])
module = sys.modules["rocq_dep"] = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
module.MEMORY, module.PART = sys.argv[2], int(sys.argv[3])
sys.argv[:4] = sys.argv[1:2]
module.main()
"""


class RocqDep(unittest.TestCase):
    def setUp(self):
        self.tmp = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        self.memory = self.tmp / "memory"
        self.memory.mkdir()
        self.toolchain = self.tmp / "image"
        (self.toolchain / "Stdlib").mkdir(parents=True)
        (self.toolchain / "Stdlib" / "Lists.v").write_text("")
        (self.toolchain / "rocqworker").write_text("")
        self.stub = self.toolchain / "rocq"
        self.stub.write_text("#!%s\n%s" % (sys.executable, STUB))
        self.stub.chmod(0o755)
        self.env = dict(os.environ)

    def tree(self, name, files):
        root = self.tmp / name
        for rel, text in files.items():
            path = root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        return root

    def run_dep(self, theory, tree, deps=(), extra_paths=(), relative=False, own_memory=True, part=1):
        """rocq_dep.py over the theory NAME at tree, with deps [(name, tree)]: (status, stderr, output or None). The
        output's bytes are json.dump's with an indent of one and sorted keys, and a newline. relative names each path
        from the working folder, as the rule's action does; own_memory gives the script the folder self.memory, which
        is empty after the run, in place of its own, and parts of part files."""
        def named(path):
            return os.path.relpath(path, self.tmp) if relative else str(path)

        out = self.tmp / "out" / "deps.json"
        out.parent.mkdir(exist_ok=True)
        if out.exists():
            out.unlink()
        lst = self.tmp / "list.txt"
        lst.write_text("".join(p + "\n" for p in sorted(str(p.relative_to(tree)) for p in tree.rglob("*.v"))))
        start = ["-c", OWN_MEMORY, str(SCRIPT), str(self.memory), str(part)] if own_memory else [str(SCRIPT)]
        argv = [sys.executable, "-I", "-B", *start, named(out), "--list", named(lst), "--toolchain",
                named(self.toolchain), "--theory", theory, named(tree)]
        for name, t in deps:
            argv += ["--dep", name, named(t)]
        command = [named(self.stub), "dep", "-boot", "-Q", named(self.toolchain / "Stdlib"), "Stdlib"]
        for name, t in list(deps) + list(extra_paths):
            command += ["-Q", named(t), name]
        command += ["-R", named(tree), theory]
        run = subprocess.run(argv + ["--"] + command, capture_output=True, text=True, cwd=self.tmp,
                             env=dict(self.env, STUB_WORKER=named(self.toolchain / "rocqworker")))
        self.assertEqual(os.listdir(self.memory), [])
        if run.returncode != 0:
            return run.returncode, run.stderr, None
        data = out.read_bytes()
        self.assertEqual(data, (json.dumps(json.loads(data), indent=1, sort_keys=True) + "\n").encode())
        return run.returncode, run.stderr, json.loads(data)

    def test_a_file_names_its_direct_imports_alone(self):
        tree = self.tree("t", {"A.v": "Require T.B.\n", "B.v": "Require T.sub.C.\n", "sub/C.v": "Definition c := 0.\n"})
        status, err, out = self.run_dep("T", tree)
        self.assertEqual(status, 0, err)
        self.assertEqual(out, {
            "A": {"imports": [["T", "B"]], "extra": []},
            "B": {"imports": [["T", "sub/C"]], "extra": []},
            "sub/C": {"imports": [], "extra": []},
        })

    def test_a_file_with_no_rule_fails_naming_it(self):
        tree = self.tree("t", {"A.v": "", "sub/NoRule.v": ""})
        status, err, out = self.run_dep("T", tree)
        self.assertNotEqual(status, 0)
        self.assertIn("made no rule for sub/NoRule\n", err)

    def test_an_import_from_a_theory_not_given_fails(self):
        other = self.tree("o", {"Y.v": ""})
        tree = self.tree("t", {"A.v": "Require O.Y.\n"})
        status, err, out = self.run_dep("T", tree, extra_paths=[("O", other)])
        self.assertNotEqual(status, 0)
        self.assertIn(str(other / "Y.vo"), err)

    def test_relative_paths_give_the_same_deps_json(self):
        dep = self.tree("u", {"X.v": ""})
        tree = self.tree("t", {"A.v": 'Ltac2 Eval "a(*b".\nRequire T.B.\nRequire U.X.\nRequire Stdlib.Lists.\n',
                               "B.v": 'From T Extra Dependency "data/x.hex" as x.\n', "data/x.hex": "00\n"})
        whole = self.run_dep("T", tree, deps=[("U", dep)])
        self.assertEqual(whole, (0, "", {"A": {"imports": [["T", "B"], ["U", "X"]], "extra": []},
                                         "B": {"imports": [], "extra": [["T", "data/x.hex"]]}}))
        self.assertEqual(self.run_dep("T", tree, deps=[("U", dep)], relative=True), whole)

    def test_a_message_of_rocq_dep_names_the_real_path(self):
        tree = self.tree("t", {"A.v": 'Ltac2 Eval "a(*b".\nRequire Nowhere.Y.\n', "B.v": "Require Nowhere.Z.\n"})
        for relative in (False, True):
            with self.subTest(relative=relative):
                status, err, out = self.run_dep("T", tree, relative=relative)
                self.assertNotEqual(status, 0)
                named = set(re.findall(r"in file (\S+), library (\S+) is", err))
                self.assertEqual(named, {(str(tree / "A.v"), "Nowhere.Y"), (str(tree / "B.v"), "Nowhere.Z")})

    def test_a_message_names_the_real_folder_of_each_library(self):
        """rocq dep names a folder with no slash after it, and one library's number here can begin another's."""
        tree = self.tree("t", {"Warns.v": ""})
        deps = [("U%d" % number, self.tree("u%d" % (20 - number), {"A.v": ""})) for number in range(11)]
        status, err, out = self.run_dep("T", tree, deps)
        self.assertEqual(status, 0, err)
        named = set(re.findall(r"found in (\S+); used the latter", err))
        self.assertEqual(named, {str(self.toolchain / "Stdlib"), str(tree), *(str(folder) for _, folder in deps)})

    def test_a_failure_of_rocq_dep_fails_naming_its_files(self):
        """A failure in one part fails the run, and so does each of two."""
        tree = self.tree("t", {"A.v": "", "Fails.v": "", "sub/C.v": "", "sub/Fails.v": ""})
        for part, over in ((4, [("A.v", "sub/Fails.v")]), (1, [("Fails.v",) * 2, ("sub/Fails.v",) * 2])):
            with self.subTest(part=part):
                status, err, out = self.run_dep("T", tree, part=part)
                self.assertNotEqual(status, 0)
                self.assertEqual(re.findall(r"rocq dep exited 1 over the files from (\S+) to (\S+)", err), over)
                self.assertIn("File %s: syntax error" % (tree / "Fails.v"), err)

    def test_a_require_after_a_string_that_holds_a_comment_opener_is_named(self):
        tree = self.tree("t", {"A.v": 'Ltac2 Eval "a(*b".\nRequire T.B.\n', "B.v": ""})
        status, err, out = self.run_dep("T", tree)
        self.assertEqual(status, 0, err)
        self.assertEqual(out["A"]["imports"], [["T", "B"]])

    def runs(self, name, tree, **named):
        """What each rocq dep of a run over the theory name at tree was given: {its own files: (working folder,
        {logical name: {file there: size}} of the folders in memory)}, with the files by their paths; the run passes."""
        logs = pathlib.Path(tempfile.mkdtemp(dir=self.tmp))
        self.env["STUB_LOGS"] = str(logs)
        status, err, _ = self.run_dep(name, tree, **named)
        self.assertEqual(status, 0, err)
        runs = {}
        for log in logs.iterdir():
            lines = [line.split() for line in log.read_text().splitlines()]
            own = tuple(line[1].partition("/own/")[2] for line in lines if line[0] == "own")
            there = {}
            for logical, folder, file, size in [line for line in lines if len(line) == 4]:
                if "rocq_dep." in folder:
                    there.setdefault(logical, {})[file] = int(size)
            runs[own] = lines[0][1], there
        return runs

    def test_rocq_dep_starts_in_the_memory_folder_and_reads_the_library_there(self):
        """As the rule's action runs it, with the script's own memory folder."""
        tree = self.tree("t", {"A.v": "Require T.B.\n", "B.v": ""})
        (start, there), = self.runs("T", tree, relative=True, own_memory=False).values()
        self.assertEqual(there, {"T": {"B.v": 0}})
        self.assertTrue(start.startswith("/dev/shm/"), start)
        self.assertFalse(os.path.exists(start), start)

    def test_the_load_path_holds_what_a_part_can_name(self):
        """An empty file for each library that a Require of the part can find and for each file that is no .v file, of
        the theory and of each that it may import; each library of the theory as rocq dep reads it, and the other's own
        tree, where a file of the part may Load one or has an import filter with a dot before a blank in it."""
        files = {"A.v": "From %s Require Import x.C.\n" % LONG, "B.v": "(* Load a word. *)\n",
                 "x/C.v": "Require %s.y.D.\n" % LONG, "y/x/C.v": "Definition c := Some (Load a).\n",
                 "y/D.v": "Definition d := 0.\n", "E.v": "Time Load F.\n",
                 "F.v": "From OSS Require Tests.lib.B.\n", "G.v": "From U Require B.\n",
                 "H.v": "Require Import B(x(.. )).\nLemma a : b.\n", "data/x.hex": "00\n",
                 "I.v": "From OSS Require Import -(notations) B(x).\n"}
        other = self.tree("u", {"B.v": "", "y/B.v": "", "C.v": "", "Gone.v": "", "x.bin": "00\n"})
        runs = {own: there for own, (_, there) in
                self.runs(LONG, self.tree("t", files), deps=[("U", other)]).items()}
        data = {"data/x.hex": 0}
        read = {file: len(text.rstrip()) for file, text in files.items()}
        read.update({file: len(files[file]) for file in ("B.v", "E.v", "H.v")})
        read.update({"y/D.v": 0, **data})
        for own, there, u in [
                ("A.v", {"x/C.v": 0, "y/x/C.v": 0}, {}), ("B.v", {}, {}), ("x/C.v", {"y/D.v": 0}, {}),
                ("y/x/C.v", {}, {}), ("y/D.v", {}, {}), ("F.v", {"B.v": 0}, {}), ("I.v", {"B.v": 0}, {}),
                ("G.v", {}, {"B.v": 0, "y/B.v": 0})]:
            self.assertEqual(runs.pop((own,)), {LONG: {**there, **data}, "U": {**u, "x.bin": 0}}, own)
        self.assertEqual(runs, {("E.v",): {LONG: read}, ("H.v",): {LONG: read}})
        two = self.runs("T", self.tree("two", {"A.v": "Load B.\n", "B.v": ""}), part=2)
        self.assertEqual([there for _, there in two.values()], [{"T": {"A.v": 8, "B.v": 0}}])

    def test_the_parts_give_the_same_deps_json(self):
        tree = self.tree("t", {"A.v": "Require LONG.B LONG.x.C.\n", "B.v": "From LONG Require Import x.C.\n",
                               "x/C.v": "From OSS Require Tests.lib.A.\n", "data/x.hex": "00\n",
                               "D.v": 'From LONG Extra Dependency "data/x.hex" as x.\nRequire LONG.A.\n'})
        for file in tree.rglob("*.v"):
            file.write_text(file.read_text().replace("LONG", LONG))
        whole = self.run_dep(LONG, tree, part=100)
        self.assertEqual(whole, (0, "", {
            "A": {"imports": [[LONG, "B"], [LONG, "x/C"]], "extra": []}, "B": {"imports": [[LONG, "x/C"]], "extra": []},
            "x/C": {"imports": [[LONG, "A"]], "extra": []},
            "D": {"imports": [[LONG, "A"]], "extra": [[LONG, "data/x.hex"]]}}))
        for part in (1, 2, 3):
            self.assertEqual(self.run_dep(LONG, tree, part=part), whole, part)

    def test_a_theory_named_below_this_one_is_found(self):
        below = self.tree("b", {"A.v": ""})
        tree = self.tree("t", {"B.v": "From %s.below Require A.\nRequire %s.C.\n" % (LONG, LONG), "C.v": ""})
        self.assertEqual(self.run_dep(LONG, tree, deps=[(LONG + ".below", below)]), (0, "", {
            "B": {"imports": [[LONG, "C"], [LONG + ".below", "A"]], "extra": []}, "C": {"imports": [], "extra": []}}))

    def test_two_parts_are_read_at_the_same_time(self):
        """The rocq dep of each part waits for the other's start."""
        self.env["STUB_TOGETHER"] = "2"
        self.assertEqual(set(self.runs("T", self.tree("t", {"A.v": "", "B.v": ""}))), {("A.v",), ("B.v",)})

    def test_two_files_of_a_part_are_read_at_the_same_time(self):
        """The read of each waits for the other's start."""
        tree, module, both = self.tree("t", {"A.v": "", "B.v": ""}), script(), threading.Barrier(2, timeout=60)

        def meet(path, mode):
            if mode == "rb":
                both.wait()
            return open(path, mode)

        theory = module.Theory(module.Library("T", str(tree), ["A.v", "B.v"]), [])
        with mock.patch.object(module, "open", meet, create=True):
            self.assertEqual(theory.lay(theory.own.files, str(self.tmp / "own")), (set(), False))

    def test_a_file_or_a_folder_that_cannot_be_read_ends_the_run(self):
        """No deps.json comes from a part of the theory."""
        tree = self.tree("t", {"A.v": "", "sub/B.v": ""})
        module = script()

        def failing(real, end):
            def call(path, *args):
                if path.endswith(end):
                    raise OSError(errno.EIO, os.strerror(errno.EIO), path)
                return real(path, *args)
            return call

        for case, patch in (("file", mock.patch.object(module, "open", failing(open, "/sub/B.v"), create=True)),
                            ("folder", mock.patch("os.scandir", failing(os.scandir, "/sub")))):
            with self.subTest(case), patch, self.assertRaisesRegex(OSError, "/t/sub"):
                (self.tmp / case).mkdir()
                theory = module.Theory(module.Library("T", str(tree), ["A.v", "sub/B.v"]), [])
                theory.lay_part(theory.own.files, str(self.tmp / case))


def script():
    spec = importlib.util.spec_from_file_location("rocq_dep", SCRIPT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Sentences(unittest.TestCase):
    """sentences, what rocq dep gets of a file, and Theory, the libraries that its Require sentences can find."""

    # (the sentences that rocq dep gets, the text after them, which it does not)
    TEXTS = [
        (["Require A.", "\nRequire\tB. "], "\nDefinition f := 0. (* c. *)\n"),
        (["Definition f := 0.", ' From T Extra Dependency "a. b" as x.'], "\nLemma a : b.\n"),
        (['Ltac2 Eval "Require. ""(*".', " (* (* *) Load. A (* B. *) C. *) Require D."], " Lemma a : b."),
        (["Require A.b... ", "Require (* Require. *) B."], "\n"),
        (["Declare ML Module. ", "Require A"], ""),
        (["Require A.", " (*" * 5 + " b. " + "*) " * 5 + ".", " Require B."], "\nLemma a : b."),
        (["Require A.", " (*" * 9 + " b. " + "*) " * 9 + ". Require B.\nLemma a : b."], ""),
        (["Require (* (* A. *) B."], ""),
        (["From T Require(* c. *)Import B."], "\nLemma a : b."),
        ([], "Definition f := 0. (* c. *)\n"),
        (["Load A."], " Definition f := Instr.Load a. Notation l := (Load). Definition myRequire := aLoad .\n"),
        ([], ""),
    ]

    def test_they_end_after_the_last_one_that_rocq_dep_reads_from(self):
        for texts, rest in self.TEXTS:
            got = list(script().sentences("".join([*texts, rest]).encode()))
            self.assertEqual(b"".join(got).decode().rstrip(), "".join(texts).rstrip(), texts)
            self.assertEqual(len(got), len(texts), got)

    def test_a_require_finds_each_library_that_its_names_end(self):
        """Of each sentence: the theory's libraries that it can find, those of the other theory U.lib, and whether rocq
        dep may read more: a file that is loaded, or what an import filter hides."""
        every, none = ["A.v", "x/A.v", "y/x/A.v"], []
        with tempfile.TemporaryDirectory() as tree:
            own = script().Library(LONG, tree, [*every, "xA.v", "B.v", "\u00e9'.v"])
            theory = script().Theory(own, [script().Library("U.lib", tree, ["A.v", "z/A.v"])])
        for text, there, other, more in [
                ("Require A.", every, ["A.v", "z/A.v"], False),
                ("From OSS Require x.A.", every[1:], none, False),
                ("From %s Require Import x.A." % LONG, every[1:], none, False),
                ("From %s.y Require A." % LONG, every[2:], none, False),
                ("From %s.x  Require\nExport\tA B." % LONG, ["x/A.v"], none, False),
                ("From %s (* c *) Require B." % LONG, ["B.v"], none, False),
                ("Require %s.B." % LONG, ["B.v"], none, False),
                ("Require lib.A (* c. *) B.", ["A.v", "B.v"], ["A.v"], False),
                ("Require lib .x .B.", ["B.v"], none, False),
                ("Require Import (notations) Coq.B.", ["B.v"], none, False),
                ("Require Import -(notations) B(x (y), A.b (* (c *), C(..)).", ["B.v"], none, False),
                ("Require Import B(x. ", ["B.v"], none, True),
                ("Require Import B(x(..", ["B.v"], none, True), ("Require Import lib.B(x(.. ", ["B.v"], none, True),
                ('#[a="(", b(c(Require ))] Require Import B(x(.. ', ["B.v"], none, True),
                ("#[b(c(Require ))] Require Import B(x).", ["B.v"], none, False),
                ("Require (* (c. *) Export B (* ( *).", ["B.v"], none, False),
                ("Notation x := (a (* Require *)). ", none, none, False),
                ("Notation x := (a (* Require *). ", none, none, False),
                (" (* Load a. Require (B). *)\n", ["B.v"], none, False), ("Require B", ["B.v"], none, True),
                ("From Coq Require B.", ["B.v"], none, False),
                ("Require \u00e9'.", ["\u00e9'.v"], none, False),
                ("From U Require A.", none, ["A.v", "z/A.v"], False),
                ("From U.lib Require z.A.", none, ["z/A.v"], False),
                ("Load B.", none, none, True), ("\n(* c. *) Load Nothing.", none, none, True),
                ('Time #[a = "]. "] Timeout 5 (* c. *)Load "a/c".', none, none, True),
                ("Time  Load B.", none, none, True), ("#[local]Load B.", none, none, True),
                ("Lemma l : decode x = Some (Load SZ1 false).", none, none, False),
                ('Notation "x . Load y" := (Load y).', none, none, False),
                ("(* Load a. *) Definition f := Instr.Load B.", none, none, False)]:
            places = {(folder, rel) for folder, rels in (("0", there), ("1", other)) for rel in rels}
            self.assertEqual(theory.named(text.encode()), (places, more), text)


class Mask(unittest.TestCase):
    """masked, the bytes that rocq dep reads in place of a file's: in each string as the compiler reads it
    (parsing/cLexer.ml at V9.2.0), each `*` beside a `(` before it or a `)` after it and each `.` before a blank
    made `_`."""

    # (bytes, their masked form where they are a string, else None)
    PARTS = [
        (b"(* ", None),
        (b'"a(*b"', b'"a(_b"'),
        (b" *)\nLtac2 Eval ", None),
        ('"x""(*y. z*)\u00e9"'.encode(), '"x""(_y_ z_)\u00e9"'.encode()),
        (b".\n(* (* ", None),
        (b'"*)\n. ."', b'"_)\n_ ."'),
        (b" ", None),
        (b'"a*b**c(*)"', b'"a*b**c(_)"'),
        (b" *) *)\nRequire T.B. (* *)\n", None),
    ]

    def setUp(self):
        self.text = b"".join(part for part, _ in self.PARTS)
        self.masked = script().masked(self.text)

    def test_the_length_and_the_lines_stay(self):
        self.assertEqual(len(self.masked), len(self.text))
        lines = [i for i, b in enumerate(self.text) if b == 10]
        self.assertEqual([i for i, b in enumerate(self.masked) if b == 10], lines)

    def test_only_the_bytes_inside_strings_change(self):
        at = 0
        for part, string in self.PARTS:
            self.assertEqual(self.masked[at:at + len(part)], part if string is None else string, part)
            at += len(part)

    def test_a_star_beside_no_bracket_changes_nothing(self):
        text = b'Ltac2 Eval "a*b". (* "c * d" *)\n'
        self.assertEqual(script().masked(text), text)

    def test_a_star_that_makes_a_bracket_is_masked(self):
        self.assertEqual(script().masked(b'"a(*b"'), b'"a(_b"')
        self.assertEqual(script().masked(b'"a*)b"'), b'"a_)b"')

    # Rocq sources whose strings are each closed: rocq.tokens runs an open string to the end of the text, where Rocq
    # refuses the file.
    SOURCES = [
        'Ltac2 Eval "a""(*b". Require T.B.\n',
        '"" """" """""" "a""" """b" "a""""b""" "c"\n',
        '(* "a(*b" *) (* (* "*)" *) "x" *) "y" *)"z"\n',
        'Ltac2 Eval "one\n(* two. \r\n""three""\n" "four\n".\n',
        'Ltac2 Eval "a\\" Require T.C. "b\\\\".\n',
        '(*"\u00e9*)"*) "\u00e9""(*" *) (*)"(*)" *)\n',
        "Definition a := 0.\n",
    ]

    def test_its_strings_are_those_of_ofts_lexer(self):
        """STRING, the strings that masked reads, finds each string literal that oft lint's lexer (tools/oft/rocq.py)
        finds, as oft's lexer lexes them, in code and in comments."""
        string = script().STRING
        for text in self.SOURCES:
            data = text.encode()
            spans, at = [], 0
            # Latin-1 reads each byte as one character, so that the offsets of rocq.tokens' pieces are the bytes'.
            for kind, piece, _ in rocq.tokens(data.decode("latin-1")):
                if kind == "string":
                    spans.append((at, at + len(piece)))
                at += len(piece)
            self.assertEqual([m.span() for m in string.finditer(data)], spans, text)


BOTH_IMEMSET = HERE.parents[3] / "projects/boost-beast/http_request/proofs/lib/Bo/BothIMemset.v"


class RealRocqDep(unittest.TestCase):
    """rocq_dep.py with Rocq 9.2's own rocq dep over boost-beast's Bo/BothIMemset.v, its import of the image AsanUbsan
    put at its end, with an empty file for each other library it requires. Two cases show that rocq dep alone misses
    an import that follows the file's KReplay payloads, whose strings hold `(*`, and that rocq_dep.py finds it."""

    LIB = "OSSVerify.Proofs.boost_beast.http_request.lib"
    IMAGES = "OSSVerify.boost_beast.http_request"

    def setUp(self):
        self.rocq = shutil.which("rocq")
        self.assertIsNotNone(self.rocq, "no rocq on PATH")
        version = subprocess.run([self.rocq, "--version"], capture_output=True, text=True)
        self.assertIn("version 9.2", version.stdout, version.stderr)
        self.assertTrue(BOTH_IMEMSET.is_file(), "%s is missing" % BOTH_IMEMSET)
        self.tmp = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        stand_ins = ["image/Stdlib/%s.v" % m for m in ("ZArith", "List", "Lia", "Bool")]
        stand_ins += ["image/LinuxProcessSemantics/LinuxProcessSem/%s.v" % m
                      for m in ("BvBase", "RiscvSemantics", "MemImageType")]
        stand_ins += ["image/LinuxProcessSemantics/Riscv/%s.v" % m for m in ("Prelude", "Instr", "Decode", "DecodeC")]
        stand_ins += ["lib/Common/KReplay.v", "lib/As/SumsLib.v", "lib/Bo/SumsBoth_code.v",
                      "statements/images/AsanUbsan.v"]
        for rel in stand_ins:
            (self.tmp / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.tmp / rel).write_bytes(b"")
        # The proof file may import the image before its payloads too, where rocq dep alone finds it.
        text = re.sub(rb"(?m)^(?:From .*)?Require .*\bAsanUbsan\b.*\n", b"", BOTH_IMEMSET.read_bytes())
        text += b"\nFrom %s.images Require AsanUbsan.\n" % self.IMAGES.encode()
        (self.tmp / "lib/Bo/BothIMemset.v").write_bytes(text)
        image = self.tmp / "image"
        self.command = [self.rocq, "dep", "-boot", "-Q", str(image / "Stdlib"), "Stdlib",
                        "-Q", str(image / "LinuxProcessSemantics"), "LinuxProcessSemantics",
                        "-Q", str(self.tmp / "statements"), self.IMAGES, "-R", str(self.tmp / "lib"), self.LIB]

    def test_alone_it_misses_the_image(self):
        run = subprocess.run(self.command + [str(self.tmp / "lib/Bo/BothIMemset.v")], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn(str(self.tmp / "lib/Common/KReplay.vo"), run.stdout)
        self.assertNotIn("AsanUbsan", run.stdout)

    def test_through_rocq_dep_py_it_names_the_image(self):
        lib, image = self.tmp / "lib", self.tmp / "image"
        listed = self.tmp / "list.txt"
        listed.write_text("".join(str(p.relative_to(lib)) + "\n" for p in sorted(lib.rglob("*.v"))))
        out = self.tmp / "out" / "deps.json"
        out.parent.mkdir()
        # rocq dep names its worker, under its own install's prefix: the toolchain's place.
        prefix = pathlib.Path(os.path.realpath(self.rocq)).parents[1]
        argv = [sys.executable, "-I", "-B", str(SCRIPT), str(out), "--list", str(listed), "--toolchain", str(prefix),
                "--theory", self.LIB, str(lib), "--dep", self.IMAGES, str(self.tmp / "statements"),
                "--dep", "Stdlib", str(image / "Stdlib"), "--dep", "LinuxProcessSemantics",
                str(image / "LinuxProcessSemantics")]
        run = subprocess.run(argv + ["--"] + self.command, capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        imports = json.loads(out.read_text())["Bo/BothIMemset"]["imports"]
        print("Bo/BothIMemset imports %s" % json.dumps(imports), file=sys.stderr)
        self.assertIn([self.IMAGES, "images/AsanUbsan"], imports)

    def test_parts_of_one_file_give_what_one_run_over_all_gives(self):
        """One rocq dep with the whole theory and the whole of another in its load path, and rocq_dep.py with a part for
        each file."""
        tree, other = self.tmp / "t", self.tmp / "u"
        for rel, text in {
                "A.v": "", "x/C.v": "", "y/x/C.v": "", "y/D.v": "Lemma a : b.\nRequire Import A.\nLemma c : d.\n",
                "From.v": "From LONG Require Import x.C.\nFrom LONG.y Require D.\nFrom LONG.y Require Export x.C.\n",
                "Blanks.v": "From LONG\nRequire (* Require Q. *) Import\tA\n D. Require LONG .y .D.\n",
                "Comments.v": "From LONG (* c. (* d. *) e. *) Require A (* f. *) y.D.\n(* Require Q. *)\n",
                "Lead.v": "Time Require A. #[local] Require D. Timeout 5 Require LONG.x.C.\n",
                "Filter.v": "Require Import (notations) A. From LONG Require Import -(coercions) D (a, b).\n",
                "Filter1.v": "Require Import A(x(.. )) D.\nLemma a : b.\n",
                "Filter2.v": "From LONG Require Import A(x(.. )) y.D.\nRequire A.\n",
                "Filter3.v": "From LONG Require Import (a. b) A D.\n",
                "Filter4.v": "From LONG Require Export -(a(b. )c. ) y.D.\nRequire A.\n",
                "Filter5.v": "Require Import A(a (* ). *) b. ) D.\n",
                "Filter6.v": "Require Import -(notations) A(x (y), b.c (* (d. *), C(..)) D.\nRequire A.\n",
                "Filter7.v": '#[warnings="-a", b(c(Require ))] Require Import A(x(.. )) D.\nLemma a : b.\n',
                "LoadsFilter.v": "Load Filter1.\n", "Logic.v": "", "LoadsToolchain.v": "Load Datatypes.\n",
                "Parts.v": "From OSS Require Tests.lib.A. Require lib.y.D. Require Tests .lib .x .C.\n",
                "Loads.v": "Load Loaded.\n", "Loaded.v": "Lemma a : b. Require D.\n", "Extra.v": 'Load "A".\n',
                "Data.v": 'Comments From LONG Extra Dependency "data.hex" as x.\nRequire A.',
                "data.hex": "00\n",
                "Other.v": 'From U Require z.A B. Require U.z.B. From U Extra Dependency "x.bin" as x.\nRequire A.',
                "OtherLoads.v": "Load OtherLoaded.\n", "OtherLoaded.v": "From U Require z.A.\n",
                "../u/A.v": "", "../u/B.v": "", "../u/z/A.v": "", "../u/z/B.v": "", "../u/x.bin": "00\n"}.items():
            self.write(rel, text)
        want, got, messages = self.alone_and_in_parts({"U": other, LONG: tree}, 1)
        self.assertEqual(messages, ("", ""))
        self.assertEqual(want["Loads"], ["t/Loaded.v", "t/y/D.vo"])
        for number in range(1, 8):
            self.assertEqual(want["Filter%d" % number], ["t/A.vo", "t/y/D.vo"])
        self.assertEqual(want["LoadsFilter"], ["t/A.vo", "t/Filter1.v", "t/y/D.vo"])
        self.assertIn("t/Logic.vo", want["LoadsToolchain"])
        self.assertEqual(want["Other"], ["t/A.vo", "u/B.vo", "u/x.bin", "u/z/A.vo", "u/z/B.vo"])
        self.assertEqual(want["OtherLoads"], ["t/OtherLoaded.v", "u/z/A.vo"])
        self.assertEqual(got, want)

    def test_several_files_that_match_give_what_rocq_dep_alone_gives(self):
        """Of one library rocq dep names every file that matches, and where two hold one full name, the file of the
        later one in the load path. It warns of both, by the files' own folders."""
        libraries = {"U": self.tmp / "u", "U.p": self.tmp / "v", LONG: self.tmp / "t", LONG + ".y": self.tmp / "w"}
        for rel, text in {
                "x/C.v": "", "y/C.v": "", "x/D.v": "", "z/D.v": "", "y/E.v": "", "x/y/E.v": "",
                "Short.v": "Require C.\n", "Root.v": "From LONG Require D.\n", "Given.v": "From LONG Require y.E.\n",
                "Own.v": "Require LONG.y.C.\n", "FromOwn.v": "From LONG.y Require C.", "Dep.v": "From U Require B.\n",
                "Full.v": "Require U.p.B.\n", "FromFull.v": "From U.p Require B.\n", "../u/p/B.v": "", "../u/q/B.v": "",
                "../v/B.v": "", "../w/C.v": ""}.items():
            self.write(rel, text)
        for last_wins, order in (("w/C.vo", list(libraries)), ("t/y/C.vo", list(reversed(libraries)))):
            for part in (1, 100):
                with self.subTest(order=order, part=part):
                    want, got, messages = self.alone_and_in_parts({name: libraries[name] for name in order}, part)
                    self.assertEqual(want["Root"], ["t/x/D.vo", "t/z/D.vo"])
                    self.assertEqual(want["Own"], [last_wins])
                    self.assertEqual(got, want)
                    alone, ours = (sorted(" ".join(m.split()) for m in text.split("***")) for text in messages)
                    self.assertEqual(ours, alone)
                    self.assertIn("several files in path", messages[0])

    def test_a_library_of_a_theory_above_this_one_is_found_as_rocq_dep_alone_finds_it(self):
        """From this theory's full name, it can be the only match, one of two, or the exact one beside a deeper one."""
        for rel in ("B.v", "y/x/C.v", "../o/lib/A.v", "../o/lib/B.v", "../o/lib/x/C.v", "../o/lib/d.hex"):
            self.write(rel, "")
        theories = [(LONG.rpartition(".")[0], self.tmp / "o"), (LONG, self.tmp / "t")]
        for either, order in (("t/B.vo", theories), ("o/lib/B.vo", theories[::-1])):
            for sentence, found in (("From LONG Require A.", "o/lib/A.vo"), ("From LONG Require B.", either),
                                    ("From LONG Require x.C.", "o/lib/x/C.vo"),
                                    ('From LONG Extra Dependency "d.hex" as x.', "o/lib/d.hex")):
                with self.subTest(order=order, sentence=sentence):
                    self.write("User.v", sentence + "\n")
                    want, got, messages = self.alone_and_in_parts(dict(order), 1)
                    self.assertEqual((want["User"], got), ([found], want))
                    self.assertEqual(*(text.count("exactly matches several files in path") for text in messages))

    def write(self, rel, text):
        (self.tmp / "t" / rel).parent.mkdir(parents=True, exist_ok=True)
        (self.tmp / "t" / rel).write_text(text.replace("LONG", LONG))

    def alone_and_in_parts(self, libraries, part):
        """What one rocq dep names for each file of the theory LONG, whose tree is t, with libraries, folders by their
        names, and the toolchain's library before them as its load path in that order, what rocq_dep.py names with parts
        of part files, and both messages."""
        tree = libraries[LONG]
        files = sorted(str(p.relative_to(tree)) for p in tree.rglob("*.v"))
        coqlib = subprocess.run([self.rocq, "c", "-where"], capture_output=True, text=True, check=True).stdout.strip()
        command = [self.rocq, "dep", "-boot", "-R", os.path.realpath(coqlib) + "/theories", "Corelib"]
        for name, folder in libraries.items():
            command += ["-R" if name == LONG else "-Q", str(folder), name]
        alone = subprocess.run(command + [str(tree / f) for f in files], capture_output=True, text=True)
        self.assertEqual(alone.returncode, 0, alone.stderr)
        want = {}
        for targets, needs in script().rules(alone.stdout):
            if targets[0].endswith(".vo"):
                own = os.path.relpath(targets[0], self.tmp)
                need = {os.path.relpath(n, self.tmp) for n in needs if n.startswith(str(self.tmp))} - {own[:-1]}
                want[own[len("t/"):-len(".vo")]] = sorted(need)
        listed, out, memory = self.tmp / "t.txt", self.tmp / "t.json", self.tmp / "memory"
        listed.write_text("".join(f + "\n" for f in files))
        memory.mkdir(exist_ok=True)
        prefix = pathlib.Path(os.path.realpath(self.rocq)).parents[1]
        deps = [arg for name, folder in libraries.items() if name != LONG for arg in ("--dep", name, str(folder))]
        run = subprocess.run([sys.executable, "-I", "-B", "-c", OWN_MEMORY, str(SCRIPT), str(memory), str(part),
                              str(out), "--list", str(listed), "--toolchain", str(prefix), "--theory", LONG, str(tree),
                              *deps, "--", *command], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        folder = {name: os.path.relpath(path, self.tmp) + "/" for name, path in libraries.items()}
        got = {name: sorted([folder[i[0]] + i[1] + ".vo" for i in e["imports"]] +
                            [folder[x[0]] + x[1] for x in e["extra"]])
               for name, e in json.loads(out.read_text()).items()}
        return want, got, (alone.stderr, run.stderr)


if __name__ == "__main__":
    unittest.main()
