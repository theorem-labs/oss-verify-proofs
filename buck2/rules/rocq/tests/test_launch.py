"""Tests of the static launcher of the Rocq actions (launch/launch.c), which the pod builds here with `cc -static`
from the source that the rules' launcher action builds."""

import ast
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE.parent / "launch" / "launch.c"
RULES = HERE.parent / "defs.bzl"
FLAGS = ROOT / "buck2" / "toolchains" / "rocq" / "flags.bzl"

# A program that records its argv in the file that RECORD names, and exits with EXIT.
RECORDER = """\
import json, os, sys
with open(os.environ["RECORD"], "w") as f:
    json.dump({"argv": sys.argv[1:]}, f)
sys.exit(int(os.environ.get("EXIT", "0")))
"""


def bzl_constant(path, name):
    """The value of a top-level constant of the .bzl file path, an expression of literals."""
    for node in ast.parse(path.read_text()).body:
        if isinstance(node, ast.Assign) and [t.id for t in node.targets if isinstance(t, ast.Name)] == [name]:
            return eval(compile(ast.Expression(node.value), str(path), "eval"), {"__builtins__": {}})
    raise AssertionError("%s defines no %s" % (path, name))


def rules_constant(name):
    """The value of a top-level constant of buck2/rules/rocq/defs.bzl."""
    return bzl_constant(RULES, name)


class Launch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bin_dir = pathlib.Path(tempfile.mkdtemp())
        cls.launch = cls.bin_dir / "launch"
        subprocess.run(["cc", "-static", "-O2", "-Wall", "-Werror", "-o", str(cls.launch), str(SOURCE)], check=True)
        cls.recorder = cls.bin_dir / "record"
        cls.recorder.write_text("#!%s\n%s" % (sys.executable, RECORDER))
        cls.recorder.chmod(0o755)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.bin_dir)

    def setUp(self):
        self.tmp = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        self.record = self.tmp / "record.json"

    def run_launch(self, args, cwd=None, env=None):
        return subprocess.run([str(self.launch)] + args, cwd=cwd or self.tmp, capture_output=True, text=True,
                              env=dict(os.environ, RECORD=str(self.record), **(env or {})))

    def recorded(self):
        return json.loads(self.record.read_text())

    def test_the_flags_output_is_the_arguments_after_compile(self):
        flags = self.tmp / "out" / "A.flags"
        flags.parent.mkdir()
        args = ["-q", "-w", "-x,+y", "-type-in-type", "-R", "a b", "T", "--", "say \"hi\"\n", "A.v"]
        run = self.run_launch(["--flags-out", str(flags), "--", str(self.recorder), "compile"] + args)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(json.loads(flags.read_text()), args)
        self.assertEqual(self.recorded()["argv"], ["compile"] + args)

    def test_the_exit_status_passes_through(self):
        for status in (0, 1, 3):
            with self.subTest(status=status):
                run = self.run_launch(["--", str(self.recorder), "compile"], env={"EXIT": str(status)})
                self.assertEqual(run.returncode, status, run.stderr)

    def test_a_missing_program_exits_other_than_0(self):
        run = self.run_launch(["--", str(self.tmp / "no-such-program")])
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("no-such-program", run.stderr)

    def view(self, folder, links, outputs, closure=None):
        """A V.json in folder whose paths are written from folder, with the key closure where closure is given."""
        folder.mkdir(parents=True, exist_ok=True)
        path = folder / "V.json"
        body = {"links": links, "outputs": outputs, "folders": []}
        if closure is not None:
            body["closure"] = list(closure)
        path.write_text(json.dumps(body))
        return path

    def node(self, path, links=None, closure=None):
        """A node of a view's closure at path, with the keys links and closure where given, whose paths are written
        from its own folder."""
        path.parent.mkdir(parents=True, exist_ok=True)
        body = {key: value for key, value in (("links", links), ("closure", closure)) if value is not None}
        path.write_text(json.dumps(body))
        return path

    def test_a_view_path_that_leaves_the_view_is_refused(self):
        (self.tmp / "x").write_text("")
        for bad in ("../x", "/abs/x", "a/../../x"):
            with self.subTest(path=bad):
                v = self.view(self.tmp / ("m" + str(len(bad))), {bad: "../x"}, {})
                work = self.tmp / ("w" + str(len(bad)))
                work.mkdir()
                run = self.run_launch(["--view", str(v), "--", "/bin/true"], cwd=work)
                self.assertNotEqual(run.returncode, 0)
                self.assertIn(bad, run.stderr)

    def test_an_output_the_program_did_not_write_fails_naming_it(self):
        v = self.view(self.tmp / "meta", {"bin/record": str(self.recorder)}, {"src/T/Z.vo": "../out/Z.vo"})
        work = self.tmp / "w"
        work.mkdir()
        run = self.run_launch(["--view", str(v), "--", "bin/record", "compile"], cwd=work)
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("src/T/Z.vo", run.stderr)

    def run_view(self, root, v, program):
        """The launcher's run of program in the view of the V.json v, from the working folder root, which holds v."""
        return self.run_launch(["--view", os.path.relpath(v, root), "--"] + program, cwd=root)

    def test_a_nodes_view_path_that_leaves_the_view_is_refused(self):
        (self.tmp / "x").write_text("")
        for k, bad in enumerate(("../x", "/abs/x", "a/../../x")):
            with self.subTest(path=bad):
                root = self.tmp / str(k)
                self.node(root / "n.json", {bad: "../x"})
                v = self.view(root, {}, {}, closure=["n.json"])
                run = self.run_view(root, v, [str(self.recorder), "compile"])
                self.assertEqual((run.returncode, run.stderr),
                                 (127, "launch: a path of the view that is not inside it: %s\n" % bad))
                self.assertFalse(self.record.exists(), "the program ran")

    def test_a_node_outside_the_working_folder_is_refused_naming_it(self):
        """Each node named exists, outside the working folder; the last V, outside it too, names the node beside it."""
        self.node(self.tmp / "out.json", {})
        outside = self.view(self.tmp / "outside", {}, {}, closure=["n.json"])
        self.node(self.tmp / "outside" / "n.json", {})
        for k, (view, closure, named_in, ref) in enumerate((
                ("V.json", ["../out.json"], "V.json", "../out.json"),
                ("meta/V.json", ["../a/../../out.json"], "meta/V.json", "../a/../../out.json"),
                ("V.json", ["nodes/m.json"], "nodes/m.json", "../../out.json"),
                (str(outside), None, str(outside), "n.json"))):
            with self.subTest(named_in=named_in, ref=ref):
                root = self.tmp / str(k)
                (root / "a").mkdir(parents=True)
                if closure is not None:
                    self.view((root / view).parent, {}, {}, closure=closure)
                if named_in == "nodes/m.json":
                    self.node(root / named_in, closure=[ref])
                run = self.run_launch(["--view", view, "--", str(self.recorder), "compile"], cwd=root)
                self.assertEqual((run.returncode, run.stderr), (
                    127, "launch: a node of the view's closure outside the working folder: %s: %s\n" % (named_in, ref)))
                self.assertFalse(self.record.exists(), "the program ran")

    # The compile rule's arguments after compile and before the source, as defs.bzl's compile action gives them to a
    # theory with no flags of its own: -q, DUNE_NATIVE_FLAGS, then -boot and the theory's own -R pair.
    NATIVE = rules_constant("DUNE_NATIVE_FLAGS")
    COMPILE_ARGS = ["-q"] + NATIVE + ["-boot", "-R", "src/T", "T"]

    def run_compile(self, args, source=("src/T/A.v",), word="compile"):
        """The launcher's run, with --compile-args projects/p/h/A.v, of a compile with args before its source, in a view
        of a working folder of its own; source and word stand in for the source and for `compile`."""
        work = pathlib.Path(tempfile.mkdtemp(dir=self.tmp))
        (work / "A.v").write_text("Definition a := 0.\n")
        v = self.view(work / "meta", {"src/T/A.v": "../A.v", "bin/record": str(self.recorder)}, {})
        if self.record.exists():
            self.record.unlink()
        return self.run_launch(["--compile-args", "projects/p/h/A.v", "--view", str(v), "--", "bin/record", word] + args +
                               list(source), cwd=work)

    # The values that each option of the fork's sysinit/coqargs.ml (Rocq 07e45e36) that loads Rocq files takes: its
    # rcfile (:306), vernacular sources (:309-313) and libraries (:296-301, :323-340, :425).
    LOADING_OPTIONS = {
        "-init-file": ["rc.v"], "-load-vernac-source": ["B.v"], "-l": ["B.v"], "-load-vernac-source-verbose": ["B.v"],
        "-lv": ["B.v"], "-load-vernac-object": ["B"], "-require": ["B"], "-require-import": ["B"], "-ri": ["B"],
        "-require-export": ["B"], "-re": ["B"], "-require-from": ["T", "B"], "-rfrom": ["T", "B"],
        "-require-import-from": ["T", "B"], "-rifrom": ["T", "B"], "-require-export-from": ["T", "B"],
        "-refrom": ["T", "B"], "-compat": ["8.20"], "-compat-from": ["T", "B"], "-unicode": [],
    }
    # Arguments that the compile rule never gives Rocq, each put right after -q, where a theory's flags and a
    # toolchain's declared flags stand (argument 3): the option's spellings, each option that loads Rocq files, flags
    # of shapes that the launcher does not admit, and an option that Rocq does not know.
    REFUSED_ARGS = {
        "-skip-qed-typecheck": ["-skip-qed-typecheck"],
        "-set of the option": ["-set", "Skip Qed Typecheck"],
        "-set of the option, its words apart by runs of spaces, with a value": ["-set", " Skip  Qed Typecheck=yes"],
        **{"-set of the option with the value " + value: ["-set", "Skip Qed Typecheck=" + value]
           for value in ("on", "no", "off")},
        "-unset of the option": ["-unset", "Skip Qed Typecheck"],
        "-set of another option": ["-set", "Mangle Names"],
        **{option: [option] + values for option, values in LOADING_OPTIONS.items()},
        "a declared -require-import M, as flags.bzl could give it": ["-require-import", "M"],
        "-native-compiler with another value": ["-native-compiler", "yes"],
        "-native-compiler ondemand as a theory's flag, a shape that only the native flags hold": [
            "-native-compiler", "ondemand"],
        "a rule-given -type-in-type, as a rocq_theory's flags could give it": ["-type-in-type"],
        "an option that Rocq does not know": ["-frobnicate"],
    }

    def test_each_argument_that_the_compile_rule_does_not_give_fails_before_the_program_runs(self):
        for name, extra in self.REFUSED_ARGS.items():
            with self.subTest(argument=name):
                run = self.run_compile(["-q"] + extra + self.COMPILE_ARGS[1:])
                self.assertEqual((run.returncode, run.stderr), (
                    127, "launch: projects/p/h/A.v: the compile's argument 3, %s, is none that the compile rule "
                         "passes there\n" % extra[0]))
                self.assertFalse(self.record.exists(), "the compile ran")

    # Arguments out of the shape at each of its places, the source A.v last, with the argument that the refusal names
    # and its place, counted from compile.
    PLACES = {
        "-l between the flags and -boot": (["-q"] + NATIVE + ["-l", "B.v", "-boot", "-R", "src/T", "T"], 9, "-l"),
        "-l between two pairs": (["-q"] + NATIVE + ["-boot", "-R", "a", "A", "-l", "B.v", "-R", "src/T", "T"], 13,
                                 "-l"),
        "-l right before the source": (["-q"] + NATIVE + ["-boot", "-R", "src/T", "T", "-l", "B.v"], 13, "-l"),
        "no -boot": (["-q"] + NATIVE + ["-R", "src/T", "T"], 9, "-R"),
        "no pair of the load path": (["-q"] + NATIVE + ["-boot"], 10, "src/T/A.v"),
        "a pair cut short by the source": (["-q"] + NATIVE + ["-boot", "-R", "src/T"], 10, "-R"),
        "-w with the source for its value": (["-q", "-w"], 3, "-w"),
        "the native flags with another value": (["-q"] + NATIVE[:-1] + ["no", "-boot", "-R", "src/T", "T"], 7,
                                                "-native-compiler"),
        "a second source": (["-q"] + NATIVE + ["-boot", "-R", "src/T", "T", "src/T/B.v"], 13, "src/T/B.v"),
        "a value after -write-interface, which takes none": (["-q", "-write-interface", "X"] + NATIVE + [
            "-boot", "-R", "src/T", "T"], 4, "X"),
        "-write-interface with a value after =": (["-q", "-write-interface=X"] + NATIVE + ["-boot", "-R", "src/T", "T"],
                                                  3, "-write-interface=X"),
    }

    def test_arguments_out_of_the_compile_rules_shape_fail_naming_the_first(self):
        for name, (args, place, said) in self.PLACES.items():
            with self.subTest(arguments=name):
                run = self.run_compile(args)
                self.assertEqual((run.returncode, run.stderr), (
                    127, "launch: projects/p/h/A.v: the compile's argument %d, %s, is none that the compile rule "
                         "passes there\n" % (place, said)))
                self.assertFalse(self.record.exists(), "the compile ran")

    def test_a_last_argument_that_is_no_source_of_the_rule_fails_before_the_program_runs(self):
        for source, said in ((("src/T/A.vo",), "the compile's argument 13, src/T/A.vo, is none that the compile rule "
                                               "passes there"),
                             (("-l.v",), "the compile's argument 13, -l.v, is none that the compile rule passes there")):
            with self.subTest(source=source):
                run = self.run_compile(self.COMPILE_ARGS, source)
                self.assertEqual((run.returncode, run.stderr), (127, "launch: projects/p/h/A.v: %s\n" % said))
                self.assertFalse(self.record.exists(), "the compile ran")
        run = self.run_compile(["-q"], ())
        self.assertEqual((run.returncode, run.stderr), (
            127, "launch: projects/p/h/A.v: the compile's arguments end before the source, which the compile rule "
                 "passes last\n"))
        self.assertFalse(self.record.exists(), "the compile ran")

    # Compiles whose arguments do not start with compile -q: Rocq reads its arguments by position
    # (coqargs.ml:264-272), so a -q that another option takes as its value keeps no rcfile out.
    NO_Q = {"no -q": NATIVE + ["-boot", "-R", "src/T", "T"],
            "-q as the value of -w": ["-w", "-q"] + NATIVE + ["-boot", "-R", "src/T", "T"],
            "-q after the flags": NATIVE + ["-q", "-boot", "-R", "src/T", "T"],
            "-q after the load path's pairs": NATIVE + ["-boot", "-R", "src/T", "T", "-q"]}

    def test_a_compile_whose_arguments_do_not_start_with_q_fails_before_the_program_runs(self):
        for name, args, word in [(name, args, "compile") for name, args in self.NO_Q.items()] + [
                ("another command than compile", self.COMPILE_ARGS, "repl")]:
            with self.subTest(arguments=name):
                run = self.run_compile(args, word=word)
                self.assertEqual((run.returncode, run.stderr), (
                    127, "launch: projects/p/h/A.v: the compile's arguments do not start with compile -q, so Rocq "
                         "may load the user's rcfile, which this check does not read\n"))
                self.assertFalse(self.record.exists(), "the compile ran")

    def test_the_arguments_of_each_compile_that_the_tree_gives_today_pass(self):
        """Each theory's flags that the tree gives, rocq_theory's default (defs.bzl), each rocq_theory call's in the
        root BUCK and a unit's from buck2/gen/dune.py (dune's :standard), with each toolchain's declared flags
        (flags.bzl, and the rule records' stub toolchains' of make_rule_records.py: -w -stub-declared, and the fork's
        bare -write-interface), then DUNE_NATIVE_FLAGS and a load path as defs.bzl's compile action lays them, pass;
        so does a -w whose value is -l, which Rocq reads as warnings."""
        rocq_theory = next(node for node in ast.parse(RULES.read_text()).body
                           if isinstance(node, ast.FunctionDef) and node.name == "rocq_theory").args
        theories = [ast.literal_eval(dict(zip([a.arg for a in rocq_theory.args][-len(rocq_theory.defaults):],
                                              rocq_theory.defaults))["flags"])]
        calls = [node for node in ast.walk(ast.parse((ROOT / "BUCK").read_text()))
                 if isinstance(node, ast.Call) and getattr(node.func, "id", None) == "rocq_theory"]
        self.assertTrue(calls)
        theories += [ast.literal_eval(kw.value) for node in calls for kw in node.keywords if kw.arg == "flags"]
        theories += [bzl_constant(ROOT / "buck2" / "gen" / "dune.py", "STANDARD_FLAGS"), ["-q", "-w", "-l"]]
        stub = bzl_constant(HERE / "make_rule_records.py", "STUB_FLAGS")
        declared = [[]] + list(bzl_constant(FLAGS, "DECLARED_FLAGS").values())
        declared += list(ast.literal_eval(stub.split("=", 1)[1]).values())
        self.assertIn(["-write-interface"], declared)
        load_path = ["-boot", "-R", "tree/lib/coq/theories", "Corelib", "-Q", "tree/lib/coq/user-contrib/Stdlib",
                     "Stdlib", "-Q", "src/Dep", "Dep", "-R", "src/T", "T"]
        for flags in theories:
            for extra in declared:
                with self.subTest(flags=flags, declared=extra):
                    args = flags + extra + self.NATIVE + load_path
                    run = self.run_compile(args)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(self.recorded()["argv"], ["compile"] + args + ["src/T/A.v"])


if __name__ == "__main__":
    unittest.main()
