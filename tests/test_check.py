#!/usr/bin/env python3
"""tests/test_check.py: tests/check.sh's own harness, on a small tree with a stand-in rocq.

    python3 tests/test_check.py        (from the repository root; tests/check.sh runs it)

Each test copies tests/check.sh into a temporary tree that holds what the script requires (the .vo files of a built
tree, toolchain/allowed-axioms.txt, six positive controls, a negative control, two instance controls of
tests/instances/ that need no Rocq, and a tests/*.py of the same name for each one this tree has, each of which, but
the failing harness that tree(harness_fails=True) puts in tests/test_check.py, records its name and arguments in
$STUB_DIR/scripts and exits 0), with this repository's tools/ for `python3 -m oft.check`, and a stand-in `rocq` first
on PATH.  The tests hold that the script:

  - runs at most its width of controls at once (oft check's width: OFT_JOBS, at most the CPUs it may run on), and more
    than one when the width allows it;
  - prints the controls in the order it starts them, when a later one ends first;
  - compiles each control's candidate and wrapper in the control's own folder, $WORK/<label>;
  - stops at a control whose own lines fail a command (set -e): the
    controls before it printed, then what the failing command printed, with its exit status, and nothing after it;
  - fails, when its own harness (this file) fails, with a FAIL line naming the harness's log, the log's last 40 lines
    quoted, the controls still run, and a non-zero exit status;
  - with no --part, prints its harness's line, the controls', mutate.py's harness's, then the closing line with every
    count and the verdict, and runs tests/mutate.py with no argument;
  - with --part build+controls, runs its harness and every control, and neither tests/test_mutate.py nor
    tests/mutate.py, and closes with the part's name and the controls' counts alone;
  - with --part mutate:K/M, runs no control and not its own harness, and needs neither the .vo files nor the
    allowlist: tests/test_mutate.py in part 0 alone, and `tests/mutate.py --part K/M`, and closes with the part's name
    and the mutation outcome alone, which fails the script when mutate.py fails;
  - refuses any other --part, and --rocqchk or --full with a mutate part (which runs no control to re-check), with
    exit status 2 before it runs anything;
  - runs neither its own harness nor tests/mutate.py's in the public repository (GITHUB_REPOSITORY_ID 1430054678),
    with a line for each that says so, and runs both with this repository's id and with none, while the controls and
    tests/mutate.py run in every case; a part prints that line only for the harness the part runs.

No test depends on how fast a process runs: the stand-in counts the candidate compiles running when one starts (a file
each, under $STUB_DIR/running), and the first control's compile waits until the second's has ended (a file under
$STUB_DIR/ended), so the order of their ends is fixed and, with a width of two or more, both run at once.
"""
import json
import os
import shutil
import subprocess
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)

# The stand-in for each tests/*.py: it appends its name and its arguments, as a JSON list, to $STUB_DIR/scripts, and
# exits with the status given here
SCRIPT = r'''import json, os, sys
with open(os.path.join(os.environ["STUB_DIR"], "scripts"), "a") as log:
    log.write(json.dumps([os.path.basename(sys.argv[0])] + sys.argv[1:]) + "\n")
sys.exit(%d)
'''

# The stand-in rocq.  `rocq dep -sort ... FILES` prints the files.  `rocq compile ... FILE` appends a line of JSON to
# $STUB_DIR/log: the file, the kind (candidate or wrapper), the working directory and, for a candidate, the most
# candidate compiles it saw running at once, itself included (when it starts, and again after it waits).  A candidate
# `STUB-NAME <name>` marks its start and its end with files, and writes its log line before its end mark, so that a
# candidate that waits for that mark logs after it: the log's order of candidates is the order the waits fix.  One
# whose text names `STUB-AFTER-START <name>` waits until that candidate has started, and one that names
# `STUB-AFTER-END <name>` until it has ended; at most 120 s, then it records `waited_out`.  For a wrapper it writes
# ./assumptions.out: the candidate's `STUB-AXIOM <name>` as an axiom, else "Closed under the global context".
ROCQ = r'''#!/usr/bin/env python3
import json, os, re, sys, time
args = sys.argv[1:]
if args[0] == "dep":
    print(" ".join(a for a in args if a.endswith(".v")))
    sys.exit(0)
assert args[0] == "compile", args
state = os.environ["STUB_DIR"]
f = args[-1]
record = {"file": f, "cwd": os.getcwd()}
if os.path.basename(f) == "Wrapper.v":
    cand = next(args[i - 1] for i, a in enumerate(args) if a.startswith("Candidate.") and args[i - 2] == "-Q")
    label = next(a for a in args if a.startswith("Candidate.")).split(".", 1)[1]
    main = [p for p in ("Proof.v", "Refutation.v") if os.path.exists(os.path.join(cand, p))][0]
    axiom = re.search(r"STUB-AXIOM (\w+)", open(os.path.join(cand, main)).read())
    with open("assumptions.out", "w") as out:
        out.write("Axioms:\nCandidate.%s.Proof.%s : False\n" % (label, axiom.group(1)) if axiom
                  else "Closed under the global context\n")
    record["kind"] = "wrapper"
else:
    text = open(f).read()
    running_dir = os.path.join(state, "running")
    running = os.path.join(running_dir, str(os.getpid()))
    open(running, "w").close()
    record.update(kind="candidate", at_once=len(os.listdir(running_dir)))
    name = re.search(r"STUB-NAME (\w+)", text)
    if name:
        open(os.path.join(state, "started", name.group(1)), "w").close()
    for mark, folder in (("STUB-AFTER-START", "started"), ("STUB-AFTER-END", "ended")):
        other = re.search(mark + r" (\w+)", text)
        if not other:
            continue
        stop = time.monotonic() + 120
        while not os.path.exists(os.path.join(state, folder, other.group(1))):
            if time.monotonic() > stop:
                record["waited_out"] = True
                break
            time.sleep(0.01)
        record["at_once"] = max(record["at_once"], len(os.listdir(running_dir)))
    os.remove(running)
with open(os.path.join(state, "log"), "a") as log:
    log.write(json.dumps(record) + "\n")
# a candidate's end mark comes after its log line (the comment above says why)
if record["kind"] == "candidate" and name:
    open(os.path.join(state, "ended", name.group(1)), "w").close()
'''

# The positive controls, in the order check.sh starts them.  With `wait`, b_second waits until a_first has started
# and a_first until b_second has ended: both run at once, and b_second ends first, whichever process starts first.
POSITIVE = ["a_first", "b_second", "c", "d", "e", "f"]
# Each positive and negative control's folder under $WORK, where its candidate and its wrapper compile
LABELS = ["pos_toy_exit0_%s_holds" % s for s in POSITIVE] + ["neg_axiom"]
# The lines check.sh prints for its own harness test and for tests/mutate.py's; in the default tree both are
# stand-ins that pass.  Where the harnesses do not run, the script prints a SKIP line for each instead (check.sh,
# harness_runs).
HARNESS = "PASS    tests/test_check.py (this script's harness)"
MUTATE_HARNESS = "PASS    tests/test_mutate.py (mutate.py's harness)"
WHY_SKIPPED = ": the public repository runs the controls alone; this repository's CI runs this harness"
SKIPPED = ["SKIP    tests/test_check.py (this script's harness)" + WHY_SKIPPED,
           "SKIP    tests/test_mutate.py (mutate.py's harness)" + WHY_SKIPPED]
# the two repository ids check.sh tells apart: the public repository's, where the harnesses do not run, and this one's
PUBLIC, INTERNAL = "1430054678", "1425069221"
# The lines the tree's controls print before its instance controls, in start order
BEFORE_INSTANCES = (["PASS    toy/exit0/%s (holds)" % s for s in POSITIVE] +
                    ["REFUSED negative/axiom at axioms (Candidate.neg_axiom.Proof.cheat)"])
# The controls' counts on the tree, as the closing line gives them
COUNTS = ("positive controls passed: 6 of 6; negative controls refused as claimed: 1 of 1; instance controls as "
          "claimed: 2 of 2")
BEHAVE = "check.sh: all controls behave"


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


class Harness(unittest.TestCase):
    # default_run's answer, once a test has asked for it
    DEFAULT_RUN = None

    def tree(self, wait=False, dies=False, harness_fails=False, mutate_fails=False, cleanup=None):
        """A tree check.sh runs on.  wait: a_first's compile waits for b_second's to end.  dies: a negative control
        whose claim.yaml is a directory, so that its own lines fail at reading it (sed: read error).  harness_fails:
        the tree's tests/test_check.py prints 60 numbered lines and exits 1.  mutate_fails: the tree's tests/mutate.py
        exits 1.  cleanup: what registers the tree's removal, the test's own addCleanup where it is None."""
        root = tempfile.mkdtemp(prefix="test-check-")
        (cleanup or self.addCleanup)(shutil.rmtree, root, True)
        os.makedirs(os.path.join(root, "tests"))
        shutil.copy2(os.path.join(HERE, "check.sh"), os.path.join(root, "tests", "check.sh"))
        for name in os.listdir(HERE):
            if name.endswith(".py"):
                write(os.path.join(root, "tests", name), SCRIPT % 0)
        if mutate_fails:
            write(os.path.join(root, "tests", "mutate.py"), SCRIPT % 1)
        if harness_fails:
            write(os.path.join(root, "tests", "test_check.py"),
                  "import sys\nfor i in range(1, 61):\n    print('harness line %d' % i)\nsys.exit(1)\n")
        os.symlink(os.path.join(REPO, "tools"), os.path.join(root, "tools"))
        write(os.path.join(root, "toolchain", "allowed-axioms.txt"), "# allowed\nStdlib.Logic.Classical_Prop.classic\n")
        for vo in ("theories/Shapes.vo", "theories/Images.vo", "tests/toy/exit0/Statements.vo",
                   "tests/toy/exit0/Images.vo"):
            write(os.path.join(root, "_build", "default", vo), "")
        for stmt in POSITIVE:
            text = "(* STUB-NAME %s *)\n" % stmt
            if wait and stmt == "a_first":
                text += "(* STUB-AFTER-END b_second *)\n"
            if wait and stmt == "b_second":
                text += "(* STUB-AFTER-START a_first *)\n"
            write(os.path.join(root, "tests", "proofs", "toy", "exit0", stmt, "Proof.v"), text)
        neg = os.path.join(root, "tests", "negative", "axiom")
        write(os.path.join(neg, "Proof.v"), "(* STUB-AXIOM cheat *)\n")
        write(os.path.join(neg, "claim.yaml"), "claims: toy/exit0/plain_halts\ntheorem: plain_halts_holds\n"
              "refused_at: axioms\nbecause: Candidate.neg_axiom.Proof.cheat\n")
        if dies:
            dead = os.path.join(root, "tests", "negative", "dies")
            write(os.path.join(dead, "Proof.v"), "\n")
            os.makedirs(os.path.join(dead, "claim.yaml"))
        for name in ("no_lemma", "no_lemma_required"):
            shutil.copytree(os.path.join(HERE, "instances", name), os.path.join(root, "tests", "instances", name))
        write(os.path.join(root, "stub-bin", "rocq"), ROCQ)
        os.chmod(os.path.join(root, "stub-bin", "rocq"), 0o755)
        for d in ("running", "started", "ended"):
            os.makedirs(os.path.join(root, "stub", d))
        return root

    def run_check(self, root, width, *args, repository_id=None):
        """check.sh in `root`, at width `width`, with the arguments `args`, and GITHUB_REPOSITORY_ID set to
        `repository_id` or unset where that is None, whatever this harness's own environment holds: (its exit status,
        its output, the stand-in rocq's calls)."""
        env = dict(os.environ, PATH=os.path.join(root, "stub-bin") + os.pathsep + os.environ["PATH"],
                   STUB_DIR=os.path.join(root, "stub"), OFT_JOBS=str(width), TMPDIR=root)
        env.pop("GITHUB_REPOSITORY_ID", None)
        if repository_id is not None:
            env["GITHUB_REPOSITORY_ID"] = repository_id
        r = subprocess.run(["bash", "tests/check.sh", *args], cwd=root, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, timeout=600)
        log = os.path.join(root, "stub", "log")
        calls = []
        if os.path.exists(log):
            with open(log, encoding="utf-8") as f:
                calls = [json.loads(line) for line in f]
        return r.returncode, r.stdout, calls

    def default_run(self):
        """check.sh with no argument at a width of 2 on a tree() of its own, run once for the tests that read it: (the
        tree, which stays until the class ends, its exit status, its output, the stand-in rocq's calls)."""
        cls = type(self)
        if cls.DEFAULT_RUN is None:
            root = self.tree(cleanup=cls.addClassCleanup)
            cls.DEFAULT_RUN = (root, *self.run_check(root, 2))
        return cls.DEFAULT_RUN

    @staticmethod
    def scripts(root):
        """The tree's tests/*.py that ran, in order, each with its arguments."""
        log = os.path.join(root, "stub", "scripts")
        if not os.path.exists(log):
            return []
        with open(log, encoding="utf-8") as f:
            return [json.loads(line) for line in f]

    def assert_controls_then(self, out, rest):
        """out is the harness's line, then every control's line in start order, then the lines of rest."""
        lines = out.splitlines()
        want = [HARNESS] + BEFORE_INSTANCES
        self.assertEqual(lines[:len(want)], want, out)
        self.assertTrue(lines[len(want)].startswith("PASS    instances/no_lemma: "), out)
        self.assertTrue(lines[len(want) + 1].startswith("REFUSED instances/no_lemma_required at missing"), out)
        self.assertEqual(lines[len(want) + 2:], rest, out)

    @staticmethod
    def at_once(calls):
        return max((c["at_once"] for c in calls if c["kind"] == "candidate"), default=0)

    def test_controls_run_up_to_the_width_at_once_and_print_in_start_order(self):
        # OFT_JOBS=2 is clamped to the CPUs this process may run on (check._jobs): one CPU runs one at a time
        if len(os.sched_getaffinity(0)) < 2:
            self.skipTest("one CPU: a width of 2 is 1 here; test_a_width_of_one_runs_one_control_at_a_time holds it")
        root = self.tree(wait=True)
        rc, out, calls = self.run_check(root, 2)
        self.assertFalse([c for c in calls if c.get("waited_out")], "a_first never ran beside b_second: %s" % calls)
        self.assertEqual(self.at_once(calls), 2, calls)
        self.assertEqual(rc, 0, out)
        ended = [os.path.basename(c["cwd"]) for c in calls if c["kind"] == "candidate"]
        self.assertLess(ended.index("pos_toy_exit0_b_second_holds"), ended.index("pos_toy_exit0_a_first_holds"),
                        "b_second ended before a_first: %s" % calls)
        lines = [l for l in out.splitlines() if l.startswith(("PASS", "REFUSED", "FAIL", "BROKEN"))]
        want = [HARNESS] + BEFORE_INSTANCES
        self.assertEqual(lines[:len(want)], want, out)
        self.assertTrue(lines[len(want)].startswith("PASS    instances/no_lemma: "), out)
        self.assertTrue(lines[len(want) + 1].startswith("REFUSED instances/no_lemma_required at missing"), out)
        self.assertIn(COUNTS + "; mutation controls: caught", out)

    def test_a_width_of_one_runs_one_control_at_a_time(self):
        root = self.tree()
        rc, out, calls = self.run_check(root, 1)
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.at_once(calls), 1, calls)

    def test_each_compile_runs_in_its_controls_own_folder(self):
        root, rc, out, calls = self.default_run()
        self.assertEqual(rc, 0, out)
        for label in LABELS:
            mine = [c for c in calls if os.path.basename(c["cwd"]) == label]
            self.assertEqual(sorted(c["kind"] for c in mine), ["candidate", "wrapper"], (label, calls))
        self.assertEqual(len(calls), 2 * len(LABELS), calls)
        for c in calls:
            self.assertNotEqual(os.path.realpath(c["cwd"]), os.path.realpath(root), c)

    def test_a_control_whose_own_lines_fail_stops_the_script_after_the_controls_before_it(self):
        """A control whose own lines fail a command stops the script (set -e), the controls before it printed."""
        root = self.tree(dies=True)
        rc, out, _ = self.run_check(root, 2)
        self.assertNotEqual(rc, 0, out)
        lines = [l for l in out.splitlines() if l != HARNESS]
        self.assertEqual(lines[:len(BEFORE_INSTANCES)], BEFORE_INSTANCES, out)
        self.assertTrue(lines[len(BEFORE_INSTANCES)].startswith("sed: "), out)
        self.assertEqual(len(lines), len(BEFORE_INSTANCES) + 1, out)

    def test_a_failing_harness_fails_the_script_with_its_last_40_lines(self):
        """check.sh's own harness branch: a FAIL line naming its log, the log's last 40 lines quoted, the controls
        still run, and the script's exit status not 0."""
        root = self.tree(harness_fails=True)
        rc, out, _ = self.run_check(root, 1)
        self.assertNotEqual(rc, 0, out)
        self.assertIn("FAIL    tests/test_check.py (this script's harness); see ", out)
        self.assertNotIn(HARNESS, out)
        quoted = [l for l in out.splitlines() if l.startswith("  | harness line ")]
        self.assertEqual(quoted, ["  | harness line %d" % i for i in range(21, 61)], out)
        self.assertIn("positive controls passed: 6 of 6", out)

    def test_a_run_with_no_part_prints_every_line_and_runs_both_harnesses_and_mutate_py_with_no_argument(self):
        root, rc, out, _ = self.default_run()
        self.assertEqual(rc, 0, out)
        self.assert_controls_then(out, [MUTATE_HARNESS, COUNTS + "; mutation controls: caught", BEHAVE])
        self.assertEqual(self.scripts(root), [["test_check.py"], ["test_mutate.py"], ["mutate.py"]])

    def test_part_build_and_controls_runs_every_control_and_no_mutation(self):
        root = self.tree()
        rc, out, calls = self.run_check(root, 2, "--part", "build+controls")
        self.assertEqual(rc, 0, out)
        self.assert_controls_then(out, ["part build+controls: " + COUNTS, BEHAVE])
        self.assertEqual(sorted((os.path.basename(c["cwd"]), c["kind"]) for c in calls),
                         sorted((label, kind) for label in LABELS for kind in ("candidate", "wrapper")), calls)
        self.assertEqual(self.scripts(root), [["test_check.py"]])

    def test_part_mutate_runs_no_control_and_needs_no_build(self):
        """mutate.py's harness in part 0 alone, then mutate.py's own part; with no _build and no allowlist."""
        for part, harness in (("0/3", [MUTATE_HARNESS]), ("2/3", [])):
            with self.subTest(part=part):
                root = self.tree()
                shutil.rmtree(os.path.join(root, "_build"))
                os.remove(os.path.join(root, "toolchain", "allowed-axioms.txt"))
                rc, out, calls = self.run_check(root, 2, "--part", "mutate:" + part)
                self.assertEqual(rc, 0, out)
                self.assertEqual(out.splitlines(),
                                 harness + ["part mutate:%s: mutation controls: caught" % part, BEHAVE])
                self.assertEqual(calls, [])
                self.assertEqual(self.scripts(root),
                                 [["test_mutate.py"]] * len(harness) + [["mutate.py", "--part", part]])

    def test_a_mutate_part_fails_when_mutate_py_fails(self):
        root = self.tree(mutate_fails=True)
        rc, out, _ = self.run_check(root, 1, "--part", "mutate:1/2")
        self.assertEqual(rc, 1, out)
        self.assertEqual(out.splitlines()[0], "part mutate:1/2: mutation controls: FAILED", out)
        self.assertTrue(out.splitlines()[1].startswith("check.sh: FAILED (work files kept in "), out)

    def test_a_bad_part_is_a_usage_error_before_anything_runs(self):
        root = self.tree()
        for args in (["--part"], ["--part", ""], ["--part="], ["--part", "controls"], ["--part", "build"],
                     ["--part", "mutate"], ["--part", "mutate:"], ["--part", "mutate:1"], ["--part", "mutate:3/3"],
                     ["--part", "mutate:4/3"], ["--part", "mutate:0/0"], ["--part", "mutate:-1/3"],
                     ["--part", "mutate:01/3"], ["--part", "mutate:1/03"], ["--part", "mutate:1/3x"],
                     ["--part", "mutate:a/b"], ["--part", "mutate:100000000000000000000/3"],
                     ["--part", "mutate:0/3", "--full"], ["--rocqchk", "--part=mutate:0/3"]):
            with self.subTest(args=args):
                rc, out, calls = self.run_check(root, 1, *args)
                self.assertEqual(rc, 2, out)
                self.assertEqual(calls, [])
                self.assertEqual(self.scripts(root), [])

    def test_the_public_repository_runs_the_controls_without_the_two_harnesses(self):
        """check.sh tells the public repository by GITHUB_REPOSITORY_ID: there it runs neither its own harness nor
        mutate.py's, and prints a line for each that says so; with this repository's id, and with none (a run by
        hand, and the release gate's pod), it runs both.  The controls and tests/mutate.py run everywhere, and on this
        tree, whose stand-ins pass, the script passes in all three."""
        harnesses = ["test_check.py", "test_mutate.py"]
        for repository_id in (None, INTERNAL, PUBLIC):
            with self.subTest(repository_id=repository_id):
                root = self.tree()
                rc, out, _ = self.run_check(root, 1, repository_id=repository_id)
                self.assertEqual(rc, 0, out)
                skipped = repository_id == PUBLIC
                lines = out.splitlines()
                for line in (HARNESS, MUTATE_HARNESS):
                    self.assertEqual(line in lines, not skipped, out)
                self.assertEqual([l for l in lines if l.startswith("SKIP")], SKIPPED if skipped else [], out)
                ran = [script[0] for script in self.scripts(root)]
                self.assertEqual([n for n in ran if n in harnesses], [] if skipped else harnesses, ran)
                # on this tree the controls, the mutation controls and the verdict are the same wherever it runs
                self.assertIn("mutate.py", ran)
                self.assertIn(COUNTS + "; mutation controls: caught", out)

    def test_in_the_public_repository_a_part_skips_only_the_harness_it_runs(self):
        """A part runs at most one harness, build+controls this script's and mutate:0/M mutate.py's.  In the public
        repository it prints that harness's SKIP line alone, runs the rest of its part, and passes on this tree."""
        for part, skipped, scripts in (("build+controls", [SKIPPED[0]], []),
                                       ("mutate:0/2", [SKIPPED[1]], [["mutate.py", "--part", "0/2"]]),
                                       ("mutate:1/2", [], [["mutate.py", "--part", "1/2"]])):
            with self.subTest(part=part):
                root = self.tree()
                rc, out, _ = self.run_check(root, 1, "--part", part, repository_id=PUBLIC)
                self.assertEqual(rc, 0, out)
                self.assertEqual([l for l in out.splitlines() if l.startswith("SKIP")], skipped, out)
                self.assertEqual(self.scripts(root), scripts)


if __name__ == "__main__":
    unittest.main()
