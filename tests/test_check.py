#!/usr/bin/env python3
"""tests/test_check.py: tests/check.sh's own harness, on a small tree with a stand-in rocq.

    python3 tests/test_check.py        (from the repository root; tests/check.sh runs it)

Each test copies tests/check.sh into a temporary tree that holds what the script requires (the .vo files of a built
tree, toolchain/allowed-axioms.txt, six positive controls, a negative control, two instance controls of
tests/instances/ that need no Rocq, and a tests/*.py of the same name for each one this tree has, each of which, but
the failing harness that tree(harness_fails=True) puts in tests/test_check.py, records its name in $STUB_DIR/ran and
exits 0), with this repository's tools/ for `python3 -m oft.check`, and a stand-in `rocq` first on PATH.  The tests
hold that the script:

  - runs at most its width of controls at once (oft check's width: OFT_JOBS, at most the CPUs it may run on), and more
    than one when the width allows it;
  - prints the controls in the order it starts them, when a later one ends first;
  - compiles each control's candidate and wrapper in the control's own folder, $WORK/<label>;
  - stops, as it did when it ran one control at a time, at a control whose own lines fail a command (set -e): the
    controls before it printed, then what the failing command printed, with its exit status, and nothing after it;
  - fails, when its own harness (this file) fails, with a FAIL line naming the harness's log, the log's last 40 lines
    quoted, the controls still run, and a non-zero exit status;
  - runs neither its own harness nor tests/mutate.py's in the public repository (GITHUB_REPOSITORY_ID 1430054678),
    with a line for each that says so, and runs both with this repository's id and with none, while the controls and
    tests/mutate.py run in every case.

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
# Each tests/*.py of the default tree is this stand-in, which records its name in $STUB_DIR/ran, so that a run says
# which of them the script ran, and exits 0 (tree(harness_fails=True) puts a failing harness in tests/test_check.py).
STUB = ("import os, sys\n"
        "with open(os.path.join(os.environ['STUB_DIR'], 'ran'), 'a', encoding='utf-8') as f:\n"
        "    f.write(os.path.basename(__file__) + '\\n')\n"
        "sys.exit(0)\n")
# The lines the tree's controls print before its instance controls, in start order
BEFORE_INSTANCES = (["PASS    toy/exit0/%s (holds)" % s for s in POSITIVE] +
                    ["REFUSED negative/axiom at axioms (Candidate.neg_axiom.Proof.cheat)"])


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


class Harness(unittest.TestCase):
    def tree(self, wait=False, dies=False, harness_fails=False):
        """A tree check.sh runs on.  wait: a_first's compile waits for b_second's to end.  dies: a negative control
        whose claim.yaml is a directory, so that its own lines fail at reading it (sed: read error).  harness_fails:
        the tree's tests/test_check.py prints 60 numbered lines and exits 1."""
        root = tempfile.mkdtemp(prefix="test-check-")
        self.addCleanup(shutil.rmtree, root, True)
        os.makedirs(os.path.join(root, "tests"))
        shutil.copy2(os.path.join(HERE, "check.sh"), os.path.join(root, "tests", "check.sh"))
        for name in os.listdir(HERE):
            if name.endswith(".py"):
                write(os.path.join(root, "tests", name), STUB)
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

    def run_check(self, root, width, repository_id=None):
        """check.sh in `root`, at width `width`, with GITHUB_REPOSITORY_ID set to `repository_id` or unset where that
        is None, whatever this harness's own environment holds: (its exit status, its output, the stand-in rocq's
        calls)."""
        env = dict(os.environ, PATH=os.path.join(root, "stub-bin") + os.pathsep + os.environ["PATH"],
                   STUB_DIR=os.path.join(root, "stub"), OFT_JOBS=str(width), TMPDIR=root)
        env.pop("GITHUB_REPOSITORY_ID", None)
        if repository_id is not None:
            env["GITHUB_REPOSITORY_ID"] = repository_id
        r = subprocess.run(["bash", "tests/check.sh"], cwd=root, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, timeout=600)
        log = os.path.join(root, "stub", "log")
        calls = []
        if os.path.exists(log):
            with open(log, encoding="utf-8") as f:
                calls = [json.loads(line) for line in f]
        return r.returncode, r.stdout, calls

    @staticmethod
    def at_once(calls):
        return max((c["at_once"] for c in calls if c["kind"] == "candidate"), default=0)

    @staticmethod
    def ran(root):
        """The tests/*.py of the tree the script ran, in the order it ran them (each stand-in of the default tree
        records its name; the failing harness of tree(harness_fails=True) records none)."""
        path = os.path.join(root, "stub", "ran")
        if not os.path.exists(path):
            return []
        with open(path, encoding="utf-8") as f:
            return f.read().split()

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
        self.assertIn("positive controls passed: 6 of 6; negative controls refused as claimed: 1 of 1; instance "
                      "controls as claimed: 2 of 2; mutation controls: caught", out)

    def test_a_width_of_one_runs_one_control_at_a_time(self):
        root = self.tree()
        rc, out, calls = self.run_check(root, 1)
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.at_once(calls), 1, calls)

    def test_each_compile_runs_in_its_controls_own_folder(self):
        root = self.tree()
        rc, out, calls = self.run_check(root, 2)
        self.assertEqual(rc, 0, out)
        labels = ["pos_toy_exit0_%s_holds" % s for s in POSITIVE] + ["neg_axiom"]
        for label in labels:
            mine = [c for c in calls if os.path.basename(c["cwd"]) == label]
            self.assertEqual(sorted(c["kind"] for c in mine), ["candidate", "wrapper"], (label, calls))
        self.assertEqual(len(calls), 2 * len(labels), calls)
        for c in calls:
            self.assertNotEqual(os.path.realpath(c["cwd"]), os.path.realpath(root), c)

    def test_a_control_whose_own_lines_fail_stops_the_script_as_one_at_a_time_did(self):
        """The serial loops' own behaviour, which main's script has too, but for this script's harness line."""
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

    def test_the_public_repository_runs_the_controls_without_the_two_harnesses(self):
        """check.sh tells the public repository by GITHUB_REPOSITORY_ID: there it runs neither its own harness nor
        mutate.py's, and prints a line for each that says so; with this repository's id, and with none (a run by
        hand, and the release gate's pod), it runs both.  The controls and tests/mutate.py run everywhere, and on this
        tree, whose stand-ins pass, the script passes in all three."""
        harnesses = ["test_check.py", "test_mutate.py"]
        for repository_id in (None, INTERNAL, PUBLIC):
            with self.subTest(repository_id=repository_id):
                root = self.tree()
                rc, out, _ = self.run_check(root, 1, repository_id)
                self.assertEqual(rc, 0, out)
                skipped = repository_id == PUBLIC
                lines = out.splitlines()
                for line in (HARNESS, MUTATE_HARNESS):
                    self.assertEqual(line in lines, not skipped, out)
                self.assertEqual([l for l in lines if l.startswith("SKIP")], SKIPPED if skipped else [], out)
                ran = self.ran(root)
                self.assertEqual([n for n in ran if n in harnesses], [] if skipped else harnesses, ran)
                # on this tree the controls, the mutation controls and the verdict are the same wherever it runs
                self.assertIn("mutate.py", ran)
                self.assertIn("positive controls passed: 6 of 6; negative controls refused as claimed: 1 of 1; "
                              "instance controls as claimed: 2 of 2; mutation controls: caught", out)


if __name__ == "__main__":
    unittest.main()
