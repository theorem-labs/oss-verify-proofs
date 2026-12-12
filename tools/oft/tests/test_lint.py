"""Every rule of `oft lint`, each with a planted positive that must fail it,
and the clean fixture and this repository itself, which must pass."""
import contextlib
import datetime
import glob
import hashlib
import html
import io
import json
import multiprocessing
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import textwrap
import time
import types
import unittest
from unittest import mock

from oft import (check, deviation, disclosure, facts, generate, layout, lint, names, nsrename, paths, port,
                 release_tree, rules, schema, shapes, symbols, unitmodel, urls, yamlio)
from oft.tests import helpers, test_release_tree
from oft.tests.helpers import (COLLECT_STEP, FIXTURE, FIXTURE_RECIPE, INTERNAL, NEXT_RECIPE, OTHER_OWN_RECIPE,
                               OUTSIDE_LINE, OWN_RECIPE, PIP_WHEELS, PUBLIC, PYCACHE, REPO, WHERE,
                               WHOLE_TREE_LINT_STEP, Tree, TreeCopy, add_build_record, add_findings, archive_pins,
                               build_record, edit, errors, fork_build, git_repo, later_release, older_shape,
                               own_recipe, port_built, recipe_built_zlib, recipe_file, recipe_only_rebuild, recount,
                               rename_namespace, rules_of, tree)
from oft.tests.test_classifier_images import with_images
from oft.tests.test_deviation import NO_TLS, PIN, write_release
from oft.tests.test_facts_review_gate import evaluate
from oft.tests.test_layout import old_layout_tree
from oft.tests.test_lint_provenance_path import LIB, Trees, copied, judged, proof, put_entries, wheres
from oft.tests.test_release_tree import add_proof, copy_harness

# pr.yml's job that calls the model gateway's jobs (gateway-model-group.yml): in a merge queue group alone
GATEWAY_MODEL_JOB = "gateway_model"


def pr_yml_jobs(test):
    """The jobs of .github/workflows/pr.yml, each step that runs a script of .github/scripts/pr/ given that script's
    text (helpers.with_scripts); the test is skipped where there is none, as in the runner image, whose build runs
    these tests with tools/oft alone (toolchain/runner.Dockerfile)."""
    path = os.path.join(REPO, ".github", "workflows", "pr.yml")
    if not os.path.exists(path):
        test.skipTest("no .github/workflows/pr.yml beside tools/oft")
    return helpers.with_scripts(yamlio.load_file(path))["jobs"]


class Clean(unittest.TestCase):
    def test_fixture_is_clean(self):
        with tree() as t:
            self.assertEqual([str(f) for f in t.lint()], [])

    # pr.yml's tests job always sets OFT_SKIP_REPOSITORY_LINT=1, and its pool lists this test as skipped: the
    # whole_tree_lint job runs it, with OFT_SKIP_REPOSITORY_LINT=0, in every run that starts the slow jobs (the reach
    # step's fast filter: a merge queue group, an unchecked push to main and a pull request of the public repository;
    # TestsJobCheckout).  On a pull request of this repository the lint job has run the same code over the change, with
    # --changed and --pr-kind on top, and, into main, with --changed-only, which reads every file the change touches
    # and leaves every other file the verdict it has at the base; the merge queue group's own run is where this test
    # runs for it.
    @unittest.skipIf(os.environ.get("OFT_SKIP_REPOSITORY_LINT") == "1",
                     "pr.yml runs it in its whole_tree_lint job alone")
    def test_this_repository_is_clean(self):
        """Every finding fails but an expired licence-pending entry's: no pull request's lint fails on one that its
        change does not touch, so this test prints it instead, and the release cut stays the hard stop."""
        found = lint.run(REPO, skeleton=True)
        for f in found:
            if lint.is_expired(f):
                print("expired %s" % f)
        self.assertEqual([str(f) for f in found if not lint.is_expired(f)], [])
        self.assertGreater(len(lint.walk(REPO)), 20, "examined almost nothing")

    def test_a_scan_that_examines_nothing_fails(self):
        with tempfile.TemporaryDirectory() as d:
            self.assertEqual(rules_of(lint.run(d, skeleton=True)), ["paths"])

    def test_a_git_worktree_skips_what_gitignore_excludes(self):
        """In a `git worktree` checkout .git is a file, not a directory; ignored files are still not linted."""
        with tree() as t, tempfile.TemporaryDirectory() as d:
            t.write(".gitignore", "*.pyc\n")
            git = ["git", "-c", "user.name=t", "-c", "user.email=t@t", "-C"]
            subprocess.run(git + [t.root, "init", "-q"], check=True)
            subprocess.run(git + [t.root, "add", "-A"], check=True)
            subprocess.run(git + [t.root, "commit", "-q", "-m", "fixture"], check=True)
            wt = os.path.join(d, "wt")
            subprocess.run(git + [t.root, "worktree", "add", "-q", "--detach", wt], check=True)
            with open(os.path.join(wt, "tools.pyc"), "w") as f:
                f.write("x")
            self.assertTrue(os.path.isfile(os.path.join(wt, ".git")))
            self.assertNotIn("tools.pyc", lint.walk(wt))
            self.assertIn(".gitignore", lint.walk(wt))


class TestsJobCheckout(unittest.TestCase):
    """pr.yml's whole_tree_lint job runs the whole-tree lint test (test_this_repository_is_clean,
    OFT_SKIP_REPOSITORY_LINT=0) alone, on the whole tree, and starts exactly where that test is the check of record:
    where the plan answers repository_lint, which its fast filter does in every run that starts the slow jobs (a merge
    queue group, a push to main that no merge queue run checked, and every pull request of
    theorem-labs/oss-verify-proofs, whose main merges with no queue; Dispatch issue OSSV-737, R6 and R10).  On a pull
    request of this repository it does not run: the merge queue group's run is that check, and a change that breaks the
    whole-tree lint fails the group and takes the head out of the queue.  The tests and enroll_publish_tests jobs start
    on their own answers, so where it starts they run beside it (step 1 of that issue's design, as OSSV-276's architect
    chose on 2026-11-23).  No other job runs that test or takes the whole tree for it: the tests job
    (OFT_SKIP_REPOSITORY_LINT=1, whose pool lists the test as skipped) and the enroll_publish_tests job always check out
    every file but the proof libraries of both layouts (proofs/*/*/lib/ and projects/*/*/proofs/lib/), with plan's own
    checkout inputs: the whole-tree lint test is the one that reads a proof library, so a job that skips it need not
    wait for the 4.56 GB of them.  Those two take 4 cores, the size Dispatch issue OSSV-737 measured for them."""
    LINTED = "needs.plan.outputs.repository_lint == 'true'"
    # the tests job's guard, which every job that once waited for lint keeps: !cancelled(), plan's own result and its
    # hold, which skips a draft
    GUARD = "!cancelled() && needs.plan.result == 'success' && needs.plan.outputs.hold != 'draft'"
    SPARSE = ("filter", "sparse-checkout-cone-mode", "sparse-checkout")
    # the condition of the steps for the publishing tools' tests: they run only where tools/publish/tests is
    PUBLISH_TESTS = "hashFiles('head/tools/publish/tests/*.py') != ''"
    # the job that runs the whole-tree lint test, and the two jobs of the other tests of tools/, each with the plan's
    # answer that routes it
    WHOLE = "whole_tree_lint"
    PARTIAL = {"tests": "tests", "enroll_publish_tests": "enroll_publish_tests"}

    def setUp(self):
        self.jobs = pr_yml_jobs(self)

    @staticmethod
    def checkouts(job):
        return [s for s in job["steps"] if s.get("uses", "").startswith("actions/checkout@")]

    def test_whole_tree_lint_runs_the_whole_tree_test_alone_and_starts_on_linted(self):
        """whole_tree_lint starts on LINTED, behind the tests job's guard, and its last step runs the whole-tree test
        alone, by its id, from tools/ (OFT_SKIP_REPOSITORY_LINT=0), in no pool, through outcome_record.py, the runner
        of the pool's classes, so that the log gives the test's outcome and its seconds; the tests job's pool skips
        that test wherever it runs; no other step sets the variable; and the other two jobs start on their own answers
        alone, never on LINTED, on 4 cores.  A whole_tree_lint that ran the other tests of the tools again, or ran its
        test with plain `python -m unittest`, or a tests or enroll_publish_tests job that did not start where it
        does, fails here."""
        whole = self.jobs[self.WHOLE]
        self.assertEqual(whole["needs"], ["plan"])
        self.assertEqual(" ".join(whole["if"].split()), "${{ %s && %s }}" % (self.GUARD, self.LINTED))
        self.assertEqual(whole["runs-on"], "ubuntu-24.04-16core")
        self.assertEqual([s.get("name") for s in whole["steps"] if "run" in s],
                         ["the object store this checkout starts from",
                          "the wheels tools/oft/requirements.txt pins, from PyPI, where no run kept them",
                          "the tools' dependencies (PyYAML, idna), hash-pinned, at this change",
                          WHOLE_TREE_LINT_STEP])
        clean = whole["steps"][-1]
        self.assertEqual(clean["name"], WHOLE_TREE_LINT_STEP)
        # no -B, and the bytecode under the runner's temp folder (tools/oft/README.md, "Python's bytecode")
        self.assertEqual((clean["working-directory"], clean["env"], clean["run"]),
                         ("head/tools", {"OFT_SKIP_REPOSITORY_LINT": "0", "PYTHONPYCACHEPREFIX": PYCACHE},
                          "python oft/tests/outcome_record.py "
                          "oft.tests.test_lint.Clean.test_this_repository_is_clean"))
        # the test the step names by its id is this module's, and the runner it names by its path is beside this file
        self.assertTrue(callable(getattr(Clean, "test_this_repository_is_clean", None)))
        self.assertTrue(os.path.isfile(os.path.join(os.path.dirname(os.path.abspath(__file__)), "outcome_record.py")))
        pool = next(s for s in self.jobs["tests"]["steps"]
                    if s.get("run") == "python -m oft.tests.parallel --weights oft/tests/class-times.tsv")
        self.assertEqual(pool["env"]["PYTHONPYCACHEPREFIX"], PYCACHE)
        self.assertEqual(pool["working-directory"], "head/tools")
        skips = {(name, s.get("name")): s["env"]["OFT_SKIP_REPOSITORY_LINT"]
                 for name, job in self.jobs.items() for s in job.get("steps", [])
                 if "OFT_SKIP_REPOSITORY_LINT" in (s.get("env") or {})}
        self.assertEqual(skips, {(self.WHOLE, WHOLE_TREE_LINT_STEP): "0", ("tests", pool["name"]): "1"})
        for name, answer in self.PARTIAL.items():
            with self.subTest(job=name):
                self.assertEqual(" ".join(self.jobs[name]["if"].split()),
                                 "${{ %s && needs.plan.outputs.%s == 'true' }}" % (self.GUARD, answer))
                self.assertEqual(self.jobs[name]["runs-on"], "ubuntu-24.04-4core")

    def head_checkouts(self, job):
        """The checkouts of `job` into head, the change's own path.  A checkout into a path of its own (the publishing
        tools' reviewed ofts, the released units tools/budgetwit's tests read) is apart; one into head is counted, with
        an `if:` or without."""
        return [s["with"] for s in self.checkouts(job) if s["with"].get("path") == "head"]

    def test_the_whole_tree_is_checked_out_exactly_when_it_is_linted(self):
        """whole_tree_lint restores main's object store and checks out the whole head, plus the base's guard when
        narrowing is active. The tests and enroll_publish_tests jobs always take plan's sparse set and filter and
        restore no object store (each job restores the wheels of its pip install, helpers.PIP_WHEELS, not the tree).
        No test job's checkout of head/ has an `if:`, so exactly one runs in each. The tests job keeps no token;
        enroll_publish_tests keeps it for its history step and fetches of the old commits and blobs its tests read.
        PUBLISH_TESTS steps are enroll_publish_tests' alone, and their checkouts never go into head/. The tests job's
        one other checkout is the released units tools/budgetwit's tests read, into released/."""
        plan = next(s["with"] for s in self.checkouts(self.jobs["plan"]) if "sparse-checkout" in s["with"])
        self.assertEqual(plan["sparse-checkout"].split(), ["/*", "!/proofs/*/*/lib/", "!/projects/*/*/proofs/lib/"])
        caches = [s for s in self.jobs[self.WHOLE]["steps"]
                  if s.get("uses", "").startswith("actions/cache") and s["with"]["path"] != PIP_WHEELS]
        self.assertEqual([(s.get("id"), s.get("if"), s["with"]["path"]) for s in caches],
                         [("git_objects", None, "head/.git")])
        [whole] = [s for s in self.checkouts(self.jobs[self.WHOLE]) if s["with"]["path"] == "head"]
        self.assertNotIn("if", whole)
        self.assertEqual((whole["with"]["path"], whole["with"]["persist-credentials"]), ("head", False))
        self.assertEqual([k for k in self.SPARSE if k in whole["with"]], [], "the whole tree")
        [guard] = [s for s in self.checkouts(self.jobs[self.WHOLE]) if s is not whole]
        self.assertEqual((guard.get("if"), guard["with"]["path"]), ("needs.plan.outputs.checkout_filter != ''", "guard"))
        for name in self.PARTIAL:
            with self.subTest(job=name):
                job = self.jobs[name]
                tree = [s for s in self.checkouts(job) if s["with"].get("path") == "head"]
                publish = [s for s in self.checkouts(job) if s.get("if") == self.PUBLISH_TESTS]
                apart = [s["with"]["path"] for s in self.checkouts(job) if s not in tree and s not in publish]
                self.assertEqual(len(tree), 1, "one checkout of head/")
                self.assertEqual(apart, ["released"] if name == "tests" else [])
                self.assertNotIn("if", tree[0])
                self.assertEqual((tree[0]["with"]["path"], tree[0]["with"]["persist-credentials"]),
                                 ("head", name == "enroll_publish_tests"))
                self.assertEqual({k: tree[0]["with"].get(k) for k in self.SPARSE}, {k: plan[k] for k in self.SPARSE})
                self.assertEqual([s for s in job["steps"] if s.get("uses", "").startswith("actions/cache")
                                  and s["with"]["path"] != PIP_WHEELS], [])
                for s in publish:
                    self.assertNotEqual(s["with"]["path"], "head")
        self.assertEqual({n for n, job in self.jobs.items() for s in job.get("steps", [])
                          if s.get("if") == self.PUBLISH_TESTS}, {"enroll_publish_tests"})

    def test_enroll_publish_tests_fetches_the_reviewed_ofts_and_checks_out_the_base_s_tools_oft(self):
        """The publishing tools' steps (PUBLISH_TESTS) of enroll_publish_tests are the step `reviewed`, which fetches
        the tools/oft of each row of tools/publish/tests/reviewed-ofts.tsv and of the plan's pr_head and checks out
        nothing (tools/publish/tests/test_reviewed_head.FetchStep runs it), and a checkout of the base's tools/oft."""
        job = self.jobs["enroll_publish_tests"]
        self.assertEqual(len([s for s in self.checkouts(job) if s.get("if") == self.PUBLISH_TESTS]), 1)
        self.assertEqual([s.get("id") for s in job["steps"] if s.get("if") == self.PUBLISH_TESTS and "uses" not in s],
                         ["reviewed"], "the step that fetches the reviewed ofts, and the base's tools/oft")

    def test_the_three_jobs_start_on_their_own_answers_side_by_side(self):
        """In every kind of run each job's `if:` reads the plan's own answer for it and nothing of the event:
        whole_tree_lint repository_lint, and the tests and enroll_publish_tests jobs theirs.  So where the plan answers
        all three true, as in every run that starts the slow jobs, the three run side by side.  A job whose `if:` still
        read the event (as the condition QUEUED negated did), or a tests or enroll_publish_tests job that did not start
        where whole_tree_lint starts, fails here."""
        for github, what in WHERE:
            for value in ("true", "false", ""):
                for routed in ("true", "false"):
                    needs = {"plan": {"result": "success",
                                      "outputs": {"repository_lint": value, "tests": routed,
                                                  "enroll_publish_tests": routed}}}
                    with self.subTest(where=what, repository_lint=value, routed=routed):
                        self.assertEqual(evaluate(self.jobs[self.WHOLE]["if"], needs, github=github), value == "true")
                        for name in self.PARTIAL:
                            self.assertEqual(evaluate(self.jobs[name]["if"], needs, github=github),
                                             routed == "true", name)

    def test_the_fast_filter_is_written_once_and_queued_is_the_collecting_and_elsewhere_steps_alone(self):
        """The plan's reach step holds the fast filter, FAST_FILTER, the one place pr.yml writes it: true for a pull
        request of this repository into any base, false for one of theorem-labs/oss-verify-proofs, a merge queue group
        and a push.  No other step names it.  QUEUED (a merge queue checks this pull request after this run) is read by
        two steps and no other: required's collecting step, for its rules of a draft and of a held check, and the plan
        job's elsewhere step, which leaves a unit no hosted job can check to the merge queue group (Dispatch issue
        OSSV-647).  The two answer different questions.  FAST_FILTER decides which jobs start (Dispatch issue
        OSSV-737, R6 and R10), and is true on a pull request into any base of this repository.  QUEUED decides which
        units a check job leaves to the merge queue group, and is true only where a merge queue follows: a pull request
        into main of this repository.  So one cannot stand in for the other."""
        reach = next(s for s in self.jobs["plan"]["steps"] if s.get("id") == "reach")
        fast = " ".join(reach["env"]["FAST_FILTER"].split())
        self.assertEqual(fast, "${{ github.event_name == 'pull_request' "
                               "&& github.repository != 'theorem-labs/oss-verify-proofs' }}")
        for github, what in WHERE:
            self.assertEqual(evaluate(fast, {}, github=github),
                             github["event_name"] == "pull_request" and github["repository"] != PUBLIC, what)
        named = {(job, s.get("id") or s.get("name")): sorted({"FAST_FILTER", "QUEUED"} & set(s.get("env") or {}))
                 for job, j in self.jobs.items() for s in j.get("steps", [])}
        self.assertEqual({k: v for k, v in named.items() if v},
                         {("plan", "reach"): ["FAST_FILTER"], ("plan", "elsewhere"): ["QUEUED"],
                          ("required", COLLECT_STEP): ["QUEUED"]})

    def test_a_second_checkout_into_the_head_s_own_path_is_counted(self):
        """Only a checkout into a path of its own is apart: a second one into head runs beside the change's checkout
        and is counted, so the test above fails on it."""
        steps = self.jobs["tests"]["steps"]
        self.assertEqual(len(self.head_checkouts({"steps": steps})), 1)
        head = next(s for s in self.checkouts({"steps": steps}) if s["with"].get("path") == "head")
        self.assertEqual(len(self.head_checkouts({"steps": steps + [head]})), 2)


class LintJobCheckout(unittest.TestCase):
    """pr.yml's lint job checks the tree out whole except for a pull request's lint that reads only the changed files,
    whose change deletes or renames no proof file (lint.deleted_proof_files) and edits no line that provenance-path
    reads in a proof file that the base holds (lint.head_altered_proof_files): the plan's
    lint_files_left_out.  That one leaves out the proof libraries but their generated dune files and their instance
    lemmas (Instances/, which the harness README reads), on the standard runner, and checks out the left-out files that
    changed before lint runs."""
    SPARSE = ["/*", "!/proofs/*/*/lib/*", "/proofs/*/*/lib/dune", "/proofs/*/*/lib/Instances/",
              "!/projects/*/*/proofs/lib/*", "/projects/*/*/proofs/lib/dune", "/projects/*/*/proofs/lib/Instances/"]

    def setUp(self):
        self.jobs = pr_yml_jobs(self)

    def test_exactly_one_checkout_runs_and_only_a_left_out_one_is_sparse(self):
        for value in ("true", "false", ""):
            needs = {"plan": {"result": "success", "outputs": {"lint_files_left_out": value}}}
            ran = [s["with"] for s in TestsJobCheckout.checkouts(self.jobs["lint"]) if evaluate(s["if"], needs)]
            with self.subTest(lint_files_left_out=value):
                self.assertEqual(len(ran), 1, "exactly one checkout runs")
                self.assertEqual(ran[0]["path"], "head")
                if value == "true":
                    self.assertEqual(ran[0]["sparse-checkout"].split(), self.SPARSE)
                    self.assertEqual(ran[0]["filter"], "blob:none")
                else:
                    self.assertEqual([k for k in TestsJobCheckout.SPARSE if k in ran[0]], [], "the whole tree")

    def test_the_left_out_files_that_changed_are_checked_out_before_lint(self):
        names = [s.get("name") for s in self.jobs["lint"]["steps"]]
        self.assertLess(names.index("the left-out files lint reads"), names.index("lint, by the base's rules"))
        self.assertGreater(names.index("the left-out files lint reads"),
                           names.index("the base branch, whose tools judge this change"))

    def test_the_gate_gives_a_head_edit_the_whole_tree(self):
        """The plan's lint_gate step gives the whole-tree checkout to a change for which lint.head_altered_proof_files
        names a file (HeadAlteredProofFiles).  test_workflow_verdicts.LintChangedOnlyTest runs the step."""
        gate = next(s for s in self.jobs["plan"]["steps"] if s.get("id") == "lint_gate")
        self.assertIn("lint.head_altered_proof_files(", gate["run"])


class DeletedProofFiles(unittest.TestCase):
    """lint.deleted_proof_files, which pr.yml's lint_gate step calls with the paths of a `git diff --no-renames
    --name-only` and the paths of the head commit's tree: a pull request for which it names a path takes the
    whole-tree checkout (test_workflow_verdicts.LintChangedOnlyTest runs the step)."""

    def test_a_deleted_proof_file_of_either_layout_is_given(self):
        for rel in ("projects/p/h/proofs/lib/A/X.v", "proofs/p/h/lib/X.v"):
            with self.subTest(rel=rel):
                self.assertEqual(lint.deleted_proof_files([rel], set()), [rel])
                self.assertEqual(lint.deleted_proof_files([rel], {"projects/p/h/proofs/lib/A/Y.v"}), [rel])

    def test_a_rename_gives_its_old_path_and_not_its_new_one(self):
        """--no-renames lists a rename as its old path and its new one; the head holds the new one alone."""
        old, new = "projects/p/h/proofs/lib/A/X.v", "projects/p/h/proofs/lib/A/Rt/X.v"
        self.assertEqual(lint.deleted_proof_files([old, new], {new, "projects/p/h/proofs/lib/dune"}), [old])

    def test_a_path_that_is_no_proof_file_is_not_given(self):
        """A .v file outside a proofs folder, a file of a proofs folder that is no .v file, and an empty line."""
        for rel in ("theories/X.v", "tools/oft/x.v", "projects/p/h/proofs/lib/dune", "projects/p/h/proofs/README.md",
                    ""):
            with self.subTest(rel=rel):
                self.assertEqual(lint.deleted_proof_files([rel], set()), [])

    def test_the_answer_is_sorted_and_names_each_path_once(self):
        a, b = "projects/p/h/proofs/lib/A/A.v", "proofs/p/h/lib/B.v"
        self.assertEqual(lint.deleted_proof_files([b, a, b, "", a], set()), [a, b])

    def test_a_list_and_a_set_both_serve_as_changed(self):
        changed = ["proofs/p/h/lib/B.v", "projects/p/h/proofs/lib/A/A.v", "a.txt", "projects/p/h/proofs/P.v"]
        held = {"projects/p/h/proofs/P.v", "a.txt"}
        want = ["projects/p/h/proofs/lib/A/A.v", "proofs/p/h/lib/B.v"]
        self.assertEqual(lint.deleted_proof_files(changed, held), want)
        self.assertEqual(lint.deleted_proof_files(set(changed), held), want)


class HeadAlteredProofFiles(unittest.TestCase):
    """lint.head_altered_proof_files, which pr.yml's lint_gate step calls with the paths of a `git diff --no-renames
    --name-only` and the commit that lint compares with: a pull request for which it names a path takes the
    whole-tree checkout (LintJobCheckout; test_workflow_verdicts.LintChangedOnlyTest runs the step)."""

    def test_a_change_of_a_line_that_provenance_path_reads_is_given(self):
        """It names a proof file that the compared commit holds and in which the change edits a line that a verdict
        of provenance-path on another file can read (lint._compared_lines).  That is one of its first 11 lines, a line
        of its leading comments that names a source (an edit of it, or a line of code above it that moves it out of
        those comments), a line that holds `by derive_y.py`, or any line when the file becomes a symbolic link, of
        which the rule reads no line.  It names no file that the change adds, no edit of line 12, which names no
        source, no edit of a line of a derive_y file that holds no derive_y.py, no line added above a derive_y line past
        line 11, no deletion (deleted_proof_files names it) and no path that is no proof file.  It reads a file that
        the sparse checkout leaves out from git's index, and it names each changed proof file when git cannot read the
        compared commit."""
        lib = "projects/p/h/proofs/lib/"
        names = ("Head.v", "Pin.v", "Below.v", "Statement.v", "Moved.v", "Derived.v", "DerivedBelow.v", "Shifted.v",
                 "Linked.v", "Added.v", "Gone.v", "Out/Left.v")
        (head, pin, below, statement, moved, derived, derived_below, shifted, linked, added, gone,
         left) = (lib + n for n in names)
        notes = "projects/p/h/proofs/README.md"
        text = "".join("(* line %d *)\n" % n for n in range(1, 13))
        stated = text + "(* copied from lib/Head.v *)\n"   # line 13, in the leading comments
        derive_y = ("".join("(* line %d *)\n" % n for n in range(1, 40))
                    + "(* derived from lib/Head.v of this library by derive_y.py *)\n(* line 41 *)\n")
        with tempfile.TemporaryDirectory(prefix="oft-head-edit-") as d:
            def write(rel, data):
                os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
                with open(os.path.join(d, rel), "w") as f:
                    f.write(data)
            for rel in (head, pin, below, linked, gone, left):
                write(rel, text)
            for rel in (statement, moved):
                write(rel, stated)
            for rel in (derived, derived_below, shifted):
                write(rel, derive_y)
            write(notes, "notes\n")
            base = git_repo(d)
            write(head, text.replace("(* line 1 *)", "(* line one *)"))
            write(pin, text.replace("(* line 11 *)", "(* line 11 at 1a2b3c4d5e6f *)"))
            write(below, text.replace("(* line 12 *)", "(* line twelve *)"))
            write(statement, stated.replace("lib/Head.v *)", "lib/Pin.v *)"))
            write(moved, text + "Definition y := 0.\n(* copied from lib/Head.v *)\n")
            write(derived, derive_y.replace("lib/Head.v", "lib/Pin.v"))
            write(derived_below, derive_y.replace("(* line 41 *)", "(* line forty-one *)"))
            write(shifted, derive_y.replace("(* line 20 *)\n", "(* line 20 *)\n(* a new line *)\n"))
            os.remove(os.path.join(d, linked))
            os.symlink("Head.v", os.path.join(d, linked))
            write(left, text.replace("(* line 10 *)", "(* line ten *)"))
            write(added, text)
            write(notes, "other notes\n")
            os.remove(os.path.join(d, gone))
            helpers.git_commit(d)
            helpers.git(d, "sparse-checkout", "set", "--no-cone", "/*", "!/%sOut/" % lib)
            self.assertFalse(os.path.exists(os.path.join(d, left)))
            changed = helpers.git(d, "diff", "--no-renames", "--name-only", base, "HEAD").split("\n")
            proofs = [head, pin, below, statement, moved, derived, derived_below, shifted, linked, added, gone, left]
            self.assertEqual(sorted(changed), sorted(proofs + [notes]))
            self.assertEqual(lint.head_altered_proof_files(d, changed, base),
                             sorted([head, pin, statement, moved, derived, linked, left]))
            self.assertEqual(lint.head_altered_proof_files(d, [added, below, derived_below, shifted, gone, notes, ""],
                                                          base), [])
            self.assertEqual(lint.head_altered_proof_files(d, changed, "no-such-commit"), sorted(proofs))


class QueueCheckedPush(unittest.TestCase):
    """A main that takes commits through a merge queue becomes the very commits the groups' runs tested, so pr.yml's
    push run of them checks nothing again when every commit the push brings has a merge queue run that passed on it,
    made on its parent: queue_run finds those runs, plan, lint and every job after them are skipped, and required and
    main-gate run and pass by naming those runs.  release-check.yml's plan job runs the same walk (its queue step)."""
    SHA, BEFORE, OTHER, MID = "e" * 40, "b" * 40, "f" * 40, "c" * 40
    QUEUE_STEP = "a merge queue run of this workflow passed main-gate on each commit this push brings"
    RELEASE_CHECK_QUEUE_STEP = "a merge queue run of pr.yml passed main-gate on each commit this push brings"

    def setUp(self):
        self.jobs = pr_yml_jobs(self)

    # the jobs whose `if:` reads the event (github.*) besides needs.*: main-gate reads the event's name and base, rekey,
    # release_window and corpus_rows run on a pull request and a merge queue group alone, cache_in_main on each push to
    # main after lint or a skipped plan, unread_tables on a pull request and a merge queue group of the internal
    # repository alone, and private_ids and the gateway model's job in a merge queue group alone
    READS_THE_EVENT = ("main-gate", "rekey", "release_window", "corpus_rows", "cache_in_main", "unread_tables",
                       "private_ids", GATEWAY_MODEL_JOB)
    # the jobs that run on a pull request and a merge queue group alone, of the internal repository for unread_tables
    CHANGE_ONLY = ("rekey", "release_window", "corpus_rows", "unread_tables")
    # the job that runs on a push to main alone: cache_in_main, the cache writer, whose case required does not judge, so
    # it runs on no pull request and in no merge queue group (cluster_tests runs the case there, and required reads it)
    PUSH_ONLY = ("cache_in_main",)
    # the jobs that run in the internal repository alone (dev/stream/, which is internal) and that no output of plan
    # skips
    INTERNAL_ONLY = ("unread_tables",)

    @staticmethod
    def github(event, base, repository=INTERNAL):
        """The github context the jobs of READS_THE_EVENT read, and the jobs that start or not with whole_tree_lint: a
        pull request names its base; a merge queue group names its own (github.base_ref is empty on it), and a push
        names none and is a push to main, its ref refs/heads/main, on which cache_in_main starts after lint or a skipped
        plan (test_shellcheck_cache.WheelsJob holds its `if:`); the repository is this one, whose main takes pull
        requests through a merge queue, unless a case names the public one. Its id is the one that corpus_rows'
        condition reads (1425069221 for this one, 1430054678 for the public one)."""
        return {"event_name": event, "base_ref": base if event == "pull_request" else "", "repository": repository,
                "repository_id": "1425069221" if repository == INTERNAL else "1430054678",
                "event": {"pull_request": {"base": {"ref": base}}} if event == "pull_request"
                else {"merge_group": {"base_ref": "refs/heads/" + base}} if event == "merge_group" else {},
                **({"ref": "refs/heads/main"} if event == "push" else {})}

    def results(self, event, checked="", failed=(), base="main", outputs=None, cancelled=(), kept=False,
                run_cancelled=False, repository=INTERNAL):
        """Each job's result in a run of this event, in the order of its needs, with GitHub's rules for a skipped
        ancestor (evaluate()); queue_run's output `checked`, the jobs in `failed` failing when they run and those in
        `cancelled` ending cancelled (a job that reached its limit), `base` the pull request's or the merge queue's
        base, and `repository` the repository it runs in.  A job that runs sets every output that starts a later job
        (`outputs` merged in).  A job in `failed` or `cancelled` sets none, or, with `kept`, every one, as a job stopped
        at its last step keeps the outputs of the steps before it.  In a `run_cancelled` run (a later run at the same
        head cancelled it before any job after queue_run started) a job whose `if:` is false there ends cancelled, as
        GitHub ends one it never started, and one that runs fails when a job it needs did not succeed, as required and
        main-gate do."""
        done = {"queue_run": {"result": "success", "outputs": {"checked": checked}} if event == "push"
                else {"result": "skipped", "outputs": {}}}
        self.assertEqual(self.jobs["queue_run"]["if"], "github.event_name == 'push'")

        def needs_of(name):
            n = self.jobs[name].get("needs", [])
            return [n] if isinstance(n, str) else n

        every = dict({"tests": "true", "enroll_publish_tests": "true", "units": "1", "controls": "true",
                      "repository_lint": "true", "lps_pin": "true", "stream_tools": "true",
                      "stream_fast": "true", "cluster_tests": "true", "made_from": "true",
                      "made_from_proofs": '["projects/curl/fuzz_bufq"]', "corpus_rows": "true", "public_rows": "true",
                      "outside_inputs": "true", "private_ids": "true", "gateway_scripts": "true", "draft_legs": '["x"]',
                      "hold": "none",
                      # the plan's archive_judge, which archive_head's if: reads, its archive_names, which
                      # archive_facts' if: reads, and archive_join's outputs, which archive-drafts, archive_check and
                      # archive_check_base read (D35 (6))
                      "archive_names": '["x"]', "archive_projects": '["x"]', "archive_legs": '["x"]',
                      "archive_every": "", "archive_judge": "head", "archive_base": "true"},
                     **(outputs or {}))

        while len(done) < len(self.jobs):
            ready = [n for n in self.jobs if n not in done and all(need in done for need in needs_of(n))]
            self.assertTrue(ready, "the jobs' needs make a cycle")
            for name in ready:
                # success() and failure() read every ancestor, not only the direct needs: a skipped queue_run skips
                # tests, check and controls although plan and lint ran (seen in a run), unless !cancelled() or
                # always() says otherwise.  `needs.<job>` names a direct need only; any other job is an error.
                ancestors, todo = set(), list(needs_of(name))
                while todo:
                    a = todo.pop()
                    if a not in ancestors:
                        ancestors.add(a)
                        todo.extend(needs_of(a))
                direct = set(needs_of(name))

                class Needs(dict):
                    def __getitem__(self, job):
                        if job not in direct:
                            raise KeyError("needs.%s: not a need of %s" % (job, name))
                        return dict.__getitem__(self, job)
                # every job but queue_run (seeded above from the event) and those of READS_THE_EVENT reads needs.*
                # alone in its `if:`: an expression that read the event would read null for it here
                runs = evaluate(self.jobs[name].get("if", "success()"), Needs({n: done[n] for n in ancestors}),
                                cancelled=run_cancelled,
                                github=self.github(event, base, repository)
                                if name in self.READS_THE_EVENT else None)
                stopped = name in failed or name in cancelled
                fails = name in failed or (run_cancelled and any(done[n]["result"] != "success" for n in direct))
                done[name] = {"result": ("failure" if fails else "cancelled" if name in cancelled else "success")
                              if runs else "cancelled" if run_cancelled else "skipped",
                              "outputs": every if runs and (kept or not stopped) else {}}
        return {n: r["result"] for n, r in done.items()}

    def test_archive_head_starts_where_the_merge_commits_tools_judge_and_archive_join_after_any_passed_plan(self):
        """archive_head (the merge commit's route) starts only where the plan named the merge commit's tools as the
        judge, and archive_join (which runs no code of either tree) starts on every event once the plan passed, though
        archive_head was skipped: its if: calls a status function, which GitHub needs to start a job whose need was
        skipped.  archive_facts (the copyleft rules of the plan's tools over the head's facts) starts on every event
        once the plan passed and listed a project (archive_names), whoever judges.  None of them reads the event, and
        each waits for the plan alone, so a draft runs them, and a failed lint stops none; the archive jobs after
        archive_join wait for its answer, and archive-drafts, which downloads with the write token, for archive_facts'
        too."""
        for job in ("archive_head", "archive_facts", "archive_join"):
            self.assertNotIn("github.", self.jobs[job]["if"], job)
        for event, checked in (("pull_request", ""), ("merge_group", ""), ("push", "false")):
            for judge, head in (("head", "success"), ("base", "skipped")):
                for name, hold, failed in (("a run", "none", ()), ("a failed lint", "none", ("lint",)),
                                           ("a draft", "draft", ())):
                    with self.subTest(event=event, archive_judge=judge, case=name):
                        got = self.results(event, checked, failed=failed,
                                           outputs={"archive_judge": judge, "hold": hold})
                        self.assertEqual((got["archive_head"], got["archive_facts"], got["archive_join"]),
                                         (head, "success", "success"), got)
        got = self.results("pull_request", outputs={"archive_names": "[]"})
        self.assertEqual((got["archive_facts"], got["archive_join"]), ("skipped", "success"), got)
        for job in ("plan", "archive_join", "archive_facts"):
            with self.subTest(failed=job):
                got = self.results("pull_request", failed=(job,))
                self.assertEqual(got["archive_head"], "skipped" if job == "plan" else "success", got)
                self.assertEqual((got["archive-drafts"], got["archive_check"], got["archive_check_base"]),
                                 ("skipped", "skipped", "skipped"), got)

    def test_a_push_the_queue_checked_runs_only_queue_run_the_verdict_jobs_and_cache_in_main(self):
        """cache_in_main judges nothing, and on a push to main it starts after lint passed or where the plan was
        skipped: queue_run found that the merge queue checked the push."""
        got = self.results("push", checked="true")
        self.assertEqual({n for n, r in got.items() if r != "skipped"},
                         {"queue_run", "required", "main-gate", "cache_in_main"}, got)

    def test_every_other_run_runs_every_job(self):
        """A pull request or a merge queue group (queue_run skipped) and a push the queue did not check run every
        job: the default rule would skip the jobs after plan and lint for a skipped ancestor.  rekey, release_window,
        corpus_rows and unread_tables run on a pull request and a merge queue group alone, and private_ids (the waiver
        of CI rules 3 and 1 for #3579) and the gateway model's job on a merge queue group alone.  cache_in_main runs on
        each push to main once lint has passed, and on no pull request and in no merge queue group, whatever the plan
        answers (test_shellcheck_cache.WheelsJob holds its `if:`).  whole_tree_lint runs where the plan answers
        repository_lint (its fast filter decides that, from the event: TestsJobCheckout), beside the tests and
        enroll_publish_tests jobs, which start on their own answers there too."""
        for event, checked in (("pull_request", ""), ("merge_group", ""), ("push", "false"), ("push", "")):
            with self.subTest(event=event, checked=checked):
                # a plan that answers repository_lint true, then one that answers it false: the tests jobs run in
                # both, and whole_tree_lint only in the first
                for outputs, left in ((None, set()), ({"repository_lint": "false"}, {"whole_tree_lint"})):
                    got = self.results(event, checked, outputs=outputs)
                    want = {n for n in self.jobs
                            if (n != "queue_run" or event == "push") and (n not in self.CHANGE_ONLY or event != "push")
                            and (n not in self.PUSH_ONLY or event == "push") and n not in left
                            and (n != GATEWAY_MODEL_JOB or event == "merge_group")
                            and (n != "private_ids" or event == "merge_group")}
                    self.assertEqual({n for n, r in got.items() if r == "success"}, want, got)
                    # each by name: a job renamed or gone fails here, where the set above would only lose it
                    for name in self.CHANGE_ONLY:
                        self.assertEqual(got[name], "skipped" if event == "push" else "success", (name, got))
                    for name in self.PUSH_ONLY:
                        self.assertEqual(got[name], "success" if event == "push" else "skipped", (name, got))

    def test_a_failed_plan_starts_no_later_job_and_a_failed_lint_stops_check_alone(self):
        """A plan that failed or was cancelled (as a job that reached its limit is) starts no later job: tests,
        whole_tree_lint, enroll_publish_tests, check and controls stay skipped, and required and main-gate run and
        judge.  A failed or cancelled lint stops check, which still waits for it, and no other of those: they wait for
        the plan alone (Dispatch issue OSSV-1029, P1), so they run, and required judges lint's result (its collecting
        step).  lint's cases run in a pull request and in a merge queue group, where whole_tree_lint starts, and on a
        push the queue did not check, where cache_in_main, which starts on a push only after lint passed or where the
        plan was skipped (R3 of Dispatch issue OSSV-737), stays skipped.  After such a plan no job runs but required,
        main-gate and queue_run, which is before it, and not cache_in_main on a push either: the set is of every job of
        pr.yml, so a job added later is held to it too (Dispatch issue OSSV-878: lint ran after a plan that failed).
        The plan's cases run twice: with no outputs, and with the outputs of the steps before the one that stopped it,
        every one of them (a plan job stopped in its plan step keeps its hold, base and tools, as job 136803985071
        did), so a later job that an output alone starts, with no test of the plan's result, runs in the model as it
        would on GitHub."""
        later = ("tests", "whole_tree_lint", "enroll_publish_tests", "check", "controls")
        cases = [("lint", how, event, checked, False) for how in ("failed", "cancelled")
                 for event, checked in (("pull_request", ""), ("merge_group", ""), ("push", "false"))]
        cases += [("plan", how, event, checked, kept) for how in ("failed", "cancelled")
                  for event, checked in (("pull_request", ""), ("merge_group", ""), ("push", "false"))
                  for kept in (False, True)]
        for job, how, event, checked, kept in cases:
            with self.subTest(job=job, how=how, event=event, kept=kept):
                got = self.results(event, checked, kept=kept, **{how: (job,)})
                want = dict.fromkeys(later, "skipped" if job == "plan" else "success")
                self.assertEqual({n: got[n] for n in later}, dict(want, check="skipped"), got)
                self.assertEqual((got["required"], got["main-gate"]), ("success", "success"), got)
                self.assertEqual(got["cache_in_main"], "skipped", got)
                if job == "plan":
                    self.assertEqual({n for n, r in got.items() if r != "skipped"},
                                     {"plan", "required", "main-gate"} | ({"queue_run"} if event == "push" else set()),
                                     got)

    def test_lint_starts_only_after_a_plan_that_succeeded(self):
        """lint waits for a plan that succeeded, as the tests job does: after a plan that failed or was cancelled,
        lint has no base, or a base without the plan's lint answers, and required names the plan's failure.  A plan
        job stopped in its plan step keeps its earlier steps' outputs (the hold answer and the base, as job
        136803985071 did), so its hold answer does not decide.  After a plan that succeeded lint starts as before:
        on the hold answers none and label, and not on a draft."""
        queue_run = {"result": "skipped", "outputs": {}}
        for result in ("failure", "cancelled", "skipped"):
            for outputs in ({}, {"hold": "none", "base": "b" * 40}):
                with self.subTest(result=result, outputs=outputs):
                    plan = {"result": result, "outputs": outputs}
                    self.assertFalse(evaluate(self.jobs["lint"]["if"], {"queue_run": queue_run, "plan": plan}))
        for hold, runs in (("none", True), ("label", True), ("draft", False)):
            with self.subTest(result="success", hold=hold):
                plan = {"result": "success", "outputs": {"hold": hold, "base": "b" * 40}}
                self.assertEqual(evaluate(self.jobs["lint"]["if"], {"queue_run": queue_run, "plan": plan}), runs)

    def test_required_always_runs(self):
        """No condition may skip required: a skipped job reports success, and the final job always runs and
        collects."""
        self.assertEqual(" ".join(self.jobs["required"]["if"].split()), "always()")

    def test_a_held_pull_request_runs_every_job_but_check_and_a_draft_no_lint(self):
        """The plan job's hold answer holds back check, the fetch-drafts legs that feed it and draft_ids, which reads
        the legs' artifact ids, and, in the internal repository, the route jobs, which check the legs' build parts
        (check_route, whose `if:` is check's but for its own legs, and check_route_restarts, which reads them).  On no
        label `check` it holds back nothing else but a made_from job that only proofs-only units would start
        (below).  On a draft it holds back lint too, and every job that waited for lint, each by its own `if:`
        (Dispatch issue OSSV-1029, P1: tests, whole_tree_lint, enroll_publish_tests, controls, stream_tools,
        stream_outside_tests, stream_alone_tests, stream_whole_tree_tests, rekey, cluster_tests, made_from, public_rows,
        private_ids, archive-drafts, archive_check, archive_check_base, outside_inputs, gateway_scripts, unread_tables
        and search_rows_rocq); plan, lps_pin, release_window, corpus_rows, archive_head, archive_facts, archive_join,
        required and main-gate run and report
        (the three jobs of the archive route before its download wait for the plan alone).  The label holds back no
        archive job.
        cache_in_main runs on no pull request, held or not (PUSH_ONLY).  With every answer true, as here,
        whole_tree_lint, tests and enroll_publish_tests start side by side (TestsJobCheckout), held or not, and a
        draft skips each.
        check runs only on the answer none: an
        empty or other answer holds it back, and required fails on it.  A merge queue group and a push are never held
        (the hold step), so check runs there.  The made_from job runs held too when the plan named a unit for it
        (made_from true), and on made_from false it runs for a list of proofs-only units only on the answer none.
        private_ids and the gateway model's job (gateway_model, which this repository's pr.yml alone has) run on
        no pull request, whatever the hold: in a merge queue group alone."""
        # the route jobs and the gateway model's job, which the public repository's pr.yml (the cut of this one) does
        # not have
        route = {n for n in ("check_route", "check_route_restarts") if n in self.jobs}
        gateway = {GATEWAY_MODEL_JOB} & self.jobs.keys()
        draft = {"lint", "tests", "whole_tree_lint", "enroll_publish_tests", "check", "fetch-drafts", "draft_ids",
                 "controls", "stream_tools", "stream_outside_tests", "stream_alone_tests", "stream_whole_tree_tests",
                 "search_rows_rocq", "rekey", "cluster_tests", "made_from", "public_rows", "private_ids", "archive-drafts",
                 "archive_check", "archive_check_base", "outside_inputs", "gateway_scripts", "unread_tables"} | route
        for hold, made_from, held in (("label", "true", {"check", "fetch-drafts", "draft_ids"} | route),
                                      ("draft", "true", draft),
                                      ("none", "false", set()),
                                      ("label", "false", {"check", "fetch-drafts", "draft_ids", "made_from"} | route),
                                      ("draft", "false", draft)):
            with self.subTest(hold=hold, made_from=made_from):
                got = self.results("pull_request", outputs={"hold": hold, "made_from": made_from})
                self.assertEqual({n for n, r in got.items() if r == "skipped"},
                                 {"queue_run", "private_ids"} | gateway | set(self.PUSH_ONLY) | held, got)
                self.assertEqual((got["required"], got["main-gate"]), ("success", "success"), got)
                # the ratchet skips a draft, not a missing label: it runs on every pull request that is no draft
                self.assertEqual(got["unread_tables"], "skipped" if hold == "draft" else "success", got)
        for answer in ("", "yes", "false"):
            with self.subTest(answer=answer):
                self.assertEqual(self.results("pull_request", outputs={"hold": answer})["check"], "skipped")
        for event, checked in (("merge_group", ""), ("push", "false")):
            with self.subTest(event=event):
                self.assertEqual(self.results(event, checked)["check"], "success")
                self.assertEqual(self.results(event, checked, outputs={"made_from": "false"})["made_from"], "success")

    def test_a_merge_group_checked_elsewhere_still_runs_the_ratchet(self):
        """A merge queue group whose every pull request was checked on a VM skips check and fetch-drafts (the plan's
        checked_elsewhere), and that skip took the ratchet's first wiring, a step of check, off the path proof changes
        merge by (pull request #2484).  No output of plan skips a job of INTERNAL_ONLY, so they still run."""
        got = self.results("merge_group", outputs={"checked_elsewhere": "true"})
        self.assertEqual({n: got[n] for n in ("check", "fetch-drafts") + self.INTERNAL_ONLY},
                         dict({"check": "skipped", "fetch-drafts": "skipped"},
                              **{n: "success" for n in self.INTERNAL_ONLY}), got)
        self.assertEqual((got["required"], got["main-gate"]), ("success", "success"), got)

    def test_the_public_repository_runs_no_ratchet(self):
        """dev/stream/ is internal (a release cuts it out), so on theorem-labs/oss-verify-proofs each job of
        INTERNAL_ONLY is skipped on every event. corpus_rows is skipped there too: its condition has the top-level
        conjunct on this repository's id, because it holds an identity token (TriggerTest of test_review.py). Every
        other job runs as it does here."""
        skipped = self.INTERNAL_ONLY + ("corpus_rows",)
        for event, checked in (("pull_request", ""), ("merge_group", ""), ("push", "false"), ("push", "")):
            with self.subTest(event=event, checked=checked):
                got = self.results(event, checked, repository=PUBLIC)
                self.assertEqual({n: got[n] for n in self.INTERNAL_ONLY}, {n: "skipped" for n in self.INTERNAL_ONLY},
                                 got)
                self.assertEqual(got, dict(self.results(event, checked), **{n: "skipped" for n in skipped}))

    def test_required_needs_the_ratchet(self):
        """The ratchet decides a merge (R6), so required needs its job and reads its result."""
        self.assertIn("unread_tables", self.jobs["required"]["needs"])

    def test_a_draft_still_holds_a_change_to_the_pins_or_theories(self):
        """lps_pin waits for the plan alone, so the hold does not reach it: on #2360, a draft whose one change was
        theories/Premises.v, lint was skipped and with it the controls, the one other job that compiles theories/,
        and required passed with every build job skipped (run 42509915684, Dispatch issue OSSV-440).  A change that
        touches no release.yaml, toolchain/ or theories/ file skips it, whatever the hold."""
        for hold in ("none", "draft", "label"):
            with self.subTest(hold=hold):
                self.assertEqual(self.results("pull_request", outputs={"hold": hold})["lps_pin"], "success")
                self.assertEqual(self.results("pull_request",
                                              outputs={"hold": hold, "lps_pin": "false"})["lps_pin"], "skipped")

    def test_main_gate_runs_on_every_push_group_and_pull_request_into_main(self):
        """main-gate is what main's ruleset requires, and a skipped job reports success: it runs, whatever required
        gave, on a push, on a merge queue group (whose github.base_ref is empty) and on a pull request into main (or
        Main: GitHub's == ignores case, and its base step does not)."""
        for event, base in (("push", "main"), ("merge_group", "main"), ("pull_request", "main"),
                            ("pull_request", "Main")):
            for failed in ((), ("required",), ("plan",)):
                with self.subTest(event=event, base=base, failed=failed):
                    got = self.results(event, checked="false" if event == "push" else "", failed=failed, base=base)
                    self.assertNotEqual(got["main-gate"], "skipped", got)
                    self.assertEqual(got["required"], "failure" if "required" in failed else "success", got)

    def test_main_gate_is_skipped_under_another_name_into_any_other_base(self):
        """On a pull request into another base main-gate is skipped, required (which still runs) being that run's
        verdict; under another name, so that the head has no main-gate to carry into the merge queue when the pull
        request is retargeted at main.  Its name reads the base as its `if:` does."""
        gate = self.jobs["main-gate"]
        cond = "(github.event_name != 'pull_request' || github.event.pull_request.base.ref == 'main')"
        self.assertEqual(" ".join(gate["if"].split()),
                         "(github.event_name != 'pull_request' && always()) || (github.event_name == 'pull_request' && "
                         "github.event.pull_request.base.ref == 'main' && !cancelled())")
        self.assertEqual(" ".join(gate["name"].split()),
                         "${{ %s && 'main-gate' || 'main-gate (skipped: the base is not main)' }}" % cond)
        for base in ("ossv/candidates", "lane", "main-next", ""):
            for failed in ((), ("required",)):
                with self.subTest(base=base, failed=failed):
                    got = self.results("pull_request", failed=failed, base=base)
                    self.assertEqual(got["main-gate"], "skipped", got)
                    self.assertEqual(got["required"], "failure" if failed else "success", got)

    def test_a_cancelled_pull_request_run_into_main_does_not_start_main_gate(self):
        """A later run at the same head cancels a pull request's run (the concurrency group): its required still runs
        and fails, and its main-gate does not start, so it leaves no failing main-gate beside the later run's (on
        #3202, run 44794639837's main-gate failed, check run 136491006814, and held the head blocked; Dispatch issue
        OSSV-737, R9).  The same run not cancelled starts main-gate."""
        for base in ("main", "Main"):
            with self.subTest(base=base):
                got = self.results("pull_request", base=base, run_cancelled=True)
                self.assertEqual((got["required"], got["main-gate"]), ("failure", "cancelled"), got)
                got = self.results("pull_request", base=base)
                self.assertEqual((got["required"], got["main-gate"]), ("success", "success"), got)

    def test_a_cancelled_merge_queue_group_or_push_still_fails_main_gate(self):
        """A cancelled merge queue group, and a cancelled push to main, run main-gate, which fails at once: neither has
        a later run at the same head to read in its place."""
        for event, checked in (("merge_group", ""), ("push", "false"), ("push", "true")):
            with self.subTest(event=event, checked=checked):
                got = self.results(event, checked=checked, run_cancelled=True)
                self.assertEqual((got["required"], got["main-gate"]), ("failure", "failure"), got)

    def test_main_gate_s_name_as_written_is_not_main_gate(self):
        """A main-gate that a cancelled run never starts ends cancelled, and GitHub names its check run by the
        name: as written, which is what keeps it out of the check main's ruleset requires (run 44884050261 at #2869's
        head of 2026-11-21 08:07Z: check run 136786550937, named by that text, and no check run named main-gate in its
        suite).  So the name: is an expression whose text is not main-gate, and whose value for a run into main is
        main-gate."""
        name = self.jobs["main-gate"].get("name")
        self.assertIsInstance(name, str, "main-gate has no name: of its own")
        self.assertNotEqual(name.strip(), "main-gate")
        self.assertRegex(" ".join(name.split()), r"^\$\{\{.*\}\}$")
        for event in ("pull_request", "merge_group", "push"):
            with self.subTest(event=event):
                self.assertEqual(helpers.gh_value(name, {"github": self.github(event, "main")}), "main-gate")

    def gh_step(self, workflow, job, step_name, data, **env):
        """A workflow step that asks gh about this commit, run as GitHub runs it, with a gh that answers from `data`
        as the API does and applies the step's own --jq with jq: `runs` (each with id, event, head_sha, head_branch,
        conclusion; None: the list call fails), `jobs` {run id: [{name, conclusion}]} and `parents` {sha: [parent
        shas]}.  (its exit, its output, the outputs it wrote)."""
        path = os.path.join(REPO, ".github", "workflows", workflow)
        if not os.path.exists(path):
            self.skipTest("no .github/workflows/%s beside tools/oft" % workflow)
        if not shutil.which("jq"):
            self.skipTest("jq is not installed")
        step = next(s for s in yamlio.load_file(path)["jobs"][job]["steps"] if s.get("name") == step_name)
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "gh.json"), "w") as f:
                json.dump(data, f)
            os.mkdir(os.path.join(d, "bin"))
            with open(os.path.join(d, "bin", "gh"), "w") as f:
                f.write("#!/bin/sh\nexec %s %s \"$@\"\n"
                        % (shlex.quote(sys.executable), shlex.quote(os.path.join(d, "gh.py"))))
            with open(os.path.join(d, "gh.py"), "w") as f:
                f.write(FAKE_GH_API % repr(os.path.join(d, "gh.json")))
            os.chmod(os.path.join(d, "bin", "gh"), 0o755)
            out = os.path.join(d, "output")
            env = dict(os.environ, PATH=os.path.join(d, "bin") + os.pathsep + os.environ["PATH"], GITHUB_OUTPUT=out,
                       GITHUB_STEP_SUMMARY=os.path.join(d, "summary"), GITHUB_REPOSITORY="example/repository",
                       GITHUB_SHA=self.SHA, RUNNER_TEMP=d, **env)
            r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", step["run"]], cwd=d,
                               env=env, capture_output=True, text=True)
            got = {}
            if os.path.exists(out):
                with open(out) as f:
                    got = dict(line.rstrip("\n").split("=", 1) for line in f if "=" in line)
            return r.returncode, r.stdout + r.stderr, got

    def run_of(self, run_id, event, sha=None, conclusion="success", base=None, branch=None, status="completed"):
        branch = branch or {"push": "main",
                            "merge_group": "gh-readonly-queue/main/pr-1-" + (base or self.BEFORE)}.get(event, "x")
        return {"id": run_id, "event": event, "head_sha": sha or self.SHA, "head_branch": branch, "status": status,
                "conclusion": conclusion if status == "completed" else None}

    @staticmethod
    def gate(main_gate, queue_run=None):
        jobs = [{"name": "required", "conclusion": main_gate}, {"name": "main-gate", "conclusion": main_gate}]
        return jobs + ([{"name": "queue_run", "conclusion": queue_run}] if queue_run else [])

    def queue_cases(self):
        """(name, gh data, (checked, runs)) for the queue walk, which pr.yml's queue_run and release-check.yml's queue
        step run alike."""
        one_parent = {self.SHA: [self.BEFORE]}
        passed = {"runs": [self.run_of(11, "merge_group")], "jobs": {"11": self.gate("success")},
                  "parents": one_parent}
        # a queue that merged two groups in one push: MID (made on BEFORE) and SHA (made on MID)
        batch = {"runs": [self.run_of(11, "merge_group", self.MID, base=self.BEFORE),
                          self.run_of(12, "merge_group", self.SHA, base=self.MID)],
                 "jobs": {"11": self.gate("success"), "12": self.gate("success")},
                 "parents": {self.SHA: [self.MID], self.MID: [self.BEFORE]}}
        long_line = {"runs": [], "jobs": {}, "parents": {}}
        line = [self.SHA] + ["%040x" % (i + 1) for i in range(20)] + [self.BEFORE]
        for i, commit in enumerate(line[:-1]):
            long_line["parents"][commit] = [line[i + 1]]
            long_line["runs"].append(self.run_of(100 + i, "merge_group", commit, base=line[i + 1]))
            long_line["jobs"][str(100 + i)] = self.gate("success")
        return [
            ("this commit's merge queue run passed", passed, ("true", "11")),
            # only main's own queue: another branch's queue, or any branch that only ends with the parent, is not it
            ("a passed run of another branch's queue", dict(passed, runs=[self.run_of(
                11, "merge_group", branch="gh-readonly-queue/lane/pr-1-" + self.BEFORE)]), ("false", "")),
            ("a passed run of a branch that ends with the parent", dict(passed, runs=[self.run_of(
                11, "merge_group", branch="topic-" + self.BEFORE)]), ("false", "")),
            ("its main-gate failed", dict(passed, jobs={"11": self.gate("failure")}), ("false", "")),
            ("its main-gate was skipped", dict(passed, jobs={"11": self.gate("skipped")}), ("false", "")),
            ("a later run passed", dict(passed, runs=[self.run_of(11, "merge_group"), self.run_of(12, "merge_group")],
                                        jobs={"11": self.gate("failure"), "12": self.gate("success")}), ("true", "12")),
            ("only another commit's run passed", dict(passed, runs=[self.run_of(11, "merge_group", self.OTHER)]),
             ("false", "")),
            ("only a push run of this commit", dict(passed, runs=[self.run_of(11, "push")]), ("false", "")),
            ("the run did not succeed", dict(passed, runs=[self.run_of(11, "merge_group", conclusion="failure")]),
             ("false", "")),
            ("the run's group was made on another base", dict(passed, runs=[self.run_of(11, "merge_group",
                                                                                        base=self.OTHER)]),
             ("false", "")),
            ("the push moved main past a commit whose parents cannot be read",
             dict(passed, parents={self.SHA: [self.OTHER]}), ("false", "")),
            ("this commit is a merge", dict(passed, parents={self.SHA: [self.BEFORE, self.OTHER]}), ("false", "")),
            ("the parents cannot be read", dict(passed, parents={}), ("false", "")),
            ("the run list cannot be read", dict(passed, runs=None), ("false", "")),
            ("a job list cannot be read", dict(passed, jobs={}), ("false", "")),
            # the release line's fetch-drafts legs (up to 256) can put main-gate past the first page of 100 jobs
            ("main-gate is on the second page of jobs",
             dict(passed, jobs={"11": [{"name": "fetch-drafts %d" % i, "conclusion": "success"} for i in range(100)]
                                + self.gate("success")}), ("true", "11")),
            ("two groups merged in one push, each passed on its own parent", batch, ("true", "11 12")),
            ("two groups, the first one's main-gate failed",
             dict(batch, jobs=dict(batch["jobs"], **{"11": self.gate("failure")})),
             ("false", "")),
            ("two groups, the second one's run made on main before the push, not on the first",
             dict(batch, runs=[batch["runs"][0], self.run_of(12, "merge_group", self.SHA, base=self.BEFORE)]),
             ("false", "")),
            # a commit pushed to main past the queue, then a queue group on it: the unqueued commit has no run
            ("a line with one commit no merge queue run checked", dict(batch, runs=[batch["runs"][1]]), ("false", "")),
            ("a line with a merge commit in it",
             dict(batch, parents={self.SHA: [self.MID], self.MID: [self.BEFORE, self.OTHER]}), ("false", "")),
            ("more than 20 commits, each checked", long_line, ("false", "")),
        ]

    def test_queue_run_answers_true_only_when_every_commit_of_the_push_passed_its_own_merge_queue_run(self):
        for workflow, job, step in (("pr.yml", "queue_run", self.QUEUE_STEP),
                                    ("release-check.yml", "plan", self.RELEASE_CHECK_QUEUE_STEP)):
            for name, data, want in self.queue_cases():
                with self.subTest(workflow=workflow, case=name):
                    rc, output, got = self.gh_step(workflow, job, step, data, BEFORE=self.BEFORE)
                    self.assertEqual(rc, 0, output)
                    self.assertEqual((got.get("checked"), got.get("runs")), want, output)
            # a push that made the branch has no `before` to walk back to
            with self.subTest(workflow=workflow, case="a push that made the branch"):
                rc, output, got = self.gh_step(workflow, job, step, {"runs": [], "jobs": {}, "parents": {self.SHA: []}},
                                               BEFORE="0" * 40)
                self.assertEqual((rc, got.get("checked"), got.get("runs")), (0, "false", ""), output)
            # a rewind (BEFORE is no ancestor of the pushed commit): the walk stops after 20 commits and says why it
            # may have, and the push is checked by its own change
            with self.subTest(workflow=workflow, case="a rewind"):
                line = [self.SHA] + ["%040x" % (i + 1) for i in range(25)]
                rewind = {"runs": [], "jobs": {}, "parents": {c: [line[i + 1]] for i, c in enumerate(line[:-1])}}
                rc, output, got = self.gh_step(workflow, job, step, rewind, BEFORE=self.BEFORE)
                self.assertEqual((rc, got.get("checked"), got.get("runs")), (0, "false", ""), output)
                self.assertIn("is no ancestor of it (a rewind or a force push)", output)

    def shared_text(self, workflow, job, step_name, name):
        """The text of that step of WORKFLOW between `# NAME` and `# end of NAME`, which it holds once, from the start
        of the first one's line and up to the indentation it sits at, a step that runs a script of .github/scripts/pr/
        read as that script's text (helpers.with_scripts); the case is skipped without the workflow."""
        path = os.path.join(REPO, ".github", "workflows", workflow)
        if not os.path.exists(path):
            self.skipTest("no .github/workflows/%s beside tools/oft" % workflow)
        jobs = helpers.with_scripts(yamlio.load_file(path))["jobs"]
        text = next(s for s in jobs[job]["steps"] if s.get("name") == step_name)["run"]
        self.assertEqual(text.count("# %s\n" % name), 1, step_name)
        start = text.rfind("\n", 0, text.index("# %s\n" % name)) + 1
        return textwrap.dedent(text[start:text.index("# end of %s" % name)])

    def test_pr_yml_and_release_check_yml_walk_the_queue_with_the_same_text(self):
        self.assertEqual(self.shared_text("pr.yml", "queue_run", self.QUEUE_STEP, "queue chain"),
                         self.shared_text("release-check.yml", "plan", self.RELEASE_CHECK_QUEUE_STEP, "queue chain"))

    def test_pr_yml_and_release_check_yml_read_a_marker_with_the_same_text(self):
        """The plan job's elsewhere step and required's held-check acceptance read the App's comment by one rule, and
        release-check.yml's release-check job reads the marker on its commit by it too: the text between
        `# vm evidence` and `# end of vm evidence`, which all three hold, up to the indentation each sits at.  It
        says whose comment it reads: the queue check posts a pull request's or, the one
        release-check.yml reads, a commit's."""
        elsewhere = self.shared_text("pr.yml", "plan", "the parts a check of record outside this run checked",
                                     "vm evidence")
        self.assertEqual(elsewhere, self.shared_text("pr.yml", "required", COLLECT_STEP, "vm evidence"))
        self.assertEqual(elsewhere, self.shared_text(
            "release-check.yml", "release-check", "the marker on this commit, for each unit of the build cluster",
            "vm evidence"))
        self.assertIn("# The App's VM evidence comment (the queue check's)", elsewhere)

    def route_env(self):
        """The env lines of required's collecting step that read the legs (test_workflow_verdicts'
        PrRequiredRouteTest): HOSTED and ROUTE, in every copy of pr.yml, and ROUTE_RESULT, this repository's alone, in
        a marked block of pr.yml that the cut takes out: the route jobs' result, or the cancellation of the job that
        reads their restarts (test_workflow_verdicts' RequiredCancelledNeedTest)."""
        env = {"HOSTED": "${{ needs.plan.outputs.plan != '[]' }}", "ROUTE": "${{ needs.plan.outputs.route != '[]' }}"}
        if "check_route" in self.jobs:
            env["ROUTE_RESULT"] = ("${{ needs.check_route_restarts.result == 'cancelled' && 'check_route_restarts "
                                   "cancelled' || needs.check_route.result }}")
        return env

    def gateway_env(self):
        """The env lines of required's collecting step that read the gateway model's job, a merge queue group's alone:
        GATEWAY_MODEL, the result this event wants of it, and GATEWAY_MODEL_RESULT, its own.  This repository's alone,
        in a marked block of pr.yml that the cut takes out with the job (OSSV-1046), so there are none where pr.yml has
        no such job."""
        if GATEWAY_MODEL_JOB not in self.jobs:
            return {}
        return {"GATEWAY_MODEL": "${{ github.event_name == 'merge_group' && 'success' || 'skipped' }}",
                "GATEWAY_MODEL_RESULT": "${{ needs.gateway_model.result }}"}

    def required_step(self, name, env):
        """required's step of this name, run as GitHub runs it with this environment (its `env:` values), with a gh
        whose every call fails, so a step that reads the pull request's comments reads none: (its exit, its output)."""
        step = next(s for s in self.jobs["required"]["steps"] if s.get("name") == name)
        with tempfile.TemporaryDirectory() as d:
            os.mkdir(os.path.join(d, "bin"))
            with open(os.path.join(d, "bin", "gh"), "w") as f:
                f.write("#!/bin/sh\necho 'gh: HTTP 404' >&2\nexit 1\n")
            os.chmod(os.path.join(d, "bin", "gh"), 0o755)
            env = dict(os.environ, GITHUB_SHA=self.SHA, GITHUB_STEP_SUMMARY=os.path.join(d, "summary"),
                       GITHUB_SERVER_URL="https://github.com", GITHUB_REPOSITORY="example/repository",
                       PATH=os.path.join(d, "bin") + os.pathsep + os.environ["PATH"], **env)
            r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", step["run"]], cwd=d, env=env,
                               capture_output=True, text=True)
            return r.returncode, r.stdout + r.stderr

    def test_required_names_the_merge_queue_runs_on_a_push_the_queue_checked(self):
        """On a push whose jobs queue_run skipped, required still runs and passes only by naming the merge queue runs
        queue_run found; on any other run its step that collects every job's result runs instead.  On a push whose
        queue_run did not pass, the step that names those runs runs too, and fails (test_workflow_verdicts'
        RequiredCancelledNeedTest runs such a push)."""
        queued = "a push the merge queue checked, by the merge queue runs of its commits"
        collect = COLLECT_STEP
        steps = {s.get("name"): " ".join(s.get("if", "").split()) for s in self.jobs["required"]["steps"]}
        self.assertIn("queue_run", self.jobs["required"]["needs"])
        # how queue_run's finding reaches the step: its job outputs, and the step's env
        self.assertEqual(self.jobs["queue_run"]["outputs"], {"checked": "${{ steps.queue.outputs.checked }}",
                                                             "runs": "${{ steps.queue.outputs.runs }}"})
        # the step whose outputs those are: a rename of its name or its id fails here rather than leaving `checked`
        # empty, which would run the full check
        ids = {s.get("name"): s.get("id") for s in self.jobs["queue_run"]["steps"]}
        self.assertEqual(ids.get(self.QUEUE_STEP), "queue", ids)
        step = next(s for s in self.jobs["required"]["steps"] if s.get("name") == queued)
        self.assertEqual((step["env"]["QUEUE_RESULT"], step["env"]["QUEUE_RUNS"]),
                         ("${{ needs.queue_run.result }}", "${{ needs.queue_run.outputs.runs }}"))
        self.assertEqual(steps[queued], "needs.queue_run.outputs.checked == 'true' "
                                        "|| (github.event_name == 'push' && needs.queue_run.result != 'success')")
        self.assertEqual(steps[collect], "needs.queue_run.outputs.checked != 'true'")
        for runs in ("40000000011", "40000000012 40000000013"):
            rc, output = self.required_step(queued, {"QUEUE_RESULT": "success", "QUEUE_RUNS": runs})
            self.assertEqual(rc, 0, output)
            for run in runs.split():
                self.assertIn("merge queue run %s passed main-gate" % run, output)
        for result, runs in (("success", ""), ("success", "not-a-run"), ("success", "1  2"), ("success", "1 "),
                             ("failure", "40000000011"), ("skipped", "40000000011")):
            with self.subTest(result=result, runs=runs):
                rc, output = self.required_step(queued, {"QUEUE_RESULT": result, "QUEUE_RUNS": runs})
                self.assertEqual(rc, 1, output)

    def test_required_fails_on_a_router_answer_it_cannot_read(self):
        """The router's answers decide which jobs had to run; an empty or other answer (a step that wrote nothing, a
        renamed output) must fail required rather than read as "not needed" and pass a job that never ran."""
        collect = COLLECT_STEP
        step = next(s for s in self.jobs["required"]["steps"] if s.get("name") == collect)
        self.assertEqual(step["env"], dict(self.route_env(), **self.gateway_env(), **{
            "DRAFTS_LISTED": "${{ needs.plan.outputs.draft_legs != '[]' }}",
            "FETCH_DRAFTS_RESULT": "${{ needs.fetch-drafts.result }}",
            "PLAN_RESULT": "${{ needs.plan.result }}", "TESTS": "${{ needs.plan.outputs.tests }}",
            "CONTROLS": "${{ needs.plan.outputs.controls }}",
            "LPS_PIN": "${{ needs.plan.outputs.lps_pin }}", "LPS_PIN_RESULT": "${{ needs.lps_pin.result }}",
            "REPOSITORY_LINT": "${{ needs.plan.outputs.repository_lint }}", "UNITS": "${{ needs.plan.outputs.units }}",
            "PLANNED": "${{ needs.plan.outputs.planned }}",
            "HOLD": "${{ needs.plan.outputs.hold }}",
            "QUEUED": "${{ github.event_name == 'pull_request' && github.event.pull_request.base.ref == 'main' "
                      "&& github.repository != 'theorem-labs/oss-verify-proofs' }}",
            "PLANNED_TOOLS": "${{ needs.plan.outputs.tools }}",
            "LINT_RESULT": "${{ needs.lint.result }}", "TESTS_RESULT": "${{ needs.tests.result }}",
            "CONTROLS_RESULT": "${{ needs.controls.result }}", "CHECK_RESULT": "${{ needs.check.result }}",
            "STREAM_TOOLS": "${{ needs.plan.outputs.stream_tools }}",
            "STREAM_TOOLS_RESULT": "${{ needs.stream_tools.result }}",
            "SEARCH_ROWS_ROCQ_RESULT": "${{ needs.search_rows_rocq.result }}",
            "CHECKER_REPIN": "${{ needs.plan.outputs.checker_repin }}",
            "CLUSTER_TESTS": "${{ needs.plan.outputs.cluster_tests }}",
            "CLUSTER_TESTS_RESULT": "${{ needs.cluster_tests.result }}",
            "MADE_FROM": "${{ needs.plan.outputs.made_from }}",
            "MADE_FROM_PROOFS": "${{ needs.plan.outputs.made_from_proofs }}",
            "MADE_FROM_RESULT": "${{ needs.made_from.result }}",
            "PUBLIC_ROWS": "${{ needs.plan.outputs.public_rows }}",
            "PUBLIC_ROWS_RESULT": "${{ needs.public_rows.result }}",
            "PRIVATE_IDS": "${{ needs.plan.outputs.private_ids }}",
            "PRIVATE_IDS_RESULT": "${{ needs.private_ids.result }}",
            "OUTSIDE_INPUTS": "${{ needs.plan.outputs.outside_inputs }}",
            "OUTSIDE_INPUTS_RESULT": "${{ needs.outside_inputs.result }}",
            # the queue check's evidence comment, for a check held for the label
            # (test_workflow_verdicts.PrHoldTest)
            "GH_TOKEN": "${{ github.token }}", "PR": "${{ github.event.pull_request.number }}",
            "HEAD_SHA": "${{ github.event.pull_request.head.sha }}", "VM_EVIDENCE_BY": "sjawhar-agent[bot]",
            # the parts a check of record outside this run checked: the pinned tree's deferred check, or a merge
            # queue group or a pull request checked on a VM; and the units of the plan's cluster a pull request's
            # run left to the merge queue group (test_workflow_verdicts.CollectTest)
            "CHECKED_ELSEWHERE": "${{ needs.plan.outputs.checked_elsewhere }}",
            "CHECKED_ELSEWHERE_NOTE": "${{ needs.plan.outputs.checked_elsewhere_note }}",
            # the build parts a merge queue group at another tree than the pinned one deferred by key (the plan step,
            # test_workflow_verdicts.PlanToolsTest)
            "DEFERRED_NOTE": "${{ needs.plan.outputs.deferred_note }}",
            "CLUSTER_SKIPPED": "${{ needs.plan.outputs.cluster_skipped }}",
            # the ratchet's job, and where it runs: on a pull request and a merge queue group of the internal
            # repository (test_workflow_verdicts.CollectTest)
            "UNREAD_TABLES_RESULT": "${{ needs.unread_tables.result }}",
            "INTERNAL": "${{ github.repository != 'theorem-labs/oss-verify-proofs' }}"}))
        # no draft listed, so fetch-drafts was skipped, as the release line's own step requires; a pull request of the
        # internal repository, whose ratchet ran and passed (the step reads the event's name as GitHub sets it)
        nothing = {"DRAFTS_LISTED": "false", "FETCH_DRAFTS_RESULT": "skipped",
                   "PLAN_RESULT": "success", "TESTS": "false", "CONTROLS": "false", "REPOSITORY_LINT": "false",
                   "UNITS": "0", "PLANNED": "0", "HOLD": "none", "QUEUED": "true", "PLANNED_TOOLS": "base",
                   "LINT_RESULT": "success",
                   "TESTS_RESULT": "skipped", "CONTROLS_RESULT": "skipped", "CHECK_RESULT": "skipped",
                   "GH_TOKEN": "t", "PR": "7", "HEAD_SHA": "c" * 40, "VM_EVIDENCE_BY": "sjawhar-agent[bot]",
                   "CHECKED_ELSEWHERE": "false", "CHECKED_ELSEWHERE_NOTE": "", "DEFERRED_NOTE": "",
                   "CLUSTER_SKIPPED": "",
                   "STREAM_TOOLS": "false", "STREAM_TOOLS_RESULT": "skipped", "SEARCH_ROWS_ROCQ_RESULT": "skipped",
                   "CHECKER_REPIN": "false",
                   "LPS_PIN": "false", "LPS_PIN_RESULT": "skipped",
                   "CLUSTER_TESTS": "false", "CLUSTER_TESTS_RESULT": "skipped",
                   "MADE_FROM": "false", "MADE_FROM_PROOFS": "[]", "MADE_FROM_RESULT": "skipped",
                   "PUBLIC_ROWS": "false", "PUBLIC_ROWS_RESULT": "skipped",
                   "PRIVATE_IDS": "false", "PRIVATE_IDS_RESULT": "skipped",
                   "OUTSIDE_INPUTS": "false", "OUTSIDE_INPUTS_RESULT": "skipped",
                   "UNREAD_TABLES_RESULT": "success", "INTERNAL": "true", "GITHUB_EVENT_NAME": "pull_request",
                   # the legs: the plan names no harness, so its `plan` and its `route` are []
                   "HOSTED": "false", "ROUTE": "false",
                   # the gateway model's job, where pr.yml has it: a merge queue group's alone, so a pull request
                   # skips it
                   **dict.fromkeys(self.gateway_env(), "skipped")}
        # a merge queue group's, where pr.yml has the gateway model's job: gateway-model-group.yml's route answered, and
        # the call passed
        gateway_model = dict.fromkeys(self.gateway_env(), "success")
        # every answer true: repository_lint true starts the whole_tree_lint job beside the tests job, which runs the
        # tools' tests and passed
        # a leg of check holds the 3 harnesses, and the plan's `route` is [], as the public repository's is
        everything = dict(nothing, TESTS="true", CONTROLS="true", REPOSITORY_LINT="true", UNITS="3", PLANNED="3",
                          HOSTED="true",
                          TESTS_RESULT="success", CONTROLS_RESULT="success", CHECK_RESULT="success",
                          STREAM_TOOLS="true", STREAM_TOOLS_RESULT="success", SEARCH_ROWS_ROCQ_RESULT="success",
                          # release.yaml, toolchain/ or theories/ changed: lps_pin ran and passed.  It waits for the
                          # plan alone, so a draft runs it too (Dispatch issue OSSV-440: on #2360 nothing compiled its
                          # theories/ change).
                          LPS_PIN="true", LPS_PIN_RESULT="success",
                          CLUSTER_TESTS="true", CLUSTER_TESTS_RESULT="success",
                          MADE_FROM="true", MADE_FROM_PROOFS='["projects/curl/fuzz_bufq"]',
                          MADE_FROM_RESULT="success", PUBLIC_ROWS="true", PUBLIC_ROWS_RESULT="success",
                          PRIVATE_IDS="true", PRIVATE_IDS_RESULT="success",
                          OUTSIDE_INPUTS="true", OUTSIDE_INPUTS_RESULT="success", **gateway_model)
        # a draft: lint, and every job whose `if:` skips a draft, skipped
        draft = dict(everything, HOLD="draft", LINT_RESULT="skipped", TESTS_RESULT="skipped",
                     CONTROLS_RESULT="skipped", CHECK_RESULT="skipped", STREAM_TOOLS_RESULT="skipped",
                     SEARCH_ROWS_ROCQ_RESULT="skipped", CLUSTER_TESTS_RESULT="skipped", MADE_FROM_RESULT="skipped",
                     PUBLIC_ROWS_RESULT="skipped", PRIVATE_IDS_RESULT="skipped", OUTSIDE_INPUTS_RESULT="skipped",
                     UNREAD_TABLES_RESULT="skipped",
                     **dict.fromkeys(self.gateway_env(), "skipped"))
        unlabelled = dict(everything, HOLD="label", CHECK_RESULT="skipped")
        # a plan that answers tests true and repository_lint false, which the reach step gives no run today: the tests
        # job is judged by the tests answer alone, and must pass
        tested = dict(everything, REPOSITORY_LINT="false")
        group = dict(everything, QUEUED="false", GITHUB_EVENT_NAME="merge_group")
        for name, env in (("nothing needed", nothing), ("everything needed and green", everything),
                          ("the base pins this change's tools", dict(everything, PLANNED_TOOLS="head")),
                          ("everything needed, into another base", dict(everything, QUEUED="false")),
                          ("a merge queue group", group),
                          ("the tools' tests without the whole-tree lint: the tests job ran", tested),
                          ("a draft into main: lint skipped", draft),
                          ("no label check, into main: check skipped", unlabelled),
                          ("a draft that plans nothing: lint skipped", dict(draft, TESTS="false", CONTROLS="false",
                                                                            REPOSITORY_LINT="false", UNITS="0",
                                                                            PLANNED="0",
                                                                            LPS_PIN="false",
                                                                            LPS_PIN_RESULT="skipped",
                                                                            STREAM_TOOLS="false", CLUSTER_TESTS="false",
                                                                            MADE_FROM="false", PUBLIC_ROWS="false",
                                                                            PRIVATE_IDS="false",
                                                                            OUTSIDE_INPUTS="false")),
                          ("no label, plans nothing, no queue", dict(nothing, HOLD="label", QUEUED="false")),
                          ("the build-cluster runner's tests alone needed and green",
                           dict(nothing, CLUSTER_TESTS="true", CLUSTER_TESTS_RESULT="success")),
                          # the plan gives repository_lint and tests together (the reach step's fast filter), so this
                          # step judges the tests job by tests alone; whole_tree_lint's own step judges repository_lint
                          ("repository_lint without tests: the tests job judged by tests alone",
                           dict(nothing, REPOSITORY_LINT="true")),
                          ("a unit's proofs alone, nothing held, checked",
                           dict(nothing, MADE_FROM_PROOFS='["projects/curl/fuzz_bufq"]', MADE_FROM_RESULT="success")),
                          ("a unit's proofs alone, held for the label, not checked",
                           dict(nothing, HOLD="label", MADE_FROM_PROOFS='["projects/curl/fuzz_bufq"]')),
                          # the plan routes private_ids in a merge queue group alone: on a pull request and a push it
                          # answers false for a change to the rule, and the job's skip by that event rule passes
                          ("a change to the private-commit rule on a pull request, its job skipped by the event rule",
                           dict(everything, PRIVATE_IDS="false", PRIVATE_IDS_RESULT="skipped")),
                          ("a change to the private-commit rule on a push, its job skipped by the event rule",
                           dict(everything, QUEUED="false", PRIVATE_IDS="false", PRIVATE_IDS_RESULT="skipped")),
                          # the ratchet runs on the internal repository's pull requests and groups alone
                          ("the public repository: no ratchet",
                           dict(nothing, INTERNAL="false", QUEUED="false", UNREAD_TABLES_RESULT="skipped")),
                          ("a push: no ratchet",
                           dict(nothing, GITHUB_EVENT_NAME="push", QUEUED="false", UNREAD_TABLES_RESULT="skipped")),
                          # a change that moves images.checker runs the compiled rows' test in the new image on the
                          # internal repository, which alone has dev/stream/
                          ("a checker repin, its compiled rows' test passed",
                           dict(nothing, CHECKER_REPIN="true", SEARCH_ROWS_ROCQ_RESULT="success")),
                          ("a checker repin on the public repository: no compiled rows' test",
                           dict(nothing, CHECKER_REPIN="true", INTERNAL="false", QUEUED="false",
                                UNREAD_TABLES_RESULT="skipped")),
                          *([("a merge queue group: the gateway model's jobs alone needed and green",
                              dict(nothing, QUEUED="false", GITHUB_EVENT_NAME="merge_group", **gateway_model))]
                            if GATEWAY_MODEL_JOB in self.jobs else [])):
            with self.subTest(case=name):
                rc, output = self.required_step(collect, env)
                self.assertEqual(rc, 0, output)
                self.assertEqual("checks skipped: " in output, "check skipped" in name, output)
                self.assertEqual("lint skipped: a draft" in output, "lint skipped" in name, output)
                self.assertNotIn("skipped on purpose", output)
        # with no merge queue after the pull request (another base, or the public repository), a held check never
        # looks green, and neither does a draft
        rc, output = self.required_step(collect, dict(unlabelled, QUEUED="false"))
        self.assertEqual(rc, 1, output)
        self.assertIn("planned checks not run at this head", output)
        self.assertIn("add the label `check` and re-run all jobs", output)
        rc, output = self.required_step(collect, dict(draft, QUEUED="false"))
        self.assertEqual(rc, 1, output)
        self.assertIn("a draft: lint and the jobs that skip a draft did not run at this head; mark it ready for review",
                      output)
        bad = [("plan failed", dict(nothing, PLAN_RESULT="failure")),
               ("no tests answer", dict(nothing, TESTS="")), ("no controls answer", dict(nothing, CONTROLS="")),
               ("no repository_lint answer", dict(nothing, REPOSITORY_LINT="")),
               ("a tests answer of another word", dict(nothing, TESTS="yes")),
               ("no units answer", dict(nothing, UNITS="")), ("units not a count", dict(nothing, UNITS="1 2")),
               ("no planned answer", dict(nothing, PLANNED="")),
               ("more units left than planned", dict(everything, UNITS="4")),
               # a unit left out of the check jobs with no check of record and no unit of the cluster for it
               ("fewer units left than planned, and no reason", dict(everything, UNITS="2")),
               ("a unit of the cluster left to a merge queue that does not follow",
                dict(everything, QUEUED="false", UNITS="2", CLUSTER_SKIPPED="acme/long_fuzzer\tno marker")),
               ("no tools answer", dict(nothing, PLANNED_TOOLS="")),
               ("a tools answer of another word", dict(nothing, PLANNED_TOOLS="base/tools")),
               ("repository_lint without tests, yet the tools' tests ran",
                dict(nothing, REPOSITORY_LINT="true", TESTS_RESULT="success")),
               ("lint failed", dict(nothing, LINT_RESULT="failure")),
               # the jobs that waited for lint wait for the plan alone, so they ran and passed; check still waits
               ("lint failed, every job that does not wait for it green",
                dict(everything, LINT_RESULT="failure", CHECK_RESULT="skipped")),
               # the tests job runs the tools' tests wherever the plan answers tests, beside the whole_tree_lint job
               # where that job starts too, and must pass in both
               ("tests needed, not run", dict(tested, TESTS_RESULT="skipped")),
               ("tests needed, failed", dict(tested, TESTS_RESULT="failure")),
               ("the whole-tree lint job starts, and the tests job beside it did not run",
                dict(everything, TESTS_RESULT="skipped")),
               ("the whole-tree lint job starts, and the tests job beside it failed",
                dict(everything, TESTS_RESULT="failure")),
               ("the whole-tree lint job starts, and the tests job beside it was cancelled",
                dict(everything, TESTS_RESULT="cancelled")),
               ("controls needed, not run", dict(everything, CONTROLS_RESULT="skipped")),
               ("check needed, cancelled", dict(everything, CHECK_RESULT="cancelled")),
               ("tests not needed, yet ran", dict(nothing, TESTS_RESULT="success")),
               ("no harness planned, yet check ran", dict(nothing, CHECK_RESULT="success")),
               ("no hold answer", dict(everything, HOLD="")),
               ("a hold answer of another word", dict(nothing, HOLD="false")),
               ("held, yet check ran", dict(unlabelled, CHECK_RESULT="success")),
               ("a draft, check failed", dict(draft, CHECK_RESULT="failure")),
               ("no stream_tools answer", dict(nothing, STREAM_TOOLS="")),
               ("a stream_tools answer of another word", dict(nothing, STREAM_TOOLS="yes")),
               ("the stream tools needed, not run", dict(everything, STREAM_TOOLS_RESULT="skipped")),
               ("the stream tools needed, failed", dict(everything, STREAM_TOOLS_RESULT="failure")),
               ("the stream tools not needed, yet ran", dict(nothing, STREAM_TOOLS_RESULT="success")),
               # the compiled rows' test in the checker image runs on the stream_tools answer, and on a checker repin of
               # the internal repository
               ("the compiled rows' test needed, not run", dict(everything, SEARCH_ROWS_ROCQ_RESULT="skipped")),
               ("the compiled rows' test needed, failed", dict(everything, SEARCH_ROWS_ROCQ_RESULT="failure")),
               ("the compiled rows' test needed, cancelled", dict(everything, SEARCH_ROWS_ROCQ_RESULT="cancelled")),
               ("the compiled rows' test not needed, yet ran", dict(nothing, SEARCH_ROWS_ROCQ_RESULT="success")),
               ("a draft, yet the compiled rows' test ran", dict(draft, SEARCH_ROWS_ROCQ_RESULT="success")),
               ("no checker_repin answer", dict(nothing, CHECKER_REPIN="")),
               ("a checker_repin answer of another word", dict(nothing, CHECKER_REPIN="yes")),
               ("a checker repin, the compiled rows' test not run", dict(nothing, CHECKER_REPIN="true")),
               ("a checker repin, the compiled rows' test failed",
                dict(nothing, CHECKER_REPIN="true", SEARCH_ROWS_ROCQ_RESULT="failure")),
               ("a checker repin on the public repository, yet the compiled rows' test ran",
                dict(nothing, CHECKER_REPIN="true", INTERNAL="false", QUEUED="false", UNREAD_TABLES_RESULT="skipped",
                     SEARCH_ROWS_ROCQ_RESULT="success")),
               ("no cluster_tests answer", dict(nothing, CLUSTER_TESTS="")),
               ("a cluster_tests answer of another word", dict(nothing, CLUSTER_TESTS="yes")),
               ("the build-cluster runner's tests needed, not run", dict(everything, CLUSTER_TESTS_RESULT="skipped")),
               ("the build-cluster runner's tests needed, one leg failed", dict(everything, CLUSTER_TESTS_RESULT="failure")),
               ("the build-cluster runner's tests needed, cancelled", dict(everything, CLUSTER_TESTS_RESULT="cancelled")),
               ("the build-cluster runner's tests not needed, yet ran", dict(nothing, CLUSTER_TESTS_RESULT="success")),
               ("a draft, yet the build-cluster runner's tests ran", dict(draft, CLUSTER_TESTS_RESULT="success")),
               ("no lps_pin answer", dict(nothing, LPS_PIN="")),
               ("an lps_pin answer of another word", dict(nothing, LPS_PIN="yes")),
               # the shape of #2360: a theories/ change whose every build job was skipped
               ("theories/ changed, yet nothing compiled it", dict(everything, LPS_PIN_RESULT="skipped")),
               ("a draft whose theories/ change nothing compiled", dict(draft, LPS_PIN_RESULT="skipped")),
               ("the pins changed, the LPS pin check failed", dict(everything, LPS_PIN_RESULT="failure")),
               ("the pins changed, the LPS pin check cancelled", dict(everything, LPS_PIN_RESULT="cancelled")),
               ("no release.yaml, toolchain/ or theories/ change, yet the LPS pin check ran",
                dict(nothing, LPS_PIN_RESULT="success")),
               ("no made_from_proofs answer", dict(nothing, MADE_FROM_PROOFS="")),
               ("a made_from_proofs answer that is not a list", dict(nothing, MADE_FROM_PROOFS="true")),
               ("a unit's proofs alone, nothing held, not checked",
                dict(nothing, MADE_FROM_PROOFS='["projects/curl/fuzz_bufq"]')),
               ("a unit's proofs alone, held for the label, yet checked",
                dict(nothing, HOLD="label", MADE_FROM_PROOFS='["projects/curl/fuzz_bufq"]',
                     MADE_FROM_RESULT="success")),
               ("no public_rows answer", dict(nothing, PUBLIC_ROWS="")),
               ("a public_rows answer of another word", dict(nothing, PUBLIC_ROWS="yes")),
               ("the record changed, its rows' check not run", dict(everything, PUBLIC_ROWS_RESULT="skipped")),
               ("the record changed, a row failed", dict(everything, PUBLIC_ROWS_RESULT="failure")),
               ("the record did not change, yet its rows' check ran", dict(nothing, PUBLIC_ROWS_RESULT="success")),
               ("a draft, yet the rows' check ran", dict(draft, PUBLIC_ROWS_RESULT="success")),
               ("no private_ids answer", dict(nothing, PRIVATE_IDS="")),
               ("a private_ids answer of another word", dict(nothing, PRIVATE_IDS="yes")),
               ("a file of the private-commit rule changed, its check not run",
                dict(everything, PRIVATE_IDS_RESULT="skipped")),
               ("a file of the private-commit rule changed, its check failed",
                dict(everything, PRIVATE_IDS_RESULT="failure")),
               ("a file of the private-commit rule changed, its check cancelled",
                dict(everything, PRIVATE_IDS_RESULT="cancelled")),
               ("no file of the rule changed, yet its check ran", dict(nothing, PRIVATE_IDS_RESULT="success")),
               ("a draft, yet the private-commit rule's check ran", dict(draft, PRIVATE_IDS_RESULT="success")),
               ("the ratchet failed", dict(nothing, UNREAD_TABLES_RESULT="failure")),
               ("the ratchet did not run", dict(nothing, UNREAD_TABLES_RESULT="skipped")),
               ("the ratchet cancelled", dict(nothing, UNREAD_TABLES_RESULT="cancelled")),
               ("no ratchet result", dict(nothing, UNREAD_TABLES_RESULT="")),
               ("a merge queue group, the ratchet failed", dict(group, UNREAD_TABLES_RESULT="failure")),
               ("a merge queue group, the ratchet did not run", dict(group, UNREAD_TABLES_RESULT="skipped")),
               ("the public repository, yet the ratchet ran",
                dict(nothing, INTERNAL="false", QUEUED="false", UNREAD_TABLES_RESULT="success")),
               ("a push, yet the ratchet ran",
                dict(nothing, GITHUB_EVENT_NAME="push", QUEUED="false", UNREAD_TABLES_RESULT="success")),
               ("a draft, yet the ratchet ran", dict(draft, UNREAD_TABLES_RESULT="success")),
               ("no outside_inputs answer", dict(nothing, OUTSIDE_INPUTS="")),
               ("an outside_inputs answer of another word", dict(nothing, OUTSIDE_INPUTS="yes")),
               ("a project.yaml or failure_handlers.tsv changed, their tests not run",
                dict(everything, OUTSIDE_INPUTS_RESULT="skipped")),
               ("a project.yaml or failure_handlers.tsv changed, their tests failed",
                dict(everything, OUTSIDE_INPUTS_RESULT="failure")),
               ("nothing they read changed, yet the outside inputs' tests ran",
                dict(nothing, OUTSIDE_INPUTS_RESULT="success")),
               ("a draft, yet the outside inputs' tests ran", dict(draft, OUTSIDE_INPUTS_RESULT="success"))]
        if GATEWAY_MODEL_JOB in self.jobs:
            bad += [("no wanted gateway_model result", dict(nothing, GATEWAY_MODEL="")),
                    ("no gateway_model result", dict(nothing, GATEWAY_MODEL_RESULT="")),
                    ("the gateway model's job needed, not run", dict(everything, GATEWAY_MODEL_RESULT="skipped")),
                    ("the gateway model's job needed, failed", dict(everything, GATEWAY_MODEL_RESULT="failure")),
                    ("the gateway model's job needed, cancelled", dict(everything, GATEWAY_MODEL_RESULT="cancelled")),
                    ("the gateway model's job not needed, yet it ran", dict(nothing, GATEWAY_MODEL_RESULT="success")),
                    ("a draft, yet the gateway model's job ran", dict(draft, GATEWAY_MODEL_RESULT="success"))]
        for name, env in bad:
            with self.subTest(case=name):
                rc, output = self.required_step(collect, env)
                self.assertEqual(rc, 1, output)
        # The publishing tools' tests run in enroll_publish_tests (Dispatch issue OSSV-737), which required's step after
        # this one holds to the plan's own enroll_publish_tests answer: needed and not run or failed, not needed yet
        # run, and a draft that ran them each fail that step.  The control: needed and green, not needed and skipped.
        jobs = ("whole_tree_lint, enroll_publish_tests, stream_outside_tests, stream_alone_tests and "
                "stream_whole_tree_tests passed where their conditions started them")
        routed = {"QUEUE_CHECKED": "", "PLAN_RESULT": "success", "LINT_RESULT": "success", "REPOSITORY_LINT": "true",
                  "HOLD": "none", "ENROLL_PUBLISH_TESTS": "true", "STREAM_TOOLS": "true", "STREAM_FAST": "true",
                  "WHOLE_TREE_LINT_RESULT": "success", "ENROLL_PUBLISH_TESTS_RESULT": "success",
                  "STREAM_OUTSIDE_TESTS_RESULT": "success", "STREAM_ALONE_TESTS_RESULT": "success",
                  "STREAM_WHOLE_TREE_TESTS_RESULT": "success"}
        unrouted = dict(routed, ENROLL_PUBLISH_TESTS="false", ENROLL_PUBLISH_TESTS_RESULT="skipped")
        # a draft is the plan's hold answer `draft`, which each job's if: skips
        drafted = dict(routed, HOLD="draft", LINT_RESULT="skipped", WHOLE_TREE_LINT_RESULT="skipped",
                       ENROLL_PUBLISH_TESTS_RESULT="skipped", STREAM_OUTSIDE_TESTS_RESULT="skipped",
                       STREAM_ALONE_TESTS_RESULT="skipped", STREAM_WHOLE_TREE_TESTS_RESULT="skipped")
        for name, env, want in (
                ("control: the publishing tools' tests needed and green", routed, 0),
                ("control: the publishing tools' tests not needed and skipped", unrouted, 0),
                ("the publishing tools' tests needed, not run", dict(routed, ENROLL_PUBLISH_TESTS_RESULT="skipped"), 1),
                ("the publishing tools' tests needed, failed", dict(routed, ENROLL_PUBLISH_TESTS_RESULT="failure"), 1),
                ("the publishing tools' tests not needed, yet ran",
                 dict(unrouted, ENROLL_PUBLISH_TESTS_RESULT="success"), 1),
                ("a draft, yet the publishing tools' tests ran", dict(drafted, ENROLL_PUBLISH_TESTS_RESULT="success"),
                 1)):
            with self.subTest(case=name):
                rc, output = self.required_step(jobs, env)
                self.assertEqual(rc, want, output)

    def test_required_names_a_failed_plan_and_not_lint(self):
        """A plan that failed or was cancelled sets no output, and skips lint and every other job after it (each one's
        `if:` wants a plan that succeeded): required fails and names the plan, the job that failed, and not lint,
        which did not run."""
        collect = COLLECT_STEP
        step = next(s for s in self.jobs["required"]["steps"] if s.get("name") == collect)
        for result in ("failure", "cancelled"):
            # every output of the plan empty: DRAFTS_LISTED is `needs.plan.outputs.draft_legs != '[]'`, true on ''
            env = {"DRAFTS_LISTED": "true", "FETCH_DRAFTS_RESULT": "skipped", "PLAN_RESULT": result,
                   "TESTS": "", "CONTROLS": "", "REPOSITORY_LINT": "", "UNITS": "", "PLANNED": "",
                   "CLUSTER_SKIPPED": "", "HOLD": "", "QUEUED": "true",
                   "PLANNED_TOOLS": "", "LINT_RESULT": "skipped", "TESTS_RESULT": "skipped",
                   "CONTROLS_RESULT": "skipped", "CHECK_RESULT": "skipped",
                   "GH_TOKEN": "t", "PR": "7", "HEAD_SHA": "c" * 40, "VM_EVIDENCE_BY": "sjawhar-agent[bot]",
                   "CHECKED_ELSEWHERE": "", "CHECKED_ELSEWHERE_NOTE": "", "DEFERRED_NOTE": "",
                   "STREAM_TOOLS": "", "STREAM_TOOLS_RESULT": "skipped", "SEARCH_ROWS_ROCQ_RESULT": "skipped",
                   "CHECKER_REPIN": "",
                   "LPS_PIN": "", "LPS_PIN_RESULT": "skipped",
                   "CLUSTER_TESTS": "", "CLUSTER_TESTS_RESULT": "skipped",
                   "MADE_FROM": "", "MADE_FROM_PROOFS": "", "MADE_FROM_RESULT": "skipped",
                   "PUBLIC_ROWS": "", "PUBLIC_ROWS_RESULT": "skipped",
                   "PRIVATE_IDS": "", "PRIVATE_IDS_RESULT": "skipped",
                   "OUTSIDE_INPUTS": "", "OUTSIDE_INPUTS_RESULT": "skipped",
                   # the ratchet's job needs the plan, so it was skipped too
                   "UNREAD_TABLES_RESULT": "skipped", "INTERNAL": "true"}
            # the gateway model's job, where pr.yml has it: it needs the plan, so it was skipped too
            env.update(dict.fromkeys(self.gateway_env(), "skipped"))
            # the legs, here: both comparisons true on the empty outputs, and the route jobs skipped with lint
            env.update({k: v for k, v in (("HOSTED", "true"), ("ROUTE", "true"), ("ROUTE_RESULT", "skipped"))
                        if k in self.route_env()})
            self.assertEqual(set(env), set(step["env"]))
            with self.subTest(plan=result):
                rc, output = self.required_step(collect, env)
                self.assertEqual(rc, 1, output)
                self.assertIn("::error::the plan failed", output)
                self.assertNotIn("lint failed", output)


class ScheduledProofCheck(unittest.TestCase):
    """weekly.yml is the one workflow that checks proofs on a schedule with check-units.sh. A publication checks only
    the parts whose keys it changes (pr.yml and release-check.yml also check each change by its own diff), so
    weekly.yml's Monday run is what checks again every proof that no change touched (docs/versioning.md). A scheduled
    check publishes nothing. rocq-dev.yml (Dispatch issue OSSV-868) also checks every unit once a week, on a checker
    built from upstream Rocq's dev, through the CI route. It gates nothing: no check of record, release or required
    check reads its results."""

    def workflows(self):
        """Each workflow of .github/workflows by its name, each step that runs a script of .github/scripts/pr/ given
        that script's text (helpers.with_scripts)."""
        d = os.path.join(REPO, ".github", "workflows")
        if not os.path.isdir(d):
            self.skipTest("no .github/workflows beside tools/oft")
        return {name: helpers.with_scripts(yamlio.load_file(os.path.join(d, name))) for name in sorted(os.listdir(d))}

    def test_only_weekly_checks_proofs_on_a_schedule(self):
        """A workflow checks proofs when a step of it runs check-units.sh, or when a job of it calls (`uses:`) a
        workflow of this repository that does, as release.yml calls weekly.yml. rocq-dev.yml's schedule is not counted:
        no step of it runs check-units.sh. Its route jobs give the CI route a command that runs the stream's verdict
        tool in a Job of the build cluster (test_rocq_dev_workflow.py holds its triggers and its jobs)."""
        flows = self.workflows()
        checking = {name for name, w in flows.items()
                    if any("check-units.sh" in s.get("run", "") for job in w["jobs"].values()
                           for s in job.get("steps", []))}
        while True:
            callers = {name for name, w in flows.items() if name not in checking
                       and any(job.get("uses", "").removeprefix("./.github/workflows/") in checking
                               for job in w["jobs"].values())}
            if not callers:
                break
            checking |= callers
        self.assertTrue({"pr.yml", "release-check.yml", "weekly.yml", "release.yml"} <= checking, checking)
        for name in sorted(checking - {"weekly.yml"}):
            with self.subTest(workflow=name):
                self.assertNotIn("schedule", flows[name]["on"])
        self.assertEqual(flows["weekly.yml"]["on"].get("schedule"), [{"cron": "17 3 * * 1"}])

    def test_a_scheduled_weekly_run_checks_every_unit(self):
        """A scheduled run has no inputs, so the plan step's UNITS is empty and it plans every unit of the tree. It runs
        in the public repository (id 1430054678) only: there plan's condition holds on a schedule (test_workflow_verdicts
        tests the condition in each repository)."""
        plan = self.workflows()["weekly.yml"]["jobs"]["plan"]
        self.assertEqual(plan["if"], "github.event_name != 'schedule' || github.repository_id == '1430054678'")
        step = next(s for s in plan["steps"] if s.get("id") == "plan")
        self.assertEqual(step["env"]["UNITS"], "${{ inputs.units }}")
        self.assertIn("jq -r '.units[]' \"$RUNNER_TEMP/all.json\" > \"$RUNNER_TEMP/units.txt\"", step["run"])

    def test_release_check_s_check_job_runs_no_tool_outside_the_checker(self):
        """release-check.yml plans no proof for a change to the files keys.NOT_THE_CHECKER names, so its check job
        may not run them: it runs oft.fetch and check-units.sh (oft.check), never `python -m oft`, whose __main__
        imports the lint, the planner and the rest."""
        job = self.workflows()["release-check.yml"]["jobs"]["check"]
        runs = " ".join(s.get("run", "") for s in job["steps"])
        self.assertIn("python -m oft.fetch", runs)
        self.assertNotRegex(runs, r"python3? -m oft\s")


# A gh stand-in for the calls of pr.yml's queue_run: the runs of a workflow, filtered by the query as GitHub filters
# them (event, head_sha, branch, and status, which GitHub matches with a run's status or its conclusion), one run's
# jobs, and one commit's parents (and its tree, from `trees`).  With `answers` in the data, the n-th list call takes the
# n-th of them (the last again once they run out), counted in the file <data>.lists beside the data: a list of runs
# (None: the call fails), or {"runs": ..., "jobs": ...}, whose jobs also answer the reads of jobs after that call.
# A list is paged as the API pages it (per_page, default 30): without --paginate gh reads the first page only, and
# with it every page, each through the step's own --jq.  Anything else is an error.
FAKE_GH_API = r'''import json, os, subprocess, sys, urllib.parse
path = %s
with open(path) as f:
    data = json.load(f)
args = sys.argv[1:]
paginate = "--paginate" in args
args = [a for a in args if a != "--paginate"]
url = urllib.parse.urlparse(args[1])
query = dict(urllib.parse.parse_qsl(url.query))
jq = args[args.index("--jq") + 1] if "--jq" in args else "."
parts = url.path.strip("/").split("/")
lists = 0
if os.path.exists(path + ".lists"):
    with open(path + ".lists") as f:
        lists = int(f.read())
if parts[-1] == "runs" and "workflows" in parts:
    lists += 1
    with open(path + ".lists", "w") as f:
        f.write(str(lists))
if data.get("answers") and lists:
    answer = data["answers"][min(lists, len(data["answers"])) - 1]
    data.update(answer if isinstance(answer, dict) else {"runs": answer})
key = None
if parts[-1] == "jobs":
    if parts[-2] not in data["jobs"]:
        sys.exit("gh: no jobs for run " + parts[-2])
    key, items = "jobs", data["jobs"][parts[-2]]
elif parts[-2] == "commits":
    if parts[-1] not in data["parents"]:
        sys.exit("gh: no commit " + parts[-1])
    bodies = [{"sha": parts[-1], "parents": [{"sha": p} for p in data["parents"][parts[-1]]],
               "commit": {"tree": {"sha": data.get("trees", {}).get(parts[-1])}}}]
elif parts[-1] == "runs" and "workflows" in parts:
    if data["runs"] is None:
        sys.exit("gh: the run list cannot be read")
    key, items = "workflow_runs", [r for r in data["runs"]
        if all(query[q] in [str(r[k]) for k in ks]
               for q, ks in (("event", ["event"]), ("head_sha", ["head_sha"]), ("branch", ["head_branch"]),
                             ("status", ["status", "conclusion"]))
               if q in query)]
else:
    sys.exit("gh: no answer for " + args[1])
if key:
    size = int(query.get("per_page", 30))
    pages = [items[i:i + size] for i in range(0, len(items), size)] or [[]]
    bodies = [{"total_count": len(items), key: page} for page in (pages if paginate else pages[:1])]
for body in bodies:
    rc = subprocess.run(["jq", "-r", jq], input=json.dumps(body), text=True).returncode
    if rc:
        sys.exit(rc)
'''


def restores_a_dune_cache(step):
    """A step that would put a dune cache on the runner: actions/cache/restore, and the combined actions/cache, which
    restores at the start of the job and saves at its end.  actions/cache/save only writes, so it is not one."""
    uses = step.get("uses", "")
    if not (uses.startswith("actions/cache@") or uses.startswith("actions/cache/restore@")):
        return False
    return "dune" in str(step.get("with", {}).get("path", ""))


class NoDuneCache(unittest.TestCase):
    """dune restores a cache entry without hashing the bytes it copies, and the kernel does not check a compiled file
    again when a proof loads it: a valid Statements.vo of a weaker statement put in a restored cache made doctored
    proofs pass check-units.sh (27 October 02:22Z).  And a cache that one unit's check writes and another's reads lets
    the first change the second's result.  So no workflow restores or saves a dune cache, no CI job uses a shared dune
    store, and check-units.sh runs dune with its cache off, in a container of each unit's own; each container of the
    checker image runs at the stack `oft check` asks for."""
    CACHE = "actions/cache@5a3ec84eff668545956fd18022155c47e93e2684"
    RESTORE = "actions/cache/restore@5a3ec84eff668545956fd18022155c47e93e2684"
    SAVE = "actions/cache/save@5a3ec84eff668545956fd18022155c47e93e2684"

    def test_no_workflow_restores_or_saves_a_dune_cache(self):
        d = os.path.join(REPO, ".github", "workflows")
        if not os.path.isdir(d):
            self.skipTest("no .github/workflows beside tools/oft")
        for name in sorted(os.listdir(d)):
            for job_name, job in yamlio.load_file(os.path.join(d, name))["jobs"].items():
                for s in job.get("steps", []):
                    if s.get("uses", "").startswith("actions/cache"):
                        with self.subTest(workflow=name, job=job_name, step=s.get("name")):
                            self.assertNotIn("dune", str(s["with"]), "a dune cache step")

    def test_no_workflow_restores_a_dune_cache(self):
        d = os.path.join(REPO, ".github", "workflows")
        if not os.path.isdir(d):
            self.skipTest("no .github/workflows beside tools/oft")
        for name in sorted(os.listdir(d)):
            for job_name, job in yamlio.load_file(os.path.join(d, name))["jobs"].items():
                for s in job.get("steps", []):
                    with self.subTest(workflow=name, job=job_name, step=s.get("name", s.get("uses"))):
                        self.assertFalse(restores_a_dune_cache(s), "a step that restores a dune cache")

    def test_a_dune_cache_restore_is_caught_however_it_is_written(self):
        """The planted positives of the rule above: the combined action is a restore too, and a job that only saves
        the cache, or caches something else, is not."""
        dune = {"path": "${{ runner.temp }}/dune-cache", "key": "k"}
        for uses in (self.CACHE, self.RESTORE):
            with self.subTest(uses=uses):
                self.assertTrue(restores_a_dune_cache({"uses": uses, "with": dune}))
        for step in ({"uses": self.SAVE, "with": dune},
                     {"uses": self.CACHE, "with": {"path": "${{ runner.temp }}/assets", "key": "k"}},
                     {"uses": self.RESTORE, "with": {"path": "~/.cache/pip", "key": "k"}},
                     {"uses": "actions/checkout@v4", "with": {"path": "dune-cache"}},
                     {"run": "echo no uses at all"}):
            with self.subTest(step=step):
                self.assertFalse(restores_a_dune_cache(step))

    def test_check_units_runs_dune_with_its_cache_off(self):
        with open(os.path.join(REPO, "tools", "oft", "ci", "check-units.sh")) as f:
            script = f.read()
        self.assertIn("-e DUNE_CACHE=disabled", script)
        self.assertNotIn("XDG_CACHE_HOME", script)
        self.assertNotIn("CACHE:", script)

    def test_every_checker_container_runs_at_the_stack_oft_check_asks_for(self):
        """The container's hard limit is what `oft check` can raise its soft limit to (check.py, raise_stack_limit:
        min(hard, STACK_NEEDED)), so a checker container below STACK_NEEDED caps every compile -- plugin-hostd's
        fuzz_command overflows at 1 GiB.  So check-units.sh names the stack, soft and hard, on every container of the
        checker image: each unit check's `docker run`, in the unit's own checker (`unit_checker`, OSSV-769), and the
        facts run, whose image is the checker's when there are units (the checker arm of `facts_image`).  The two are
        held to each other here rather than written down twice."""
        with open(os.path.join(REPO, "tools", "oft", "ci", "check-units.sh")) as f:
            script = f.read()
        self.assertEqual(check.STACK_NEEDED, 2 << 30)
        limit = "--ulimit stack=%d:%d" % (check.STACK_NEEDED, check.STACK_NEEDED)
        self.assertIn("stack=(%s)" % limit, script)
        runs = re.findall(r'docker run [^\n]*(?:\\\n[^\n]*)*"(?:\$checker|\$\{unit_checker\[\$u\]\})"', script)
        self.assertTrue(runs, "no unit check's docker run of the checker image")
        arms = [a for a in re.findall(r'\bfacts_image=\(([^)\n]*)\)', script) if a.endswith('"$checker"')]
        self.assertEqual(len(arms), 1, "no single checker arm of facts_image")
        self.assertLess(script.index("stack=("), script.index("facts_image=("), "the stack is defined after its use")
        for run in runs + arms:
            with self.subTest(run=run[:80]):
                self.assertIn('"${stack[@]}"', run)


def put_classifier_proof(t, elf, pinned):
    """Prove zlib/checksum_fuzzer/plain_halts in t with a classifier program, classifier/c, whose bytes are elf and
    whose SHA-256 its proof.yaml pins as pinned, and render t: the proof.yaml's path."""
    d = "proofs/zlib/checksum_fuzzer/plain_halts/"
    t.put_yaml(d + "proof.yaml", {
        "schema": "oss-fuzz-theorems/proof/1", "proves": "zlib/checksum_fuzzer/plain_halts",
        "fingerprint": next(s for s in facts.load(t.root).statements()
                            if s.id == "zlib/checksum_fuzzer/plain_halts").fingerprint,
        "classifier": {"source": "classifier/c.c", "elf": "classifier/c", "sha256": pinned}})
    t.write(d + "Proof.v", "Theorem plain_halts_holds : True. Proof. exact I. Qed.\n")
    t.write(d + "classifier/c.c", "int main(void) { return 0; }\n")
    t.write(d + "classifier/c", elf, "wb")
    assert t.generate() == 0, t.last_output
    return d + "proof.yaml"


class Paths(unittest.TestCase):
    def test_a_stray_path(self):
        with tree() as t:
            t.write("projects/zlib/checksum_fuzzer/scratch/x.log", "a stray file\n")
            self.assertIn("paths", rules_of(t.lint()))

    def test_the_stream_s_operational_tools_are_hand_written_files_of_their_own_top_level(self):
        """dev/stream/ is a top level of its own, outside tools/, so that keys.checker (which lists tools/ alone) holds
        no file of it in any unit's key (dev/stream/README.md).  The paths table must still name it, or every file of
        the stream's tools would be a finding of this rule."""
        for rel in ("dev/stream/README.md", "dev/stream/bin/ossv-tools", "dev/stream/src/ossv/tools.py",
                    "dev/stream/tests/test_x.py"):
            self.assertEqual([c for c, _, _ in paths.classify(rel)], ["hand"], rel)
        with tree() as t:
            t.write("dev/stream/bin/ossv-tools", "#!/bin/sh\necho deployed\n")
            t.write("dev/stream/README.md", "# stream\n")
            self.assertNotIn("paths", rules_of(t.lint()))

    def test_another_top_level_directory_is_still_a_finding(self):
        """Only dev/stream/ is added: a file at any other unlisted top level is reported, as it was before."""
        with tree() as t:
            t.write("streaming/x.md", "a top level the table does not name\n")
            self.assertIn("paths streaming/x.md: matches no path pattern", [str(f) for f in t.lint()])

    def test_a_derived_file(self):
        with tree() as t:
            t.write("projects/zlib/checksum_fuzzer/Statements.vo", "x")
            self.assertIn("paths", rules_of(t.lint()))

    def test_an_opam_file_of_a_project_is_a_finding(self):
        """No row of the paths table owns projects/<project>/rocq-oss-verify-<project>.opam, so lint refuses the file
        as it refuses any path no row names; the same tree without it has no such finding."""
        rel = "projects/zlib/rocq-oss-verify-zlib.opam"
        finding = "paths %s: matches no path pattern" % rel
        with tree() as t:
            self.assertNotIn(finding, [str(f) for f in t.lint()])
            t.write(rel, 'opam-version: "2.0"\n')
            self.assertIn(finding, [str(f) for f in t.lint()])

    def test_the_rows_of_the_prove_tools(self):
        """The paths the prove tools add each have one owner before the tools arrive, so that a pull request into
        main that adds them passes lint by the base's rules: ./theorem, a change's ledger, a build's symbol fact and
        the Symbols.v rendered from it.  A harness named Symbols.v is no harness."""
        for rel, owner in (("theorem", "hand"), ("changes/libreac-35/ledger.tsv", "hand"),
                           ("changes/tools/journal.md", "hand"),
                           ("projects/zlib/checksum_fuzzer/symbols/plain.tsv", "facts"),
                           ("projects/zlib/checksum_fuzzer/Symbols.v", "gen")):
            self.assertEqual([c for c, _, _ in paths.classify(rel)], [owner], rel)
        self.assertEqual(paths.classify("projects/zlib/Symbols.v/harness.yaml"), [])

    def test_the_witness_record_beside_a_proof(self):
        """OSSV-360: the land of a proof writes, beside its Proof.v, the record of which term discharged
        the statement, so a reader checks a credited term against it by conversion.  The table owns it in both
        layouts; without a row the first proof that carries one would be `matches no path pattern`, and the target
        gate would refuse the commit that lands it."""
        for rel in ("proofs/zlib/checksum_fuzzer/plain_halts/plain_halts.witness.json",
                    "projects/zlib/checksum_fuzzer/proofs/plain_halts/plain_halts.witness.json"):
            self.assertEqual([c for c, _, _ in paths.classify(rel)], ["contrib"], rel)
        with tree() as t:
            add_proof(t, "zlib/checksum_fuzzer/plain_halts")
            t.write("proofs/zlib/checksum_fuzzer/plain_halts/plain_halts.witness.json",
                    '{\n "schema": "oss-verify/witness-record/1",\n "node": "plain_halts",\n'
                    ' "term": "OssFuzzTheorems.Proofs.zlib.checksum_fuzzer.lib.A.Sched.plain_halts.plain_halts_holds",\n'
                    ' "require": [\n  [\n   "OssFuzzTheorems.Proofs.zlib.checksum_fuzzer.lib.A.Sched",\n'
                    '   "plain_halts"\n  ]\n ]\n}\n')
            self.assertNotIn("paths", rules_of(t.lint()))

    def test_a_name_git_quotes(self):
        # a path a source pattern admits, so that only the name is wrong
        for name in ('a"b.c', "a\\b.c", "a\tb.c"):
            with tree() as t:
                t.write("projects/zlib/checksum_fuzzer/source/" + name, "int x;\n")
                found = [f for f in t.lint() if f.rule == "paths"]
                self.assertTrue(any("control character" in f.msg for f in found), (name, [str(f) for f in found]))

    def test_paths_equal_up_to_case(self):
        """Two files, or two directories, whose paths differ only in case collide on a case-insensitive checkout."""
        for a, b in (("lib/Ab.v", "lib/aB.v"), ("lib/X/a.v", "lib/x/b.v")):
            with tree() as t:
                for name in (a, b):
                    t.write("proofs/zlib/checksum_fuzzer/" + name, "Lemma x : True.\nProof. exact I. Qed.\n")
                entries = os.listdir(t.path("proofs/zlib/checksum_fuzzer/lib"))
                if not {a.split("/")[1], b.split("/")[1]} <= set(entries):
                    self.skipTest("a case-insensitive file system holds only one of the two spellings")
                found = [str(f) for f in t.lint() if "equal up to case" in f.msg]
                self.assertEqual(len(found), 1, (a, b, found))

    def test_paths_that_differ_in_more_than_case(self):
        with tree() as t:
            for name in ("lib/Ab.v", "lib/Ab_c1.v", "lib/X/a.v", "lib/Y/a.v"):
                t.write("proofs/zlib/checksum_fuzzer/" + name, "Lemma x : True.\nProof. exact I. Qed.\n")
            self.assertFalse([str(f) for f in t.lint() if "equal up to case" in f.msg])

    def test_an_elf_file(self):
        with tree() as t:
            t.write("projects/zlib/checksum_fuzzer/source/a.out", "\x7fELF\x02\x01\x01")
            found = t.lint()
            self.assertTrue(any("an ELF file" in f.msg for f in found))

    NUL = "a NUL byte: binary data is a release asset, not a file in git"

    def test_a_nul_byte_anywhere_in_a_file(self):
        """Past the first 8 KiB too, where the text rules would still read the file as text."""
        for at in (0, 9000):
            with self.subTest(at=at), tree() as t:
                t.write("notes/json.md", "x" * at + "\0 notes\n")
                self.assertIn("paths notes/json.md: " + self.NUL, [str(f) for f in t.lint()])

    def test_binary_data_where_it_belongs(self):
        """A counterexample's and a finding's runs, and the tests' fixtures, are bytes."""
        with tree() as t:
            add_findings(t)
            t.write("tools/oft/tests/fixtures/x.bin", "\0\1\2")
            self.assertTrue(os.path.getsize(t.path("counterexamples/json/fuzzer-parse_bjdata/plain_halts/input.bin")))
            self.assertFalse(any(self.NUL in f.msg for f in t.lint()))
            t.write("counterexamples/json/fuzzer-parse_bjdata/plain_halts/expect.yaml", "\0", "a")
            self.assertTrue(any(self.NUL in str(f) and "expect.yaml" in str(f) for f in t.lint()))

    def test_binary_data_where_it_belongs_in_the_per_project_layout(self):
        """The runs of a counterexample and of a finding in projects/<p>/<h>/ are bytes as in the old layout."""
        with tree() as t:
            add_findings(t)
            self.assertEqual(port.port_worktree(t.root, out=io.StringIO()), 0)
            self.assertEqual(t.generate(), 0, t.last_output)
            cx = "projects/json/fuzzer-parse_bjdata/counterexamples/plain_halts/"
            runs = [cx + "input.bin"] + [os.path.relpath(p, t.root) for p in glob.glob(
                t.path("projects/zlib/checksum_fuzzer/findings/*/input.bin"))]
            self.assertEqual(len(runs), 2, runs)
            for rel in runs:
                t.write(rel, "\0", "a")
            self.assertFalse([str(f) for f in t.lint() if self.NUL in f.msg])
            t.write(cx + "expect.yaml", "\0", "a")
            self.assertEqual([str(f) for f in t.lint() if self.NUL in f.msg],
                             ["paths %sexpect.yaml: %s" % (cx, self.NUL)])

    def test_a_mutant_runs_input_kept_as_evidence_is_bytes(self):
        """A mutant run's input under a fuzz target's provenance/evidence/mutants/<m>/ is a fuzz input, bytes as a
        counterexample's; any other file of that folder, or an input.bin elsewhere in the evidence, is not."""
        with tree() as t:
            self.assertEqual(port.port_worktree(t.root, out=io.StringIO()), 0)
            self.assertEqual(t.generate(), 0, t.last_output)
            ev = "projects/zlib/checksum_fuzzer/proofs/provenance/evidence/"
            t.write(ev + "mutants/len/input.bin", "\0\1\2")
            self.assertFalse([str(f) for f in t.lint() if self.NUL in f.msg])
            for rel in (ev + "mutants/len/run.log", ev + "other/len/input.bin", ev + "mutants/input.bin"):
                t.write(rel, "\0")
            self.assertEqual(sorted(str(f) for f in t.lint() if self.NUL in f.msg),
                             sorted("paths %s: %s" % (rel, self.NUL) for rel in (
                                 ev + "mutants/len/run.log", ev + "other/len/input.bin", ev + "mutants/input.bin")))

    def classifier(self, t, elf, pinned):
        """A classifier proof of zlib/checksum_fuzzer/plain_halts whose proof.yaml pins `pinned` as its program's
        SHA-256; the program's bytes are elf."""
        put_classifier_proof(t, elf, pinned)
        return [str(f) for f in t.lint() if f.rule == "paths"]

    def test_a_classifier_program_its_proof_pins(self):
        elf = b"\x7fELF\x02\x01\x01\0\0 a classifier"
        with tree() as t:
            self.assertEqual(self.classifier(t, elf, hashlib.sha256(elf).hexdigest()), [])
        with tree() as t:
            self.assertEqual(self.classifier(t, elf, "0" * 64), [
                "paths proofs/zlib/checksum_fuzzer/plain_halts/classifier/c: a classifier program whose SHA-256 is not "
                "the classifier.sha256 of proofs/zlib/checksum_fuzzer/plain_halts/proof.yaml"])

    def test_an_elf_file_under_classifier_that_no_proof_pins(self):
        with tree() as t:
            t.write("proofs/zlib/checksum_fuzzer/plain_halts/classifier/other", "\x7fELF\x02\x01\x01\0")
            found = [str(f) for f in t.lint()]
            self.assertIn("paths proofs/zlib/checksum_fuzzer/plain_halts/classifier/other: an ELF file: binaries are "
                          "release assets, not files in git", found)

    PUBLISHING = {"tools/publish/needles.txt": "/" + "home/someone/x\nsomeone" + "@example.com\n",
                  "tools/publish/tests/test_scan.py": "NEEDLE = 'https://github.com/theorem-labs/" + "internal'\n",
                  ".github/workflows/publish.yml": "name: publish\n",
                  ".github/workflows/publish-gate.yml": "name: publish-gate\n"}

    def test_the_internal_paths_have_an_owner_and_their_text_is_not_read(self):
        """tools/publish/ holds the scanner's needles, host paths and addresses on purpose; no release carries it, so
        the text rules read it for secrets alone (test_a_secret_in_an_internal_path_is_a_finding)."""
        with tree() as t:
            for rel, text in self.PUBLISHING.items():
                t.write(rel, text)
            self.assertEqual([str(f) for f in t.lint()], [])

    def test_an_internal_path_is_still_held_to_the_path_rules(self):
        with tree() as t:
            t.write("tools/publish/blob", "\x7fELF\x02\x01\x01")
            self.assertIn("paths tools/publish/blob: an ELF file: binaries are release assets, not files in git",
                          [str(f) for f in t.lint()])

    def test_a_secret_in_an_internal_path_is_a_finding(self):
        """The text rules read an internal path for a private key or an access token alone: a secret in tools/enroll/,
        dev/enroll/ (lint.LINT_ONLY_INTERNAL) or tools/publish/ is as bad as one in a shipped file, while the host paths
        and addresses of tools/publish/ and dev/enroll/ are not read
        (test_the_internal_paths_have_an_owner_and_their_text_is_not_read)."""
        token = "gh" + "p_" + "a" * 36
        key = "-----BEGIN " + "OPENSSH PRIVATE KEY-----"
        with tree() as t:
            t.write("tools/enroll/creds.txt", "x\n" + token + "\n")
            t.write("dev/enroll/creds.txt", token + "\n")
            t.write("dev/enroll/hosts.txt", "/" + "home/someone/x\n")
            t.write("tools/publish/key.txt", key + "\n")
            t.write("tools/publish/needles.txt", "/" + "home/someone/x\n")
            found = sorted((f.where, f.msg) for f in t.lint() if f.rule == "private-data")
            self.assertEqual(found, [("dev/enroll/creds.txt:1", "an access token"),
                                     ("tools/enroll/creds.txt:2", "an access token"),
                                     ("tools/publish/key.txt:1", "a private key")])

    def test_only_a_maintainer_changes_an_internal_path(self):
        with tree() as t:
            for rel, text in self.PUBLISHING.items():
                t.write(rel, text)
            changed = sorted(self.PUBLISHING)
            self.assertEqual(len([f for f in t.lint(changed=changed, pr_kind="contributor") if f.rule == "paths"]),
                             len(changed))
            self.assertEqual(t.lint(changed=changed, pr_kind="maintainer"), [])

    def test_the_elf_fixture_of_the_tools_tests(self):
        """The small ELF files test_symbols reads, built as tools/oft/tests/fixtures/elf/README.md says; any other ELF
        file is still a finding, beside them and under tools/oft/tests/ too."""
        with tree() as t:
            for rel in lint.ELF_FIXTURES:
                t.write(rel, "\x7fELF\x02\x01\x01")
            t.write("tools/oft/tests/fixtures/elf/three.stripped", "\x7fELF\x02\x01\x01")
            t.write("tools/oft/tests/fixtures/tree/a.out", "\x7fELF\x02\x01\x01")
            self.assertEqual([str(f) for f in t.lint() if "an ELF file" in f.msg],
                             ["paths %s: an ELF file: binaries are release assets, not files in git" % rel
                              for rel in ("tools/oft/tests/fixtures/elf/three.stripped",
                                          "tools/oft/tests/fixtures/tree/a.out")])

    def test_an_lfs_pointer(self):
        with tree() as t:
            t.write("notes/json.md", "version https://git-lfs.github.com/spec/v1\noid sha256:00\n")
            self.assertTrue(any("LFS" in f.msg for f in t.lint()))

    def test_gitattributes_that_change_what_a_checkout_holds(self):
        """A checkout that differs from the blobs: an LFS filter, and a working-tree-encoding (a file checked out in
        UTF-16 has NUL bytes, so the text rules would skip it, while GitHub serves its UTF-8 blob)."""
        for line, msg in (("*.bin filter=lfs diff=lfs merge=lfs -text", "an LFS filter"),
                          ("notes/*.md working-tree-encoding=UTF-16LE", "a working-tree-encoding")):
            with self.subTest(line=line), tree() as t:
                t.write(".gitattributes", line + "\n")
                self.assertIn("paths .gitattributes: " + msg, [str(f) for f in t.lint()])

    def test_a_gitattributes_below_the_top_of_the_tree(self):
        """A .gitattributes below the top of the tree sets how git checks out the files under it, so the bytes on disk,
        which the text rules read, can differ from the blobs: `working-tree-encoding` hides a file's text, `eol` and
        `ident` change it.  Whatever it holds, and where a path pattern admits it (a proof's provenance/recipe/ and
        provenance/evidence/, tools/), it is a finding, in the whole tree and as a changed file.  The top one is judged
        by its lines (the case above), and one with no such line is no finding."""
        msg = "a .gitattributes below the top of the tree, which changes how the files under it are checked out"
        for rel, kind in (("projects/zlib/checksum_fuzzer/proofs/provenance/recipe/.gitattributes", "contributor"),
                          ("projects/zlib/checksum_fuzzer/proofs/provenance/evidence/.gitattributes", "contributor"),
                          ("tools/oft/.gitattributes", "maintainer")):
            for text in ("*.txt working-tree-encoding=UTF-16LE\n", "*.md text eol=crlf ident\n", "# no attribute\n"):
                with self.subTest(rel=rel, text=text), tree() as t:
                    t.write(rel, text)
                    want = "paths %s: %s" % (rel, msg)
                    self.assertIn(want, [str(f) for f in t.lint()])
                    self.assertIn(want, [str(f) for f in t.lint(changed=[rel], pr_kind=kind)])
        with tree() as t:
            t.write(".gitattributes", "* text=auto eol=lf\n")
            self.assertEqual([str(f) for f in t.lint() if ".gitattributes" in str(f)], [])

    def test_a_non_release_change_to_facts(self):
        with tree() as t:
            changed = ["projects/zlib/checksum_fuzzer/harness.yaml"]
            self.assertIn("paths", rules_of(t.lint(changed=changed, pr_kind="maintainer")))
            self.assertEqual(t.lint(changed=changed, pr_kind="release"), [])

    def test_a_contributor_outside_proofs(self):
        with tree() as t:
            self.assertIn("paths", rules_of(t.lint(changed=["tools/oft/lint.py"], pr_kind="contributor")))
            self.assertEqual(t.lint(changed=["docs/proving.md"], pr_kind="contributor"), [])

    def test_a_size_cap(self):
        with tree() as t:
            t.write("notes/json.md", "x" * (facts.MAX_BYTES + 1))
            self.assertTrue(any("cap" in f.msg for f in t.lint()))

    # main's cap table before facts.CAPS (lint.CAPS, matched by paths.py's globs: `*` is any part, `**` any number of
    # parts, none included), with the per-project layout's rows that L1 (ossv/recipes #400) added to it
    GLOB_CAPS = [
        ("index/*.tsv", 64 << 20),
        ("projects/*/*/source/**", 256 << 10),
        ("counterexamples/**", 64 << 10),
        ("projects/*/*/counterexamples/**", 64 << 10),
        ("findings/*/*/*/input.bin", 1 << 20),
        ("projects/*/*/findings/*/input.bin", 1 << 20),
        ("findings/*/*/*/control.bin", 1 << 20),
        ("projects/*/*/findings/*/control.bin", 1 << 20),
        ("findings/**", 64 << 10),
        ("projects/*/*/findings/**", 64 << 10),
        ("projects/*/unpatched.yaml", 64 << 10),
        ("proofs/*/*/*/classifier/**", 1 << 20),
        ("projects/*/*/proofs/*/classifier/**", 1 << 20),
        ("projects/*/*/proofs/provenance/evidence/instances/*", 64 << 20),
    ]

    def test_each_file_s_size_cap(self):
        """facts.CAPS: the first pattern that matches the whole path gives the cap, else facts.MAX_BYTES.  It gives
        every path the cap main's glob table gave it: for each row, a path it matches with each `*` filled and `**`
        filled by no part (a file named like the cap's directory: the gate round's B2), one part and two, and the same
        path with its last part changed, a part more or a part less at either end."""
        finding = "findings/zlib/checksum_fuzzer/stand-in-abort/"
        for rel, cap in (("index/statements.tsv", 64 << 20), ("index/sub/statements.tsv", facts.MAX_BYTES),
                         ("projects/zlib/checksum_fuzzer/source/sub/fuzz.c", 256 << 10),
                         ("projects/zlib/checksum_fuzzer/harness.yaml", facts.MAX_BYTES),
                         ("counterexamples/zlib/checksum_fuzzer/asan_halts/expect.yaml", 64 << 10),
                         (finding + "input.bin", 1 << 20), (finding + "control.bin", 1 << 20),
                         (finding + "0001-stand-in.patch", 64 << 10), ("findings/zlib/checksum_fuzzer/series", 64 << 10),
                         ("proofs/zlib/checksum_fuzzer/asan_halts/classifier/run.v", 1 << 20),
                         ("proofs/zlib/checksum_fuzzer/asan_halts/classifier", 1 << 20),
                         ("patches/zlib/0001-stand-in.patch", facts.MAX_BYTES), ("notes/zlib.md", facts.MAX_BYTES)):
            with self.subTest(rel=rel):
                self.assertEqual(facts.file_cap(rel), cap)
        probes = set()
        for pattern, _ in self.GLOB_CAPS:
            filled = [[]]
            for part in pattern.split("/"):
                filled = [f + more for f in filled
                          for more in (([], ["a"], ["a", "b.v"]) if part == "**" else ([part.replace("*", "x")],))]
            for f in filled:
                probes.update("/".join(p) for p in (f, f[:-1] + [f[-1] + "x"], f + ["y"], ["z"] + f, f[1:], f[:-1])
                              if p)
        for rel in sorted(probes):
            glob = next((cap for pattern, cap in self.GLOB_CAPS
                         if paths.match(pattern, rel) is not None), facts.MAX_BYTES)
            with self.subTest(rel=rel):
                self.assertEqual(facts.file_cap(rel), glob)

    def lint_in_a_child(self, t):
        """oft lint over t in a child process, so a read that blocks fails the test instead of hanging it."""
        tools = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
        try:
            r = subprocess.run([sys.executable, "-B", "-m", "oft", "--root", t.root, "lint"], cwd=tools,
                               env=dict(os.environ, PYTHONPATH=tools), capture_output=True, text=True, timeout=60)
        except subprocess.TimeoutExpired:
            self.fail("oft lint blocked reading a file")
        return r.stdout

    def test_a_symlink_is_reported_and_never_read(self):
        """A link to a file outside the tree is not read for text: its target's host path is not reported."""
        with tree() as t, tempfile.TemporaryDirectory() as outside:
            target = os.path.join(outside, "target.md")
            with open(target, "w") as f:
                f.write("see /" + "data/someone/x\n")
            os.remove(t.path("notes/zlib.md"))
            os.symlink(target, t.path("notes/zlib.md"))
            out = self.lint_in_a_child(t)
            self.assertIn("paths notes/zlib.md: a symbolic link", out)
            self.assertNotIn("private-data notes/zlib.md", out)

    def test_a_link_is_a_finding_wherever_it_is(self):
        """No directory of the tree may hold a tracked symbolic link, dev/stream/ (which no release carries) among
        them, whatever the link names: a file beside it, a file outside its directory, nothing, another link, or
        itself."""
        for name, link, target in (
                ("naming a file beside it", "dev/stream/bin/ossv-cb", "cb-90203d09"),
                ("naming a file outside its directory", "dev/stream/tools/cb", "../bin/cb-90203d09"),
                ("dangling", "dev/stream/bin/gone", "never-imported.sh"),
                ("naming another link", "dev/stream/bin/chain", "cb-link"),
                ("naming itself", "dev/stream/bin/loop", "loop")):
            with self.subTest(case=name), tree() as t:
                t.write("dev/stream/bin/cb-90203d09", "#!/bin/sh\necho cb\n")
                os.symlink("cb-90203d09", t.path("dev/stream/bin/cb-link"))
                os.makedirs(os.path.dirname(t.path(link)), exist_ok=True)
                os.symlink(target, t.path(link))
                found = [f for f in t.lint() if f.rule == "paths" and f.where == link]
                self.assertEqual([f.msg for f in found], ["a symbolic link"], [str(f) for f in t.lint()])

    def test_a_link_under_a_cut_directory_is_a_finding(self):
        """A link inside a directory `oft release-tree` removes whole, `tools/enroll/` among them, is a finding as
        any other: the cut does not refuse such a link (release_tree.checkout_links skips it, as shutil.rmtree unlinks
        it), so this rule is what keeps a tracked one from reaching main (the review of 669, (a))."""
        with tree() as t:
            t.write("tools/enroll/ci/entry.py", "VALUE = 1\n")
            os.symlink("entry.py", t.path("tools/enroll/ci/entry-link.py"))
            found = [f for f in t.lint() if f.rule == "paths" and f.where == "tools/enroll/ci/entry-link.py"]
            self.assertEqual([f.msg for f in found], ["a symbolic link"], [str(f) for f in t.lint()])

    def test_a_derived_file_is_a_finding_wherever_it_is(self):
        """No directory of the tree may hold a derived file, dev/stream/ (which no release carries) among them, and a
        `__pycache__` directory is a finding wherever it is."""
        derived = "a derived file (.vo, .hex, .pyc, ...): these are never stored"
        for rel in ("dev/stream/bin/twin-controls/C_x.6d15d8457ae.glob", "dev/stream/bin/C_x.vo",
                    "tools/enroll/ci/C_x.glob", "dev/stream/bin/__pycache__/x.pyc"):
            with self.subTest(rel=rel), tree() as t:
                t.write(rel, "derived bytes\n")
                found = [f for f in t.lint() if f.rule == "paths" and f.where == rel]
                self.assertEqual([f.msg for f in found], [derived], [str(f) for f in t.lint()])

    def test_a_git_that_will_not_list_the_files_fails_the_lint_by_name(self):
        """An error must not become a permission, and it must not be an exit code either.

        `walk` ran `git ls-files` with `check=True`, so a git that would not answer ended `oft lint` with git's
        exit 128 and no message of this tool's (the review of 673).  `oft lint` now reports it.
        """
        with tempfile.TemporaryDirectory() as raw:
            self.assertIsNone(lint.index_files(raw))           # no .git: no index to disagree with
            with open(os.path.join(raw, ".git"), "w") as f:
                f.write("gitdir: /nowhere/at/all\n")
            self.assertIs(lint.index_files(raw), lint.INDEX_UNREADABLE)
            with self.assertRaises(lint.IndexUnreadable):
                lint.walk(raw)
            found = lint.run(raw)
            self.assertEqual([f.rule for f in found], ["paths"], [str(f) for f in found])
            self.assertIn("git could not list this checkout's files", found[0].msg)

    def test_a_git_that_refuses_with_nothing_on_stderr_still_says_so(self):
        """The fallback in that message could never appear, so the quiet case said nothing at all.

        `% (err or "no message")` tests the exception object, and an exception instance is always truthy, so
        a git that failed with an empty stderr printed `git could not list this checkout's files (), so
        nothing was examined` -- a message written to explain a failure, whose explanation was unreachable.
        """
        with tempfile.TemporaryDirectory() as raw, mock.patch.object(
            lint, "walk", side_effect=lint.IndexUnreadable("")
        ):
            found = lint.run(raw)
        self.assertEqual([f.rule for f in found], ["paths"], [str(f) for f in found])
        self.assertIn("no message", found[0].msg)

    def test_a_link_to_a_fifo_or_a_fifo_never_blocks_lint(self):
        for kind in ("link", "fifo"):
            with self.subTest(kind=kind), tree() as t, tempfile.TemporaryDirectory() as outside:
                os.remove(t.path("notes/zlib.md"))
                fifo = os.path.join(outside, "fifo") if kind == "link" else t.path("notes/zlib.md")
                os.mkfifo(fifo)
                if kind == "link":
                    os.symlink(fifo, t.path("notes/zlib.md"))
                out = self.lint_in_a_child(t)
                self.assertIn("paths notes/zlib.md: %s" % ("a symbolic link" if kind == "link" else "not a regular file"),
                              out)

    def test_a_file_over_its_cap_is_reported_and_not_read_for_text(self):
        with tree() as t:
            t.write("notes/zlib.md", "see /" + "data/someone/x\n" + "x" * facts.MAX_BYTES)
            found = [str(f) for f in t.lint()]
            self.assertTrue(any(f.startswith("paths notes/zlib.md: ") and "cap" in f for f in found), found)
            self.assertFalse(any(f.startswith("private-data notes/zlib.md") for f in found), found)


class InternalFirstSegment(unittest.TestCase):
    """is_internal tests a path's first segment before its full test (OSSV-1096): a path whose first segment is that of
    no entry of lint.PATHS_INTERNAL and of no pattern of LINT_ONLY_INTERNAL is not internal.  Its answers, and those of
    _secret_only, are OLD's, whose is_internal took the full test for each path (old)."""

    @staticmethod
    def old(rel):
        """OLD's is_internal, as its body read."""
        return paths.is_internal(rel) or any(paths.match(p, rel) is not None for p in lint.LINT_ONLY_INTERNAL)

    @staticmethod
    def near():
        """For each entry of lint.PATHS_INTERNAL, which holds paths.INTERNAL_FILES and paths.INTERNAL_DIRS, and each
        pattern of LINT_ONLY_INTERNAL: the path itself, paths under it, the path with its trailing / (or /**) removed,
        near names, paths under projects/, and its first segment with and without another path under it."""
        out = []
        for p in lint.PATHS_INTERNAL + lint.LINT_ONLY_INTERNAL:
            bare = p[:-len("/**")] if p.endswith("/**") else p.rstrip("/")
            first, _, rest = bare.partition("/")
            out += [p, bare, bare + "/x.yml", bare + "/a/b.v", bare + "x", bare[:-1], bare + ".bak", "projects/" + bare,
                    "projects/zlib/" + p, first, first + "/nosuch", first + "x/" + rest]
        return list(dict.fromkeys(out))

    def test_the_answers_are_olds(self):
        """For the paths near each entry and pattern (near) and every path of this repository's git ls-files, NEW's
        is_internal and _secret_only give OLD's answers; both answers are met among each, and the first segments are
        tested (else NEW would be OLD)."""
        self.assertIsNotNone(lint._internal_firsts())
        near = self.near()
        tracked = [rel for rel in helpers.git(REPO, "ls-files", "-z").split("\0") if rel]
        old = {rel: self.old(rel) for rel in near + tracked}
        self.assertEqual({old[rel] for rel in near}, {True, False})
        self.assertEqual({old[rel] for rel in tracked}, {True, False})
        self.assertEqual([rel for rel, internal in old.items() if lint.is_internal(rel) != internal], [])
        self.assertEqual([rel for rel, internal in old.items()
                          if lint._secret_only(rel) != (internal and not rel.startswith(paths.INTERNAL_DIRS))], [])

    def test_a_first_segment_with_a_placeholder_turns_the_set_off(self):
        """With a pattern of LINT_ONLY_INTERNAL whose first segment is a placeholder, no first segment is tested, and a
        path whose first segment the set lacks, which only that pattern matches, is internal, as OLD gives it."""
        rel = "zlib/x.yml"
        lint._internal_firsts.cache_clear()
        self.addCleanup(lint._internal_firsts.cache_clear)
        self.assertNotIn("zlib", lint._internal_firsts())
        lint._internal_firsts.cache_clear()
        with mock.patch.object(lint, "LINT_ONLY_INTERNAL", lint.LINT_ONLY_INTERNAL + ("{project}/x.yml",)):
            self.assertIsNone(lint._internal_firsts())
            self.assertTrue(self.old(rel))
            self.assertTrue(lint.is_internal(rel))
            self.assertTrue(lint._secret_only(rel))


class Changes(unittest.TestCase):
    FINDING = "findings/zlib/checksum_fuzzer/stand-in-abort"
    YAML = FINDING + "/finding.yaml"

    def test_a_finding_is_never_deleted_by_any_pull_request_kind(self):
        for kind in ("contributor", "maintainer", "release"):
            with self.subTest(kind=kind), tree() as t:
                add_findings(t)
                shutil.rmtree(t.path(self.FINDING))
                found = [str(f) for f in t.lint(changed=[self.YAML], pr_kind=kind)]
                self.assertIn("paths %s: a finding is never deleted: %s" % (self.YAML, self.YAML), found)

    def test_pruning_a_finding_with_an_agreeing_record_is_not_a_deletion(self):
        for kind in ("maintainer", "release"):
            with self.subTest(kind=kind), tree() as t:
                add_findings(t)
                y = t.yaml(self.YAML)
                y["state"] = "pruned"
                y["input"] = {b: dict(r) for b, r in y["control"].items()}
                t.put_yaml(self.YAML, y)
                t.write("findings/zlib/checksum_fuzzer/series", "")
                self.assertEqual([str(f) for f in t.lint(changed=[self.YAML], pr_kind=kind)], [])

    def test_unpatched_pins_are_not_deleted_while_the_base_has_a_finding(self):
        rel = "findings/zlib/unpatched.yaml"
        for kind in ("contributor", "maintainer", "release"):
            with self.subTest(kind=kind), tree() as base, tree() as t:
                add_findings(base)
                add_findings(t)
                os.remove(t.path(rel))
                found = [str(f) for f in t.lint(changed=[rel], pr_kind=kind, base=base.root)]
                self.assertIn("paths %s: a finding's unpatched pins are never deleted: %s" % (rel, rel), found)

    def test_a_finding_moved_away_is_deleted_though_the_diff_names_only_where_it_went(self):
        """A diff that detects renames lists a moved file only at its new path, so the base's ledger is walked."""
        moved = "findings/zlib/checksum_fuzzer/stand-in-abort.yaml"
        with tree() as base, tree() as t:
            add_findings(base)
            add_findings(t)
            os.rename(t.path(self.YAML), t.path(moved))
            found = [str(f) for f in t.lint(changed=[moved], pr_kind="maintainer", base=base.root)]
            self.assertIn("paths %s: a finding is never deleted: %s" % (self.YAML, self.YAML), found)

    def test_removing_a_whole_project_ledger_deletes_every_record_and_its_pins(self):
        with tree() as base, tree() as t:
            add_findings(base)
            base.write("findings/zlib/bin/zlib-unpatched-bin.tar.zst", "fetched, not tracked")
            found = [str(f) for f in t.lint(changed=[], pr_kind="release", base=base.root)]
            deleted = sorted(f.split(": ", 1)[0] for f in found if "never deleted" in f)
            self.assertEqual(deleted, ["paths findings/zlib/checksum_fuzzer/stand-in-abort/" + name for name in
                                       ("0001-stand-in.patch", "control.bin", "finding.yaml", "input.bin")]
                             + ["paths findings/zlib/unpatched.yaml"])

    def test_a_base_without_findings_judges_only_the_diff(self):
        with tree() as base, tree() as t:
            add_findings(t)
            self.assertEqual([str(f) for f in t.lint(changed=[self.YAML], pr_kind="maintainer", base=base.root)], [])

    def ledger_change(self, change, runner=None):
        """The findings of a maintainer change to the fixture's finding, judged against a base that has it.  runner:
        the proposed tree's images.runner, which only a release pull request changes."""
        with tree() as base, tree() as t:
            add_findings(base)
            add_findings(t)
            changed = change(t)
            if runner:
                y = t.yaml("release.yaml")
                y["images"]["runner"] = runner
                t.put_yaml("release.yaml", y)
                changed.append("release.yaml")
            kind = "release" if runner else "maintainer"
            return [str(f) for f in t.lint(changed=changed, pr_kind=kind, base=base.root)]

    def runs_changed(self, which_builds):
        return ["paths %s: a finding's recorded runs are never changed: %s %s" % (self.YAML, self.YAML, wb)
                for wb in which_builds]

    def test_a_recorded_input_is_never_rewritten(self):
        """The gate's case: the input replaced by the control, its runs copied, the finding marked pruned and its
        patch taken out of the series.  Every rule of the record passes; only the ledger refuses it."""
        rel = self.FINDING + "/input.bin"

        def rewrite(t):
            shutil.copyfile(t.path(self.FINDING, "control.bin"), t.path(rel))
            y = t.yaml(self.YAML)
            y["state"] = "pruned"
            y["input"] = {b: dict(r) for b, r in y["control"].items()}
            t.put_yaml(self.YAML, y)
            t.write("findings/zlib/checksum_fuzzer/series", "")
            return [rel, self.YAML, "findings/zlib/checksum_fuzzer/series"]
        self.assertEqual(self.ledger_change(rewrite), ["paths %s: a finding's input.bin is never changed: %s" % (rel, rel)]
                         + self.runs_changed(["input.asan", "input.asan-ubsan"]))

    def test_a_recorded_control_is_never_rewritten(self):
        rel = self.FINDING + "/control.bin"

        def rewrite(t):
            t.write(rel, "\0\0\0\0\0\0\nanother control\n")
            return [rel]
        self.assertEqual(self.ledger_change(rewrite),
                         ["paths %s: a finding's control.bin is never changed: %s" % (rel, rel)])

    def test_a_recorded_input_over_64_kib_is_never_rewritten(self):
        """The base comparison reads input.bin and control.bin up to the finding input cap, as the loader does, so a
        full-payload input is compared too."""
        for name in ("input.bin", "control.bin"):
            rel = self.FINDING + "/" + name
            long_input = b"\0\0\0\0\0\0" + b"x" * (64 << 10)
            with self.subTest(name=name), tree() as base, tree() as t:
                add_findings(base)
                add_findings(t)
                base.write(rel, long_input, "wb")
                t.write(rel, long_input, "wb")
                self.assertEqual([str(f) for f in t.lint(changed=[rel], pr_kind="maintainer", base=base.root)], [])
                t.write(rel, long_input[:-1] + b"y", "wb")
                self.assertEqual([str(f) for f in t.lint(changed=[rel], pr_kind="maintainer", base=base.root)],
                                 ["paths %s: a finding's %s is never changed: %s" % (rel, name, rel)])

    def test_the_statements_a_finding_shows_false_only_grow(self):
        """Narrowed to asan_agrees, with the asan-ubsan runs dropped beside it, the record meets every rule; the base
        narrowed the same way, the proposed tree's two statements are a stronger claim, which CI checks."""
        def narrow(t):
            y = t.yaml(self.YAML)
            y["statements"] = ["asan_agrees"]
            for runs in (y["input"], y["control"]):
                del runs["asan-ubsan"]
            t.put_yaml(self.YAML, y)
            return [self.YAML]
        self.assertEqual(self.ledger_change(narrow),
                         ["paths %s: a finding's statements only grow: %s no longer names asan_ubsan_agrees"
                          % (self.YAML, self.YAML)] + self.runs_changed(["input.asan-ubsan", "control.asan-ubsan"]))
        with tree() as base, tree() as t:
            add_findings(base)
            add_findings(t)
            narrow(base)
            self.assertEqual([str(f) for f in t.lint(changed=[self.YAML], pr_kind="maintainer", base=base.root)], [])

    def test_a_finding_never_returns_to_open(self):
        """For an enrolled project an open finding holds back only its statements, so setting a patched one back to
        open would release most of the hold while the pinned build still carries the patch."""
        def reopen(t):
            y = t.yaml(self.YAML)
            y["state"] = "open"
            t.put_yaml(self.YAML, y)
            t.write("findings/zlib/checksum_fuzzer/series", "")
            return [self.YAML, "findings/zlib/checksum_fuzzer/series"]
        self.assertEqual(self.ledger_change(reopen),
                         ["paths %s: a finding's state never returns to open: %s was patched" % (self.YAML, self.YAML)])

    def test_an_open_finding_may_move_on(self):
        with tree() as base, tree() as t:
            add_findings(base)
            add_findings(t)
            y = base.yaml(self.YAML)
            y["state"] = "open"
            base.put_yaml(self.YAML, y)
            base.write("findings/zlib/checksum_fuzzer/series", "")
            self.assertEqual([str(f) for f in t.lint(changed=[self.YAML], pr_kind="maintainer", base=base.root)], [])

    def test_the_unpatched_pins_of_a_harness_with_a_finding_never_change(self):
        rel = "findings/zlib/unpatched.yaml"

        def repin(t):
            y = t.yaml(rel)
            y["harnesses"]["checksum_fuzzer"]["asan"]["sha256"] = "8" * 64
            t.put_yaml(rel, y)
            return [rel]
        self.assertEqual(self.ledger_change(repin),
                         ["paths %s: a finding's unpatched pins are never changed: %s harnesses.checksum_fuzzer.asan"
                          % (rel, rel)])

    def test_a_pin_for_a_build_no_base_finding_ran_may_be_added_or_changed(self):
        """The base finding runs plain, asan and asan-ubsan, so only those pins are frozen."""
        rel = "findings/zlib/unpatched.yaml"
        with tree() as base, tree() as t:
            add_findings(base)
            add_findings(t)
            y = base.yaml(rel)
            del y["harnesses"]["checksum_fuzzer"]["ubsan"]
            base.put_yaml(rel, y)
            self.assertEqual([str(f) for f in t.lint(changed=[rel], pr_kind="maintainer", base=base.root)], [])
            y = t.yaml(rel)
            y["harnesses"]["checksum_fuzzer"]["ubsan"]["sha256"] = "9" * 64
            t.put_yaml(rel, y)
            self.assertEqual([str(f) for f in t.lint(changed=[rel], pr_kind="maintainer", base=base.root)], [])

    def prune(self, t):
        """The finding pruned with its input.bin kept, its input's runs those of its control."""
        y = t.yaml(self.YAML)
        y["state"] = "pruned"
        y["input"] = {b: dict(r) for b, r in y["control"].items()}
        t.put_yaml(self.YAML, y)
        t.write("findings/zlib/checksum_fuzzer/series", "")
        return [self.YAML, "findings/zlib/checksum_fuzzer/series"]

    def test_a_base_finding_s_runs_never_change_with_the_same_runner(self):
        """The adversarial gate's M2lin, judged by lint: the base has the finding and no asan or asan-ubsan pin; the
        change pins those builds to the fixed binaries and prunes the finding with its input kept.  The same prune
        where the base pins every build is refused too: the same binaries in the same runner give the same runs."""
        rel = "findings/zlib/unpatched.yaml"

        def prune_onto_fixed(t):
            u = t.yaml(rel)
            for b in ("asan", "asan-ubsan"):
                u["harnesses"]["checksum_fuzzer"][b]["sha256"] = "e" * 64
            t.put_yaml(rel, u)
            return self.prune(t) + [rel]
        with tree() as base, tree() as t:
            add_findings(base)
            add_findings(t)
            u = base.yaml(rel)
            for b in ("asan", "asan-ubsan"):
                del u["harnesses"]["checksum_fuzzer"][b]
            base.put_yaml(rel, u)
            found = [str(f) for f in t.lint(changed=prune_onto_fixed(t), pr_kind="maintainer", base=base.root)]
            self.assertEqual(found, self.runs_changed(["input.asan", "input.asan-ubsan"]))
        self.assertEqual(self.ledger_change(self.prune), self.runs_changed(["input.asan", "input.asan-ubsan"]))

    def test_a_new_runner_may_record_a_base_finding_s_runs_again(self):
        """The base is checked, so its runs are what its runner gave on its pins: a change that pins another runner
        image may record them again, or prune the finding, and CI's re-run in that runner checks the new runs."""
        runner = "ghcr.io/theorem-labs/oss-fuzz-theorems-runner@sha256:" + "3" * 64
        self.assertEqual(self.ledger_change(self.prune, runner=runner), [])

        def rerecord(t):
            """The new runner prints the control's stdout otherwise, on every build alike."""
            y = t.yaml(self.YAML)
            for run in y["control"].values():
                run["stdout_sha256"] = "0" * 64
            t.put_yaml(self.YAML, y)
            return [self.YAML]
        self.assertEqual(self.ledger_change(rerecord, runner=runner), [])

    def test_a_finding_s_state_summary_upstream_and_archive_may_change(self):
        """CI re-runs the record against inputs and binaries that stay fixed, so what it says of them may change."""
        def edit(t):
            y = t.yaml(self.YAML)
            y.update(state="reported", upstream="https://bugs.example.org/1", summary="A stand-in finding, reported.")
            t.put_yaml(self.YAML, y)
            u = t.yaml("findings/zlib/unpatched.yaml")
            u["asset"]["sha256"] = "5" * 64
            t.put_yaml("findings/zlib/unpatched.yaml", u)
            return [self.YAML, "findings/zlib/unpatched.yaml"]
        self.assertEqual(self.ledger_change(edit), [])


class Schemas(unittest.TestCase):
    def test_an_unknown_key(self):
        with tree() as t:
            t.write("projects/abseil-py/project.yaml", "colour: {shade: blue}\n", "a")
            self.assertIn("schema", rules_of(t.lint()))

    def test_a_repeated_key(self):
        with tree() as t:
            t.write("projects/abseil-py/project.yaml", "status: available\n", "a")
            self.assertTrue(any("duplicate key" in f.msg for f in t.lint()))

    def test_a_bad_digest(self):
        with tree() as t:
            y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
            y["builds"]["plain"]["sha256"] = "77b4a5be"
            t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            self.assertIn("schema", rules_of(t.lint()))

    def test_a_statement_whose_name_its_fields_contradict(self):
        with tree() as t:
            y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
            y["statements"]["asan_agrees"]["builds"] = ["plain", "ubsan"]
            t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            self.assertTrue(any("give the name ubsan_agrees" in f.msg for f in t.lint()))

    def test_the_exit_guard_fields(self):
        """failure_handlers, exit_reaches_guard and an exit_status that is any C int load; other values do not."""
        def schema_findings(**change):
            with tree() as t:
                y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
                y["failure_handlers"] = change.get("failure_handlers", "none")
                y["checks"].append({"kind": "algebraic", "strength": "full", "stops_with": "exit",
                                    "exit_status": change.get("exit_status", -1),
                                    "exit_reaches_guard": change.get("exit_reaches_guard", True), "live": True,
                                    "where": "source/checksum_fuzzer.c:17", "what": "An exit check."})
                t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
                # Only what the schema says of the three keys: what a value means for a statement is not this test's.
                keys = ("failure_handlers", "exit_reaches_guard", "exit_status")
                return [str(f) for f in t.lint() if f.rule == "schema" and any(k in f.msg for k in keys)]
        self.assertEqual(schema_findings(), [])
        for change in ({"exit_status": 256}, {"exit_status": -2147483648}, {"exit_status": 2147483647},
                       {"failure_handlers": "present"}, {"failure_handlers": "unknown"},
                       {"exit_reaches_guard": False}, {"exit_reaches_guard": "unknown"}):
            with self.subTest(change=change):
                self.assertEqual(schema_findings(**change), [])
        for change in ({"exit_status": 2147483648}, {"exit_status": -2147483649}, {"failure_handlers": "maybe"},
                       {"exit_reaches_guard": "maybe"}, {"exit_reaches_guard": "true"}):
            with self.subTest(change=change):
                self.assertNotEqual(schema_findings(**change), [])

    def test_a_second_pin_of_the_images_is_refused(self):
        # release.yaml's images: is the one place an image is pinned; toolchain/toolchain.lock repeated it until it was
        # removed, and the paths rule refuses it now, even when it agrees
        with tree() as t:
            img = t.yaml("release.yaml")["images"]
            t.write("toolchain/toolchain.lock", "checker=%s\nrunner=%s\n" % (img["checker"], img["runner"]))
            self.assertTrue(any(f.rule == "paths" and "toolchain/toolchain.lock" in str(f) for f in t.lint()))

    def test_a_project_builder_release_yaml_does_not_pin(self):
        with tree() as t:
            img = t.yaml("release.yaml")["images"]
            y = t.yaml("projects/json/project.yaml")
            self.assertEqual(y["build"]["builder"], img["builder"][0])
            self.assertEqual([f for f in t.lint() if f.rule == "schema"], [])
            y["build"]["builder"] = img["runner"]
            t.put_yaml("projects/json/project.yaml", y)
            found = [f for f in t.lint() if f.rule == "schema"]
            self.assertEqual([(f.where, f.msg) for f in found], [
                ("projects/json/project.yaml", "build.builder is not one of release.yaml's images.builder")])

    def test_counts_that_disagree_with_the_tree(self):
        with tree() as t:
            y = t.yaml("release.yaml")
            y["counts"]["binaries"] += 1
            t.put_yaml("release.yaml", y)
            self.assertIn("schema", rules_of(t.lint()))

    def test_a_bad_field_of_the_record_of_the_fork_build(self):
        # release.yaml's images.checker_build, the record of the checker's build from Theorem's fork of Rocq, is held
        # to the schema like the rest of release.yaml: the real record, naming another copy of the fork, is a schema
        # finding on release.yaml that names the record (a schema that has no such field refuses it whole)
        record = fork_build()
        record["rocq"]["repository"] = "https://github.com/example/rocq"
        with tree() as t:
            edit(t, "release.yaml", lambda y: y["images"].update(checker_build=record))
            found = [f for f in t.lint() if f.rule == "schema" and f.where == "release.yaml"]
            self.assertTrue(any("checker_build" in f.msg for f in found), [str(f) for f in found])

    def test_a_witness_names_one_of_the_statements_builds(self):
        with tree() as t:
            y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
            y["statements"]["ubsan_halts_may_fail"]["witness"]["build"] = "plain"
            t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            self.assertTrue(any("does not name" in f.msg for f in t.lint()))


class Held(unittest.TestCase):
    """The rule held (lint.check_held): no file that a change touches names what the release holds back where the
    release keeps it, read as the search of `oft release-tree` reads it, with the cut's own needles and plan.  The tree
    is test_release_tree.HeldFuzzTarget's: zlib holds held_target, a stand-in of these tests (private_harnesses), and
    the tree has tools/publish/, as the internal tree has; the cut takes it.  Each test holds a refusal of the rule, so
    each fails without it.

    The tree is built once for the class (setUpClass, with HeldFuzzTarget.build), and build gives each test a copy of
    it of its own (helpers.TreeCopy): the copy and render of the fixture and HeldFuzzTarget.build's steps, which end in
    a lint of the whole tree, take some 2 s in the 4-CPU pod, where the copy takes 0.2 s, and a copy is the tree made
    in place byte for byte, mode for mode (none of its files names the folder it is in).  The rule's lint run (held)
    is the whole lint.run, about 0.46 s a call in the pod: most of what the class costs is that run, which it tests."""

    PROJECT_YAML = test_release_tree.HeldFuzzTarget.PROJECT_YAML
    make_tree = test_release_tree.HeldFuzzTarget.build
    HELD = test_release_tree.HELD
    # a workflow, which the release keeps, as .github/workflows/pr.yml is
    WORKFLOW = ".github/workflows/kept.yml"
    # what the cut says the held fuzz target is
    LABEL = "%s, a held fuzz target (private_harnesses of zlib)" % test_release_tree.HELD
    JSON = "json/fuzzer-parse_bjdata"
    JSON_LABEL = "%s, a fuzz target of held project json" % JSON

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.prepared = Tree()
        cls.addClassCleanup(cls.prepared.close)
        # an instance that has no test, for make_tree's self: it takes the tree as self.t, and asserts with self
        maker = cls()
        maker.t = cls.prepared
        cls.make_tree(maker)

    def build(self):
        """The tree of test_release_tree.HeldFuzzTarget.build, which setUpClass made once for the class, as a copy of
        its own (self.t) that the test closes, so that what a test writes in it reaches no other test."""
        self.t = TreeCopy(self.prepared.root)
        self.addCleanup(self.t.close)

    def held(self, changed, t=None, **kw):
        """The findings of the rule held, as str, when the change touches the paths changed."""
        with contextlib.redirect_stderr(io.StringIO()):
            return [str(f) for f in (t or self.t).lint(changed=changed, pr_kind="maintainer", **kw) if f.rule == "held"]

    def refused(self, rel, label=None):
        """The finding of the rule held on the file rel, which names label (the held fuzz target's, by default)."""
        return "held %s: %s" % (rel, lint.HELD_NAMED % (label or self.LABEL))

    def test_a_kept_workflow_that_names_a_held_fuzz_target_fails_the_change_that_touches_it(self):
        """A comment that names the held fuzz target in a workflow the release keeps fails the change, which names the
        file and what it names in the cut's words; `oft release-tree` stops on the same file with the same words.  A
        change that does not touch the file does not read it."""
        self.build()
        self.t.write(self.WORKFLOW, "# the job that read %s is gone\non: push\n" % self.HELD)
        self.assertEqual(self.held([self.WORKFLOW]), [self.refused(self.WORKFLOW)])
        rc, out = test_release_tree.release(self.t)
        self.assertEqual(rc, 1, out)
        self.assertIn("error: %s names %s\n" % (self.WORKFLOW, self.LABEL), out)
        self.assertEqual(self.held(["CHANGELOG.md"]), [])

    def test_the_name_in_a_file_the_release_removes_passes(self):
        """The same comment in a file the cut removes is no finding: an internal workflow (release_tree.INTERNAL), a
        file under an internal directory, and a file of the held fuzz target's own folder.  In the workflow the
        release keeps, it is."""
        self.build()
        removed = [".github/workflows/search-rows.yml", "dev/stream/notes.md", "projects/%s/notes.md" % self.HELD]
        for rel in removed + [self.WORKFLOW]:
            self.t.write(rel, "# the job that read %s is gone\n" % self.HELD)
        for rel in removed:
            with self.subTest(rel=rel):
                self.assertEqual(self.held([rel]), [])
        self.assertEqual(self.held(removed + [self.WORKFLOW]), [self.refused(self.WORKFLOW)])

    def test_every_file_of_a_tree_the_cut_takes_passes_as_the_cut_writes_it(self):
        """A change that touches every file of a tree the cut takes passes: each file that names the held fuzz target
        or this internal repository (zlib's project.yaml, its build records and their copies of the port,
        lint-exceptions.yaml) is read as the cut writes it, which names neither.  A kept CHANGELOG.md that names it
        fails."""
        self.build()
        every = self.t.files()
        loaded = facts.load(self.t.root)
        plan = lint.release_search(self.t.root, loaded, facts.hold(loaded))[1]
        self.assertLessEqual({self.PROJECT_YAML, release_tree.LINT_EXCEPTIONS}, set(plan.writes) & set(every))
        self.assertEqual(self.held(every), [])
        self.t.write("CHANGELOG.md", "Fixed %s.\n" % self.HELD)
        self.assertEqual(self.held(every), [self.refused("CHANGELOG.md")])

    def test_a_held_fuzz_target_that_public_before_hold_lists_passes(self):
        """A fuzz target of a project held whole that a public release carried before the hold began (a unit row of
        tools/publish/public-before-hold.tsv, with a row for each statement) is no name, as the cut relaxes it; without
        the rows the name fails the change, and the cut stops on it."""
        self.build()
        test_release_tree.make_private(self.t, "json")
        self.t.write(self.WORKFLOW, "# %s\n" % self.JSON)
        self.assertEqual(self.held([self.WORKFLOW]), [self.refused(self.WORKFLOW, self.JSON_LABEL)])
        self.assertIn("error: %s names %s\n" % (self.WORKFLOW, self.JSON_LABEL), test_release_tree.release(self.t)[1])
        self.t.write(disclosure.PUBLIC_BEFORE_HOLD, self.json_rows())
        self.assertEqual(self.held([self.WORKFLOW]), [])
        self.assertNotIn("error: %s names" % self.WORKFLOW, test_release_tree.release(self.t)[1])

    def test_a_changed_file_that_names_nothing_passes(self):
        """A changed kept file that names nothing held passes; the same file with the held fuzz target's Rocq module
        in it fails, by the module and by the bare name in it (disclosure.held_match)."""
        self.build()
        self.t.write(self.WORKFLOW, "# the job that read zlib/checksum_fuzzer is gone\non: push\n")
        self.assertEqual(self.held([self.WORKFLOW]), [])
        self.t.write(self.WORKFLOW, "# Require OssFuzzTheorems.zlib.held_target.Statements.\n", "a")
        module = "OssFuzzTheorems.zlib.held_target, the Rocq module of held fuzz target %s" % self.HELD
        self.assertEqual(self.held([self.WORKFLOW]), [self.refused(self.WORKFLOW, module),
                                                      self.refused(self.WORKFLOW)])

    def test_a_tree_with_no_held_project_gives_no_finding(self):
        """In a tree that holds nothing back, the name of a fuzz target is no finding: here the fixture with
        tools/publish/ and zlib/held_target named in a kept workflow.  In a tree that holds it, the same file fails."""
        with tree() as plain:
            os.makedirs(plain.path(lint.PUBLISH_DIR))
            plain.write(self.WORKFLOW, "# %s\n" % self.HELD)
            hold = facts.hold(facts.load(plain.root))
            self.assertFalse(hold.whole or hold.entries or hold.ids, hold)
            self.assertEqual(self.held([self.WORKFLOW], plain), [])
        self.build()
        self.t.write(self.WORKFLOW, "# %s\n" % self.HELD)
        self.assertEqual(self.held([self.WORKFLOW]), [self.refused(self.WORKFLOW)])

    def test_the_rule_does_not_repeat_the_cuts_two_stops_that_decide_no_kept_file(self):
        """Two stops of the cut decide neither which files the release keeps nor what it reads in them, and the rule
        does not repeat them (release_tree.plan, whole=False): a file git tracks at an ignored path (tracked_ignored)
        and the rules over the facts as the release has them (rules.check of the cut's facts, here a stand-in that finds
        an error).  On each, the cut stops in its words, and the rule still reads the change and names the kept
        workflow that names the held fuzz target."""
        self.build()
        self.t.write(self.WORKFLOW, "# %s\n" % self.HELD)
        git_repo(self.t.root)
        self.t.write("docs/_build/page.html", "built\n")
        helpers.git(self.t.root, "add", "-f", "docs/_build/page.html")
        helpers.git_commit(self.t.root, "a file at an ignored path")
        self.assertEqual(self.held([self.WORKFLOW]), [self.refused(self.WORKFLOW)])
        rc, out = test_release_tree.release(self.t)
        self.assertEqual(rc, 1, out)
        self.assertIn("error: docs/_build/page.html (tracked by git at an ignored path): a file a release cannot "
                      "carry\n", out)
        os.remove(self.t.path("docs/_build/page.html"))
        helpers.git_commit(self.t.root, "no file at an ignored path")
        # release_tree's rules, but for check: the cut checks the tree's facts and then the facts as the release has
        # them, and the stand-in finds an error in the second; lint's own rules stay as they are
        checked = []

        def check(tree):
            rules.check(tree)
            checked.append(tree)
            if len(checked) > 1:
                tree.errors.append("a stand-in error of the release's facts")
        with mock.patch.object(release_tree, "rules", types.SimpleNamespace(**dict(vars(rules), check=check))):
            self.assertEqual(self.held([self.WORKFLOW]), [self.refused(self.WORKFLOW)])
            self.assertEqual(checked, [])
            rc, out = test_release_tree.release(self.t)
        self.assertEqual(rc, 1, out)
        self.assertIn("error: after the cut: a stand-in error of the release's facts\n", out)

    def test_a_tree_whose_facts_have_an_error_gets_no_finding(self):
        """The cut refuses a tree whose facts have an error, and the schema rule names it, so the rule reads nothing
        there: here an unknown key in json's project.yaml (zlib, which holds the fuzz target back, loads as before), and
        a tree with no release.yaml (facts.load names it missing), each with a kept workflow that names the held fuzz
        target.  With the facts mended, the same change fails."""
        self.build()
        self.t.write(self.WORKFLOW, "# %s\n" % self.HELD)
        json_yaml = "projects/json/project.yaml"
        project = self.t.yaml(json_yaml)
        self.t.put_yaml(json_yaml, dict(project, no_such_key=1))
        self.assertEqual(self.held([self.WORKFLOW]), [])
        self.t.put_yaml(json_yaml, project)
        self.assertEqual(self.held([self.WORKFLOW]), [self.refused(self.WORKFLOW)])
        release_yaml = self.t.read("release.yaml")
        os.remove(self.t.path("release.yaml"))
        self.assertEqual(self.held([self.WORKFLOW]), [])
        self.t.write("release.yaml", release_yaml)
        self.assertEqual(self.held([self.WORKFLOW]), [self.refused(self.WORKFLOW)])

    def test_a_skeleton_with_no_release_yaml_gets_no_finding(self):
        """lint --skeleton clears the facts' errors of a tree with no project and no release.yaml (lint._run), so its
        facts have no error even though release.yaml is missing; the cut cannot cut such a tree, and the rule reads
        nothing there.  Here a skeleton with tools/publish/ and a kept workflow that names this internal repository,
        which the cut's needles always hold."""
        with tempfile.TemporaryDirectory(prefix="oft-skeleton-") as d:
            os.makedirs(os.path.join(d, lint.PUBLISH_DIR))
            os.makedirs(os.path.join(d, ".github", "workflows"))
            with open(os.path.join(d, self.WORKFLOW), "w") as f:
                f.write("# see %s\n" % schema.INTERNAL_PORT_REPOSITORY)
            self.assertIn("release.yaml: missing", facts.load(d).errors)
            with contextlib.redirect_stderr(io.StringIO()):
                found = lint.run(d, skeleton=True, changed=[self.WORKFLOW], pr_kind="maintainer")
            self.assertEqual([str(f) for f in found if f.rule == "held"], [])

    def test_a_tree_without_tools_publish_reads_nothing(self):
        """A tree without tools/publish/ (the public repository, a release) is no tree the cut cuts, so the rule reads
        nothing there.  With tools/publish/ the same change fails."""
        self.build()
        self.t.write(self.WORKFLOW, "# %s\n" % self.HELD)
        self.assertEqual(self.held([self.WORKFLOW]), [self.refused(self.WORKFLOW)])
        shutil.rmtree(self.t.path(lint.PUBLISH_DIR))
        self.assertEqual(self.held([self.WORKFLOW]), [])

    def test_the_rule_reads_with_the_cuts_own_needles_and_plan(self):
        """lint.release_search gives the needles and the plan that `oft release-tree` searches the same tree with: the
        needles of disclosure.search, its skip, and the text of each file the cut writes, on a tree with a held fuzz
        target and a project held whole.  So the two cannot differ on what is held back, what the release keeps or how
        it reads a file it writes."""
        self.build()
        test_release_tree.make_private(self.t, "json")
        self.t.write(self.WORKFLOW, "# %s\n" % self.HELD)
        searched = []
        real = disclosure.search

        def search(root, needles, skip, writes):
            searched.append((needles, sorted(s.rstrip("/") for s in skip), writes))
            return real(root, needles, skip, writes)
        with mock.patch.object(disclosure, "search", search):
            self.assertIn("error: %s names %s\n" % (self.WORKFLOW, self.LABEL), test_release_tree.release(self.t)[1])
        loaded = facts.load(self.t.root)
        rules.check(loaded)
        needles, plan = lint.release_search(self.t.root, loaded, facts.hold(loaded))
        [(cut_needles, cut_skip, cut_texts)] = searched
        self.assertEqual(needles, cut_needles)
        self.assertTrue(needles.held and needles.names)
        self.assertEqual(sorted(s.rstrip("/") for s in plan.skip), cut_skip)
        self.assertEqual({rel: cut_texts[rel] for rel in plan.writes}, plan.writes)
        self.assertIn(self.PROJECT_YAML, plan.writes)
        self.assertEqual(self.held([self.WORKFLOW]), [self.refused(self.WORKFLOW)])

    def test_where_the_cut_stops_before_its_search_the_rule_says_why(self):
        """Where the cut stops before its search (here AGENTS.md holds a marked block that never ends) or cannot read
        a holding finding's evidence, which files it keeps, or what it looks for, is not known: the rule says why, in
        the cut's words, and reads no file."""
        self.build()
        self.t.write(self.WORKFLOW, "# %s\n" % self.HELD)
        self.t.write("AGENTS.md", "# Agents\n\nBEGIN-INTERNAL\nours\n")
        rc, out = test_release_tree.release(self.t)
        self.assertEqual(rc, 1, out)
        why = [line[len("error: AGENTS.md: "):] for line in out.splitlines() if line.startswith("error: AGENTS.md: ")]
        self.assertEqual(len(why), 1, out)
        stop = ("held %s: oft release-tree stops on this tree (AGENTS.md: %s), so which files the release keeps is "
                "not known" % (self.t.root, why[0]))
        self.assertEqual(self.held([self.WORKFLOW]), [stop])
        os.remove(self.t.path("AGENTS.md"))
        self.assertEqual(self.held([self.WORKFLOW]), [self.refused(self.WORKFLOW)])
        with mock.patch.object(disclosure, "needles", side_effect=facts.BoundedFileError("x: over the 9-byte cap")):
            self.assertEqual(self.held([self.WORKFLOW]), [
                "held %s: a holding finding's evidence cannot be read within its cap, so what the release may not keep "
                "is not known: x: over the 9-byte cap" % self.t.root])

    def test_ossv1020_where_the_cut_stops_on_pr_yml_the_rule_says_why(self):
        """The twin of test_where_the_cut_stops_before_its_search_the_rule_says_why for pr.yml (Dispatch issue
        OSSV-1020, R3): where pr.yml's markers do not pair (here an end that no line starts), the cut stops before its
        search, and the rule says why, in the cut's words, and reads no file.  With the markers paired, the cut takes
        the block out of pr.yml, so the block's name of the held fuzz target is no finding, and the change fails on the
        kept workflow alone."""
        self.build()
        rel = test_release_tree.PR_YML
        self.t.write(self.WORKFLOW, "# %s\n" % self.HELD)
        text, _strip = test_release_tree.pr_yml("job")
        start = test_release_tree.PR_YML_JOB_START
        self.assertEqual(text.count(start), 1)
        self.t.write(rel, text.replace(start, ""))
        rc, out = test_release_tree.release(self.t)
        self.assertEqual(rc, 1, out)
        prefix = "error: %s: " % rel
        why = [line[len(prefix):] for line in out.splitlines() if line.startswith(prefix)]
        self.assertEqual(len(why), 1, out)
        stop = ("held %s: oft release-tree stops on this tree (%s: %s), so which files the release keeps is not known"
                % (self.t.root, rel, why[0]))
        self.assertEqual(self.held([self.WORKFLOW, rel]), [stop])
        self.t.write(rel, text.replace(start, start + "  # %s\n" % self.HELD))
        self.assertEqual(self.held([self.WORKFLOW, rel]), [self.refused(self.WORKFLOW)])

    def test_a_touched_file_a_sparse_checkout_leaves_out(self):
        """A file the change touches that a sparse checkout leaves out is read from git's objects: without
        --changed-only it is read so and refused by name, and one whose bytes git cannot give is this rule's finding;
        with --changed-only, a file that differs from its base is lint's paths finding (the lint job checks it out), and
        the rule leaves the file to that."""
        self.build()
        self.t.write(self.WORKFLOW, "on: push\n")
        git_repo(self.t.root)
        self.t.write(self.WORKFLOW, "# %s\n" % self.HELD)
        helpers.git_commit(self.t.root, "a comment")
        self.assertEqual(self.held([self.WORKFLOW]), [self.refused(self.WORKFLOW)])
        helpers.git(self.t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/" + self.WORKFLOW)
        self.assertEqual(lint.left_out(self.t.root), {self.WORKFLOW})
        self.assertEqual(self.held([self.WORKFLOW]), [self.refused(self.WORKFLOW)])
        with mock.patch.object(lint, "_head_blobs", return_value=({}, [self.WORKFLOW])):
            self.assertEqual(self.held([self.WORKFLOW]), ["held %s: %s" % (self.WORKFLOW, lint.HELD_LEFT_OUT)])
        with contextlib.redirect_stderr(io.StringIO()):
            found = [str(f) for f in self.t.lint(changed=[self.WORKFLOW], pr_kind="maintainer", changed_only="HEAD~1")]
        self.assertEqual([f for f in found if f.startswith("held ")], [])
        self.assertIn("paths %s: this file differs from HEAD~1, and this sparse checkout leaves it out" % self.WORKFLOW,
                      "\n".join(found))

    def test_a_left_out_file_the_release_does_not_keep_is_not_read(self):
        """A file the change touches that a sparse checkout leaves out and that the release does not keep is not read
        from git, and no blob is asked for it: an internal-only workflow (release_tree.INTERNAL, which the cut skips
        only where it is on disk) and a file under an internal directory, each naming the held fuzz target.  The same
        change on the whole checkout passes too."""
        self.build()
        internal = [".github/workflows/search-rows.yml", "dev/stream/notes.md"]
        for rel in internal:
            self.t.write(rel, "# the job that read %s is gone\n" % self.HELD)
        git_repo(self.t.root)
        self.assertEqual(self.held(internal), [])
        helpers.git(self.t.root, "sparse-checkout", "set", "--no-cone", "/*", *("!/" + rel for rel in internal))
        self.assertEqual(lint.left_out(self.t.root), set(internal))
        self.assertEqual(self.held(internal), [])
        with mock.patch.object(lint, "_head_blobs", return_value=({}, internal)) as blobs:
            self.assertEqual(self.held(internal), [])
        self.assertEqual(blobs.call_count, 0)

    def json_rows(self):
        """tools/publish/public-before-hold.tsv with a unit row for json/fuzzer-parse_bjdata and a row for each of its
        statements: a public release carried them before the hold of json began."""
        statements = sorted(facts.load(self.t.root).projects["json"].harnesses["fuzzer-parse_bjdata"].statements)
        rows = [self.JSON] + ["%s/%s" % (self.JSON, s) for s in statements]
        return "".join("%s\tv2026.10.1\t#7\n" % row for row in rows)

    def test_with_changed_only_it_reads_the_touched_files_the_per_file_rules_read(self):
        """With --changed-only the rule reads the touched files that differ from that commit, as the per-file rules
        do: a push that leaves a touched file as it is does not read it again (beside the files the cut writes, which
        it reads whatever the change touches)."""
        self.build()
        test_release_tree.make_private(self.t, "json")
        self.t.write(disclosure.PUBLIC_BEFORE_HOLD, self.json_rows())
        git_repo(self.t.root)
        self.t.write(self.WORKFLOW, "# %s\n" % self.JSON)
        helpers.git_commit(self.t.root, "a comment that names a fuzz target the table allows")
        self.assertEqual(self.held([self.WORKFLOW]), [])
        self.t.write("CHANGELOG.md", "- A note.\n", "a")
        helpers.git_commit(self.t.root, "a note")
        read, real = [], disclosure.search_files

        def search_files(root, needles, rels, skip, writes, jobs, blobs=None):
            read.append(list(rels))
            return real(root, needles, rels, skip, writes, jobs, blobs)
        with mock.patch.object(disclosure, "search_files", search_files):
            self.assertEqual(self.held([self.WORKFLOW, "CHANGELOG.md"], changed_only="HEAD~1"), [])
        # beside the files the cut writes, which the rule reads whatever the change touches
        writes = set(lint.release_search(self.t.root, facts.load(self.t.root), facts.hold(facts.load(self.t.root)))[1]
                     .writes)
        self.assertEqual([[rel for rel in rels if rel not in writes] for rels in read], [["CHANGELOG.md"]])

    def test_a_kept_file_the_cut_writes_from_a_file_it_does_not_keep_is_read(self):
        """The cut writes tools/oft/templates/cluster-checks.tsv from the corpus check table,
        dev/stream/data/corpus-checks.tsv, which it does not keep (release_tree.cut_pack_data).  A change to the table
        alone touches no kept file, and the rule still reads each file the cut writes, as the cut's search does: here
        the cut's cluster checks (a stand-in of cut_pack_data, so that the text names the held fuzz target) fail the change
        on cluster-checks.tsv, and the cut stops on the same file."""
        self.build()
        self.t.write(release_tree.PACK, test_release_tree.PACK_STANDIN)
        self.t.write(release_tree.SWEEP_TIMES, test_release_tree.SWEEP_STANDIN)
        self.t.write(release_tree.PROOF_TIMES, test_release_tree.TIMES_STANDIN)
        self.t.write(release_tree.CORPUS_CHECKS, test_release_tree.corpus_table(()))
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        change = [release_tree.CORPUS_CHECKS]
        self.assertEqual(self.held(change), [])
        cluster_writes = {release_tree.CLUSTER_CHECKS: "# the cluster checks\nunit\trun\tdate\n%s\tr1\t2026-11-24\n" % self.HELD}
        with mock.patch.object(release_tree, "cut_pack_data", return_value=(cluster_writes, [])):
            self.assertEqual(self.held(change), [self.refused(release_tree.CLUSTER_CHECKS)])
            self.assertIn("error: %s names %s\n" % (release_tree.CLUSTER_CHECKS, self.LABEL),
                          test_release_tree.release(self.t)[1])

    def test_a_generated_file_is_read_as_the_cut_renders_it(self):
        """The cut reads the render of the release's facts in place of each generated file (render_all).  A change that
        touches a generated file is read so: here a render that names the held fuzz target (a stand-in of
        generate.render_all) fails the change on that file, as the cut does, and a change that does not touch it does
        not read it."""
        self.build()
        real = generate.render_all
        rendered = real(facts.load(self.t.root))
        gen = sorted(rel for rel in rendered if paths.is_gen(rel) and not paths.is_internal(rel)
                     and rel.startswith("projects/zlib/") and os.path.isfile(self.t.path(rel)))[0]

        def render_all(tree, *args, **kwargs):
            texts = real(tree, *args, **kwargs)
            texts[gen] = texts[gen] + "\nThe job that read %s is gone.\n" % self.HELD
            return texts
        self.assertEqual(self.held([gen]), [])
        with mock.patch.object(generate, "render_all", render_all):
            self.assertEqual(self.held([gen]), [self.refused(gen)])
            self.assertEqual(self.held(["CHANGELOG.md"]), [])
            self.assertIn("error: %s names %s\n" % (gen, self.LABEL), test_release_tree.release(self.t)[1])

    def test_head_blobs_fetches_the_blobs_a_blob_none_clone_lacks_in_one_request(self):
        """pr.yml's lint of a pull request is a `filter: blob:none` clone with the proof libraries out of its sparse
        checkout, so it has no blob of a library at all.  lint._head_blobs fetches those blobs from origin in one
        request (no lazy fetch, which GIT_NO_LAZY_FETCH stops), and gives their bytes; with origin gone, git cannot
        give them, and the paths come back as missing, which the rule names (HELD_LEFT_OUT).  The clone is over file://,
        as HeadRepoTest.partial of test_workflow_verdicts builds one: a clone from a path copies every object and
        ignores the filter."""
        lib = "proofs/zlib/api-driver/lib/Names.v"
        other = "proofs/zlib/api-driver/lib/Other.v"
        with tempfile.TemporaryDirectory(prefix="oft-head-blobs-") as d:
            src, bare, head = (os.path.join(d, n) for n in ("src", "origin.git", "head"))
            for rel, text in ((lib, "(* the names *)\n"), (other, "Definition one := 1.\n"), ("README.md", "x\n")):
                os.makedirs(os.path.dirname(os.path.join(src, rel)), exist_ok=True)
                with open(os.path.join(src, rel), "w") as f:
                    f.write(text)
            git_repo(src)
            helpers.git(d, "clone", "-q", "--bare", src, bare)
            helpers.git(bare, "config", "uploadpack.allowfilter", "true")
            helpers.git(bare, "config", "uploadpack.allowanysha1inwant", "true")
            helpers.git(d, "clone", "-q", "--filter=blob:none", "--no-checkout", "file://" + bare, head)
            helpers.git(head, "sparse-checkout", "set", "--no-cone", "/*", "!/proofs/*/*/lib/*")
            helpers.git(head, "checkout", "-q", "--detach", "HEAD")
            self.assertFalse(os.path.exists(os.path.join(head, lib)))
            missing_before = helpers.git(head, "rev-list", "--objects", "--missing=print", "HEAD")
            self.assertEqual(missing_before.count("\n?") + missing_before.startswith("?"), 2, missing_before)
            trace = os.path.join(d, "trace.json")
            with mock.patch.dict(os.environ, {"GIT_TRACE2_EVENT": trace}):
                blobs, missing = lint._head_blobs(head, [lib, other])
            self.assertEqual((blobs, missing), ({lib: b"(* the names *)\n", other: b"Definition one := 1.\n"}, []))
            with open(trace) as f:
                events = [json.loads(line) for line in f]
            starts = [e for e in events if e.get("event") == "start" and "fetch" in e.get("argv", [])]
            lazy = [e for e in events if e.get("event") == "child_start" and "fetch" in e.get("argv", [])]
            self.assertEqual((len(starts), len(lazy)), (1, 0), starts + lazy)
            # a second clone with origin gone: git cannot give the bytes, and the paths come back as missing
            again = os.path.join(d, "again")
            helpers.git(d, "clone", "-q", "--filter=blob:none", "--no-checkout", "file://" + bare, again)
            helpers.git(again, "sparse-checkout", "set", "--no-cone", "/*", "!/proofs/*/*/lib/*")
            helpers.git(again, "checkout", "-q", "--detach", "HEAD")
            shutil.rmtree(bare)
            self.assertEqual(lint._head_blobs(again, [lib]), ({}, [lib]))

    # a fuzz target of zlib with no proof in HeldFuzzTarget's tree, so the cut ships no proofs folder of it
    DRIVER = "zlib/api-driver"

    def statements(self):
        """The statements of DRIVER that a proof may prove (no counterexample, rendered), sorted."""
        h = facts.load(self.t.root).projects["zlib"].harnesses[self.DRIVER.split("/")[1]]
        return sorted(s.name for s in h.statements.values() if not s.counterexample and s.rendered())

    def test_a_change_that_makes_the_release_keep_a_proof_library_has_the_rule_read_it(self):
        """The cut keeps a fuzz target's proofs folder, its proof library with it, only beside a proof it keeps.  A
        library of zlib/api-driver that names the held fuzz target passes while the fuzz target has no proof, and a
        change that adds its first proof, and leaves the library as it is, fails on the library, as the cut does.
        With --changed-only the rule reads by git's tree at that commit: the change that brings the first proof reads
        the library, and a change that adds a second proof reads only that proof's folder.  The library's file is
        named Proof.v, as a statement folder's proof is: git's tree reads it as no proof."""
        self.build()
        lib = "proofs/%s/lib/Proof.v" % self.DRIVER
        self.t.write(lib, "(* the names %s used *)\n" % self.HELD)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        self.assertEqual(self.held([lib]), [])
        git_repo(self.t.root)
        first, second = ("%s/%s" % (self.DRIVER, s) for s in self.statements()[:2])
        test_release_tree.add_proof(self.t, first)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        helpers.git_commit(self.t.root, "the first proof")
        change = ["proofs/%s/proof.yaml" % first, "proofs/%s/Proof.v" % first]
        self.assertEqual(self.held(change), [self.refused(lib)])
        self.assertEqual(self.held(change, changed_only="HEAD~1"), [self.refused(lib)])
        self.assertIn("error: %s names %s\n" % (lib, self.LABEL), test_release_tree.release(self.t)[1])
        test_release_tree.add_proof(self.t, second)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        helpers.git_commit(self.t.root, "a second proof")
        read, real = [], disclosure.search_files

        def search_files(root, needles, rels, skip, writes, jobs, blobs=None):
            read.append(list(rels))
            return real(root, needles, rels, skip, writes, jobs, blobs)
        change = ["proofs/%s/proof.yaml" % second, "proofs/%s/Proof.v" % second]
        with mock.patch.object(disclosure, "search_files", search_files):
            self.assertEqual(self.held(change, changed_only="HEAD~1"), [])
        writes = set(lint.release_search(self.t.root, facts.load(self.t.root), facts.hold(facts.load(self.t.root)))[1]
                     .writes)
        self.assertEqual([[rel for rel in rels if not rel.startswith("proofs/%s/" % second) and rel not in writes]
                          for rels in read], [[]])

    def test_a_library_a_sparse_checkout_leaves_out_is_read_from_git(self):
        """pr.yml's lint of a pull request checks out the tree without the proof libraries (/proofs/*/*/lib/*, as the
        lint job's sparse checkout).  The change that brings a fuzz target's first kept proof makes the release keep its
        library, which that checkout leaves out: the rule reads it from git's objects (lint._head_blobs) and fails the
        change on the library file that names the held fuzz target, as the cut does."""
        self.build()
        lib = "proofs/%s/lib/Names.v" % self.DRIVER
        self.t.write(lib, "(* the names %s used *)\n" % self.HELD)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        base = git_repo(self.t.root)
        first = "%s/%s" % (self.DRIVER, self.statements()[0])
        test_release_tree.add_proof(self.t, first)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        helpers.git_commit(self.t.root, "the first proof")
        helpers.git(self.t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/proofs/*/*/lib/*")
        self.assertFalse(os.path.exists(self.t.path(lib)))
        self.assertIn(lib, lint.left_out(self.t.root))
        changed = [rel for rel in helpers.git(self.t.root, "diff", "--name-only", base, "HEAD").split("\n") if rel]
        self.assertEqual(self.held(changed, changed_only=base), [self.refused(lib)])
        with mock.patch.object(lint, "_head_blobs", return_value=({}, [lib])):
            self.assertEqual(self.held(changed, changed_only=base), ["held %s: %s" % (lib, lint.HELD_LEFT_OUT)])

    def test_a_refutation_that_becomes_a_proof_has_the_rule_read_the_library_the_release_then_keeps(self):
        """A fuzz target whose one proof refutes ships no proofs folder: its library that names the held fuzz target
        passes.  The change that makes that refutation a proof makes the release keep the library, and fails on it,
        with --changed-only too, where the refutation's folder kept a stale Proof.v beside its Refutation.v at that
        commit (git's tree then reads it as no proof: lint._proofs_at)."""
        self.build()
        lib = "proofs/%s/lib/Names.v" % self.DRIVER
        self.t.write(lib, "(* the names %s used *)\n" % self.HELD)
        sid = "%s/%s" % (self.DRIVER, self.statements()[0])
        test_release_tree.refute(self.t, sid)
        self.t.write("proofs/%s/Proof.v" % sid, "(* a stale proof *)\n")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        self.assertEqual(self.held([lib, "proofs/%s/proof.yaml" % sid, "proofs/%s/Refutation.v" % sid]), [])
        git_repo(self.t.root)
        test_release_tree.add_proof(self.t, sid)
        os.remove(self.t.path("proofs", sid, "Refutation.v"))
        helpers.git_commit(self.t.root, "the refutation becomes a proof")
        change = ["proofs/%s/%s" % (sid, f) for f in ("proof.yaml", "Proof.v", "Refutation.v")]
        self.assertEqual(self.held(change), [self.refused(lib)])
        self.assertEqual(self.held(change, changed_only="HEAD~1"), [self.refused(lib)])
        self.assertIn("error: %s names %s\n" % (lib, self.LABEL), test_release_tree.release(self.t)[1])


class PrivateHarnesses(unittest.TestCase):
    """A project.yaml's private_harnesses (lint.check_private_harnesses; K9 of Dispatch issue OSSV-424): the fuzz
    targets of the project that no public repository may hold.  The field is a list, given one time.  Each name is of
    the form that every reader of the held entries takes ([a-z0-9][a-z0-9_-]*), has 8 or more characters, is given one
    time, is no harness of another project, and is in the name of no other harness and of no project by the bare form
    of the match rule (decision 1 (a)).  Its Rocq module is not the module of a kept harness of its own project when
    case is ignored (decision 1 (a)).  Neither the cut nor the scanners find it, in any case, in what the release keeps:
    the name, the entry, the path or the Rocq module of a fuzz target that no field holds, or the name or the path of
    a project (rule 5 of lint.check_private_harnesses, decision 1).  Each such refusal tells a person to hold such a
    harness with its whole project (lint.HOLD_WHOLE).  A field that holds every fuzz target of its project that builds
    is refused too, unless the project is `release: private` (decision 1 (b)), and its message tells a person to hold
    the whole project with `release: private` (lint.HOLD_PROJECT)."""

    ZLIB, JSON = "projects/zlib/project.yaml", "projects/json/project.yaml"
    INSIDE = ("which the scanners also find in the name of %s: they match the bare name of a held harness wherever no "
              "letter, digit or `_` is next to it, so they would also hold back the files of that name")
    TWIN = ("whose Rocq module zlib.held_target is also the module of %s when case is ignored: the cut looks for the "
            "module of each held harness in every kept file and ignores case, so it would stop on the files of that "
            "kept harness")
    EVERY = ("private_harnesses holds every fuzz target of zlib that publishes a build (%s), so the cut would keep no "
             "published binary of zlib and would stop (\"'assets' with every binary withheld\"). " + lint.HOLD_PROJECT)

    def hold(self, t, **fields):
        """Give each project of FIELDS its private_harnesses."""
        for project, field in fields.items():
            edit(t, "projects/%s/project.yaml" % project, lambda y, field=field: y.update(private_harnesses=field))

    def lint_held(self, t, **fields):
        """hold, then lint t: (where, message) of each finding that names the field, the schema's findings among them,
        sorted.  Each is of the rule schema."""
        self.hold(t, **fields)
        found = [f for f in t.lint() if "private_harnesses" in f.msg]
        self.assertEqual({f.rule for f in found} - {"schema"}, set(), [str(f) for f in found])
        return sorted((f.where, f.msg) for f in found)

    def refused(self, name, why):
        return "private_harnesses names %r, %s. %s" % (name, why, lint.HOLD_WHOLE)

    def outside(self, name):
        return self.refused(name, "which is not of the form [a-z0-9][a-z0-9_-]* that every reader of the held entries "
                                  "takes")

    def keep_a_json_target(self, t, name="fuzzer-parse_cbor"):
        """Give json a second fuzz target that builds, name, which json does not hold: a copy of fuzzer-parse_bjdata
        under its own name (its folder, its source file and its entry in project.yaml), counted and rendered."""
        old, folder = "fuzzer-parse_bjdata", "projects/json/" + name
        shutil.copytree(t.path("projects/json", old), t.path(folder))
        os.rename(t.path(folder, "source", old + ".cpp"), t.path(folder, "source", name + ".cpp"))
        rel = folder + "/harness.yaml"
        t.write(rel, t.read(rel).replace(old, name).replace(names.ident(old), names.ident(name)))
        edit(t, self.JSON, lambda y: y["harnesses"].append({"name": name, "status": "included", "origin": "upstream"}))
        recount(t)
        self.assertEqual(t.generate(), 0, t.last_output)

    def zlib_target(self, t, name):
        """Give zlib a fuzz target, name, a copy of checksum_fuzzer (test_release_tree.copy_harness) whose Rocq module
        is the one its name gives."""
        copy_harness(t, name)
        edit(t, "projects/zlib/%s/harness.yaml" % name,
             lambda y: y.update(rocq=names.rocq_harness(names.NAMESPACE_DEFAULT, "zlib", name)))

    def test_no_field_and_a_well_formed_field_pass(self):
        """The negative control.  zlib holds its own folder with a harness.yaml, its own entry with no folder, a
        harness with no files yet, and a name of exactly 8 characters; json holds its own fuzz target and keeps
        another one that builds (keep_a_json_target)."""
        with tree() as t:
            self.assertEqual(self.lint_held(t), [])
            self.keep_a_json_target(t)
            self.hold(t, zlib=["checksum_fuzzer", "minigzip_fuzzer", "held_target", "held_tgt"],
                      json=["fuzzer-parse_bjdata"])
            self.assertEqual([str(f) for f in t.lint()], [])

    def test_a_field_that_is_not_a_list_is_refused(self):
        """The schema refuses the shape, so facts.load does not load project.yaml: the rule reads the field from the
        file and gives the way out."""
        with tree() as t:
            self.assertEqual(self.lint_held(t, zlib="held_target"), [
                (self.ZLIB, "private_harnesses is 'held_target', not a list of harness names. " + lint.HOLD_WHOLE),
                (self.ZLIB, "project.private_harnesses: expected a list")])

    def test_a_project_yaml_out_of_the_tree_is_not_read(self):
        """The rule reads the field of a project.yaml the schema refused from the file as a file of the tree
        (lint._tree_yaml): a symbolic link to a project.yaml outside the tree, whose field the schema refuses, is not
        read, so none of this rule's findings shows its field (facts.load refuses it too: facts.read_tree_file)."""
        with tree() as t, tempfile.TemporaryDirectory() as outside:
            target = os.path.join(outside, "project.yaml")
            with open(target, "w") as f:
                f.write(yamlio.dump(dict(t.yaml(self.ZLIB), private_harnesses=OUTSIDE_LINE)))
            os.remove(t.path(self.ZLIB))
            os.symlink(target, t.path(self.ZLIB))
            found = t.lint()
        self.assertEqual([str(f) for f in found if f.msg.startswith("private_harnesses")], [])

    def test_a_name_outside_the_form_that_every_reader_takes_is_refused(self):
        """The schema's harness-name takes each of these three, and no reader of the held entries takes one."""
        names = ["Held_Target", "held.target", "held+target"]
        with tree() as t:
            self.assertEqual(self.lint_held(t, zlib=names), sorted((self.ZLIB, self.outside(n)) for n in names))

    def test_a_name_that_is_no_harness_name_is_refused_with_the_way_out(self):
        """No harness-name: the schema refuses it, and the rule reads the field from the file that facts.load left."""
        with tree() as t:
            self.assertEqual(self.lint_held(t, zlib=["held target"]), [
                (self.ZLIB, self.outside("held target")),
                (self.ZLIB, "project.private_harnesses[0]: 'held target' is not a valid harness-name")])

    def test_a_name_of_fewer_than_8_characters_is_refused(self):
        with tree() as t:
            self.assertEqual(self.lint_held(t, zlib=["held_tg", "held_tgt"]), [
                (self.ZLIB, self.refused("held_tg", "which has fewer than 8 characters: the scanners look for the bare "
                                                    "name in every published file, and a short name also matches text "
                                                    "that does not name the harness"))])

    def test_a_name_given_more_than_one_time_is_refused(self):
        with tree() as t:
            self.assertEqual(self.lint_held(t, zlib=["held_target", "held_tgt", "held_target"]), [
                (self.ZLIB, "private_harnesses names 'held_target' more than one time: name each held harness one "
                            "time. " + lint.HOLD_WHOLE)])

    def test_a_name_that_is_a_harness_of_another_project_is_refused(self):
        """checksum_fuzzer is a folder of zlib with a harness.yaml, and minigzip_fuzzer an entry of zlib's project.yaml
        with no folder: zlib may hold both, and json neither, since the scanners match a held harness by its bare
        name."""
        other = ("which is also a harness of zlib: the scanners match a held harness by its bare name, so they would "
                 "also hold back the files of that harness")
        with tree() as t:
            self.assertEqual(self.lint_held(t, zlib=["checksum_fuzzer", "minigzip_fuzzer"]), [])
            self.assertEqual(self.lint_held(t, json=["checksum_fuzzer", "minigzip_fuzzer"]),
                             [(self.JSON, self.refused(n, other)) for n in ("checksum_fuzzer", "minigzip_fuzzer")])

    def test_a_name_that_the_scanners_find_in_the_name_of_another_harness_is_refused(self):
        """Decision 1 (a): the bare form of the match rule (disclosure.held_match) finds parse_bjdata after the `-` of
        json's folder fuzzer-parse_bjdata, so the scanners, and the cut, would take that kept fuzz target for the one
        that zlib holds.  A harness of the name's own project counts too: held_target is in held_target-v2.  The
        negative control: `_` continues a name, so held_target is not in held_target_v2, and zlib may hold it."""
        with tree() as t:
            self.assertEqual(self.lint_held(t, zlib=["parse_bjdata"]), [
                (self.ZLIB, self.refused("parse_bjdata", self.INSIDE % "harness json/fuzzer-parse_bjdata"))])
        for sibling, want in (("held_target_v2", []), ("held_target-v2", [
                (self.ZLIB, self.refused("held_target", self.INSIDE % "harness zlib/held_target-v2"))])):
            with self.subTest(sibling=sibling), tree() as t:
                self.zlib_target(t, sibling)
                self.assertEqual(self.lint_held(t, zlib=["held_target"]), want)

    def test_a_name_that_the_scanners_find_in_an_entry_with_no_folder_is_refused(self):
        """Decision 1 (a) reads each harness name of a project, its project.yaml entries with no folder among them:
        zlib lists held_target-v2 (not-included, no folder) beside the held_target it holds."""
        with tree() as t:
            edit(t, self.ZLIB, lambda y: y["harnesses"].append(
                {"name": "held_target-v2", "status": "not-included", "reason": "not-attempted"}))
            self.assertEqual(self.lint_held(t, zlib=["held_target"]), [
                (self.ZLIB, self.refused("held_target", self.INSIDE % "harness zlib/held_target-v2"))])

    def test_a_kept_fuzz_target_whose_rocq_module_is_the_held_ones_is_refused(self):
        """Decision 1 (a): held_target has no files yet, and zlib keeps HELD_TARGET, held-target, held.target or
        held+target.  names.ident gives each of them the Rocq module zlib.held_target when case is ignored
        (OssFuzzTheorems.zlib.<ident>), and the cut's needle of held fuzz target zlib/held_target finds that module
        case-folded, so the cut would stop on the kept fuzz target's Statements.v.  The match rule finds none of these
        names.  A kept entry of project.yaml with no folder counts too.  The negative control: held_target_v2, whose
        module is another one."""
        for sibling, refused in (("HELD_TARGET", True), ("held-target", True), ("held.target", True),
                                 ("held+target", True), ("held_target_v2", False)):
            with self.subTest(sibling=sibling), tree() as t:
                self.zlib_target(t, sibling)
                self.assertEqual(self.lint_held(t, zlib=["held_target"]),
                                 [(self.ZLIB, self.refused("held_target", self.TWIN % ("harness zlib/" + sibling)))]
                                 if refused else [])
        with tree() as t:
            edit(t, self.ZLIB, lambda y: y["harnesses"].append(
                {"name": "Held-Target", "status": "not-included", "reason": "not-attempted"}))
            self.assertEqual(self.lint_held(t, zlib=["held_target"]), [
                (self.ZLIB, self.refused("held_target", self.TWIN % "harness zlib/Held-Target"))])

    def test_a_kept_fuzz_target_whose_module_has_the_leading_digit_prefix_is_refused(self):
        """Decision 1 (a): names.ident puts `h_` before a name that starts with a digit, so zlib holding 1url_fuzzer
        (module zlib.h_1url_fuzzer) beside h_1url_fuzzer or H-1URL_FUZZER, and zlib holding h_1url_fuzzer beside
        1url_fuzzer, give one module, and the cut would stop on the kept fuzz target's files.  The negative control:
        h_1url_fuzzer2, whose module is another one."""
        for held, sibling, refused in (("1url_fuzzer", "h_1url_fuzzer", True), ("1url_fuzzer", "H-1URL_FUZZER", True),
                                       ("h_1url_fuzzer", "1url_fuzzer", True),
                                       ("1url_fuzzer", "h_1url_fuzzer2", False)):
            with self.subTest(held=held, sibling=sibling), tree() as t:
                self.zlib_target(t, sibling)
                twin = self.TWIN.replace("zlib.held_target", "zlib.h_1url_fuzzer") % ("harness zlib/" + sibling)
                self.assertEqual(self.lint_held(t, zlib=[held]),
                                 [(self.ZLIB, self.refused(held, twin))] if refused else [])

    STOPS = ("which the cut or the scanners find in the name, the path or the Rocq module of %s: the cut looks for the "
             "held entry and its module in every kept file, and the scanners look for the held entry in lower case, so "
             "each would stop every publication on the files of that name")

    def test_a_name_in_the_rocq_module_of_another_projects_fuzz_target_is_refused(self):
        """Decision 1 (the architect, 2026-11-16T04:04Z): names.ident gives json's kept url-fuzzer, url.fuzzer,
        url+fuzzer and URL-FUZZER the module OssFuzzTheorems.json.url_fuzzer (URL_FUZZER), which their rendered files
        hold.  The cut's bare form of zlib/url_fuzzer finds url_fuzzer there between `.` and the end, and the scanners
        find it in lower case in the last one too, so each stops every publication.  The negative control:
        url-fuzzer2, whose module continues the name."""
        for sibling, refused in (("url-fuzzer", True), ("url.fuzzer", True), ("url+fuzzer", True),
                                 ("URL-FUZZER", True), ("url-fuzzer2", False)):
            with self.subTest(sibling=sibling), tree() as t:
                self.keep_a_json_target(t, sibling)
                self.assertEqual(self.lint_held(t, zlib=["url_fuzzer"]),
                                 [(self.ZLIB, self.refused("url_fuzzer", self.STOPS % ("harness json/" + sibling)))]
                                 if refused else [])

    def test_a_kept_name_that_holds_the_held_module_is_refused(self):
        """Decision 1: zlib keeps an entry zlib.Url_Fuzzer or zlib.url-fuzzer (no folder).  The cut's needle of the
        module of zlib/url_fuzzer, case folded with `-` read as `_`, finds it in the files that name the entry, and the
        cut stops.  The negative control: zlib.url.fuzzer."""
        for sibling, refused in (("zlib.Url_Fuzzer", True), ("zlib.url-fuzzer", True), ("zlib.url.fuzzer", False)):
            with self.subTest(sibling=sibling), tree() as t:
                edit(t, self.ZLIB, lambda y, s=sibling: y["harnesses"].append(
                    {"name": s, "status": "not-included", "reason": "not-attempted"}))
                self.assertEqual(self.lint_held(t, zlib=["url_fuzzer"]),
                                 [(self.ZLIB, self.refused("url_fuzzer", self.STOPS % ("harness zlib/" + sibling)))]
                                 if refused else [])

    def test_a_name_that_the_scanners_find_in_another_case_is_refused(self):
        """Decision 1: both ossv-binscan --held match a held entry in lower case, so json keeping PARSE_CBOR_X stops
        the gate when zlib holds parse_cbor_x, although the cut's case-sensitive held_match passes it.  The negative
        control: json keeping PARSE_CBOR_X2, which continues the name."""
        for sibling, refused in (("PARSE_CBOR_X", True), ("PARSE_CBOR_X2", False)):
            with self.subTest(sibling=sibling), tree() as t:
                self.keep_a_json_target(t, sibling)
                self.assertEqual(self.lint_held(t, zlib=["parse_cbor_x"]),
                                 [(self.ZLIB, self.refused("parse_cbor_x", self.STOPS % ("harness json/" + sibling)))]
                                 if refused else [])

    def test_a_name_that_is_the_name_of_a_project_is_refused(self):
        """Decision 1 (a): the path of each file of a project holds the project's name between two `/`, so the
        scanners would hold back the whole project imagemagick for a held fuzz target named imagemagick, of another
        project or of imagemagick itself."""
        refused = self.refused("imagemagick", self.INSIDE % "project imagemagick")
        with tree() as t:
            self.assertEqual(self.lint_held(t, zlib=["imagemagick"], imagemagick=["imagemagick"]),
                             [("projects/imagemagick/project.yaml", refused), (self.ZLIB, refused)])

    def test_a_field_that_holds_every_fuzz_target_that_builds_is_refused(self):
        """Decision 1 (b): zlib's fuzz targets that build are api-driver and checksum_fuzzer, two folders with
        published builds.  minigzip_fuzzer is an entry that does not build (not-included).  A field that holds both
        leaves zlib no published binary, whatever it does with minigzip_fuzzer, and the cut stops on zlib's 'assets'.
        A build that is withheld is not published: with every build of api-driver withheld, checksum_fuzzer is the one
        fuzz target of zlib that publishes a build.  The negative control: zlib holds checksum_fuzzer and keeps
        api-driver."""
        with tree() as t:
            for field in (["checksum_fuzzer", "api-driver"], ["api-driver", "checksum_fuzzer", "minigzip_fuzzer"]):
                with self.subTest(field=field):
                    self.assertEqual(self.lint_held(t, zlib=field),
                                     [(self.ZLIB, self.EVERY % "api-driver, checksum_fuzzer")])
            self.assertEqual(self.lint_held(t, zlib=["checksum_fuzzer"]), [])
            edit(t, "projects/zlib/api-driver/harness.yaml",
                 lambda y: [b.update(withheld="not-yet-published") for b in y["builds"].values()])
            self.assertEqual(self.lint_held(t, zlib=["checksum_fuzzer"]), [(self.ZLIB, self.EVERY % "checksum_fuzzer")])

    def test_a_release_private_project_may_hold_every_fuzz_target_that_builds(self):
        """Decision 1 (b) refuses only a project that is not `release: private`.  The cut holds a `release: private`
        project back whole, so the refusal would ask for what the project already has.  zlib says `release:
        private` and holds both of its fuzz targets that build, with minigzip_fuzzer or without it."""
        with tree() as t:
            edit(t, self.ZLIB, lambda y: y.update(release="private"))
            for field in (["checksum_fuzzer", "api-driver"], ["api-driver", "checksum_fuzzer", "minigzip_fuzzer"]):
                with self.subTest(field=field):
                    self.assertEqual(self.lint_held(t, zlib=field), [])

    def test_the_field_given_two_times_is_refused(self):
        with tree() as t:
            t.write(self.ZLIB, "private_harnesses: [held_target]\n" * 2, "a")
            found = self.lint_held(t)
            self.assertEqual([where for where, _ in found], [self.ZLIB])
            self.assertRegex(found[0][1], r" duplicate key 'private_harnesses' at line \d+\Z")

    def test_the_generated_list_is_internal(self):
        """tools/publish/private-harnesses.txt, which `oft generate` renders from the fields, is of the internal
        class (tools/publish/**): no release carries it."""
        self.assertEqual([c for c, _, _ in paths.classify("tools/publish/private-harnesses.txt")], ["internal"])


class InternalEnrollment(unittest.TestCase):
    """An enrollment through this repository (R12 and K12 of Dispatch issue OSSV-424).  A project with a held fuzz
    target (private_harnesses) names the port's internal copy in build.oss_verify.repository of its project.yaml and in
    port.repository of each build record, and its approvals.yaml entry names its facts pull request on this
    repository: `oft generate` and `oft lint` take it.  Both refuse the internal copy for a project that holds no fuzz
    target and that is not held back whole (no finding holds it back whole, and its project.yaml does not say
    `release: private`).  `oft lint` refuses the port repository `none` in the internal tree (a tree with
    tools/publish/) and takes it in a tree without tools/publish/ (the cut)."""

    ZLIB = "projects/zlib/project.yaml"
    HELD = "api-driver"   # held: zlib's other fuzz target, checksum_fuzzer, publishes
    UNITS = ("zlib/api-driver", "zlib/checksum_fuzzer")
    # built from INTERNAL: no kept file spells the internal copy's full name as one literal
    FACTS_PR = "https://github.com/" + INTERNAL + "/pull/41"
    PORT_PR = "https://github.com/theorem-labs/oss-verify/pull/41"
    INTERNAL_PORT = ("build.oss_verify.repository is %s: only a project held back whole (a finding holds it, or it is "
                     "release: private), or a project with a held fuzz target (private_harnesses), builds from %s"
                     % (INTERNAL, INTERNAL))
    # rules._approvals' refusal of a facts pull request on this repository, for the fuzz target of an entry
    FACTS_PR_REFUSED = ("approvals.fuzz_targets[0]: %%s: enrollment.pull_request is a pull request on %s: only a "
                        "project held back whole (a finding holds it, or it is release: private), or a project with a "
                        "held fuzz target (private_harnesses), enrolls through that repository" % INTERNAL)

    def records(self, where=layout.OLD):
        """The build record of each fuzz target of UNITS, in the layout where."""
        return [layout.record_path(*u.split("/"), where) for u in self.UNITS]

    def enroll(self, t, repository=INTERNAL, held=True, publish=True):
        """zlib as an enrollment through repository writes it: build.oss_verify and the port of each fuzz target's
        build record (old layout) name it, and with held, private_harnesses holds HELD.  Each record names the port
        archive and the archives that project.yaml pins.  With publish, t has tools/publish/, as the internal tree
        has."""
        port_built(t, "zlib")

        def change(y):
            y["build"]["oss_verify"]["repository"] = repository
            if held:
                y["private_harnesses"] = [self.HELD]
        edit(t, self.ZLIB, change)
        assets = t.yaml(self.ZLIB)["assets"]
        record = {"schema": "oss-verify-proofs build record v1",
                  "port": {"repository": repository, "commit": "d" * 40, "path": "projects/zlib",
                           "asset": {k: assets["port"][k] for k in lint.PIN}}}
        record.update(archive_pins(t.root, "zlib"))
        for rel in self.records():
            t.write(rel, yamlio.dump(record))
        if publish:
            os.makedirs(t.path("tools", "publish"))

    def approve(self, t, unit, pull_request):
        """approvals.yaml with one enrollment entry, of unit, whose merge is of pull_request."""
        t.put_yaml("approvals.yaml", {"schema": "oss-fuzz-theorems/approvals/1", "fuzz_targets": [{
            "fuzz_target": unit, "statements": ["plain_halts"], "approved_by": "approver", "date": "2026-10-29",
            "origin": "enrollment", "enrollment": {"pull_request": pull_request, "merged_by": "approver",
                                                   "merged_at": "2026-10-29T17:04:11Z", "merge_commit": "5e" * 20}}]})

    def test_a_project_with_a_held_fuzz_target_passes_generate_and_lint(self):
        """In either layout of the build records.  `oft generate` writes the held fuzz target into
        tools/publish/private-harnesses.txt, and the entry of the published fuzz target names the facts pull
        request."""
        for where in layout.LAYOUTS:
            with self.subTest(layout=where), tree() as t:
                self.enroll(t)
                self.approve(t, "zlib/checksum_fuzzer", self.FACTS_PR)
                if where == layout.NEW:
                    self.assertEqual(port.port_worktree(t.root, out=io.StringIO()), 0)
                self.assertEqual(sorted(facts.load(t.root).records_at.values()), self.records(where))
                self.assertEqual(t.generate(), 0, t.last_output)
                self.assertEqual(t.read(generate.PRIVATE_HARNESSES), "zlib/%s\n" % self.HELD)
                self.assertEqual(t.generate(check=True), 0, t.last_output)
                self.assertEqual([str(f) for f in t.lint()], [])

    def test_a_project_that_holds_no_fuzz_target_may_not_name_the_internal_copy(self):
        """The negative control: zlib holds no fuzz target, and no finding holds it back whole.  `oft generate` stops
        on the rule (rules._held).  `oft lint` gives the rule, and a private-data finding on each line that names the
        internal copy.  A finding that holds zlib back whole allows the same lines, and so does `release: private` in
        zlib's project.yaml (rules.internal_port_projects)."""
        with tree() as t:
            self.enroll(t, held=False)
            self.assertEqual(t.generate(), 1, t.last_output)
            self.assertIn("%s: %s" % (self.ZLIB, self.INTERNAL_PORT), t.last_output)
            found = t.lint()
            self.assertIn(("schema", self.ZLIB, self.INTERNAL_PORT), [(f.rule, f.where, f.msg) for f in found])
            self.assertEqual(sorted(f.where.split(":")[0] for f in found if f.rule == "private-data"),
                             sorted([self.ZLIB] + self.records()))
        with tree() as t:
            add_findings(t)
            self.enroll(t, held=False)
            self.assertEqual([str(f) for f in t.lint() if f.rule == "private-data" or "build.oss_verify" in f.msg], [])
        with tree() as t:
            self.enroll(t, held=False)
            edit(t, self.ZLIB, lambda y: y.update(release="private"))
            self.assertEqual([str(f) for f in t.lint() if f.rule == "private-data" or "build.oss_verify" in f.msg], [])

    def test_another_field_of_a_build_record_may_not_name_the_internal_copy(self):
        """Only port.repository: the same name under another key of the record is a private-data finding, on that
        line alone."""
        with tree() as t:
            self.enroll(t)
            rel = self.records()[0]
            line = len(t.read(rel).splitlines()) + 2   # the second line appended
            t.write(rel, "upstream:\n  repository: %s\n" % INTERNAL, "a")
            self.assertEqual([(f.rule, f.where) for f in t.lint()], [("private-data", "%s:%d" % (rel, line))])

    def test_the_facts_pull_request_is_taken_only_for_a_project_that_may_build_from_the_internal_copy(self):
        """The schema takes a pull request of the OSS Verify port or of this repository (schema.py
        enrollment-pull-request), and no other URL.  The rules take this repository's only for a project of
        rules.internal_port_projects (rules._approvals): zlib holds a fuzz target, and json holds none and is not held
        back whole."""
        why = self.FACTS_PR_REFUSED % "json/fuzzer-parse_bjdata"
        with tree() as t:
            self.enroll(t)
            for unit, pull_request in (("zlib/checksum_fuzzer", self.FACTS_PR), ("zlib/checksum_fuzzer", self.PORT_PR),
                                       ("json/fuzzer-parse_bjdata", self.PORT_PR)):
                with self.subTest(unit=unit, pull_request=pull_request):
                    self.approve(t, unit, pull_request)
                    self.assertEqual([str(f) for f in t.lint()], [])
            self.approve(t, "json/fuzzer-parse_bjdata", self.FACTS_PR)
            self.assertEqual([(f.rule, f.where, f.msg) for f in t.lint()], [("schema", "approvals.yaml", why)])
            # the public repository, a page of the pull request, a longer repository name and an issue
            for url in ("https://github.com/theorem-labs/oss-verify-proofs/pull/41", self.FACTS_PR + "/files",
                        "https://github.com/" + INTERNAL + "-x/pull/41",
                        "https://github.com/" + INTERNAL + "/issues/41"):
                with self.subTest(url=url):
                    self.approve(t, "zlib/checksum_fuzzer", url)
                    self.assertEqual([(f.rule, f.where, f.msg) for f in t.lint() if f.where == "approvals.yaml"], [
                        ("schema", "approvals.yaml", "approvals.fuzz_targets[0].enrollment.pull_request: %r is not a "
                                                     "valid enrollment-pull-request" % url)])

    def test_the_facts_pull_request_is_taken_for_a_project_held_back_whole(self):
        """Decision 19: rules._approvals takes this repository's pull request for each project of
        rules.internal_port_projects, the set that also decides which project builds from the internal copy.  zlib
        holds no fuzz target.  Its entry passes when its project.yaml says `release: private`, and when a finding holds
        it back whole.  The negative control: the same entry is refused while zlib is public and has no hold."""
        def refusals(t):
            return [(f.rule, f.msg) for f in t.lint() if f.where == "approvals.yaml"]
        with tree() as t:
            self.enroll(t, held=False)
            self.approve(t, "zlib/checksum_fuzzer", self.FACTS_PR)
            self.assertEqual(refusals(t), [("schema", self.FACTS_PR_REFUSED % "zlib/checksum_fuzzer")])
            edit(t, self.ZLIB, lambda y: y.update(release="private"))
            self.assertEqual(refusals(t), [])
        with tree() as t:
            add_findings(t)
            self.enroll(t, held=False)
            self.approve(t, "zlib/checksum_fuzzer", self.FACTS_PR)
            self.assertEqual(refusals(t), [])

    def test_the_port_repository_none_is_refused_in_the_internal_tree_and_taken_in_the_cut(self):
        """`none` is what the cut writes for the internal copy of a project with a held fuzz target (with no
        private_harnesses and no tools/publish/ left): the schema takes it, and lint refuses it only where
        tools/publish/ is, in project.yaml and in each build record."""
        with tree() as t:
            self.enroll(t, repository="none")
            self.assertEqual(sorted((f.rule, f.where, f.msg) for f in t.lint()),
                             sorted([("schema", self.ZLIB, "build.oss_verify.repository " + lint.NO_PORT)]
                                    + [("schema", rel, "port.repository " + lint.NO_PORT) for rel in self.records()]))
        with tree() as t:
            self.enroll(t, repository="none", held=False, publish=False)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])


class Namespace(unittest.TestCase):
    """release.yaml's `namespace` and `opam_stem` (OSSV-162): their forms, and the theory each harness.yaml states."""

    def test_rocq_must_be_the_name_the_namespace_gives(self):
        rel = "projects/zlib/checksum_fuzzer/harness.yaml"
        with tree(render=False) as t:
            rename_namespace(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            edit(t, rel, lambda y: y.update(rocq="OssFuzzTheorems.zlib.checksum_fuzzer"))
            self.assertIn("%s: rocq must be OSSVerify.zlib.checksum_fuzzer" % rel, errors(t))
            self.assertTrue(any(f.where == rel and f.msg == "rocq must be OSSVerify.zlib.checksum_fuzzer"
                                for f in t.lint()))

    def test_the_namespace_and_stem_patterns(self):
        """A namespace is a capital letter, then letters and digits; an opam stem is lower-case words of letters and
        digits joined by single dashes."""
        with tree(render=False) as t:
            rename_namespace(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(errors(t), [])
            saved = t.read("release.yaml")
            for key, value in (("namespace", "ossverify"), ("namespace", "OSS.Verify"), ("namespace", "OSS_Verify"),
                               ("opam_stem", "Oss"), ("opam_stem", "a--b"), ("opam_stem", "oss-verify-")):
                with self.subTest(key=key, value=value):
                    edit(t, "release.yaml", lambda r: r.update({key: value}))
                    self.assertTrue(any(e.startswith("release.yaml: release.%s: %r does not match" % (key, value))
                                        for e in errors(t)), errors(t))
                    t.write("release.yaml", saved)


class WitnessRefutes(unittest.TestCase):
    """A witness is accepted only against a statement it can refute: one run refutes a halts or an agreement
    statement, never a bound or a decidability statement; and a run that refuses a memory request refutes only a
    statement that lets the environment refuse any request (may-fail)."""

    HARNESS = "projects/zlib/checksum_fuzzer/harness.yaml"
    REFUSED_ABORT = {"build": "plain", "input_hex": "01000000000000", "refused": {"call": "mmap", "position": 3,
                                                                                 "bytes": 4096},
                     "outcome": "abort", "after": "uncaught-bad-alloc", "runner": "qemu-riscv64 10.0.11"}

    def witness_findings(self, t, name, witness, **fields):
        """Give statement `name` of the fixture's checksum_fuzzer this witness (and these fields), render T (a
        tree(render=False), so this render is its first) and return the lint findings against that statement."""
        y = t.yaml(self.HARNESS)
        st = y["statements"][name]
        st.update(fields, status="witnessed-false", witness=witness)
        st.pop("binds_checks", None)
        t.put_yaml(self.HARNESS, y)
        t.generate()
        return [f.msg for f in t.lint() if "statements.%s" % name in str(f)]

    def test_a_refusal_is_refused_against_a_budget_statement(self):
        with tree(render=False) as t:
            found = self.witness_findings(t, "plain_halts", self.REFUSED_ABORT)
        self.assertTrue(any("refuses a memory request, which a statement read budget" in m for m in found), found)

    def test_a_refusal_is_refused_against_an_alloc_forced_only_statement(self):
        with tree(render=False) as t:
            found = self.witness_findings(t, "asan_agrees", self.REFUSED_ABORT, reading="alloc-forced-only")
        self.assertTrue(any("refuses a memory request, which a statement read alloc-forced-only" in m for m in found),
                        found)

    def test_no_witness_refutes_a_bound_or_a_decidability_statement(self):
        nothing_refused = {k: v for k, v in self.REFUSED_ABORT.items() if k not in ("refused", "after")}
        for name, kind in (("asan_disagrees_at_most", "bound"), ("asan_agreement_decidable", "decidability")):
            for witness in (self.REFUSED_ABORT, nothing_refused):
                with tree(render=False) as t:
                    found = self.witness_findings(t, name, witness)
                self.assertTrue(any("a witness is one run, which refutes no %s statement" % kind in m for m in found),
                                (name, witness, found))

    def test_the_witnesses_a_statement_can_refute_stay_accepted(self):
        """A refusal and an abort against a may-fail agreement statement; and, with nothing refused, a trap against an
        alloc-forced-only agreement statement and an exit against a budget halts statement that leaves its status
        out."""
        trap = {"build": "asan", "input_hex": "01000000000000", "outcome": "trap", "runner": "qemu-riscv64 10.0.11"}
        exit78 = {"build": "plain", "input_hex": "01000000000000", "outcome": "exit", "exit": 78,
                  "runner": "qemu-riscv64 10.0.11"}
        for name, witness, fields in (("asan_agrees", self.REFUSED_ABORT, {}),
                                      ("asan_agrees", trap, {"reading": "alloc-forced-only"}),
                                      ("plain_halts", exit78, {})):
            with tree(render=False) as t:
                self.assertEqual(self.witness_findings(t, name, witness, **fields), [], (name, witness))

    def test_every_published_witness_shape_stays_accepted(self):
        """The shapes of the witnesses this repository publishes (libarchive_xar_fuzzer: three may-fail agreement
        statements read with abort as SIGABRT, and the plain and UBSan may-fail halts statements, each a refused mmap
        then an abort of the build it names) are accepted, all five at once."""
        run = {"input_hex": "00000000000078617221001c00010000000000000000000000000000000000000000",
               "refused": {"call": "mmap", "position": 6, "bytes": 16384}, "outcome": "abort",
               "after": "uncaught-bad-alloc", "runner": "qemu-riscv64 10.0.11"}
        with tree() as t:
            y = t.yaml(self.HARNESS)
            for name, build, fields in (("asan_agrees", "plain", {"abort": "signal"}),
                                        ("ubsan_agrees", "plain", {"abort": "signal"}),
                                        ("asan_ubsan_agrees", "plain", {"abort": "signal"}),
                                        ("plain_halts_may_fail", "plain", {}),
                                        ("ubsan_halts_may_fail", "ubsan", {})):
                y["statements"][name].update(fields, status="witnessed-false", witness=dict(run, build=build))
            t.put_yaml(self.HARNESS, y)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])


class FactsPool(unittest.TestCase):
    def test_a_pool_loads_the_tree_a_serial_load_does_errors_in_the_same_order(self):
        with tree() as t:
            t.write("projects/zlib/checksum_fuzzer/harness.yaml", "statements: {a: 1}\nstatements: {}\n", "a")
            t.write("projects/zlib/project.yaml", "status: [unclosed\n", "a")
            os.makedirs(t.path("projects/nofacts"))
            serial = facts.load(t.root, jobs=1)
            with mock.patch.object(facts, "POOL_MIN_FILES", 0):
                pooled = facts.load(t.root, jobs=4)
            self.assertEqual(len(serial.errors), 2)
            self.assertEqual(pooled.errors, serial.errors)
            self.assertEqual(sorted(pooled.projects), sorted(serial.projects))

    def test_a_facts_file_out_of_the_tree_is_refused_and_none_of_it_is_shown(self):
        """facts.load reads each facts file as lint reads a file of the tree (facts.read_tree_file): a project.yaml and
        a release.yaml that are symbolic links to files outside the tree, and the harness.yaml of a fuzz target folder
        that is one, are each refused with a loader error that says why, in a serial load and a pooled one alike, and
        no error shows a line of the files they lead to.  read_release_names refuses that release.yaml too."""
        harness = "projects/json/fuzzer-parse_bjdata"
        with tree(render=False) as t, tempfile.TemporaryDirectory() as outside:
            for rel in ("projects/zlib/project.yaml", "release.yaml"):
                target = os.path.join(outside, os.path.basename(rel))
                with open(target, "w") as f:
                    f.write(yamlio.dump(dict(t.yaml(rel), **{OUTSIDE_LINE: OUTSIDE_LINE})))
                os.remove(t.path(rel))
                os.symlink(target, t.path(rel))
            shutil.move(t.path(harness), os.path.join(outside, "harness"))
            with open(os.path.join(outside, "harness", "harness.yaml"), "a") as f:
                f.write("%s: %s\n" % (OUTSIDE_LINE, OUTSIDE_LINE))
            os.symlink(os.path.join(outside, "harness"), t.path(harness))
            serial = facts.load(t.root, jobs=1)
            with mock.patch.object(facts, "POOL_MIN_FILES", 0):
                pooled = facts.load(t.root, jobs=4)
            try:
                refused = "no refusal: %r" % (facts.read_release_names(t.root),)
            except facts.BoundedFileError as e:
                refused = str(e)
        for want in ("projects/zlib/project.yaml: a symbolic link", "release.yaml: a symbolic link",
                     harness + "/harness.yaml: a symbolic link on its path"):
            self.assertIn(want, serial.errors)
        self.assertEqual(pooled.errors, serial.errors)
        self.assertEqual([e for e in serial.errors if OUTSIDE_LINE in e], [])
        self.assertEqual(refused, "release.yaml: a symbolic link")

    def test_a_facts_file_with_other_line_breaks_loads_to_the_same_data(self):
        """facts.load and read_release_names load a project.yaml and a release.yaml written with \\r\\n (or lone \\r)
        line breaks to the data of the same files written with \\n, with no error.  This does not tell the translation
        (facts.text_mode) apart: PyYAML reads those breaks as \\n too, so a loader that decoded the bytes alone would
        pass it as well.  The reader that needs the translation is lint._facts_text, whose text model-field splits on
        \\n to find a line `semantics:` and a line `images:`
        (ModelField.test_a_project_and_a_harness_with_other_line_breaks)."""
        with tree() as t:
            want = facts.load(t.root)
            names_want = facts.read_release_names(t.root)
        self.assertEqual(want.errors, [])
        for nl in (b"\r\n", b"\r"):
            with self.subTest(newline=nl), tree() as t:
                for rel in ("projects/zlib/project.yaml", "release.yaml"):
                    with open(t.path(rel), "rb") as f:
                        data = f.read()
                    with open(t.path(rel), "wb") as f:
                        f.write(data.replace(b"\n", nl))
                got = facts.load(t.root)
                self.assertEqual(got.errors, [])
                self.assertEqual(got.projects["zlib"].data, want.projects["zlib"].data)
                self.assertEqual(got.release, want.release)
                self.assertEqual(facts.read_release_names(t.root), names_want)


class PerFileScope(unittest.TestCase):
    """--changed-only BASE: the per-file text rules read only the files that differ from commit BASE, or every file
    when a file that every file's verdict reads differs from it; the rules over the whole tree run as they always do."""
    MAIL = "mail someone" + "@" + "example.com"
    HOST = "see /" + "data/someone/x"
    PER_FILE_RULES = ("private-data", "links", "proofs", "licence", "contract-literals", "read-from")

    def commit(self, t):
        """Make t a git checkout of one commit, HEAD: the base that --changed-only compares with."""
        git = ["git", "-C", t.root, "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false"]
        subprocess.run(git[:3] + ["init", "-q"], check=True)
        subprocess.run(git + ["add", "-A"], check=True)
        subprocess.run(git + ["commit", "-q", "-m", "base"], check=True)

    def changed_only(self, t, **kw):
        """t.lint(changed_only="HEAD", ...) as strings, and what it wrote on stderr."""
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            found = [str(f) for f in t.lint(changed_only="HEAD", **kw)]
        return found, err.getvalue()

    def test_a_pool_reports_what_one_process_reports_in_the_same_order(self):
        with tree() as t:
            t.write("notes/zlib.md", self.MAIL + "\n", "a")
            t.write("docs/x.md", self.HOST + "\n")
            t.write("proofs/zlib/checksum_fuzzer/lib/Table.v", "(* " + self.MAIL + " *)\nDefinition t := 0.\n")
            serial = [str(f) for f in t.lint(jobs=1)]
            pooled = [str(f) for f in t.lint(jobs=4)]
            self.assertEqual(len([f for f in serial if f.startswith("private-data")]), 3)
            self.assertEqual(pooled, serial)

    def test_findings_in_many_files_keep_their_order_across_the_pool(self):
        with tree() as t:
            t.write("notes/zlib.md", "mail someone" + "@" + "example.com; see https://example.org/x\n", "a")
            t.write("proofs/zlib/checksum_fuzzer/lib/Cheat.v", "Axiom cheat : False.\n")
            # findings in many files, so that they span many of the pool's workers
            for i in range(48):
                t.write("docs/mail-%02d.md" % i, "mail person%d" % i + "@" + "example.com\n")
            one = [str(f) for f in t.lint(jobs=1)]
            self.assertEqual(sorted({f.split()[0] for f in one}), ["links", "private-data", "proofs"])
            self.assertEqual(sum("docs/mail-" in f for f in one), 48)
            self.assertEqual([str(f) for f in t.lint(jobs=4)], one)

    def test_changed_only_scans_only_the_files_changed_since_base(self):
        with tree() as t:
            t.write("notes/zlib.md", self.MAIL + "\n", "a")   # in the base, unchanged since: a per-file finding
            t.write("docs/y.md", "nothing private\n")         # in the base, changed since
            self.commit(t)
            t.write("docs/x.md", self.HOST + "\n")            # added since the base
            t.write("docs/y.md", self.MAIL + "\n", "a")
            mail_line = t.read("notes/zlib.md").split("\n").index(self.MAIL) + 1
            private = lambda found: sorted(f.split()[1].rstrip(":") for f in found if f.startswith("private-data "))
            self.assertEqual(private(map(str, t.lint())),
                             ["docs/x.md:1", "docs/y.md:2", "notes/zlib.md:%d" % mail_line])
            only, err = self.changed_only(t)
            self.assertEqual(private(only), ["docs/x.md:1", "docs/y.md:2"])
            self.assertEqual(err, "")

    def test_a_deleted_file_is_not_read_and_its_exception_is_checked(self):
        """A file the change deletes has no text left to read; an exception for it is now unused, as a full lint
        reports."""
        with tree() as t:
            t.write("docs/old.md", self.HOST + "\n")
            t.put_yaml("tools/oft/lint-exceptions.yaml", {
                "schema": "oss-fuzz-theorems/lint-exceptions/1",
                "exceptions": [{"path": "docs/old.md", "rule": "private-data", "key": "0" * 16, "count": 1,
                                "reason": "a test"}]})
            self.commit(t)
            os.remove(t.path("docs/old.md"))
            whole = [str(f) for f in t.lint()]
            self.assertEqual(whole, ["paths tools/oft/lint-exceptions.yaml: an exception for private-data docs/old.md "
                                     "that is not used 1 time(s)"])
            self.assertEqual(self.changed_only(t), (whole, ""))

    def test_an_exception_for_an_unchanged_file_is_not_reported_unused(self):
        with tree() as t:
            t.write("docs/x.md", self.HOST + "\n")
            t.put_yaml("tools/oft/lint-exceptions.yaml", {
                "schema": "oss-fuzz-theorems/lint-exceptions/1",
                "exceptions": [{"path": "docs/x.md", "rule": "private-data", "key": "0" * 16, "count": 1,
                                "reason": "a test"}]})
            self.commit(t)
            t.write("docs/y.md", "nothing private\n")
            self.assertEqual(self.changed_only(t), ([], ""))
            t.write("docs/x.md", "nothing private either\n")     # the entry's file changed: it is read, and the
            only, _ = self.changed_only(t)                         # entry is reported as a full lint reports it
            self.assertEqual([f for f in only if "not used" in f], [f for f in map(str, t.lint()) if "not used" in f])
            self.assertEqual(len(only), 1)

    def test_an_entry_in_either_layout_is_checked_when_its_file_changes(self):
        """An entry names its file in either layout (layout.canonical), and the changed paths name it in theirs: once
        the file an entry in the per-project form clears changes in an old-layout tree, the entry is read again, and an
        unused one is reported as a full lint reports it."""
        rel = "proofs/zlib/checksum_fuzzer/provenance/port/projects/zlib/Dockerfile"
        with tree() as t:
            port_built(t, "zlib")
            self.assertEqual(t.generate(), 0, t.last_output)
            t.write(rel, "# Copyright " + self.MAIL + "\n")
            key = next(f.key for f in t.lint() if f.rule == "private-data")
            t.put_yaml("tools/oft/lint-exceptions.yaml", {
                "schema": "oss-fuzz-theorems/lint-exceptions/1",
                "exceptions": [{"path": layout.moved(rel), "rule": "private-data", "key": key, "count": 1,
                                "reason": "a test"}]})
            self.assertEqual([str(f) for f in t.lint()], [])
            self.commit(t)
            t.write(rel, "# Copyright the authors\n")
            whole = [str(f) for f in t.lint()]
            self.assertEqual(whole, ["paths tools/oft/lint-exceptions.yaml: an exception for private-data %s that is "
                                     "not used 1 time(s)" % layout.moved(rel)])
            self.assertEqual(self.changed_only(t), (whole, ""))

    def test_changed_only_reads_every_file_when_the_exceptions_change(self):
        """An entry removed from lint-exceptions.yaml leaves its finding in a file that did not change, and an entry
        added for a path that does not exist is unused: --changed-only reports what a full lint reports, and says
        why it read every file."""
        with tree() as t:
            rel = "projects/zlib/checksum_fuzzer/source/checksum_fuzzer.c"
            t.write(rel, "/* built in /" + "home/someone/zlib */\n", "a")
            key = [f for f in t.lint() if f.rule == "private-data"][0].key
            entry = {"path": rel, "rule": "private-data", "key": key, "count": 1, "reason": "a test"}
            t.put_yaml("tools/oft/lint-exceptions.yaml",
                       {"schema": "oss-fuzz-theorems/lint-exceptions/1", "exceptions": [entry]})
            self.commit(t)
            self.assertEqual(self.changed_only(t), ([], ""))
            t.put_yaml("tools/oft/lint-exceptions.yaml", {
                "schema": "oss-fuzz-theorems/lint-exceptions/1",
                "exceptions": [dict(entry, path="docs/gone.md")]})
            whole = [str(f) for f in t.lint()]
            self.assertEqual([f.split()[0] for f in whole], ["private-data", "paths"])
            only, err = self.changed_only(t)
            self.assertEqual(only, whole)
            self.assertEqual(err, "oft lint --changed-only: tools/oft/lint-exceptions.yaml changed, and the verdict on "
                                  "a file that did not change can depend on it: the per-file rules read every file\n")

    def test_changed_only_reads_every_file_when_a_fact_changes(self):
        """A link the facts record may be linked from any file: once zlib's homepage changes, an unchanged page
        that links to the old one has an unknown link."""
        with tree() as t:
            t.write("docs/x.md", "see https://www.zlib.net/\n")
            self.commit(t)
            y = t.yaml("projects/zlib/project.yaml")
            y["homepage"] = "https://zlib.example.org/"
            t.put_yaml("projects/zlib/project.yaml", y)
            whole = [str(f) for f in t.lint()]
            self.assertIn("docs/x.md:1:", [f.split()[1] for f in whole if f.startswith("links ")])
            only, err = self.changed_only(t)
            self.assertEqual(only, whole)
            self.assertIn("projects/zlib/project.yaml changed", err)

    def held_internal_port(self, t):
        """The fixture with its finding, which holds zlib back, and zlib built from the port's internal copy: its
        project.yaml may name that copy."""
        add_findings(t)
        p = t.yaml("projects/zlib/project.yaml")
        p["build"]["oss_verify"] = {"repository": INTERNAL, "commit": "d" * 40, "path": "projects/zlib"}
        p["assets"]["port"] = {"release": "v2026.11.0", "file": "zlib-port.tar.zst", "bytes": 1000,
                               "sha256": "9" * 64}
        t.put_yaml("projects/zlib/project.yaml", p)

    def test_changed_only_reads_every_file_again_when_a_finding_changes(self):
        """Which project.yaml may name the port's internal copy follows from the findings: once zlib's finding is public,
        zlib is not held back, and --changed-only reads its unchanged project.yaml again and finds what a full lint
        finds."""
        rel = "findings/zlib/checksum_fuzzer/stand-in-abort/finding.yaml"
        with tree() as t:
            self.held_internal_port(t)
            self.commit(t)
            y = t.yaml(rel)
            y.update(state="public", upstream="https://bugs.example.org/1")
            t.put_yaml(rel, y)
            private = lambda found: sorted(f.split()[1].split(":")[0] for f in found if f.startswith("private-data "))
            whole = [str(f) for f in t.lint()]
            self.assertEqual(private(whole), ["projects/zlib/project.yaml"])
            only, err = self.changed_only(t)
            self.assertEqual(private(only), private(whole))
            self.assertIn(rel + " changed", err)

    def test_a_pool_lets_a_held_project_name_the_internal_port(self):
        with tree() as t:
            self.held_internal_port(t)
            serial = [str(f) for f in t.lint(jobs=1)]
            pooled = [str(f) for f in t.lint(jobs=4)]
            self.assertEqual([f for f in serial if f.startswith("private-data")], [])
            self.assertEqual(pooled, serial)

    def test_the_rules_over_the_whole_tree_still_run(self):
        """A stray path, a schema error and a contributor's change outside its paths, none of them in a file the
        change touches, are found as a full lint finds them."""
        with tree() as t:
            t.write("stray.txt", "x\n")
            t.write("projects/abseil-py/project.yaml", "colour: {shade: blue}\n", "a")
            t.write("notes/zlib.md", self.MAIL + "\n", "a")
            self.commit(t)
            t.write("docs/x.md", "nothing private\n")
            kw = dict(changed=["tools/oft/lint.py", "docs/x.md"], pr_kind="contributor")
            whole = [str(f) for f in t.lint(**kw)]
            only, err = self.changed_only(t, **kw)
            self.assertLessEqual({"paths", "private-data", "schema"}, {f.split()[0] for f in whole}, whole)
            self.assertEqual(only, [f for f in whole if f.split()[0] not in self.PER_FILE_RULES])
            self.assertTrue(any("stray.txt" in f for f in only), only)
            self.assertEqual(err, "")

    def test_changed_only_needs_a_base_git_can_read(self):
        from oft import __main__ as cli
        with tree() as t:
            err = io.StringIO()
            with contextlib.redirect_stderr(err), self.assertRaises(SystemExit) as e:
                cli.main(["--root", t.root, "lint", "--changed-only"])
            self.assertEqual(e.exception.code, 2)
            self.assertIn("argument --changed-only: expected one argument", err.getvalue())
            t.write("notes/zlib.md", self.MAIL + "\n", "a")
            self.commit(t)
            git = ["git", "-C", t.root, "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false"]
            subprocess.run(git + ["commit", "-q", "--allow-empty", "-m", "change"], check=True)
            # a commit the checkout does not have, a word that names a directory of the tree (git would read it as
            # a path and compare the index with the work tree: an empty change), a tree rather than a commit, and
            # an option: each an error, never an empty change
            for bad in ("no-such-commit", "notes", "HEAD^{tree}", "--output=x"):
                with self.subTest(base=bad):
                    self.assertRaisesRegex(lint.ChangedOnlyError, "names no commit", t.lint, changed_only=bad)
            self.assertFalse(os.path.exists(t.path("x")))
            with contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(cli.main(["--root", t.root, "lint", "--changed-only", "notes"]), 1)
            self.assertEqual(out.getvalue(), "FAIL oft lint --changed-only: 'notes' names no commit of %s\n" % t.root)
            # a revision that names a commit, by any spelling, works
            sha = subprocess.run(git[:3] + ["rev-parse", "HEAD~1"], capture_output=True, text=True).stdout.strip()
            for good in ("HEAD", "HEAD~1", sha):
                with self.subTest(base=good), contextlib.redirect_stderr(io.StringIO()) as err:
                    self.assertEqual([str(f) for f in t.lint(changed_only=good)], [])
                    self.assertEqual(err.getvalue(), "")

    def test_changed_only_refuses_a_root_below_the_checkout_top(self):
        """git names the changed paths from the checkout's top, walk names them from root: below the top no tracked
        change would match, so lint stops rather than read nothing."""
        from oft import __main__ as cli
        with tree() as t:
            parent = os.path.dirname(t.root)
            git = ["git", "-C", parent, "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false"]
            subprocess.run(git[:3] + ["init", "-q"], check=True)
            subprocess.run(git + ["add", "-A"], check=True)
            subprocess.run(git + ["commit", "-q", "-m", "base"], check=True)
            t.write("notes/zlib.md", self.MAIL + "\n", "a")
            self.assertIn("private-data", [f.rule for f in t.lint()])
            self.assertRaisesRegex(lint.ChangedOnlyError, "is not the top of a git checkout", t.lint,
                                   changed_only="HEAD")
            with contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(cli.main(["--root", t.root, "lint", "--changed-only", "HEAD"]), 1)
            self.assertIn("FAIL oft lint --changed-only: %s is not the top of a git checkout" % t.root, out.getvalue())
        with tree() as t:   # no checkout at all
            self.assertRaisesRegex(lint.ChangedOnlyError, "is not the top of a git checkout", t.lint,
                                   changed_only="HEAD")

    def test_changed_only_reads_every_file_when_the_running_tools_change(self):
        """A local ./oft lint runs the tree's own tools: a change to them (a stricter rule, a new phrase) can change
        the verdict on a file that did not change, so every file is read.  CI runs the base's tools, outside the tree,
        and a change under tools/ is then just a changed file."""
        with tree() as t:
            t.write("notes/zlib.md", self.MAIL + "\n", "a")   # in the base, unchanged since: a per-file finding
            self.commit(t)
            t.write("tools/oft/rules_extra.py", "RULE = 1\n")
            private = lambda found: [f for f in found if f.startswith("private-data notes/zlib.md:")]
            only, err = self.changed_only(t)                    # the running tools are outside the tree
            self.assertEqual((private(only), err), ([], ""))
            self.assertIsNone(lint.running_tools(t.root))
            with mock.patch.object(lint, "HERE", t.path("tools", "oft")):
                self.assertEqual(lint.running_tools(t.root), "tools/oft")
                only, err = self.changed_only(t)
                self.assertEqual(private(only), private(map(str, t.lint())))
                self.assertEqual(len(private(only)), 1)
                self.assertIn("tools/oft/rules_extra.py changed", err)
            with mock.patch.object(lint, "HERE", t.root):         # tools at the top: any change is a change to them
                self.assertEqual(lint.running_tools(t.root), ".")
                only, err = self.changed_only(t)
                self.assertEqual(len(private(only)), 1)

    def test_changed_only_reads_every_file_when_gitattributes_changes(self):
        """A .gitattributes (at the top or in a directory) changes the bytes git checks out for a file whose blob did
        not change (line ends, encoding), so a change to one reads every file."""
        for rel in (".gitattributes", "docs/.gitattributes"):
            with self.subTest(rel=rel), tree() as t:
                t.write("notes/zlib.md", self.MAIL + "\n", "a")
                self.commit(t)
                t.write(rel, "*.md text\n")
                only, err = self.changed_only(t)
                self.assertTrue(any(f.startswith("private-data notes/zlib.md:") for f in only), only)
                self.assertIn(rel + " changed", err)

    def test_changed_only_reads_every_contract_when_a_symbol_fact_changes(self):
        """A contract file's verdict reads its fuzz target's symbol facts (contract-literals): a change to one that
        drops a name the contract uses makes the unchanged contract a finding."""
        with tree() as t:
            put_contract_fact(t)
            t.write(CONTRACT, CONTRACT_HEAD + "Definition A : Z := Symbols.Plain.s_pcap_source_next.\n")
            t.generate()
            self.commit(t)
            put_contract_fact(t, [r for r in CONTRACT_FACT if r[0] != "pcap_source_next"])
            only, err = self.changed_only(t)
            self.assertIn("contract-literals %s:3: plain has no symbol s_pcap_source_next" % CONTRACT, only)
            self.assertIn(layout.symbol_fact("zlib", "checksum_fuzzer", "plain") + " changed", err)

    def test_changed_only_reads_changelog_md_alone_when_it_alone_changes(self):
        """CHANGELOG.md is a fact no other file's verdict reads (the inventory below says why): a change to it alone
        has the per-file rules read it and no other file, and a finding in it is still found."""
        with tree() as t:
            t.write("notes/zlib.md", self.MAIL + "\n", "a")   # unchanged since the base: a per-file finding
            t.write("CHANGELOG.md", "# Changelog\n")
            self.commit(t)
            t.write("CHANGELOG.md", "# Changelog\n\nA line.\n")
            self.assertEqual(self.changed_only(t), ([], ""))
            t.write("CHANGELOG.md", "# Changelog\n\n%s\n" % self.HOST)
            only, err = self.changed_only(t)
            self.assertEqual([(f.split()[0], f.split()[1].rstrip(":")) for f in only],
                             [("private-data", "CHANGELOG.md:3")], only)
            self.assertEqual(err, "")

    # The byte checks of paths under --changed-only (Dispatch issue OSSV-1032, decision D-A): they read the files the
    # per-file rules read, and a verdict that reads another path is judged whenever that path is read: that of a path
    # under a proof directory's classifier/, which reads the directory's proof.yaml (whether it pins the path as its
    # program, and with what SHA-256), a deleted one too.
    NUL_FOUND = "paths docs/nul.md: " + lint.NUL_BYTE
    ELF = b"\x7fELF\x02\x01\x01\0\0 a classifier"
    PROGRAM = "proofs/zlib/checksum_fuzzer/plain_halts/classifier/c"
    ELF_FOUND = "paths %s: an ELF file: binaries are release assets, not files in git" % PROGRAM

    def classifier_proof(self, t):
        """zlib/checksum_fuzzer/plain_halts proved with the classifier program PROGRAM, whose bytes are ELF and whose
        SHA-256 its proof.yaml pins, rendered (put_classifier_proof): the proof.yaml's path."""
        return put_classifier_proof(t, self.ELF, hashlib.sha256(self.ELF).hexdigest())

    def test_changed_only_reads_the_bytes_of_a_changed_file(self):
        """A NUL byte in a file the change touches is a finding."""
        with tree() as t:
            t.write("docs/nul.md", "no NUL byte yet\n")
            self.commit(t)
            t.write("docs/nul.md", "a NUL byte \0 here\n")
            self.assertEqual(self.changed_only(t), ([self.NUL_FOUND], ""))

    def test_changed_only_leaves_the_bytes_of_an_unchanged_file(self):
        """A NUL byte in a file the change leaves as it is is not read under --changed-only, and a lint of the whole
        tree finds it."""
        with tree() as t:
            t.write("docs/nul.md", "a NUL byte \0 here\n")
            self.commit(t)
            t.write("docs/x.md", "nothing private\n")
            self.assertEqual(self.changed_only(t), ([], ""))
            self.assertEqual([str(f) for f in t.lint()], [self.NUL_FOUND])

    def unchanged_derived(self, rel, text, target=None):
        """(the findings under --changed-only, what it wrote on stderr, the findings of a lint of the whole tree) of a
        tree whose file rel, of text, did not change since the base; with target, rel is instead a symbolic link to
        target, a file of text beside it, and neither changed."""
        with tree() as t:
            if target is None:
                t.write(rel, text)
            else:
                t.write(os.path.join(os.path.dirname(rel), target), text)
                os.symlink(target, t.path(rel))
            self.commit(t)
            t.write("docs/x.md", "nothing private\n")
            only, err = self.changed_only(t)
            return only, err, [str(f) for f in t.lint()]

    def test_changed_only_judges_an_unchanged_vo_file_by_its_name(self):
        """The derived-file check reads a name alone, so every path keeps it under --changed-only (decision D-A,
        condition 1): an unchanged .vo file where none may be is a finding, as in a lint of the whole tree, which alone
        reads its bytes (a NUL byte here)."""
        rel = "tools/enroll/ci/C_x.vo"
        only, err, whole = self.unchanged_derived(rel, "derived \0 bytes\n")
        self.assertEqual(whole, ["paths %s: %s" % (rel, lint.DERIVED_FILE), "paths %s: %s" % (rel, lint.NUL_BYTE)])
        self.assertEqual((only, err), (whole[:1], ""))

    def test_changed_only_judges_an_unchanged_file_in_a_pycache_folder_by_its_name(self):
        """As a .vo file: an unchanged file in a __pycache__ folder is a derived file, under --changed-only as in a lint
        of the whole tree."""
        rel = "tools/enroll/ci/__pycache__/entry.cpython-312.pyc"
        only, err, whole = self.unchanged_derived(rel, "derived bytes\n")
        self.assertEqual(whole, ["paths %s: %s" % (rel, lint.DERIVED_FILE)])
        self.assertEqual((only, err), (whole, ""))

    def test_changed_only_leaves_an_unchanged_link_named_as_a_vo_file(self):
        """The derived-file check of a path whose bytes --changed-only leaves unread judges a regular file alone, as
        the check of a read path does: an unchanged symbolic link named as a .vo file to a regular
        file is no finding there, and a lint of the whole tree refuses it as a symbolic link, and as nothing else."""
        rel = "tools/enroll/ci/L.vo"
        only, err, whole = self.unchanged_derived(rel, "VALUE = 1\n", target="entry.py")
        self.assertEqual(whole, ["paths %s: a symbolic link" % rel])
        self.assertEqual((only, err), ([], ""))

    def test_changed_only_judges_an_unchanged_classifier_program_whose_pin_changes(self):
        """A change of the classifier.sha256 of a proof.yaml alone, which has no rule read every file, makes its
        program, which did not change, a finding."""
        with tree() as t:
            proof = self.classifier_proof(t)
            self.commit(t)
            edit(t, proof, lambda y: y["classifier"].update(sha256="0" * 64))
            self.assertEqual(self.changed_only(t), (["paths %s: a classifier program whose SHA-256 is not the "
                                                     "classifier.sha256 of %s" % (self.PROGRAM, proof)], ""))

    def unpinned(self, change):
        """(the paths findings under --changed-only, what it wrote on stderr, the paths findings of a lint of the whole
        tree) after change(t, proof), on classifier_proof's tree t and its proof.yaml proof, which leaves PROGRAM as it
        is and pins it no more."""
        with tree() as t:
            proof = self.classifier_proof(t)
            self.commit(t)
            change(t, proof)
            only, err = self.changed_only(t)
            with contextlib.redirect_stderr(io.StringIO()):   # the whole run's count of bare proof files
                whole = [str(f) for f in t.lint()]
        return [f for f in only if f.startswith("paths ")], err, [f for f in whole if f.startswith("paths ")]

    def test_changed_only_judges_an_unchanged_program_that_classifier_elf_no_longer_names(self):
        """The change points classifier.elf at a new program and leaves the old one as it is: the old one is an ELF
        file that no proof pins, as a lint of the whole tree finds."""
        def change(t, proof):
            t.write(os.path.dirname(self.PROGRAM) + "/d", self.ELF, "wb")
            edit(t, proof, lambda y: y["classifier"].update(elf="classifier/d"))
        self.assertEqual(self.unpinned(change), ([self.ELF_FOUND], "", [self.ELF_FOUND]))

    def test_changed_only_judges_an_unchanged_program_whose_classifier_block_is_dropped(self):
        """The change drops the classifier block of the proof.yaml and leaves its program as it is: the program is an
        ELF file that no proof pins, as a lint of the whole tree finds."""
        self.assertEqual(self.unpinned(lambda t, proof: edit(t, proof, lambda y: y.pop("classifier"))),
                         ([self.ELF_FOUND], "", [self.ELF_FOUND]))

    def test_changed_only_judges_an_unchanged_program_whose_proof_yaml_is_deleted(self):
        """The change deletes the proof.yaml and leaves its program as it is: the deleted file is no file of the tree,
        and the program is an ELF file that no proof pins, as a lint of the whole tree finds."""
        self.assertEqual(self.unpinned(lambda t, proof: os.remove(t.path(proof))),
                         ([self.ELF_FOUND], "", [self.ELF_FOUND]))

    def test_changed_only_reads_every_file_s_bytes_when_a_file_every_verdict_reads_changes(self):
        """A change to a .gitattributes, to a project.yaml or to lint-exceptions.yaml has the per-file rules read every
        file (read_by_every_verdict), and so the byte checks of paths: an unchanged file's NUL byte is a finding."""
        homepage = lambda y: y.update(homepage="https://zlib.example.org/")
        for rel, change in (
                (".gitattributes", lambda t: t.write(".gitattributes", "*.c text\n")),
                ("projects/zlib/project.yaml", lambda t: edit(t, "projects/zlib/project.yaml", homepage)),
                (lint.EXCEPTIONS, lambda t: t.put_yaml(lint.EXCEPTIONS, {
                    "schema": "oss-fuzz-theorems/lint-exceptions/1", "exceptions": []}))):
            with self.subTest(changed=rel), tree() as t:
                t.write("docs/nul.md", "a NUL byte \0 here\n")
                self.commit(t)
                change(t)
                only, err = self.changed_only(t)
                self.assertIn(self.NUL_FOUND, only)
                self.assertIn("oft lint --changed-only: %s changed, and the verdict on a file that did not change can "
                              "depend on it: the per-file rules read every file" % rel, err.splitlines())

    def test_the_per_project_mode_reads_the_bytes_the_whole_run_reads(self):
        """On one change (a classifier program's pin and a new proof file with a NUL byte),
        the cross-project mode and each subject's per-project mode, from the input files `oft lint-inputs` writes, give
        together the whole run's findings under --changed-only; and an unchanged file's NUL byte is none of them."""
        new, old = "proofs/zlib/checksum_fuzzer/lib/New.v", "proofs/zlib/checksum_fuzzer/lib/Old.v"
        with tree() as t:
            proof = self.classifier_proof(t)
            t.write(old, "Definition old := 0.\n(* a NUL byte \0 here *)\n")
            t.write("docs/nul.md", "a NUL byte \0 here\n")
            self.commit(t)
            edit(t, proof, lambda y: y["classifier"].update(sha256="0" * 64))
            t.write(new, "Definition new := 0.\n(* a NUL byte \0 here *)\n")
            whole, _ = self.changed_only(t)
            modes = []
            with tempfile.TemporaryDirectory() as inputs, contextlib.redirect_stderr(io.StringIO()):
                lint.write_inputs(t.root, inputs, changed_only="HEAD", jobs=1)
                modes += [str(f) for f in t.lint(cross=True, changed_only="HEAD")]
                for p in lint.subjects(lint.walk(t.root)):
                    modes += [str(f) for f in t.lint(projects=[p], inputs=inputs)]
        self.assertEqual(sorted(modes), sorted(whole))
        self.assertEqual(sorted(f.split(":")[0] for f in whole if f.startswith("paths ")),
                         sorted("paths " + rel for rel in (new, self.PROGRAM)))

    # The fact files outside the margin (read_by_every_verdict), each with the reason no per-file verdict on another
    # file reads it: files facts.load parses, by paths.py's pattern, beyond the ones paths.py classes "facts", and
    # CHANGELOG.md, the one file paths.py classes "facts" that the margin leaves out.  A file a per-file rule reads
    # for another file's verdict must be inside the margin instead.
    # This is a reviewed inventory, not a detector: it is written by hand against the rules as they read today, so
    # it holds a new rule's author to naming the file it reads here.  It cannot see a new rule read one by itself.
    FACTS_OUTSIDE_THE_MARGIN = {
        "approvals.yaml": "which proofs a release publishes: no per-file rule reads it",
        "findings/{project}/unpatched.yaml": "the findings ledger: check_paths reads it over the whole tree, so a "
                                             "change to it is judged there, every run",
        "findings/{project}/{harness}/series": "the ledger's series: the same whole-tree rule",
        "proofs/{project}/{harness}/{statement}/proof.yaml": "a proof's own pins: rules.check reads them over the "
                                                             "whole tree",
        "counterexamples/{project}/{harness}/{statement}/expect.yaml": "a counterexample's own outcome: the same",
        "CHANGELOG.md": "the release notes: no rule reads them for a verdict on another file (fact_urls reads "
                        "projects, harnesses and findings; facts.load does not parse it; release_tree reads it only "
                        "as a file the cut keeps), so a change to it is judged in itself",
    }
    FACT_FILES = (["findings/{project}/{harness}/*/finding.yaml",
                   "proofs/{project}/{harness}/provenance/PROVENANCE.yaml",
                   "projects/{project}/{harness}/proofs/provenance/PROVENANCE.yaml"] + list(FACTS_OUTSIDE_THE_MARGIN))

    def test_the_margin_matches_the_reviewed_inventory_of_facts(self):
        """read_by_every_verdict is a margin over the files a per-file verdict reads.  Nothing derives it from the
        facts, so this test pins it to the inventory above: every file facts.load parses is inside the margin or
        carries its reason there.  It fails when the margin and the inventory disagree, not when a rule starts to read
        a new file; that stays the reviewer's question for any change to scan_file, fact_urls or apply_exceptions."""
        facts_classed = [p for cls, p in paths.TABLE if cls == "facts"]
        patterns = facts_classed + [p for p in self.FACT_FILES if p not in facts_classed]
        self.assertIn("projects/{project}/{harness}/harness.yaml", patterns)
        for pattern in patterns:
            rel = (pattern.replace("{project}", "zlib").replace("{harness}", "api-driver")
                   .replace("{statement}", "s1").replace("**", "x").replace("*", "x"))
            with self.subTest(pattern=pattern):
                inside = lint.read_by_every_verdict(rel)
                if pattern in self.FACTS_OUTSIDE_THE_MARGIN:
                    self.assertFalse(inside, "%s is inside the margin now: drop its row" % pattern)
                else:
                    self.assertTrue(inside, "%s is a fact a verdict could read and the margin misses: cover it in "
                                            "read_by_every_verdict, or give it a row with its reason" % pattern)

    def lint_step(self, into="refs/heads/main", routed="true", event="pull_request",
                  kind="maintainer", changed=(), planned="base", rc=(0, 0), main=None):
        """pr.yml's lint step, run as the workflow runs it for a change into the branch whose full ref is `into`, with
        the base step's `routed`, the plan job's answer `planned`, and a python that exits as `rc` says for the base's
        run and the change's own: (the step's exit status, its lint runs, each as [PYTHONPATH, ...the arguments]).
        main: the text of the base's tools/oft/__main__.py (default: this one's)."""
        jobs = pr_yml_jobs(self)
        step = next(s for s in jobs["lint"]["steps"] if s.get("name") == "lint, by the base's rules")
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "base", "tools", "oft"))
            shutil.copy(os.path.join(REPO, "tools", "oft", "__main__.py"), os.path.join(d, "base", "tools", "oft"))
            if main is not None:
                with open(os.path.join(d, "base", "tools", "oft", "__main__.py"), "w") as f:
                    f.write(main)
            os.makedirs(os.path.join(d, "head"))
            open(os.path.join(d, "head", "release.yaml"), "w").close()
            with open(os.path.join(d, "changed.txt"), "w") as f:
                f.write("".join(p + "\n" for p in changed))
            os.mkdir(os.path.join(d, "bin"))
            with open(os.path.join(d, "bin", "python"), "w") as f:
                f.write("#!/bin/sh\ncase \"$PYTHONPATH\" in base/tools) rc=%d ;; *) rc=%d ;; esac\n"
                        'printf "%%s\\n" "$PYTHONPATH" "$@" >> "%s"\nprintf "\\0" >> "%s"\nexit "$rc"\n'
                        % (rc[0], rc[1], os.path.join(d, "args"), os.path.join(d, "args")))
            os.chmod(os.path.join(d, "bin", "python"), 0o755)
            env = dict(os.environ, PATH=os.path.join(d, "bin") + os.pathsep + os.environ["PATH"], RUNNER_TEMP=d,
                       GITHUB_WORKSPACE=d, GITHUB_STEP_SUMMARY=os.path.join(d, "summary.md"), ROUTED=routed,
                       GITHUB_EVENT_NAME=event, BASE="b" * 40, INTO=into, KIND=kind, PLANNED_TOOLS=planned)
            done = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", step["run"]], cwd=d,
                                  env=env, capture_output=True, text=True)
            runs = []
            if os.path.exists(os.path.join(d, "args")):
                with open(os.path.join(d, "args")) as f:
                    runs = [r.split("\n")[:-1] for r in f.read().split("\0")[:-1]]
            return done.returncode, runs

    def test_pr_yml_lints_changed_files_only_for_a_routed_change(self):
        """A routed change, into main or into any other branch (a pull request stacked on another, or into a lane's
        branch), a pull request, a merge queue group or a push alike, lints its changed files only: each is judged on
        its own change, and an unchanged file keeps its verdict at the base.  The gate into main is unchanged: a branch
        reaches main only through a pull request into main, whose own lint reads every file that differs from main.
        A push the base step could not route (no base to compare with) has no base to take verdicts from: it lints
        every file."""
        for event in ("pull_request", "merge_group", "push"):
            with self.subTest(event=event):
                self.assertEqual(self.lint_step("refs/heads/main", event=event)[1][0][-2:],
                                 ["--changed-only", "b" * 40])
        for into in ("refs/heads/mcsl/s1", "refs/heads/main-old", "refs/heads/refs/heads/main", "main"):
            with self.subTest(into=into):
                self.assertEqual(self.lint_step(into, "true", "pull_request")[1][0][-2:],
                                 ["--changed-only", "b" * 40])
        for routed in ("false", ""):
            with self.subTest(routed=routed):
                self.assertNotIn("--changed-only", self.lint_step("refs/heads/main", routed, "push")[1][0])

    def test_pr_yml_hands_the_base_step_s_routing_to_every_step_that_reads_it(self):
        """ROUTED reaches each step that reads it from its own job's base step."""
        jobs = pr_yml_jobs(self)
        for job, step_key in (("plan", "plan"), ("plan", "reach"),
                              ("lint", "the findings ledger over the change's history, by the base's rules"),
                              ("lint", "lint, by the base's rules")):
            step = next(s for s in jobs[job]["steps"] if step_key in (s.get("id"), s.get("name")))
            with self.subTest(job=job, step=step_key):
                self.assertEqual(step["env"]["ROUTED"], "${{ steps.base.outputs.routed }}")
                self.assertIn("$ROUTED", step["run"])

    # the change the plan job answered `head` for: its facts are unreadable to the base's tools and readable to its
    # own, the one change the base's rules cannot give a verdict on
    JOIN = dict(kind="release", changed=["tools/oft/lint.py", "projects/zlib/project.yaml"], planned="head")

    def test_the_change_the_plan_job_named_is_judged_by_its_own_tools(self):
        """Both runs happen, in that order, and the change's own tools lint every file (no --changed-only)."""
        rc, runs = self.lint_step(**self.JOIN)
        self.assertEqual(rc, 0)
        self.assertEqual([r[0] for r in runs], ["base/tools", "head/tools"])
        self.assertEqual([r[1:5] for r in runs], [["-m", "oft", "--root", "head"]] * 2)
        self.assertNotIn("--changed-only", runs[1])
        self.assertIn("--pr-kind", runs[1])

    def test_the_base_s_status_is_reported_and_the_change_s_own_decides(self):
        """Each run's status on its own: the base's does not fail the step, and the change's own does."""
        self.assertEqual(self.lint_step(rc=(1, 0), **self.JOIN)[0], 0)
        self.assertEqual(self.lint_step(rc=(0, 1), **self.JOIN)[0], 1)
        self.assertEqual(self.lint_step(rc=(1, 1), **self.JOIN)[0], 1)
        rc, runs = self.lint_step(event="merge_group", **self.JOIN)
        self.assertEqual(([r[0] for r in runs], rc), (["base/tools", "head/tools"], 0))

    def test_every_other_change_is_judged_by_the_base_s_rules_alone(self):
        """One run, the base's, and its status is the step's, wherever the plan job did not answer `head`: a release
        change of the tools whose facts the base's tools read, and anything the plan job leaves alone."""
        for why, kw in (("the plan job answered base", dict(self.JOIN, planned="base")),
                        ("no answer at all", dict(self.JOIN, planned="")),
                        ("a maintainer's", dict(self.JOIN, kind="maintainer", planned="base")),
                        ("a contributor's", dict(self.JOIN, kind="contributor", planned="base"))):
            with self.subTest(why=why):
                rc, runs = self.lint_step(**kw)
                self.assertEqual(([r[0] for r in runs], rc), (["base/tools"], 0))
                self.assertEqual(self.lint_step(rc=(1, 0), **kw)[0], 1)

    def test_pr_yml_always_passes_the_base_checkout_as_the_pending_base(self):
        """The licence-pending entries a pull request may keep are the base commit's, which lint reads through git
        from the sparse checkout of the base (--pending-base), whatever the event; tools older than the flag get
        none.  The change's own tools, when the plan names them, read the tree's own entries, as the whole_tree_lint
        job's lint does: their run takes no --pending-base."""
        for event, into in (("pull_request", "refs/heads/main"), ("pull_request", "refs/heads/ossv/candidates"),
                            ("push", "refs/heads/main"), ("merge_group", "refs/heads/main")):
            with self.subTest(event=event, into=into):
                args = self.lint_step(into, event=event)[1][0]
                self.assertIn("--pending-base", args)
                self.assertEqual(os.path.basename(args[args.index("--pending-base") + 1]), "base")
        old = 'li.add_argument("--changed-only")\n'
        self.assertNotIn("--pending-base", self.lint_step("refs/heads/ossv/candidates", main=old)[1][0])
        rc, runs = self.lint_step(**self.JOIN)
        self.assertEqual(([r[0] for r in runs], rc), (["base/tools", "head/tools"], 0))
        self.assertIn("--pending-base", runs[0])
        self.assertNotIn("--pending-base", runs[1])

    def test_the_command_reads_changed_only(self):
        from oft import __main__ as cli
        with tree() as t:
            t.write("notes/zlib.md", self.MAIL + "\n", "a")   # unchanged since the base
            self.commit(t)
            with contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(cli.main(["--root", t.root, "lint"]), 1, out.getvalue())
            with contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(cli.main(["--root", t.root, "lint", "--changed-only", "HEAD"]), 0, out.getvalue())

    def test_jobs_takes_one_or_more(self):
        from oft import __main__ as cli
        with tree() as t:
            for jobs in ("0", "-1", "x"):
                with self.subTest(jobs=jobs):
                    err = io.StringIO()
                    with contextlib.redirect_stderr(err), self.assertRaises(SystemExit) as e:
                        cli.main(["--root", t.root, "lint", "--jobs", jobs])
                    self.assertEqual(e.exception.code, 2)
                    self.assertIn("argument --jobs: %r is not a number of processes (1 or more)" % jobs, err.getvalue())
            with contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(cli.main(["--root", t.root, "lint", "--jobs", "1"]), 0, out.getvalue())

class PrivateData(unittest.TestCase):
    def check(self, text, path="notes/zlib.md"):
        with tree() as t:
            t.write(path, text, "a")
            return [f for f in t.lint() if f.rule == "private-data"]

    def test_a_host_path(self):
        self.assertEqual(len(self.check("see /" + "data/someone/x\n")), 1)

    # (path, what is written there, the private-data messages expected): each kind of file the rule reads for host
    # paths, and each kind it reads for none
    LEGION_KINDS = (("notes/zlib.md", "see %s\n", ["a host path"]),
                    ("tools/oft/notes.py", "# see %s\n", ["a host path"]),
                    ("projects/zlib/checksum_fuzzer/proofs/lib/Other.v", "(* see %s *)\n", ["a host path"]),
                    ("projects/zlib/checksum_fuzzer/proofs/provenance/gen.py", "T = '%s'\n", ["a host path"]),
                    ("projects/zlib/checksum_fuzzer/source/fuzz.c", "/* see %s */\n", ["a host path"]),
                    ("docs/reference/x.md", "see %s\n", ["a host path"]),
                    ("changes/c/checks.tsv", "implement\t%s\n", []),
                    ("dev/stream/bin/x", "# see %s\n", []),
                    ("dev/evals/x.py", "# see %s\n", []))

    def test_a_legion_host_path_is_read_except_in_change_ledgers(self):
        """A Legion pod's path is read as every other host path is: a finding wherever the rule reads host paths, and
        none where it reads none (a change ledger, an internal path).  The /data/ path on the same file is the
        control: it shows the rule reads that file for host paths."""
        for path, line, expected in self.LEGION_KINDS:
            for shape in ("/" + "legion/scratch/tmp/run.log", "/" + "data/someone/x"):
                with self.subTest(path=path, shape=shape):
                    self.assertEqual(sorted({f.msg for f in self.check(line % shape, path)}), expected)

    def test_a_path_on_a_data_disk_of_our_machines(self):
        """/mnt/disks/ and /mnt/nvme/ name a machine's disk, in a module the release ships too."""
        for path in ("/" + "mnt/nvme/someone/compute-inventory.csv", "/" + "mnt/disks/someone/x"):
            with self.subTest(path=path):
                self.assertEqual([f.msg for f in self.check("see %s\n" % path, "tools/oft/notes.py")],
                                 ["a host path"])
        self.assertEqual(self.check("see /" + "mnt/cdrom/x\n"), [])

    def test_a_change_ledger_names_the_host_paths_of_its_inputs(self):
        """A change ledger records where its logs and inputs are on the machine that summed it, and the release
        removes changes/; a token there is still a finding."""
        path = "changes/c/checks.tsv"
        self.assertEqual(self.check("implement\t/" + "mnt/nvme/someone/run.log\n", path), [])
        self.assertEqual(self.check("implement\t/" + "home/someone/run.log\n", path), [])
        self.assertEqual([f.msg for f in self.check("ghp_" + "a" * 36 + "\n", path)], ["an access token"])

    def test_the_caller_says_when_a_change_ledger_keeps_host_paths(self):
        """scan_file gives scan_shapes host_paths=False for changes/, rather than scan_shapes deciding from where."""
        text = "see /" + "mnt/nvme/someone/run.log\n"
        self.assertEqual(lint.scan_shapes(text, "changes/c/checks.tsv", host_paths=False), [])
        self.assertEqual([f.msg for f in lint.scan_shapes(text, "changes/c/checks.tsv")], ["a host path"])

    def test_a_private_address(self):
        self.assertEqual(len(self.check("host " + ".".join(["10", "1", "2", "3"]) + "\n")), 1)

    def test_a_shared_address_space_address(self):
        address = ".".join(("100", "88", "1", "2"))
        self.assertEqual(len(self.check("host " + address + "\n")), 1)
        self.assertEqual(self.check("version 100.1.2\n"), [])

    def test_an_email_address(self):
        self.assertEqual(len(self.check("mail someone" + "@" + "example.com\n")), 1)

    def test_a_numeric_reference_too_long_for_any_code_point_is_read_as_text(self):
        """html.unescape reads a decimal reference with
        int(), which refuses more than 4,300 digits, so one such line stopped `oft lint`; and
        leading zeros count too.  urls.unescape, which the private-data and link rules read references
        with, leaves a reference too long for any code point as it is, reads one padded with zeros without them, and
        reads every other one as html.unescape does."""
        huge, padded = "&#" + "9" * 4400 + ";", "&#" + "0" * 5000 + "65;"
        for text in (huge + "\n", "[a](https://example.org/%s)\n" % huge, '<a href="%s">a</a>\n' % huge,
                     "&#38;#" + "9" * 4400 + ";\n", padded + "\n", "&#x" + "0" * 5000 + "41;\n",
                     "[a](https://example.org/%s)\n" % padded):
            with self.subTest(text=text[:20]):
                self.assertEqual(self.check(text), [])
        self.assertEqual(urls.unescape(huge), huge)
        self.assertEqual(urls.unescape(padded), "A")
        same = "&amp; &#65; &#x42; &ampx &#128; &#0; &#x110000; &notit; &#0000000000067; &#65 &#x42"
        self.assertEqual(urls.unescape(same), html.unescape(same))

    def test_an_address_shape_inside_a_proof_string_is_payload(self):
        at = "x" + "@" + "y.zz"
        lib = "proofs/zlib/checksum_fuzzer/lib/Table.v"
        self.assertEqual(self.check('Definition t : PrimString.string := "#$%s#$".\n' % at, lib), [])
        self.assertEqual(len(self.check("(* mail %s *)\nDefinition t := 0.\n" % at, lib)), 1)
        self.assertEqual(len(self.check('Definition t := "/' + 'data/someone/x".\n', lib)), 1)

    # A proof library's symbol table as symgen.py writes it (lint.SYMTAB_KEY), and the names in it, each written in
    # parts: every rule reads this file.  KEY is the one key of curl_fuzzer_proto_file's tables with a private host's
    # shape, a function-local static of musl's mbrlen; HOST is a machine's name.
    SYMTAB = "proofs/zlib/checksum_fuzzer/lib/SymPlain.v"
    KEY = "mbrlen" + ".internal"
    HOST = "db" + ".internal"

    def symtab(self, *trees):
        """The text of a symbol-table file holding each tree as symgen.py writes one: on a line of its own, after its
        Definition."""
        return "".join("Definition sym_tab_%d : stree Z :=\n  %s.\n" % (i, t) for i, t in enumerate(trees))

    def test_a_symbol_tables_key_is_not_a_host_name(self):
        """(a) The key after an empty left subtree, as lib/SymPlain.v holds it, and after the `)` that closes a left
        subtree, once and twice, as lib/SymUbsan.v holds it, each followed by its address and its right subtree."""
        text = self.symtab(
            '(SNode (SNode SLeaf "%s" 0x3e6d48 SLeaf) "mbrtowc" 0x3755d4 SLeaf)' % self.KEY,
            '(SNode (SNode SLeaf "mbrlen" 0x3a5188 SLeaf) "%s" 0x416b28 (SNode SLeaf "mbrtowc" 0x3a51a8 SLeaf))'
            % self.KEY,
            '(SNode (SNode SLeaf "max6out" 0x1 (SNode SLeaf "mbrlen" 0x2 SLeaf)) "%s" 0x3 SLeaf)' % self.KEY)
        self.assertEqual([str(f) for f in self.check(text, self.SYMTAB)], [])

    def test_a_host_name_with_no_address_is_refused(self):
        """(b) A host name as a string of a proof, and as a key of a table whose value is not an address, also when a
        later key's address stands on the line."""
        for text in ('Definition h : PrimString.string := "%s".\n' % self.HOST,
                     self.symtab('(SNode SLeaf "%s" [] SLeaf)' % self.HOST),
                     self.symtab('(SNode SLeaf "%s" [] (SNode SLeaf "a" 0x1 SLeaf))' % self.HOST)):
            with self.subTest(text=text):
                self.assertEqual([f.msg for f in self.check(text, self.SYMTAB)], ["a private host name"])

    def test_a_host_name_in_a_comment_of_a_proof_is_refused(self):
        """(c) Also when the comment holds it as a symbol table's key, and also on a table's line, since the generator
        writes no comment."""
        for text in ("(* built on %s *)\nDefinition x := 0.\n" % self.HOST,
                     '(* (SNode SLeaf "%s" 0x10 SLeaf) *)\nDefinition x := 0.\n' % self.HOST,
                     self.symtab('(SNode (* (SNode SLeaf "%s" 0x10 SLeaf) *) SLeaf "a" 0x1 SLeaf)' % self.HOST)):
            with self.subTest(text=text):
                self.assertEqual([f.msg for f in self.check(text, self.SYMTAB)], ["a private host name"])

    def test_a_key_that_is_not_two_c_identifiers_is_refused(self):
        """(d) A name in the place of a key and with its address that is not two C identifiers joined by one dot: one
        with a `-` in it, one of three labels, and one whose first label starts with a digit."""
        for key in ("db-1" + ".internal", "a.b" + ".local", "1db" + ".internal"):
            with self.subTest(key=key):
                text = self.symtab('(SNode SLeaf "%s" 0x10 SLeaf)' % key)
                self.assertEqual([f.msg for f in self.check(text, self.SYMTAB)], ["a private host name"])

    def test_a_key_with_its_address_but_not_after_the_constructor_is_refused(self):
        """(e) The key and its address as a pair, and in a table's line after another word than the constructor's,
        also when a leaf stands earlier on the line."""
        for text in ('Definition x := ("%s", 0x3e6d48).\n' % self.KEY,
                     self.symtab('(SNode x "%s" 0x3e6d48 SLeaf)' % self.KEY),
                     self.symtab('(SNode (SNode SLeaf "a" 0x1 SLeaf) x "%s" 0x10 SLeaf)' % self.HOST)):
            with self.subTest(text=text):
                self.assertEqual([f.msg for f in self.check(text, self.SYMTAB)], ["a private host name"])

    def test_a_key_on_a_line_that_is_not_a_tables_is_refused(self):
        """(f) A host name with its address, after the constructor and with a right subtree, but on a line that does
        not start as a table's line does, and on one that does not end as a table's line does."""
        for text in ('Definition x := (SNode SLeaf "%s" 0x10 SLeaf).\n' % self.HOST,
                     self.symtab('(SNode SLeaf "%s" 0x10 SLeaf) ' % self.HOST)):
            with self.subTest(text=text):
                self.assertEqual([f.msg for f in self.check(text, self.SYMTAB)], ["a private host name"])

    def test_a_host_name_in_a_comment_over_several_lines_is_refused(self):
        """(c) for a comment that spans lines: a line inside it may have a table line's shape and hold no `(*`, and
        the name on it is still in a comment."""
        for text in ('(*\n  (SNode SLeaf "%s" 0x10 SLeaf).\n*)\nDefinition x := 0.\n' % self.HOST,
                     'Definition x := 0. (* from\n  (SNode SLeaf "%s" 0x10 SLeaf).\n*)\n' % self.HOST):
            with self.subTest(text=text):
                self.assertEqual([f.msg for f in self.check(text, self.SYMTAB)], ["a private host name"])

    def test_a_tables_line_outside_a_proofs_rocq_file_is_refused(self):
        """The exemption holds in a proof's Rocq file alone: the same table line in another file names a host."""
        text = self.symtab('(SNode SLeaf "%s" 0x10 SLeaf)' % self.HOST)
        for path in ("notes/zlib.md", "projects/zlib/checksum_fuzzer/proofs/lib/sym.txt"):
            with self.subTest(path=path):
                self.assertEqual([f.msg for f in self.check(text, path)], ["a private host name"])

    def test_an_encoded_host_name_on_a_tables_line_is_refused(self):
        """The key a table's line holds is the one read as two C identifiers: a host name that only the line's decoded
        reading (`%` or a character reference) shows is still refused there.  Each key is written in parts, as HOST is:
        this file's own lint reads a line with `%` or `&` decoded too."""
        for key in ("db%" + "2Einternal", "db&#" + "46;internal", "db.intern%" + "61l"):
            with self.subTest(key=key):
                text = self.symtab('(SNode SLeaf "%s" 0x10 SLeaf)' % key)
                self.assertEqual([f.msg for f in self.check(text, self.SYMTAB)], ["a private host name"])

    def test_a_key_on_a_line_that_does_not_start_as_a_tables_is_refused_beside_a_table(self):
        """(f) also in a file that holds a table's line, so that the start of the line is the condition that refuses:
        the key with its address after the constructor, on a line that ends as a table's line does."""
        text = (self.symtab('(SNode SLeaf "mbrlen" 0x1 SLeaf)')
                + 'Definition x := (SNode SLeaf "%s" 0x10 SLeaf).\n' % self.HOST)
        self.assertEqual([f.msg for f in self.check(text, self.SYMTAB)], ["a private host name"])

    def test_a_private_key(self):
        self.assertEqual(len(self.check("-----BEGIN RSA " + "PRIVATE KEY-----\n")), 1)

    def test_an_access_token(self):
        self.assertEqual(len(self.check("ghp" + "_" + "A" * 36 + "\n")), 1)

    def test_a_pinned_copy_is_verbatim_only_while_its_bytes_are_the_pinned_ones(self):
        path = "LICENSES/anthropic-proofs-NOTICE"
        text = "Contact someone" + "@" + "example.com; see https://example.org/x\n"
        pin = {path: hashlib.sha256(text.encode()).hexdigest()}
        with mock.patch.dict(lint.PINNED_VERBATIM, pin), tree() as t:
            t.write(path, text)
            self.assertEqual([str(f) for f in t.lint() if f.rule in ("private-data", "links")], [])
            t.write(path, text.replace("x\n", "y\n"))
            self.assertEqual(sorted(f.rule for f in t.lint() if f.rule in ("private-data", "links")),
                             ["links", "private-data"])

    def test_the_huffman_licence_text_is_verbatim_only_while_its_bytes_are_the_pinned_ones(self):
        """LICENSES/coq-community-huffman-LICENSE, the licence file of the third-party proof files (lint.THIRD_PARTY),
        is classed (paths.py) and pinned (lint.PINNED_VERBATIM) as the anthropic-proofs texts are: with the pinned bytes
        no rule finds anything in it, and with one byte changed it is a licence finding, and ordinary text, held to
        every other rule.  The pin is the SHA-256 of that file at coq-community/huffman's commit cc7d4cc4, which the
        tree holds only with the zlib lane's copies, so the test stands in a text of its own for those bytes."""
        path = "LICENSES/coq-community-huffman-LICENSE"
        self.assertEqual(lint.PINNED_VERBATIM[path], "3f5037854d29f6b9621925b165e18ea223d8f81de4ed29ca0da5860d55f14701")
        self.assertEqual([cls for cls, _, _ in paths.classify(path)], ["hand"])
        text = "Copyright (C) 2003-2018 someone" + "@" + "example.com; see https://example.org/x\n"
        with mock.patch.dict(lint.PINNED_VERBATIM, {path: hashlib.sha256(text.encode()).hexdigest()}), tree() as t:
            t.write(path, text)
            self.assertEqual([str(f) for f in t.lint()], [])
            t.write(path, text.replace("x\n", "y\n"))
            self.assertEqual(sorted(f.rule for f in t.lint()), ["licence", "links", "private-data"])

    def test_a_pinned_text_whose_bytes_are_not_its_pin_is_a_finding_that_names_it(self):
        """Every text of lint.PINNED_VERBATIM, main's anthropic-proofs texts included, is held to its pinned bytes:
        present with bytes other than its pin, it is a finding that names the file, also when the changed text holds
        nothing another rule finds; with its pinned bytes, no finding names it.  Each path in turn is pinned to the
        bytes of a stand-in text, Licence.HUFFMAN_TEXT."""
        text = Licence.HUFFMAN_TEXT
        changed = text.replace("GNU", "GNX", 1)
        for path in sorted(lint.PINNED_VERBATIM):
            with self.subTest(path=path), \
                    mock.patch.dict(lint.PINNED_VERBATIM, {path: hashlib.sha256(text.encode()).hexdigest()}), \
                    tree() as t:
                t.write(path, text)
                self.assertEqual([str(f) for f in t.lint() if path in f.where or path in f.msg], [])
                t.write(path, changed)
                self.assertTrue(any(path in f.where or path in f.msg for f in t.lint()),
                                "%s with bytes other than its pin: no finding names it" % path)

    def test_container_home_is_not_a_host(self):
        self.assertEqual(self.check("WORKDIR /home/opam\n"), [])

    def test_upstream_copies_keep_their_authors_addresses(self):
        mail = "/* by someone" + "@" + "example.com */\n"
        self.assertEqual(self.check(mail, "projects/zlib/checksum_fuzzer/source/checksum_fuzzer.c"), [])
        self.assertTrue(lint.verbatim("projects/zlib/checksum_fuzzer/source/x.c"))
        # the API driver is a fuzz target OSS Verify builds (origin oss-verify): its source is the port's own text,
        # held to the rules through oss_verify_source, with no exception of its own in verbatim
        self.assertTrue(lint.verbatim("projects/zlib/api-driver/source/dsl.c"))
        self.assertEqual([f.msg for f in self.check(mail, "projects/zlib/api-driver/source/dsl.c")],
                         ["an e-mail address"])

    def test_an_exception_clears_one_finding_in_an_upstream_copy(self):
        with tree() as t:
            rel = "projects/zlib/checksum_fuzzer/source/checksum_fuzzer.c"
            t.write(rel, "/* built in /" + "home/someone/zlib */\n", "a")
            found = [f for f in t.lint() if f.rule == "private-data"]
            self.assertEqual(len(found), 1)
            t.put_yaml("tools/oft/lint-exceptions.yaml", {
                "schema": "oss-fuzz-theorems/lint-exceptions/1",
                "exceptions": [{"path": rel, "rule": "private-data", "key": found[0].key, "count": 1,
                                "reason": "a test"}]})
            self.assertEqual(t.lint(), [])

    def test_a_text_file_that_is_not_utf8_is_read(self):
        rel = "docs/x.md"
        text = b"\xa9 notes\n\nhttps:" + b"//buildbox-7/x\n\nsee /theorem-labs/" + b"agent-infra\n"
        with tree() as t:
            t.write(rel, "", "a")
            with open(t.path(rel), "wb") as out:
                out.write(text)
            found = {(f.rule, f.where) for f in t.lint() if f.where.startswith(rel + ":")}
        self.assertEqual(found, {("links", rel + ":3"), ("private-data", rel + ":5")})

    def test_the_internal_port_name_is_allowed_only_in_a_held_project_field(self):
        with tree() as t:
            t.write("notes/zlib.md", INTERNAL + "\n", "a")
            self.assertTrue(any(f.rule == "private-data" for f in t.lint()))
        with tree() as t:
            add_findings(t)
            p = t.yaml("projects/zlib/project.yaml")
            p["build"]["oss_verify"] = {"repository": INTERNAL, "commit": "d" * 40, "path": "projects/zlib"}
            p["assets"]["port"] = {"release": "v2026.11.0", "file": "zlib-port.tar.zst", "bytes": 1000,
                                   "sha256": "9" * 64}
            t.put_yaml("projects/zlib/project.yaml", p)
            self.assertEqual([f for f in t.lint() if f.rule == "private-data"], [])
        with tree() as t:
            p = t.yaml("projects/zlib/project.yaml")
            p["build"]["oss_verify"] = {"repository": INTERNAL, "commit": "d" * 40, "path": "projects/zlib"}
            t.put_yaml("projects/zlib/project.yaml", p)
            self.assertTrue(any(f.rule == "private-data" and f.where.startswith("projects/zlib/project.yaml:")
                                for f in t.lint()))

    def test_another_repository_field_of_a_held_project_may_not_name_the_internal_port(self):
        """Only build.oss_verify.repository: another repository key of the same file is not that field."""
        with tree() as t:
            add_findings(t)
            p = t.yaml("projects/zlib/project.yaml")
            p["build"]["oss_verify"] = {"repository": INTERNAL, "commit": "d" * 40, "path": "projects/zlib"}
            p["assets"]["port"] = {"release": "v2026.11.0", "file": "zlib-port.tar.zst", "bytes": 1000,
                                   "sha256": "9" * 64}
            p["library"]["repository"] = "https://github.com/" + INTERNAL
            t.put_yaml("projects/zlib/project.yaml", p)
            found = [f for f in t.lint() if f.rule == "private-data"]
            self.assertTrue(found and all(f.where.startswith("projects/zlib/project.yaml:") for f in found), found)

    def test_the_public_rocq_fork_by_its_name_and_the_names_near_it(self):
        """rocq, the public fork that Theorem's Rocq releases publish to, may be named as owner/name in a published
        page and in a workflow; a name near it, and this private repository's name, may not."""
        for path, line in (("docs/checking.md", "source: %s\n"), (".github/workflows/images.yml", "# source: %s\n")):
            with self.subTest(path=path, name="rocq"):
                self.assertEqual(self.check(line % ("theorem-labs/" + "rocq"), path), [])
            for name in ("theorem-labs/" + "rocq-x", "theorem-labs/" + "rocqx", INTERNAL):
                with self.subTest(path=path, name=name):
                    self.assertEqual([f.msg for f in self.check(line % name, path)], ["a private repository's name"])

    # a repository of the organisation by its parts: written whole, this file's own lint refuses it
    ORG = "theorem" + "-labs"
    INTERNAL_NAME = "oss-verify-proofs" + "-internal"

    def test_a_private_repository_as_owner_colon_name_or_after_a_step_back(self):
        """GitHub names a fork's branch owner:name, and `..` steps back out of a public repository's path: a private
        name either way is still named.  The public fork as owner:name is not a private name."""
        for text in (self.ORG + ":" + self.INTERNAL_NAME, self.ORG + "/rocq/../" + self.INTERNAL_NAME):
            with self.subTest(text=text):
                self.assertEqual([f.msg for f in self.check("see %s\n" % text)], ["a private repository's name"])
        self.assertEqual(self.check("see %s:rocq\n" % self.ORG), [])

    def private_library(self, t, private=True, name="lib-x", internal=True):
        """zlib as a library of ours whose repository is not public (OSSV-618): release: private unless
        private=False, its library and its homepage that repository, its fuzz target's library too, its pages rendered
        again, and checksum_fuzzer's build record naming it as the upstream; then, unless internal=False, built from
        the port's internal copy, as every such library is (project.yaml's build.oss_verify and the record's port,
        after the render: the rest of a port build's facts is not this test's).  The repository's URL."""
        repo = "https://github.com/%s/%s" % (self.ORG, name)
        p = t.yaml("projects/zlib/project.yaml")
        p["library"]["repository"] = p["homepage"] = repo
        if private:
            p["release"] = "private"
        t.put_yaml("projects/zlib/project.yaml", p)
        h = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
        h["library"]["repository"] = repo
        t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", h)
        record = add_build_record(t)
        r = t.yaml(record)
        r["upstream"]["repository"] = repo
        t.put_yaml(record, r)
        self.assertEqual(t.generate(), 0, t.last_output)
        if internal:
            p["build"]["oss_verify"] = {"repository": INTERNAL, "commit": "d" * 40, "path": "projects/zlib"}
            t.put_yaml("projects/zlib/project.yaml", p)
            r["port"] = dict(r.get("port") or {}, repository=INTERNAL)
            t.put_yaml(record, r)
        return repo

    def named(self, t, name="lib-x"):
        """The private-data and links findings of a lint of t that name the repository `name` (by its key, the
        finding's text, or the file the name is in), as (rule, file)."""
        out = set()
        for f in t.lint():
            if f.rule in ("private-data", "links"):
                where = f.where.split(":")[0]
                if name in str(f) or name in (t.read(where) if os.path.isfile(t.path(where)) else ""):
                    out.add((f.rule, where))
        return out

    def record_files(self, t, repo):
        """The other files of zlib's build record that name its library, as facts.py and the record's copies write
        them: PROVENANCE.md with facts.py's Upstream row, the copy of the port's project.yaml under port/, whose repo
        names the library at a commit, and a comment of checksum_fuzzer's source copy.  Their paths."""
        record = os.path.dirname(layout.record_path(
            "zlib", "checksum_fuzzer", facts.load(t.root).unit_layout("zlib/checksum_fuzzer")))
        added = {os.path.join(record, "PROVENANCE.md"): "\n| Upstream | %s at `%s` |\n" % (repo, "e" * 40),
                 os.path.join(record, "port", "projects", "zlib", "project.yaml"): "repo: %s#%s\n" % (repo, "e" * 40),
                 "projects/zlib/checksum_fuzzer/source/checksum_fuzzer.c": "/* from %s */\n" % repo}
        for rel, text in added.items():
            t.write(rel, (t.read(rel) if os.path.isfile(t.path(rel)) else "") + text)
        return sorted(added)

    def test_a_private_librarys_own_files_may_name_its_repository(self):
        with tree() as t:
            repo = self.private_library(t)
            written = self.record_files(t, repo)
            # the facts, the build record, its other files and the rendered pages all name it
            for rel in ["projects/zlib/project.yaml", "projects/zlib/checksum_fuzzer/harness.yaml",
                        "projects/zlib/README.md", "projects/zlib/checksum_fuzzer/README.md",
                        "projects/zlib/checksum_fuzzer/Statements.v"] + written:
                self.assertIn("lib-x", t.read(rel), rel)
            self.assertEqual(self.named(t), set())

    def test_its_repository_is_refused_outside_its_own_files(self):
        with tree() as t:
            repo = self.private_library(t)
            t.write("notes/zlib.md", "See %s for it.\n" % repo, "a")
            t.write("projects/json/notes.md", "zlib is %s.\n" % repo, "a")
            found = self.named(t)
            self.assertIn(("private-data", "notes/zlib.md"), found)
            self.assertIn(("links", "notes/zlib.md"), found)
            self.assertIn(("private-data", "projects/json/notes.md"), found)
            self.assertEqual({w for _, w in found}, {"notes/zlib.md", "projects/json/notes.md"})

    def test_its_repository_is_accepted_in_its_own_rows_of_failure_handlers_alone(self):
        # facts.py writes a row of the shared failure_handlers.tsv for each of the project's fuzz targets: a row of
        # zlib's may name zlib's library, and a row of json's may not; nor may a row of a fuzz target zlib no longer
        # has, which release-tree keeps in the cut (it cuts only the rows of the tree's own fuzz targets)
        handlers = "analyses/failure-handlers/failure_handlers.tsv"
        with tree() as t:
            repo = self.private_library(t)
            t.write(handlers, "project\tharness\tvalue\tevidence\nzlib\tchecksum_fuzzer\tnone\tread %s\n"
                              "json\tfuzzer-parse_bjdata\tnone\tread %s\n"
                              "zlib\tremoved_fuzzer\tnone\tread %s\n" % (repo, repo, repo))
            found = {(f.rule, f.where) for f in t.lint() if f.rule in ("private-data", "links")
                     and f.where.startswith(handlers + ":")}
            self.assertEqual(found, {(rule, "%s:%d" % (handlers, no)) for rule in ("private-data", "links")
                                     for no in (3, 4)})

    def test_another_private_repository_in_its_files_is_refused(self):
        # check c2's negative control: one generated file names a repository of ours that no list names, a Markdown
        # file of the project links to it, and so does the record's copy of the port, whose links only the rule
        # against private repositories judges (it is not link-strict)
        with tree() as t:
            repo = self.private_library(t)
            rel = "projects/zlib/checksum_fuzzer/Statements.v"
            t.write(rel, t.read(rel).replace("lib-x", "model-gateway"))
            t.write("projects/zlib/notes.md", "See https://github.com/%s/model-gateway.\n" % self.ORG)
            port = [p for p in self.record_files(t, repo.replace("lib-x", "model-gateway")) if "/port/" in p]
            found = self.named(t, "model-gateway")
            self.assertIn(("private-data", rel), found)
            for kind in ("private-data", "links"):
                self.assertIn((kind, "projects/zlib/notes.md"), found)
                self.assertIn((kind, port[0]), found)

    def test_a_project_that_is_not_private_may_not_name_it(self):
        with tree() as t:
            repo = self.private_library(t, private=False)
            written = self.record_files(t, repo)
            found = {w for _, w in self.named(t)}
            self.assertLessEqual({"projects/zlib/project.yaml", "projects/zlib/checksum_fuzzer/harness.yaml",
                                  "projects/zlib/checksum_fuzzer/Statements.v"}, found)
            md = [rel for rel in written if rel.endswith(".md")]
            self.assertEqual(len(md), 1)
            self.assertIn(("private-data", md[0]), self.named(t))
            self.assertIn(("links", md[0]), self.named(t))

    def test_a_private_project_not_built_from_the_internal_port_may_not_name_it(self):
        # every library that is not public builds from the port's internal copy: a private project of another
        # build (publish: never, or held by a finding) gets no pass for its library
        with tree() as t:
            self.private_library(t, internal=False)
            self.assertLessEqual({"projects/zlib/project.yaml", "projects/zlib/checksum_fuzzer/harness.yaml",
                                  "projects/zlib/checksum_fuzzer/Statements.v"}, {w for _, w in self.named(t)})

    def test_a_private_library_may_not_be_the_internal_port(self):
        # release: private, built from the internal port, and a library named the port's internal copy, as it is or
        # with a name that reads as it once its dots and one .git are off: no line names that copy but its own field
        for tail in ("", ".git", ".git.git", "..git", "."):
            with self.subTest(tail=tail), tree() as t:
                p = t.yaml("projects/zlib/project.yaml")
                p["library"]["repository"] = "https://github.com/" + INTERNAL + tail
                p["release"] = "private"
                p["build"]["oss_verify"] = {"repository": INTERNAL, "commit": "d" * 40, "path": "projects/zlib"}
                t.put_yaml("projects/zlib/project.yaml", p)
                found = self.named(t, self.INTERNAL_NAME)
                self.assertIn(("private-data", "projects/zlib/project.yaml"), found)
                self.assertIn(("links", "projects/zlib/project.yaml"), found)

    def test_a_private_projects_build_records_may_name_the_internal_port(self):
        # a library built from the port's internal copy names it in project.yaml's build.oss_verify and in each
        # build record's port, which facts.py writes equal; no other field of a record may name it
        with tree() as t:
            self.private_library(t)
            record = layout.record_path("zlib", "checksum_fuzzer", facts.load(t.root).unit_layout("zlib/checksum_fuzzer"))
            self.assertEqual(self.named(t, self.INTERNAL_NAME), set())
            r = t.yaml(record)
            r["upstream"]["note"] = "built from " + INTERNAL
            t.put_yaml(record, r)
            self.assertIn(("private-data", record), self.named(t, self.INTERNAL_NAME))

    def test_a_public_projects_build_record_may_not_name_the_internal_port(self):
        with tree() as t:
            record = add_build_record(t)
            r = t.yaml(record)
            r["port"] = dict(r.get("port") or {}, repository=INTERNAL)
            t.put_yaml(record, r)
            self.assertIn(("private-data", record), self.named(t, self.INTERNAL_NAME))

    # zlib/checksum_fuzzer's source copy, the harness's own bytes; and two lines of a harness of a private library
    # that name the port's internal copy, which builds it (as the repository it reads a default corpus from)
    SOURCE = "projects/zlib/checksum_fuzzer/source/checksum_fuzzer.c"
    CORPUS = '#define CORPUS_REPOSITORY "%s"\n' % INTERNAL
    CORPUS_NOTE = "/* reads its default corpus from %s */\n" % INTERNAL

    def private_library_in(self, t, lay, **kw):
        """private_library, with zlib/checksum_fuzzer's proofs, and so its build record, in the layout lay."""
        if lay == layout.OLD:
            t.write(layout.proof_lib_dir("zlib", "checksum_fuzzer", lay) + "/A.v", "Definition a := 0.\n")
        self.private_library(t, **kw)
        self.assertEqual(facts.load(t.root).unit_layout("zlib/checksum_fuzzer"), lay)

    def test_a_private_projects_source_copy_may_name_the_internal_port(self):
        """A fuzz target's source copy of a project that says `release: private` and builds from the port's internal
        copy, the condition of its own library (_own_library), may name that copy as owner/name on any of its lines,
        in either layout; written after a /, as a URL's path, it is still refused there."""
        for lay in layout.LAYOUTS:
            with self.subTest(layout=lay), tree() as t:
                self.private_library_in(t, lay)
                t.write(self.SOURCE, t.read(self.SOURCE) + self.CORPUS + self.CORPUS_NOTE)
                self.assertEqual(self.named(t, self.INTERNAL_NAME), set())
                t.write(self.SOURCE, t.read(self.SOURCE) + "/* https://github.com/%s */\n" % INTERNAL)
                self.assertIn(("private-data", self.SOURCE), self.named(t, self.INTERNAL_NAME))

    def test_the_internal_port_is_refused_in_a_private_projects_other_files(self):
        # beside its source copy that may name it: the same project's harness.yaml, its READMEs, a proof file of the
        # same fuzz target (in either layout), and a source/ folder that is no fuzz target's.  Only a fuzz target's
        # source copy is the harness's bytes
        for lay in layout.LAYOUTS:
            with self.subTest(layout=lay), tree() as t:
                self.private_library_in(t, lay)
                t.write(self.SOURCE, t.read(self.SOURCE) + self.CORPUS)
                lines = {"projects/zlib/checksum_fuzzer/harness.yaml": "# the corpus: %s\n",
                         "projects/zlib/checksum_fuzzer/README.md": "The corpus is in %s.\n",
                         "projects/zlib/README.md": "The corpus is in %s.\n",
                         layout.proof_lib_dir("zlib", "checksum_fuzzer", lay) + "/Corpus.v": "(* the corpus: %s *)\n",
                         "projects/zlib/source/corpus.c": "/* reads its default corpus from %s */\n"}
                for rel, line in lines.items():
                    t.write(rel, (t.read(rel) if os.path.isfile(t.path(rel)) else "") + line % INTERNAL)
                self.assertEqual({w for rule, w in self.named(t, self.INTERNAL_NAME) if rule == "private-data"},
                                 set(lines))

    def test_the_internal_port_is_refused_in_the_source_copy_of_another_project(self):
        # zlib's, when it does not say `release: private`, or does but builds from elsewhere; and json's, a public
        # project, beside a zlib that may
        for kw in ({"private": False}, {"internal": False}):
            with self.subTest(**kw), tree() as t:
                self.private_library(t, **kw)
                t.write(self.SOURCE, t.read(self.SOURCE) + self.CORPUS)
                self.assertIn(("private-data", self.SOURCE), self.named(t, self.INTERNAL_NAME))
        json = "projects/json/fuzzer-parse_bjdata/source/fuzzer-parse_bjdata.cpp"
        with tree() as t:
            self.private_library(t)
            for rel in (self.SOURCE, json):
                t.write(rel, t.read(rel) + self.CORPUS)
            self.assertEqual(self.named(t, self.INTERNAL_NAME), {("private-data", json)})

    def test_the_internal_port_is_refused_in_every_file_outside_projects(self):
        # beside a private project's source copy that may name it: a note, a document, a tool, a path shaped as a
        # source copy, and the project's own row of failure_handlers.tsv, which may name its own library
        handlers = "analyses/failure-handlers/failure_handlers.tsv"
        with tree() as t:
            self.private_library(t)
            t.write(self.SOURCE, t.read(self.SOURCE) + self.CORPUS)
            rels = ["notes/zlib.md", "docs/corpus.md", "tools/oft/corpus.c", "zlib/checksum_fuzzer/source/corpus.c",
                    "source/checksum_fuzzer.c"]
            for rel in rels:
                t.write(rel, self.CORPUS)
            t.write(handlers, "project\tharness\tvalue\tevidence\nzlib\tchecksum_fuzzer\tnone\tread %s\n" % INTERNAL)
            self.assertEqual({w for rule, w in self.named(t, self.INTERNAL_NAME) if rule == "private-data"},
                             set(rels + [handlers]))

    def test_an_unused_exception(self):
        with tree() as t:
            t.put_yaml("tools/oft/lint-exceptions.yaml", {
                "schema": "oss-fuzz-theorems/lint-exceptions/1",
                "exceptions": [{"path": "notes/zlib.md", "rule": "private-data", "key": "0" * 16, "count": 1,
                                "reason": "stale"}]})
            self.assertTrue(any("not used" in f.msg for f in t.lint()))

    def test_an_entry_of_a_kind_this_lint_does_not_read_is_skipped(self):
        """A later lint's entries (one with a path, one with none, as `licence` and `licence-pending` were for the lint
        before them) clear nothing and are not reported unused, so its pull request passes this lint; the kinds it reads
        still are."""
        rel = "projects/zlib/checksum_fuzzer/source/checksum_fuzzer.c"
        later = [{"path": "proofs/zlib/checksum_fuzzer/lib/A.v", "rule": "a-later-kind", "message": "72% of its lines",
                  "key": "proofs/zlib/checksum_fuzzer/lib/B.v", "count": 1, "reason": "written here"},
                 {"unit": "zlib/checksum_fuzzer", "rule": "a-later-kind-pending", "due": "2026-10-31",
                  "series": "pending", "reason": "applied in its own series"}]
        with tree() as t:
            t.write(rel, "/* built in /" + "home/someone/zlib */\n", "a")
            found = [f for f in t.lint() if f.rule == "private-data"]
            self.assertEqual(len(found), 1)
            clear = {"path": rel, "rule": "private-data", "key": found[0].key, "count": 1, "reason": "a test"}
            stale = {"path": "notes/zlib.md", "rule": "private-data", "key": "0" * 16, "count": 1, "reason": "stale"}
            t.put_yaml("tools/oft/lint-exceptions.yaml", {"schema": "oss-fuzz-theorems/lint-exceptions/1",
                                                          "exceptions": [clear] + later})
            self.assertEqual(t.lint(), [])
            t.put_yaml("tools/oft/lint-exceptions.yaml", {"schema": "oss-fuzz-theorems/lint-exceptions/1",
                                                          "exceptions": later + [stale]})
            self.assertEqual([f.msg for f in t.lint() if "not used" in f.msg],
                             ["an exception for private-data notes/zlib.md that is not used 1 time(s)"])


class NoticePins(unittest.TestCase):
    """The notice that came with the proofs made from Anthropic's bundle is LICENSES/anthropic-proofs-NOTICE at the
    root, and a build record that lists it holds a copy in its own LICENSES/.  Every file
    of that name whose folder is LICENSES, at any depth, is held to the one pin, the root key's in lint.PINNED_VERBATIM:
    with bytes other than the pin's it is a licence finding at its own path, and with the pin's bytes it is none.  Only
    the root key is pinned here, to the bytes of a stand-in text, Licence.HUFFMAN_TEXT, so that the tests also run where
    only tools/oft/ is installed."""
    ROOT = "LICENSES/anthropic-proofs-NOTICE"
    # every copy, all in one tree: the root's; the copy of openssl/client's build record, in the per-project layout, and
    # the fixture's zlib/checksum_fuzzer's in either layout; and copies under folders of no fuzz target.  No path names a
    # fuzz target of a held project, since the release keeps this file (lint's rule held)
    COPIES = (ROOT,
              "projects/openssl/client/proofs/provenance/LICENSES/anthropic-proofs-NOTICE",
              "projects/zlib/checksum_fuzzer/proofs/provenance/LICENSES/anthropic-proofs-NOTICE",
              "proofs/zlib/checksum_fuzzer/provenance/LICENSES/anthropic-proofs-NOTICE",
              "notes/LICENSES/anthropic-proofs-NOTICE",
              "notes/a/b/c/LICENSES/anthropic-proofs-NOTICE")
    # paths of no copy: a folder whose name only ends in LICENSES, a folder below LICENSES/, a name that only starts or
    # only ends as the notice's, and the folder's name in another case
    NOT_COPIES = ("XLICENSES/anthropic-proofs-NOTICE",
                  "LICENSES/sub/anthropic-proofs-NOTICE",
                  "LICENSES/anthropic-proofs-NOTICE.orig",
                  "LICENSES/x-anthropic-proofs-NOTICE",
                  "licenses/anthropic-proofs-NOTICE")

    @staticmethod
    def licence_at(found, paths):
        """The licence findings among found at a file of paths, or at one of its lines.  The other rules read these
        files as they read any file, and what they find there is not this rule's."""
        return [f for f in found if f.rule == "licence" and f.where.split(":")[0] in paths]

    def test_every_notice_path_is_pinned(self):
        """While every copy has the pin's bytes, no copy has a licence finding.  With one byte of one copy changed, that
        copy has one licence finding, at its own path, and no other copy has any: each is held to the pin, and none to
        another copy.  The finding names the pin and the root key: the root's by its path, and a copy's in its message,
        where the copy's own path, which ends as the root key does, is not that name."""
        text = Licence.HUFFMAN_TEXT
        changed = text.replace("GNU", "GNX", 1)
        digest = hashlib.sha256(text.encode()).hexdigest()
        with mock.patch.dict(lint.PINNED_VERBATIM, {self.ROOT: digest}), tree() as t:
            for path in self.COPIES:
                t.write(path, text)
            unchanged = t.lint()
            for path in self.COPIES:
                with self.subTest(path=path):
                    self.assertEqual([str(f) for f in self.licence_at(unchanged, [path])], [])
                    t.write(path, changed)
                    try:
                        found = self.licence_at(t.lint(), self.COPIES)
                    finally:
                        t.write(path, text)
                    self.assertEqual([f.where for f in found], [path])
                    self.assertIn(digest, found[0].msg)
                    self.assertTrue(path == self.ROOT or self.ROOT in found[0].msg.replace(path, ""), found[0].msg)

    def test_only_exact_notice_paths_use_the_root_pin(self):
        """A file whose name or folder is not exactly the notice's, beside the notice or below it, is no copy: the root
        key's pin does not hold it, so with bytes other than the pin's it has no licence finding."""
        text = Licence.HUFFMAN_TEXT
        changed = text.replace("GNU", "GNX", 1)
        with mock.patch.dict(lint.PINNED_VERBATIM, {self.ROOT: hashlib.sha256(text.encode()).hexdigest()}), \
                tree() as t:
            for path in self.NOT_COPIES:
                t.write(path, changed)
            found = t.lint()
            for path in self.NOT_COPIES:
                with self.subTest(path=path):
                    self.assertEqual([str(f) for f in self.licence_at(found, [path])], [])


class PrivateDataGates(unittest.TestCase):
    """scan_shapes searches a text with a private-data pattern only when the text holds one of the pattern's texts
    (lint._SHAPE_TEXTS): every form each pattern takes is found as before, on its own line, wherever the line and the
    text put it, in any case the pattern reads.  The shapes are written in pieces so that this file holds none."""
    SHAPES = {"a host path": "/" + "home/someone/x",
              "a private key": "-----BEGIN " + "RSA PRIVATE KEY-----",
              "an access token": "ghp_" + "a" * 36,
              "a private address": ".".join(["10", "1", "2", "3"]),
              "a private repository's name": "theorem-" + "labs/secret-tool",
              "a private host name": "build" + ".corp",
              "an e-mail address": "someone" + "@" + "example.org"}
    # each alternative of each pattern, which a text missing from _SHAPE_TEXTS would no longer find
    FORMS = {"a host path": ["/" + d + "/someone/x" for d in ("data", "home", "srv", "Users", "legion", "root",
                                                              "mnt/disks", "mnt/nvme")],
             "an access token": (["gh" + k + "_" + "a" * 36 for k in "pousr"]
                                 + ["xo" + "x" + k + "-" + "a" * 10 for k in "abprs"]
                                 + ["github_" + "pat_" + "a" * 22, "AK" + "IA" + "A" * 16, "AI" + "za" + "a" * 35,
                                    "ya" + "29." + "a" * 20]),
             "a private address": [".".join(p) for p in (("10", "1", "2", "3"), ("100", "64", "1", "2"),
                                                         ("172", "16", "1", "2"), ("192", "168", "1", "2"),
                                                         ("169", "254", "1", "2"))],
             "a private host name": ["build." + s for s in lint.PRIVATE_SUFFIXES],
             "a private repository's name": ["theorem-" + "labs/secret-tool",
                                             "theorem-" + "labs.github.io/secret-tool"]}

    def found(self, text, where="notes/zlib.txt", **kw):
        return [(f.where.rsplit(":", 1)[1], f.msg) for f in lint.scan_shapes(text, where, **kw)]

    def test_each_shape_is_found_on_each_line_that_holds_it(self):
        for what, shape in self.SHAPES.items():
            with self.subTest(what=what):
                # line 1 is the shape alone, 3 starts with it, 4 ends with it, 6 (the last, with no line break after
                # it) is it alone again; 2 and 5 hold none, and the lines end with CR LF
                text = "\r\n".join([shape, "nothing here", shape + " starts this line", "this line ends with " + shape,
                                    "", shape])
                self.assertEqual(self.found(text), [(no, what) for no in ("1", "3", "4", "6")])
                self.assertEqual(self.found(text.replace(shape, "")), [])

    def test_every_form_of_each_pattern_is_found(self):
        for what, forms in self.FORMS.items():
            for form in forms:
                with self.subTest(form=form):
                    self.assertEqual(self.found("Lemma x : True.\nsee " + form + "\n"), [("2", what)])

    def test_a_pattern_that_reads_any_case_is_asked_in_any_case(self):
        """IGNORECASE matches `ſ` with s and `ı` with i, which str.lower does not: the texts are searched the same way."""
        for name in ("THEOREM-" + "LABS/secret-tool", "theorem-" + "lab\u017f/secret-tool",
                     "theorem-" + "labs/secret-tool".upper()):
            with self.subTest(name=name):
                self.assertEqual(self.found(name + "\n"), [("1", "a private repository's name")])
        self.assertEqual(self.found("build" + ".CORP\n"), [("1", "a private host name")])
        self.assertEqual(self.found("build" + ".\u0131nternal\n"), [("1", "a private host name")])

    def test_a_name_that_only_an_unescaped_line_holds_is_found_on_its_line(self):
        """A percent-encoded or an HTML-escaped name has no shape in the line as written, nor the text any of its
        pattern's texts: each unescaped variant of a line that holds a `%` or a `&` is asked again, and holds it."""
        what = "a private repository's name"
        for escaped in ("theorem%2D" + "labs/secret-tool", "theorem&#45;" + "labs/secret-tool"):
            with self.subTest(escaped=escaped):
                text = "\n".join([escaped, "x", "a link to " + escaped, "y", escaped])
                self.assertEqual(self.found(text), [("1", what), ("3", what), ("5", what)])

    def test_a_markdown_file_reads_each_line_s_unescaped_variant(self):
        what = "a private repository's name"
        text = "\n".join(["# Notes", "see theorem\\-" + "labs/secret-tool", "", "theorem\\-" + "labs/secret-tool"])
        self.assertEqual(self.found(text, "notes/zlib.md"), [("2", what), ("4", what)])
        self.assertEqual(self.found(text, "notes/zlib.txt"), [])

    def test_the_e_mail_check_reads_its_own_text_s_lines(self):
        """email_text (a proof with its string literals blanked) gives the lines the e-mail check reads; the other
        shapes are still read in the text itself.  c-gate-plants J3 form 2 (verification v126), the plant an e-mail
        address at the end of a proof file: a proof whose last line is the address, with no line break after it, read
        as scan_file reads it (rule_texts' blanked text as email_text), fails the rule private-data on that line, and
        the same proof without the address passes."""
        mail = self.SHAPES["an e-mail address"]
        text = "\n".join(['Definition a := "%s".' % mail, mail, "(* " + self.SHAPES["a host path"] + " *)"])
        blanked = "\n".join(['Definition a := "%s".' % (" " * len(mail)), mail, "(* *)"])
        self.assertEqual(self.found(text, "proofs/zlib/x/Proof.v", email_text=blanked),
                         [("3", "a host path"), ("2", "an e-mail address")])
        self.assertEqual(self.found(text, "proofs/zlib/x/Proof.v"),
                         [("3", "a host path"), ("1", "an e-mail address"), ("2", "an e-mail address")])
        rel = "projects/zlib/checksum_fuzzer/proofs/plain_halts/Proof.v"
        proof = "Lemma l : True.\nProof. exact I. Qed.\n"
        for name, text, want in (("without the plant", proof, []),
                                 ("the plant", proof + mail, [("private-data", rel + ":3", "an e-mail address")])):
            with self.subTest(name):
                email_text = lint.rule_texts(rel, text, set())[0]
                self.assertEqual([(f.rule, f.where, f.msg) for f in lint.scan_shapes(
                    text, rel, email_text="" if email_text is None else email_text)], want)


class InternalOnly(unittest.TestCase):
    """dev/stream/, the OSS Verify stream's operational tools: `oft release-tree` cuts the directory whole, so the
    shapes that name a place and the link rule, which keep such a name out of a release, do not read it
    (lint.internal_only).  A credential is not a name, and still does."""

    # What these tools say while they do their work: the tree they run from, the box they run on and its address,
    # the repository they are in, the address they write to, and a lock file's line pinning a package by its URL.
    # Each shape is written in parts, since this test file is not under dev/stream/ and every rule reads it.
    TREE = "/" + "home/someone/src/oss-verifier"
    BOX = "box-7.tailnet." + "ts.net"
    ADDRESS = ".".join(("10", "1", "2", "3"))
    MAIL = "ops" + "@" + "example.com"
    TOOL = ("#!/bin/sh\n"
            "# the agent's tree is %s, on %s (%s), from %s\n"
            "curl -fsS https://%s/ready || mail %s\n" % (TREE, BOX, ADDRESS, INTERNAL, BOX, MAIL))
    LOCK = ('[[package]]\nname = "ossv"\n'
            'url = "https://files.pythonhosted.org/packages/ab/cd/ossv-1.0-py3-none-any.whl"\n')
    SHAPES = ("a host path", "a private host name", "a private address", "a private repository's name",
              "an e-mail address")

    def test_the_stream_s_tools_may_name_their_machines_and_pin_their_packages(self):
        with tree() as t:
            t.write("dev/stream/bin/ossv-agent", self.TOOL)
            t.write("dev/stream/uv.lock", self.LOCK)
            self.assertEqual([str(f) for f in t.lint()], [])

    def test_the_same_text_outside_the_stream_is_still_a_finding(self):
        """The exemption is the directory's, not the shapes': every one of them is reported in a file a release
        carries."""
        with tree() as t:
            t.write("notes/zlib.md", self.TOOL + self.LOCK, "a")
            found = [str(f) for f in t.lint()]
            self.assertEqual(sorted({f.split()[0] for f in found}), ["links", "private-data"], found)
            for what in self.SHAPES:
                self.assertTrue(any(f.startswith("private-data notes/zlib.md:") and what in f for f in found),
                                (what, found))
            for link in ("https://%s/ready" % self.BOX, "https://files.pythonhosted.org/"):
                self.assertTrue(any(f.startswith("links notes/zlib.md:") and link in f for f in found),
                                (link, found))

    def test_a_private_key_or_an_access_token_in_the_stream_is_still_a_finding(self):
        """A committed credential is a live credential whether or not it ships, so the cut does not clear it."""
        with tree() as t:
            t.write("dev/stream/bin/ossv-agent",
                    "#!/bin/sh\ntoken=" + "ghp" + "_" + "A" * 36 + "\n-----BEGIN RSA " + "PRIVATE KEY-----\n")
            found = [f for f in t.lint() if f.rule == "private-data"]
            self.assertEqual(sorted(f.msg for f in found), ["a private key", "an access token"],
                             [str(f) for f in found])

    def test_a_url_s_user_information_in_the_stream_is_still_a_finding(self):
        """A password written into a git remote or a curl line is a live credential of a shape no token pattern
        knows.  It names no place, so the cut that clears the places does not clear it; the plain address on the
        next line still names a place, and is still not read here."""
        with tree() as t:
            # written in parts: this file is not under dev/stream/, and every rule reads it, the link rule among them
            t.write("dev/stream/bin/ossv-agent",
                    "#!/bin/sh\n"
                    "curl -fsS http" + "s://" + "ossv-bot:" + "S3cretPassw0rd" + "@" + "gateway.example.org/x\n"
                    "mail " + self.MAIL + "\n")
            found = [f for f in t.lint() if f.rule == "private-data"]
            self.assertEqual([f.msg for f in found], ["a URL's user information"], [str(f) for f in found])
            self.assertTrue(found[0].where.endswith(":2"), str(found[0]))

    def test_github_s_own_ssh_user_is_not_user_information_and_every_other_user_still_is(self):
        """GitHub's SSH clone URL, user `git` at `github.com`, is the only way to clone over SSH from GitHub, so that user
        is a fixed part of a URL and not a credential: an imported tool that clones writes it, and three of the five
        findings pull request 496's review left open were that one docstring shape (R5-1).  The boundary is that the
        user half is read for anything else: a person's account, a token, and the password form the rule exists for.
        """
        with tree() as t:
            t.write("dev/stream/bin/ossv-agent",
                    "#!/bin/sh\n"
                    "git clone ssh" + "://" + "git" + "@github.com/google/oss-fuzz\n")
            self.assertEqual([str(f) for f in t.lint()], [])
        with tree() as t:
            # written in parts for the same reason as the test above: every rule reads this file
            t.write("dev/stream/bin/ossv-agent",
                    "#!/bin/sh\n"
                    "git clone ssh" + "://" + "deploy" + "-bot@" + "github.com/google/oss-fuzz\n"
                    "git clone http" + "s://" + "x-access-token:" + "ghp" + "_" + "A" * 36 + "@"
                    + "github.com/google/oss-fuzz\n")
            found = [f for f in t.lint() if f.rule == "private-data"]
            self.assertEqual(sorted(f.msg for f in found),
                             ["a URL's user information", "a URL's user information", "an access token"],
                             [str(f) for f in found])

    def test_an_exception_clears_a_stand_in_credential_in_the_stream(self):
        """The stream's own secret scanner has tests, and a test of a scanner holds the shapes it scans for: a
        reviewed entry, read by a person, is how such a stand-in is recorded."""
        with tree() as t:
            rel = "dev/stream/bin/test_ossv_binscan.py"
            t.write(rel, "STAND_IN = " + '"' + "ghp" + "_" + "A" * 36 + '"\n')
            found = [f for f in t.lint() if f.rule == "private-data"]
            self.assertEqual([f.msg for f in found], ["an access token"], [str(f) for f in found])
            t.put_yaml("tools/oft/lint-exceptions.yaml", {
                "schema": "oss-fuzz-theorems/lint-exceptions/1",
                "exceptions": [{"path": rel, "rule": "private-data", "key": found[0].key, "count": 1,
                                "reason": "a test"}]})
            self.assertEqual(t.lint(), [])

    def test_the_exemption_stands_on_the_cut_that_justifies_it(self):
        """Each exempt directory is one `oft release-tree` removes whole (release_tree.INTERNAL, where a directory is
        written with its trailing /): were it ever kept, the text these rules stop reading would be published."""
        from oft import release_tree
        for prefix in lint.INTERNAL_ONLY:
            self.assertTrue(prefix.endswith("/"), prefix)
            self.assertIn(prefix, release_tree.INTERNAL, prefix)
            self.assertTrue(lint.internal_only(prefix + "bin/x"), prefix)
        for rel in ("streaming/x.md", "notes/zlib.md", "tools/oft/lint.py", "projects/zlib/project.yaml"):
            self.assertFalse(lint.internal_only(rel), rel)


class Links(unittest.TestCase):
    def test_a_link_to_a_private_repository(self):
        # the link rule refuses the link, and the private-data rule the private repository's name in the text
        with tree() as t:
            t.write("notes/zlib.md", "See https://github.com/theorem-labs/" + "some-private-repository.\n", "a")
            self.assertEqual(rules_of(t.lint()), ["links", "private-data"])

    def test_a_link_to_a_public_repository(self):
        with tree() as t:
            t.write("notes/zlib.md", "Enroll at https://github.com/" + "theorem-labs/oss-verify.\n", "a")
            self.assertEqual(rules_of(t.lint()), [])

    def test_a_link_to_asan_static_by_its_name_and_by_its_former_name(self):
        """asan-static is public, and GitHub redirects its former name, static-asan, to it."""
        for name in ("asan-static", "static-asan"):
            with self.subTest(name=name), tree() as t:
                url = "https://github.com/" + "theorem-labs/%s/commit/b05061352064" % name
                t.write("notes/zlib.md", "Built from %s.\n" % url, "a")
                self.assertEqual(rules_of(t.lint()), [])

    def test_a_link_to_the_public_rocq_fork(self):
        """rocq, the public fork that Theorem's Rocq releases publish to: a published page may link to it, to its
        clone URL and to one of its releases."""
        repo = "https://github.com/theorem-labs/" + "rocq"
        for url in (repo, repo + ".git", repo + "/releases/tag/v9.2"):
            with self.subTest(url=url), tree() as t:
                t.write("notes/zlib.md", "Built from %s.\n" % url, "a")
                self.assertEqual(rules_of(t.lint()), [])

    def test_a_workflow_may_name_the_public_rocq_fork_as_its_source(self):
        """A comment of a published workflow may say that what it builds comes from the fork, or from an archive of
        one of its releases: neither the link rule nor the private-data rule refuses it."""
        repo = "https://github.com/theorem-labs/" + "rocq"
        for url in (repo, repo + "/archive/v9.2.tar.gz"):
            with self.subTest(url=url), tree() as t:
                t.write(".github/workflows/images.yml", "# source: %s\n" % url, "a")
                self.assertEqual([str(f) for f in t.lint() if f.rule in ("links", "private-data")], [])

    def test_a_link_to_a_name_near_the_rocq_fork_or_to_a_private_repository(self):
        """Only the fork's own name is public: a link to a name that starts as it does, or to this private
        repository, is still refused by both rules."""
        for repo in ("theorem-labs/" + "rocq-x", INTERNAL):
            with self.subTest(repo=repo), tree() as t:
                t.write("notes/zlib.md", "See https://github.com/%s.\n" % repo, "a")
                self.assertEqual(rules_of(t.lint()), ["links", "private-data"])

    def test_a_private_repository_name_split_where_github_shows_it_whole(self):
        """GitHub shows `\\-` as `-` and drops an HTML comment, so a public name with a private one's suffix after
        either reads as the private name: the private-data rule refuses it in a URL and in a path, and the link rule
        the URL too."""
        public = "theorem-labs/" + "oss-verify"
        for split in ("\\-prelaunch", "<!-- -->-prelaunch"):
            for text, rules in (("https://github.com/" + public + split, ["links", "private-data"]),
                                ("see /" + public + split, ["private-data"]),
                                (public + split, ["private-data"])):
                with self.subTest(text=text), tree() as t:
                    t.write("notes/zlib.md", text + "\n", "a")
                    self.assertEqual(rules_of(t.lint()), rules)

    def test_a_compare_link_to_a_branch_of_a_private_repository(self):
        """A compare link names the head's repository as owner:name after the range's `...`
        (`.../compare/main...<owner>:<name>:<branch>`): a private name there is refused by both rules, though the
        repository the link opens is public."""
        org, name = PrivateData.ORG, PrivateData.INTERNAL_NAME
        url = "https://github.com/%s/oss-verify/compare/main...%s:%s:main" % (org, org, name)
        with tree() as t:
            t.write("notes/zlib.md", "See %s.\n" % url, "a")
            self.assertEqual(rules_of(t.lint()), ["links", "private-data"])

    def test_a_link_to_the_opam_repository_a_fork_build_derives_from(self):
        """release.yaml's record of a fork build of the checker names, in ocaml/opam-repository, the stock opam files
        the fork's own are made from: a link there is allowed, and one to another repository of that owner is not."""
        repo = "https://github.com/ocaml/opam-repository"
        for url, rules in ((repo, []), (repo + "/blob/" + "f" * 40 + "/packages/rocq-core/rocq-core.9.2.0/opam", []),
                           ("https://github.com/ocaml/dune", ["links"])):
            with self.subTest(url=url), tree() as t:
                t.write("notes/zlib.md", "From %s.\n" % url, "a")
                self.assertEqual(rules_of(t.lint()), rules)

    def test_an_unknown_link_in_rendered_text(self):
        with tree() as t:
            t.write("notes/zlib.md", "See https://example.org/x and http://www.zlib.net/.\n", "a")
            self.assertEqual(len([f for f in t.lint() if f.rule == "links"]), 2)

    def test_a_link_shape_inside_a_proof_string_is_payload(self):
        lib = "proofs/zlib/checksum_fuzzer/lib/Replay.v"
        def links(text):
            with tree() as t:
                t.write(lib, text, "a")
                return [f for f in t.lint() if f.rule == "links"]
        self.assertEqual(links('Definition t : PrimString.string := "#x://%Q~z#".\n'), [])
        self.assertEqual(len(links("(* see https://example.org/x *)\nDefinition t := 0.\n")), 1)

    def test_a_long_payload_line_is_read_in_linear_time(self):
        line = "0a" * 50000
        start = time.process_time()
        self.assertIsNone(lint.URL.search(line))
        self.assertLess(time.process_time() - start, 1.0)

    def test_a_markdown_destination_has_githubs_parenthesis_limit(self):
        def link(depth):
            return "[x](x%s%s)" % ("(" * depth, ")" * depth)
        self.assertEqual([item.ref for item in urls.links(link(32), True)], ["x" + "(" * 32 + ")" * 32])
        self.assertEqual(list(urls.links(link(33), True)), [])
        start = time.process_time()
        list(urls.links("](" * 10000, True))
        self.assertLess(time.process_time() - start, 1.0)

    def test_links_the_facts_record_are_allowed(self):
        with tree() as t:
            t.write("notes/zlib.md", "See https://github.com/madler/zlib/blob/master/README.\n", "a")
            self.assertEqual(t.lint(), [])

    def test_only_the_debian_snapshot_archive_may_be_read_over_http(self):
        with tree() as t:
            t.write("notes/zlib.md", "From http://snapshot.debian.org/archive/debian/20261001T000000Z and "
                    "https://snapshot.debian.org/file/0123, not http://deb.debian.org/debian.\n", "a")
            found = [f for f in t.lint() if f.rule == "links"]
            self.assertEqual([f.msg.rsplit(" ", 1)[-1] for f in found], ["http://deb.debian.org/debian."])

    # The two pages AddressSanitizer's runtime names in a report, which the comparison kit copies verbatim into a
    # build record's evidence.
    WIKI = "https://github.com/google/sanitizers/wiki/AddressSanitizerContainerOverflow"
    ISSUE = "https://github.com/google/sanitizers/issues/189"
    EVIDENCE = "proofs/zlib/checksum_fuzzer/provenance/evidence/asan-report.txt"

    def links_of(self, rel, text):
        """What the links rule says of text written at rel: the target of each finding."""
        with tree() as t:
            t.write(rel, text, "a")
            return [f.msg.rsplit(" ", 1)[-1] for f in t.lint() if f.rule == "links"]

    def test_the_two_sanitizer_urls_asan_prints_are_allowed_anywhere(self):
        for rel in (self.EVIDENCE, "notes/zlib.md"):
            for url in (self.WIKI, self.ISSUE):
                with self.subTest(rel=rel, url=url):
                    self.assertEqual(self.links_of(rel, "==1==HINT: see %s\n" % url), [])

    def test_a_sanitizer_url_is_allowed_as_a_report_and_a_page_write_it(self):
        """How the kit's output and a page that quotes it put the URL: a report ends the sentence after it, and a
        page may make it a Markdown or an HTML link.  A link ends before the full stop or the bracket."""
        for text in ("If you suspect a false positive see also: %s.\n" % self.WIKI,
                     "(%s)\n" % self.ISSUE,
                     "[the page](%s)\n" % self.WIKI,
                     '<a href="%s">issue 189</a>\n' % self.ISSUE):
            with self.subTest(text=text):
                self.assertEqual(self.links_of(self.EVIDENCE, text), [])
                self.assertEqual(self.links_of("notes/zlib.md", text), [])

    def test_a_markdown_destination_is_read_as_github_builds_the_link(self):
        """A destination carries its escapes and character references into the link GitHub builds, and the rule
        reads it the same way, so an escaped spelling of an allowed URL is that URL and nothing else is."""
        for text, found in (("[x](https&#58;//github.com/google/sanitizers/issues/189)\n", []),
                            ('<a href="https&#58;//github.com/google/sanitizers/issues/189">x</a>\n', []),
                            ("[x](https\\://github.com/google/sanitizers/issues/189)\n", []),
                            ("[x](https&#58;//github.com/google/sanitizers/issues/190)\n",
                             ["https&#58;//github.com/google/sanitizers/issues/190"])):
            with self.subTest(text=text):
                self.assertEqual(self.links_of("notes/zlib.md", text), found)

    def test_only_those_two_urls_written_as_they_are_are_allowed(self):
        """Each stands as it is written and nothing else: another page of the same wiki or repository, a deeper
        path, a trailing character, a query, a fragment, another spelling of the same page, and http."""
        others = ("https://github.com/google/sanitizers/wiki/AddressSanitizerLeakSanitizer",
                  "https://github.com/google/sanitizers/issues/1890",
                  self.ISSUE + "/events",
                  self.WIKI + "X",
                  self.WIKI + "?x=1",
                  self.WIKI + "#overflow",
                  self.ISSUE + "?x=1",
                  self.ISSUE + "#issue-1",
                  "https://GITHUB.COM/google/sanitizers/issues/189",
                  "https://github.com:443/google/sanitizers/issues/189",
                  "https://github.com/google%2Fsanitizers%2Fissues%2F189",
                  "https://github.com/google/sanitizers/x/../issues/189",
                  "http://github.com/google/sanitizers/issues/189")
        for url in others:
            with self.subTest(url=url):
                self.assertEqual(self.links_of(self.EVIDENCE, "see %s\n" % url), [url])

    def test_an_unrelated_bad_link_in_evidence_is_still_reported(self):
        self.assertEqual(self.links_of(self.EVIDENCE, "see %s and https://example.org/x\n" % self.ISSUE),
                         ["https://example.org/x"])

    # Every backslash below is one character: the kit quotes the runtime's output, so the end of the printed line
    # follows the URL as text.
    def test_the_escaped_tail_the_kit_leaves_after_a_sanitizer_url(self):
        """One run of literal C escapes at the very end, and the full stop a report puts before it, is not part of
        the page the line names; the three forms the fuzz_uci evidence holds."""
        for tail, url in ((r"\n\x00", self.ISSUE), (r"\x00", self.WIKI), (r".\n\x00", self.WIKI)):
            for rel in (self.EVIDENCE, "notes/zlib.md", "proofs/zlib/checksum_fuzzer/lib/Replay.v"):
                with self.subTest(tail=tail, rel=rel):
                    self.assertEqual(self.links_of(rel, "see %s%s\n" % (url, tail)), [])

    def test_a_backslash_that_is_not_that_tail_opens_another_page(self):
        """A backslash is a slash to a browser and to urls.parse, so a link written with one opens whatever the
        whole of it names.  Only the escaped tail comes off, and only at the end: anything else is the finding it
        always was, in rendered text, in a target's source copy and in evidence."""
        others = (r"https://github.com/google/oss-fuzz\..\..\evil-page",
                  self.ISSUE + r"\n\..\evil",
                  self.ISSUE + r"\x00extra",
                  "https://github.com/google/sanitizers/issues/190" + r"\n\x00",
                  "http://github.com/google/sanitizers/issues/189" + r"\n\x00")
        for url in others:
            for rel in (self.EVIDENCE, "notes/zlib.md", "proofs/zlib/checksum_fuzzer/lib/Replay.v"):
                with self.subTest(url=url, rel=rel):
                    self.assertEqual(self.links_of(rel, "see %s\n" % url), [url])


class FreeText(unittest.TestCase):
    def test_text_with_no_place_in_the_rendering(self):
        with tree() as t:
            y = t.yaml("projects/imagemagick/project.yaml")
            y["reason_args"]["text"] = "a note that no sentence uses"
            t.put_yaml("projects/imagemagick/project.yaml", y)
            self.assertIn("free-text", rules_of(t.lint()))


class ModelField(unittest.TestCase):
    """model-field, on every lint: a project names its own model and checker in its project.yaml, and a harness its own
    in its harness.yaml (tools/oft/unitmodel.py), with both blocks or neither, release.yaml's package, a checker
    images.yml pushes, each block's key a line `semantics:` or `images:` and nothing else, and in a harness.yaml the two
    blocks as the file's last top-level entries.  Any project may, public or private, and any harness (OSSV-775, R1).
    Each harness case mirrors the project case of the same name, on the shared fixture's pub/own (helpers)."""
    REL = "projects/json/project.yaml"
    SEMANTICS = {"name": "linux-process-semantics", "version": "unreleased",
                 "repository": "https://github.com/theorem-labs/rocq-linux-process-semantics",
                 "commit": "c0dd863a0f8f307beca7f2ee5cb4d7686a875779", "published": True}
    CHECKER = "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:" + "5" * 64
    RUNNER = "ghcr.io/theorem-labs/oss-fuzz-theorems-runner@sha256:" + "6" * 64

    def lint_on(self, t, rel):
        """[(where, message)] of the model-field findings of t's lint; self.on_file is then the (rule, message) of
        every finding on rel, and self.schema the messages of the schema findings on it."""
        found = t.lint()
        self.on_file = [(f.rule, f.msg) for f in found if f.where == rel]
        self.schema = [msg for rule, msg in self.on_file if rule == "schema"]
        return [(f.where, f.msg) for f in found if f.rule == "model-field"]

    def found(self, change):
        """lint_on's findings of the fixture whose json, a public project, names its own model, with change applied
        to its project.yaml data."""
        with tree() as t:
            y = t.yaml(self.REL)
            y.update(semantics=dict(self.SEMANTICS), images={"checker": self.CHECKER})
            change(y)
            t.put_yaml(self.REL, y)
            return self.lint_on(t, self.REL)

    def found_in_harness(self, **model):
        """lint_on's findings, on its harness.yaml, of the fixture whose pub/own names its own model
        (helpers.name_harness_model with model) and whose project names none."""
        with tree() as t:
            helpers.name_harness_model(t, **model)
            return self.lint_on(t, helpers.OWN_YAML)

    def test_a_private_project_that_names_both_blocks(self):
        with tree() as t:
            y = t.yaml(self.REL)
            y.update(release="private", semantics=dict(self.SEMANTICS), images={"checker": self.CHECKER})
            t.put_yaml(self.REL, y)
            self.assertEqual([str(f) for f in t.lint()], [])

    def test_a_public_project_that_names_both_blocks_passes(self):
        """R1: any project may name its own model, public or private, and a release keeps its blocks (OSSV-798).
        `ossv-gate publish`'s refusal of such a source (R2) is that route's, not lint's."""
        with tree() as t:
            helpers.name_project_model(t)
            self.assertNotIn("release", t.yaml(helpers.PUB_YAML))
            self.assertEqual([str(f) for f in t.lint()], [])

    def test_a_harness_that_names_both_blocks_passes(self):
        """R1: a harness.yaml may name its own model, in the form docs/checking.md gives (its two blocks as its last
        entries), whether its project names one (the shared fixture: pub at model A, pub/own at model B) or not."""
        for lay in (helpers.pub_fixture, helpers.name_harness_model):
            with self.subTest(lay=lay.__name__), tree() as t:
                lay(t)
                self.assertEqual([str(f) for f in t.lint()], [])

    def test_one_block_alone(self):
        """Refused once: the loader records the resolver's refusal of the project.yaml it read, which the schema
        rule reports, so model-field does not say it again."""
        for block, other in (("semantics", "images"), ("images", "semantics")):
            with self.subTest(block=block):
                self.found(lambda y: y.pop(other))
                self.assertEqual(len(self.on_file), 1, self.on_file)
                self.assertEqual(self.on_file[0][0], "schema", self.on_file)
                self.assertTrue(self.on_file[0][1].startswith("names %s and no %s: a project names its own model "
                                                              "with `semantics`" % (block, other)), self.on_file)

    def test_a_harness_with_one_block_alone(self):
        """Refused once, as a project.yaml is: the loader records the resolver's refusal of the harness.yaml it read
        and judged, which the schema rule reports.  The loader judges no harness of a project whose project.yaml the
        resolver refuses, so there model-field says the harness's refusal itself (fail closed)."""
        for block, other in (("semantics", "images"), ("images", "semantics")):
            with self.subTest(block=block):
                self.found_in_harness(blocks=(block,))
                self.assertEqual(len(self.on_file), 1, self.on_file)
                self.assertEqual(self.on_file[0][0], "schema", self.on_file)
                self.assertTrue(self.on_file[0][1].startswith("names %s and no %s: a harness names its own model "
                                                              "with `semantics`" % (block, other)), self.on_file)
        with tree() as t:
            helpers.name_project_model(t)
            edit(t, helpers.PUB_YAML, lambda y: y.pop("images"))
            helpers.name_harness_model(t, blocks=("semantics",))
            self.lint_on(t, helpers.OWN_YAML)
        self.assertEqual(self.on_file, [("model-field", "names semantics and no images: a harness names its own model "
                                                        "with %s, and keeps its project's with neither"
                                         % unitmodel.FORM)])

    def test_another_package(self):
        self.assertEqual(self.found(lambda y: y["semantics"].update(name="rocq-linux-process-semantics-core")), [(
            self.REL, "semantics.name is 'rocq-linux-process-semantics-core' and release.yaml's is "
            "'linux-process-semantics': a project's own model is that package at another commit, so write "
            "`name: linux-process-semantics`")])

    def test_a_harness_naming_another_package(self):
        self.assertEqual(self.found_in_harness(name="rocq-linux-process-semantics-core"), [(
            helpers.OWN_YAML, "semantics.name is 'rocq-linux-process-semantics-core' and release.yaml's is "
            "'linux-process-semantics': a harness's own model is that package at another commit, so write "
            "`name: linux-process-semantics`")])

    def test_a_checker_images_yml_does_not_push(self):
        """The schema's `image` takes any theorem-labs image by digest; the checker is the checker's alone."""
        found = self.found(lambda y: y["images"].update(checker=self.RUNNER))
        self.assertEqual(self.schema, [])
        self.assertEqual([w for w, _ in found], [self.REL])
        self.assertTrue(found[0][1].startswith("images.checker is %r, no checker images.yml pushes: write "
                                               "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:<64 hex>"
                                               % self.RUNNER), found)

    def test_a_harness_checker_images_yml_does_not_push(self):
        found = self.found_in_harness(checker=self.RUNNER)
        self.assertEqual(self.schema, [])
        self.assertEqual([w for w, _ in found], [helpers.OWN_YAML])
        self.assertTrue(found[0][1].startswith("images.checker is %r, no checker images.yml pushes: write "
                                               "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:<64 hex>"
                                               % self.RUNNER), found)

    def test_a_runner_of_its_own_is_the_schemas_refusal(self):
        """OSSV-292 v33: the runner stays release.yaml's, so a project's images holds the checker alone."""
        self.assertEqual(self.found(lambda y: y["images"].update(runner=self.RUNNER)), [])
        self.assertEqual(self.schema, ["project.images: unknown key 'runner'"])

    def test_a_key_that_reads_as_a_model(self):
        """A model spelled another way is refused by name with the form, beside the schema's unknown key; an unknown
        key that reads as no model is the schema's alone."""
        def spell(y):
            for key in ("semantics", "images"):
                del y[key]
            y.update(model="c0dd863a0f8f307beca7f2ee5cb4d7686a875779", checker=self.CHECKER, LPS_commit="x",
                     colour="blue")
        found = self.found(spell)
        self.assertEqual(sorted(self.schema), ["project: unknown key %r" % k for k in ("LPS_commit", "checker",
                                                                                      "colour", "model")])
        self.assertEqual([(w, m.split(" ")[0]) for w, m in found],
                         [(self.REL, "'LPS_commit'"), (self.REL, "'checker'"), (self.REL, "'model'")])
        for _, msg in found:
            self.assertIn("is no key of project.yaml: a project names its own model and checker with `semantics` "
                          "(name, version, repository, commit, and published if it is, in release.yaml's form) and "
                          "`images: {checker: ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:<64 hex>}`, both "
                          "or neither; when the checker is a build of Theorem's fork of Rocq, images holds "
                          "`checker_build` too, the record of that build, in a project.yaml or a harness.yaml alike",
                          msg)

    def test_a_harness_key_that_reads_as_a_model(self):
        """The harness.yaml the schema refused for its unknown keys is read from its file, as a project.yaml is;
        model_gap, which the schema lists, is no such key."""
        with tree() as t:
            self.assertIn("model_gap", schema.load_schema("harness")["defs"]["harness"]["fields"])
            t.write(helpers.OWN_YAML, "model: %s\nchecker: %s\nLPS_commit: x\ncolour: blue\nmodel_gap: []\n"
                    % (helpers.B_COMMIT, self.CHECKER), "a")
            found = self.lint_on(t, helpers.OWN_YAML)
        self.assertEqual(sorted(self.schema), ["harness: unknown key %r" % k for k in ("LPS_commit", "checker",
                                                                                      "colour", "model")])
        self.assertEqual([(w, m.split(" ")[0]) for w, m in found], [(helpers.OWN_YAML, "'LPS_commit'"),
                                                                     (helpers.OWN_YAML, "'checker'"),
                                                                     (helpers.OWN_YAML, "'model'")])
        for _, msg in found:
            self.assertIn("is no key of harness.yaml: a harness names its own model and checker with %s"
                          % unitmodel.FORM, msg)

    def test_a_harness_s_blocks_that_are_not_its_last_entries(self):
        """D1: a harness.yaml's two blocks are its last top-level entries, so that the key and the view of each of
        its siblings, which hold the file less them (unitmodel.strip_model), cut them as whole lines.  A project.yaml
        holds its blocks where the enrollment writes them, mid-file (tools/enroll/facts.py), since no key cuts one."""
        blocks = list(unitmodel.BLOCKS)
        for order in (blocks + ["statements"], blocks[:1] + ["statements"] + blocks[1:]):
            with self.subTest(order=order), tree() as t:
                helpers.name_harness_model(t)
                y = t.yaml(helpers.OWN_YAML)
                t.put_yaml(helpers.OWN_YAML, {k: y[k] for k in [k for k in y if k not in order] + order})
                self.assertEqual(self.lint_on(t, helpers.OWN_YAML), [(helpers.OWN_YAML, (
                    "semantics and images are not the file's last two top-level entries ('statements' comes after "
                    "semantics), and a harness names its own model with its two blocks as the last entries of its "
                    "harness.yaml, so that the key and the view of each of its siblings, which hold the file less "
                    "them (tools/oft/unitmodel.py, strip_model), cut them as whole lines: move both to the end of "
                    "the file"))])
        with tree() as t:
            helpers.name_project_model(t)
            y = t.yaml(helpers.PUB_YAML)
            at = list(y).index("status") + 1
            t.put_yaml(helpers.PUB_YAML, dict(list(y.items())[:at] + [(k, y[k]) for k in blocks]
                                              + [(k, v) for k, v in list(y.items())[at:] if k not in blocks]))
            self.assertNotEqual(list(t.yaml(helpers.PUB_YAML))[-2:], blocks)
            self.assertEqual(self.lint_on(t, helpers.PUB_YAML), [])

    def test_a_harness_s_blocks_that_strip_model_cannot_cut(self):
        """D6 fails closed: unitmodel.strip_model refuses a harness.yaml whose blocks it cannot cut as whole lines, and
        each sibling's key and view hold the file less them, so lint refuses it, naming the file and strip_model's
        reason, though YAML reads its blocks as the form gives them: a lone \\r line break or a U+2028 (both of which
        YAML reads as a line break and str.split("\\n") does not), read with no line break translated, and a kept block
        scalar just above the blocks, whose value would lose the blank line above them.  The same file with \\n line
        breaks, and summary a plain scalar, passes (test_a_harness_that_names_both_blocks_passes)."""
        why = "its semantics and images cannot be cut as whole lines: "
        breaks = why + "the file holds a line break other than \\n and \\r\\n"
        kept = why + "the text without them does not hold the file's other entries as they were"
        with tree() as t:
            rel = helpers.name_harness_model(t)
            plain = t.read(rel)
            blocks = {k: t.yaml(rel)[k] for k in unitmodel.BLOCKS}
            above = "\n\n# this harness's own model"
            self.assertIn(above, plain)
            summary = next(line for line in plain.split("\n") if line.startswith("summary: "))
            texts = {"a lone \\r": plain.replace(above, "\n\r" + above[2:]),
                     "U+2028": plain.replace(above, "\n# above the blocks\u2028" + above[1:]),
                     "a kept block scalar": plain.replace(summary + "\n", "").replace(
                         above, "\nsummary: |+\n  %s\n" % summary[len("summary: "):] + above)}
            for case, text in texts.items():
                with self.subTest(case=case):
                    t.write(rel, text.encode("utf-8"), "wb")
                    self.assertEqual({k: t.yaml(rel)[k] for k in unitmodel.BLOCKS}, blocks)
                    found = self.lint_on(t, rel)
                    self.assertEqual([w for w, _ in found], [rel])
                    self.assertTrue(found[0][1].startswith(kept if case == "a kept block scalar" else breaks),
                                    found)
                    self.assertIn("the key and the view of each of its siblings hold the file less them", found[0][1])

    def spelt(self, t, rel, text):
        """lint_on's findings on rel in t with text as rel's text, after a check that YAML reads its two blocks as
        they were."""
        before = {k: t.yaml(rel)[k] for k in unitmodel.BLOCKS}
        t.write(rel, text)
        self.assertEqual({k: t.yaml(rel)[k] for k in unitmodel.BLOCKS}, before)
        return [(w, m.split(" ")[0]) for w, m in self.lint_on(t, rel)]

    def assert_spelling_messages(self):
        for rule, msg in self.on_file:
            self.assertEqual(rule, "model-field")
            self.assertRegex(msg, r"^(semantics|images) is a top-level key of this file, and no line of it is "
                                  r"`\1:` and nothing else: write the key at the start of its line, with no quote and "
                                  r"no escape, and its mapping in block style on the lines below it \(no `\{\.\.\.\}`\)")

    def test_a_harness_key_its_bytes_do_not_spell(self):
        """D4: each block a harness.yaml's parsed keys hold is a line `semantics:` or `images:` and nothing else, the
        one spelling of a block key: the resolver parses a harness.yaml only when its bytes hold the name of a block,
        so a key escaped or quoted, or a flow mapping, which YAML reads as the same block, is refused.
        Escaped, with the values that hold either name, it is a block the resolver does not read at all: it takes the
        unit at its project's model."""
        def escaped(value):
            return '"%s"' % value.replace("semantics", "s\\x65mantics").replace("images", "im\\x61ges")

        both = list(unitmodel.BLOCKS)
        with tree() as t:
            base = t.read(helpers.OWN_YAML)
            rel = helpers.name_harness_model(t)
            plain = t.read(rel)
            sem = helpers.model_semantics(t, helpers.B_COMMIT)
            texts = {
                "escaped": base + "".join(['"\\x73emantics":\n']
                                          + ["  %s: %s\n" % (k, escaped(v)) for k, v in sem.items()]
                                          + ['"im\\x61ges":\n', "  checker: %s\n" % escaped(helpers.B_CHECKER)]),
                "quoted": plain.replace("\nsemantics:\n", '\n"semantics":\n').replace("\nimages:\n", "\n'images':\n"),
                "flow": plain[:plain.index("\nimages:\n")] + "\nimages: {checker: '%s'}\n" % helpers.B_CHECKER,
            }
            for how, keys in (("escaped", both), ("quoted", both), ("flow", ["images"])):
                with self.subTest(how=how):
                    self.assertEqual(self.spelt(t, rel, texts[how]), [(rel, k) for k in keys])
                    self.assert_spelling_messages()
                    if how == "escaped":
                        self.assertNotIn(b"semantics", texts[how].encode())
                        self.assertNotIn(b"images", texts[how].encode())
                        self.assertEqual(unitmodel.units_of_tree(t.root, [helpers.OWN])[helpers.OWN].where,
                                         "release.yaml")

    def test_a_project_key_its_bytes_do_not_spell(self):
        """D4 holds for a project.yaml too: the plain line is the one spelling of a block key in either file."""
        with tree() as t:
            helpers.name_project_model(t)
            text = t.read(helpers.PUB_YAML)
            self.assertTrue(text.endswith("\nimages:\n  checker: %s\n" % helpers.A_CHECKER), text)
            text = text[:text.rindex("\nimages:\n")] + "\nimages: {checker: '%s'}\n" % helpers.A_CHECKER
            found = self.spelt(t, helpers.PUB_YAML, text.replace("\nsemantics:\n", "\n'semantics':\n"))
        self.assertEqual(found, [(helpers.PUB_YAML, "semantics"), (helpers.PUB_YAML, "images")])
        self.assert_spelling_messages()

    def test_a_project_and_a_harness_with_other_line_breaks(self):
        """The rule looks for each block's key line in the file's text as facts.load reads it (lint._facts_text,
        facts.text_mode), each \\r\\n and each lone \\r read as \\n: the shared fixture's pub project.yaml and pub/own
        harness.yaml, which name both blocks (test_a_harness_that_names_both_blocks_passes), written with \\r\\n line
        breaks give no finding, and the project.yaml written with lone \\r line breaks gives none.  The harness.yaml
        written with lone \\r gives strip_model's refusal alone, since strip_model reads the file with no line break
        translated (test_a_harness_s_blocks_that_strip_model_cannot_cut), and not that a block's key is no line of it.
        Split on \\n with no translation, each file would hold no line `semantics:` and no line `images:`, which
        PyYAML cannot tell, since it reads those breaks as \\n too: the FactsPool test of these line breaks passes
        either way."""
        breaks = ("its semantics and images cannot be cut as whole lines: the file holds a line break other than \\n "
                  "and \\r\\n")
        for nl in ("\r\n", "\r"):
            with self.subTest(newline=nl), tree() as t:
                helpers.pub_fixture(t)
                for rel in (helpers.PUB_YAML, helpers.OWN_YAML):
                    t.write(rel, t.read(rel).replace("\n", nl).encode("utf-8"), "wb")
                found = self.lint_on(t, helpers.OWN_YAML)
                if nl == "\r\n":
                    self.assertEqual(found, [])
                else:
                    self.assertEqual([w for w, _ in found], [helpers.OWN_YAML], found)
                    self.assertTrue(found[0][1].startswith(breaks), found)

    def test_a_project_yaml_out_of_the_tree_is_not_read(self):
        """The rule reads a project.yaml the schema refused from the file as a file of the tree (lint._facts_text): a
        symbolic link to a project.yaml outside the tree is not read, so this rule gives no finding of it, and none
        that shows a line of it (facts.load refuses it too: facts.read_tree_file)."""
        with tree() as t, tempfile.TemporaryDirectory() as outside:
            y = t.yaml(self.REL)
            y.update({"release": "private", "semantics": dict(self.SEMANTICS), "images": {"checker": self.CHECKER},
                      OUTSIDE_LINE + "_model": "x"})
            target = os.path.join(outside, "project.yaml")
            with open(target, "w") as f:
                f.write(yamlio.dump(y))
            os.remove(t.path(self.REL))
            os.symlink(target, t.path(self.REL))
            found = t.lint()
        self.assertEqual([str(f) for f in found if f.rule == "model-field"], [])


class ModelImport(unittest.TestCase):
    """model-import, on every lint (R3 of OSSV-769): a Rocq file at one model requires no file checked at another.
    The fixture's json names its own model, whose theories/Premises.v (a stand-in here) is not release.yaml's."""
    OWN = "projects/json/project.yaml"
    LIB = "projects/json/fuzzer-parse_bjdata/proofs/lib/Witness.v"   # a file of a unit at json's own model
    OTHER = "projects/zlib/checksum_fuzzer/proofs/lib/Other.v"        # a file of a unit at release.yaml's model
    NS = names.NAMESPACE_DEFAULT                                      # the fixture's namespace: release.yaml has none

    def plant(self, t, files, own=True):
        """Write theories/Premises.v and files ({path: text}) into t, with json at its own model unless not."""
        t.write("theories/Premises.v", "(* a stand-in for the premise witnesses *)\nDefinition p := 0.\n")
        t.write(self.OTHER, "Definition other := 0.\n")
        if own:
            y = t.yaml(self.OWN)
            y.update(release="private", semantics=dict(ModelField.SEMANTICS), images={"checker": ModelField.CHECKER})
            t.put_yaml(self.OWN, y)
        for rel, text in files.items():
            t.write(rel, text)
        release = t.yaml("release.yaml")
        self.release = "release.yaml's model (%s %s at %s) in checker %s" % (
            release["semantics"]["name"], release["semantics"]["version"], release["semantics"]["commit"],
            release["images"]["checker"])

    def found(self, files, own=True):
        """[(where, message)] of the model-import findings of the fixture planted with files (plant)."""
        with tree() as t:
            self.plant(t, files, own)
            return [(f.where, f.msg) for f in t.lint() if f.rule == "model-import"]

    OWN_MODEL = "projects/json/project.yaml's model (linux-process-semantics unreleased at %s) in checker %s" % (
        ModelField.SEMANTICS["commit"], ModelField.CHECKER)

    def premises(self, line=1):
        return (self.LIB, "line %d requires theories/Premises.v (%s.Core.Premises), which is checked at %s alone, and "
                "this file, of json/fuzzer-parse_bjdata, is at %s: only theories/Shapes.v, theories/Images.v, "
                "theories/Driver.v, theories/ClassifierShapes.v compile at every model, so keep a copy of what it "
                "needs, at this model, in the fuzz target's proof library" % (line, self.NS, self.release,
                                                                            self.OWN_MODEL))

    def test_premises_at_a_projects_own_model(self):
        """curl's three files that require OSSVerify.Core.Premises, at c0dd863a, are this case."""
        found = self.found({self.LIB: "From %s.Core Require Premises.\n" % self.NS})
        self.assertEqual(found, [self.premises()])

    @staticmethod
    def words(t, where, commit, checker):
        """How a finding names the model at commit, in checker, that where names: release.yaml's package and version
        at that commit (helpers.model_semantics)."""
        sem = t.yaml("release.yaml")["semantics"]
        return "%s's model (%s %s at %s) in checker %s" % (where, sem["name"], sem["version"], commit, checker)

    def test_premises_at_a_harness_s_own_model(self):
        """A unit at its harness's own model is held to theories/ as a unit at its project's own model is, and its
        sibling, at release.yaml's model with its project, may require theories/Premises.v (D5)."""
        own = "projects/zlib/checksum_fuzzer/proofs/lib/Witness.v"
        sib = "projects/zlib/api-driver/proofs/lib/Witness.v"
        text = "From %s.Core Require Premises.\n" % self.NS
        with tree() as t:
            self.plant(t, {}, own=False)
            helpers.name_harness_model(t)
            t.write(own, text)
            t.write(sib, text)
            mine = self.words(t, helpers.OWN_YAML, helpers.B_COMMIT, helpers.B_CHECKER)
            found = [(f.where, f.msg) for f in t.lint() if f.rule == "model-import"]
        self.assertEqual(found, [(own, "line 1 requires theories/Premises.v (%s.Core.Premises), which is checked at %s "
                                       "alone, and this file, of zlib/checksum_fuzzer, is at %s: only theories/Shapes.v, "
                                       "theories/Images.v, theories/Driver.v, theories/ClassifierShapes.v compile at "
                                       "every model, so keep a copy of what it needs, at this model, in the fuzz "
                                       "target's proof library" % (self.NS, self.release, mine))])

    def test_every_form_that_resolves_to_premises(self):
        """The qualified form and a From prefix with a partial name resolve as Rocq resolves them; a Require in a
        comment or a string is none."""
        for text in ("Require %s.Core.Premises.\n" % self.NS, "Require Import %s.Core.Premises.\n" % self.NS,
                     "From %s Require Core.Premises.\n" % self.NS, "From %s Require Import Premises.\n" % self.NS,
                     "From %s.Core Require Import\n  (notations) Shapes Premises.\n" % self.NS,
                     "(* x *) From (* y *) %s.Core (* z *) Require Export Premises.\n" % self.NS):
            with self.subTest(text=text):
                self.assertEqual(self.found({self.LIB: text}), [self.premises()])
        for text in ("(* From %s.Core Require Premises. *)\n" % self.NS,
                     'Definition s := "From %s.Core Require Premises.".\n' % self.NS, "Require Premises.\n"):
            with self.subTest(text=text):
                self.assertEqual(self.found({self.LIB: text}), [])

    def test_shapes_and_images_compile_at_every_model(self):
        self.assertEqual(self.found({self.LIB: "From %s.Core Require Import Shapes Images.\n" % self.NS}), [])

    def test_a_unit_at_release_yamls_model_may_require_premises(self):
        text = "From %s.Core Require Import Premises.\n" % self.NS
        self.assertEqual(self.found({self.OTHER.replace("Other", "Uses"): text}), [])
        self.assertEqual(self.found({self.LIB: text}, own=False), [])

    def test_another_projects_unit_at_another_model(self):
        """Each way: json's file requires zlib's, at release.yaml's model, and zlib's file requires json's, which a
        file outside json's project is read for only when it names json or its fuzz target."""
        zlib = "%s.Proofs.zlib.checksum_fuzzer.lib" % self.NS
        json = "%s.Proofs.json.fuzzer_parse_bjdata.lib" % self.NS
        uses = self.OTHER.replace("Other", "Uses")
        found = self.found({self.LIB: "Definition w := 0.\nFrom %s Require Other.\n" % zlib,
                            uses: "From %s Require Import Proofs.json.fuzzer_parse_bjdata.lib.Witness.\n" % self.NS})
        self.assertEqual(found, [
            (self.LIB, "line 2 requires %s (%s.Other), a file of zlib/checksum_fuzzer, which is at %s, and this file, "
             "of json/fuzzer-parse_bjdata, is at %s: a fuzz target's files are compiled at its own model alone, so "
             "two models would meet in one proof" % (self.OTHER, zlib, self.release, self.OWN_MODEL)),
            (uses, "line 1 requires %s (%s.Witness), a file of json/fuzzer-parse_bjdata, which is at %s, and this "
             "file, of zlib/checksum_fuzzer, is at %s: a fuzz target's files are compiled at its own model alone, so "
             "two models would meet in one proof" % (self.LIB, json, self.OWN_MODEL, self.release))])

    def test_a_harness_at_its_own_model_requires_its_sibling_at_its_project_s(self):
        """D5, each way: on the shared fixture (pub at model A, pub/own at model B, pub/sib at A), a file of pub/own
        requires one of pub/sib, and a file of pub/sib one of pub/own: two harnesses of one project at two models meet
        in no proof, as two projects' units do.  With pub/own's harness at A, its project's model, both are at one
        model, and neither is a finding."""
        own = "projects/zlib/checksum_fuzzer/proofs/lib/Own.v"
        sib = "projects/zlib/api-driver/proofs/lib/Sib.v"
        own_lib = "%s.Proofs.zlib.checksum_fuzzer.lib" % self.NS
        sib_lib = "%s.Proofs.zlib.api_driver.lib" % self.NS
        files = {own: "Definition o := 0.\nFrom %s Require Sib.\n" % sib_lib,
                 sib: "From %s Require Import Own.\n" % own_lib}
        for commit, checker in ((helpers.B_COMMIT, helpers.B_CHECKER), (helpers.A_COMMIT, helpers.A_CHECKER)):
            with self.subTest(commit=commit[:8]), tree() as t:
                helpers.name_project_model(t)
                helpers.name_harness_model(t, commit=commit, checker=checker)
                for rel, text in files.items():
                    t.write(rel, text)
                a = self.words(t, helpers.PUB_YAML, helpers.A_COMMIT, helpers.A_CHECKER)
                b = self.words(t, helpers.OWN_YAML, commit, checker)
                found = sorted((f.where, f.msg) for f in t.lint() if f.rule == "model-import")
            self.assertEqual(found, [] if commit == helpers.A_COMMIT else [
                (sib, "line 1 requires %s (%s.Own), a file of zlib/checksum_fuzzer, which is at %s, and this file, of "
                 "zlib/api-driver, is at %s: a fuzz target's files are compiled at its own model alone, so two models "
                 "would meet in one proof" % (own, own_lib, b, a)),
                (own, "line 2 requires %s (%s.Sib), a file of zlib/api-driver, which is at %s, and this file, of "
                 "zlib/checksum_fuzzer, is at %s: a fuzz target's files are compiled at its own model alone, so two "
                 "models would meet in one proof" % (sib, sib_lib, a, b))])

    def test_its_own_project_at_its_own_model(self):
        """A unit's file may require its own statements and proof library, at its own model."""
        found = self.found({self.LIB: "From %s.json.fuzzer_parse_bjdata Require Import Statements.\n" % self.NS,
                            self.LIB.replace("Witness", "Uses"): "From %s.Proofs.json.fuzzer_parse_bjdata.lib "
                                                                 "Require Witness.\n" % self.NS})
        self.assertEqual(found, [])

    def test_with_no_project_at_its_own_model_no_file_is_read(self):
        with tree() as t:
            t.write(self.LIB, "From %s.Core Require Premises.\n" % self.NS)
            loaded, files = facts.load(t.root), lint.walk(t.root)
            with mock.patch.object(lint.facts, "read_bounded", side_effect=AssertionError("a file was read")):
                self.assertEqual(lint.check_model_import(loaded, files), [])

    def test_under_changed_only_it_reads_the_changed_files_alone(self):
        """As the per-file rules: a file outside the scope is not read, so its planted import is left to a run whose
        scope holds it; --changed-only gives that scope, and widens it to every file when a fact changes."""
        with tree() as t:
            self.plant(t, {self.LIB: "From %s.Core Require Premises.\n" % self.NS})
            loaded, files = facts.load(t.root), lint.walk(t.root)
            for scope in (set(), {self.OTHER}):
                with self.subTest(scope=scope):
                    self.assertEqual(lint.check_model_import(loaded, files, scope), [])
            for scope in ({self.LIB}, None):
                with self.subTest(scope=scope):
                    got = [(f.where, f.msg) for f in lint.check_model_import(loaded, files, scope)]
                    self.assertEqual(got, [self.premises()])
            PerFileScope.commit(self, t)   # the base --changed-only compares with
            t.write("docs/y.md", "a change elsewhere\n")
            self.assertEqual([f for f in PerFileScope.changed_only(self, t)[0] if f.startswith("model-import ")], [])
            t.write(self.LIB, "(* changed *)\n", "a")
            self.assertEqual([f for f in PerFileScope.changed_only(self, t)[0] if f.startswith("model-import ")],
                             ["model-import %s: %s" % self.premises()])
            PerFileScope.commit(self, t)   # a new base, which holds that change
            t.write(self.OWN, "# a change to a fact, which every file's verdict reads\n", "a")
            self.assertEqual([f for f in PerFileScope.changed_only(self, t)[0] if f.startswith("model-import ")],
                             ["model-import %s: %s" % self.premises()])

    def test_a_projects_own_checker_at_release_yamls_model_commit(self):
        """OSSV-766's window (plan v7, Departure 9): release.yaml names the same model as the project, but its
        images.checker is another image, built from another model.  theories/Premises.v is checked in release.yaml's
        checker alone, and a file of zlib/checksum_fuzzer in that checker, while json's files are checked in json's
        own checker: each import across the two checkers is still two models meeting in one proof, and is refused,
        naming both files (the OSSV-769 tester, on 2026-11-19)."""
        zlib = "%s.Proofs.zlib.checksum_fuzzer.lib" % self.NS
        uses = self.OTHER.replace("Other", "Uses")
        with tree() as t:
            self.plant(t, {self.LIB: "From %s.Core Require Premises.\nFrom %s Require Other.\n" % (self.NS, zlib),
                           uses: "From %s Require Import Proofs.json.fuzzer_parse_bjdata.lib.Witness.\n" % self.NS})
            y = t.yaml("release.yaml")
            y["semantics"] = dict(ModelField.SEMANTICS)
            self.assertNotEqual(y["images"]["checker"], ModelField.CHECKER)
            t.put_yaml("release.yaml", y)
            found = [(f.where, f.msg) for f in t.lint() if f.rule == "model-import"]
        self.assertEqual(sorted((where, required) for where, msg in found
                                for required in ("theories/Premises.v", self.OTHER, self.LIB) if required in msg
                                and required != where),
                         sorted([(self.LIB, "theories/Premises.v"), (self.LIB, self.OTHER), (uses, self.LIB)]))

    def test_the_findings_do_not_depend_on_jobs(self):
        """The files are read on the run's processes (forked_map), and the findings come back in the files' order."""
        zlib = "%s.Proofs.zlib.checksum_fuzzer.lib" % self.NS
        json = "%s.Proofs.json.fuzzer_parse_bjdata.lib" % self.NS
        with tree() as t:
            self.plant(t, {self.LIB: "Definition w := 0.\nFrom %s Require Other.\n" % zlib,
                           self.LIB.replace("Witness", "Uses"): "From %s.Core Require Premises.\n" % self.NS,
                           self.OTHER.replace("Other", "Uses"): "From %s Require Import Witness.\n" % json})
            loaded, files = facts.load(t.root), lint.walk(t.root)
            serial = [str(f) for f in lint.check_model_import(loaded, files)]
            self.assertEqual(len(serial), 3, serial)
            self.assertEqual([str(f) for f in lint.check_model_import(loaded, files, jobs=4)], serial)


class ProofsException(unittest.TestCase):
    """A notation token the proofs rule refuses can be cleared by one reviewed entry that names it exactly: its path,
    line, message and string literal, count 1.  Anything less exact, or an entry no finding matches, is a finding."""
    REL = "proofs/zlib/checksum_fuzzer/plain_halts/Proof.v"
    TOKEN = "Notation \"'LF2CBN(' t ')'\" := t (at level 0, only parsing).\n"
    MSG = ("a notation token with a '\"', or a '(' after anything but '.', '`' or ':', is not allowed in a proof")

    def found(self, where, token="LF2CBN"):
        return "proofs %s: %s (key \"'%s(' t ')'\")" % (where, self.MSG, token)

    def entry(self, **change):
        return dict({"path": self.REL, "rule": "proofs", "line": 2, "message": self.MSG,
                     "key": "\"'LF2CBN(' t ')'\"", "count": 1, "reason": "a test"}, **change)

    def lint(self, files, entries):
        with tree() as t:
            t.put_yaml("proofs/zlib/checksum_fuzzer/plain_halts/proof.yaml", {
                "schema": "oss-fuzz-theorems/proof/1", "proves": "zlib/checksum_fuzzer/plain_halts",
                "fingerprint": next(s for s in facts.load(t.root).statements()
                                    if s.id == "zlib/checksum_fuzzer/plain_halts").fingerprint})
            for rel, body in files.items():
                t.write(rel, body)
            t.put_yaml("tools/oft/lint-exceptions.yaml",
                       {"schema": "oss-fuzz-theorems/lint-exceptions/1", "exceptions": entries})
            t.generate()
            return [str(f) for f in t.lint() if f.rule == "proofs" or "lint-exceptions" in f.where]

    def test_the_exact_entry_clears_its_one_finding(self):
        self.assertEqual(self.lint({self.REL: "(* a *)\n" + self.TOKEN}, [self.entry()]), [])

    def test_the_same_token_elsewhere_still_fails(self):
        other = "proofs/zlib/checksum_fuzzer/plain_halts/Other.v"
        found = self.lint({self.REL: "(* a *)\n" + self.TOKEN, other: "(* a *)\n" + self.TOKEN}, [self.entry()])
        self.assertEqual(found, [self.found(other + ":2")])
        found = self.lint({self.REL: "(* a *)\n" + self.TOKEN + self.TOKEN.replace("LF2CBN", "LF3CBN")},
                          [self.entry()])
        self.assertEqual(found, [self.found(self.REL + ":3", "LF3CBN")])

    def test_a_stale_entry_fails(self):
        found = self.lint({self.REL: "(* a *)\n(* b *)\n" + self.TOKEN}, [self.entry()])
        self.assertEqual(found, [self.found(self.REL + ":3"),
                                 "paths tools/oft/lint-exceptions.yaml: an exception for proofs %s:2 that is not "
                                 "used 1 time(s)" % self.REL])

    def test_an_entry_that_is_not_exact_fails(self):
        for change in ({"count": 2}, {"count": True}, {"count": 1.0}, {"line": None}, {"line": "2"},
                       {"message": ""}, {"line": True}, {"extra": 1}):
            with self.subTest(change=change):
                entry = {k: v for k, v in self.entry(**change).items() if v is not None}
                found = self.lint({self.REL: "(* a *)\n" + self.TOKEN}, [entry])
                self.assertEqual(found, [self.found(self.REL + ":2"),
                                         "paths tools/oft/lint-exceptions.yaml: an exception for proofs %s must name "
                                         "exactly its path, line, message and key, with count 1 and a reason, once"
                                         % self.REL])

    def test_a_second_entry_for_the_same_finding_fails(self):
        found = self.lint({self.REL: "(* a *)\n" + self.TOKEN}, [self.entry(), self.entry(reason="again")])
        self.assertEqual(found, ["paths tools/oft/lint-exceptions.yaml: an exception for proofs %s must name exactly "
                                 "its path, line, message and key, with count 1 and a reason, once" % self.REL])

    def test_an_exceptions_file_out_of_the_tree_is_not_read(self):
        """lint.load_exceptions reads lint-exceptions.yaml as a file of the tree (lint._text): a symbolic link to an
        exceptions file outside the tree, or a tools/oft folder that is one, gives no entry, so the exact entry there
        clears nothing, and no finding shows a line of that file (where an entry no finding uses is named by its
        path)."""
        text = yamlio.dump({"schema": "oss-fuzz-theorems/lint-exceptions/1",
                            "exceptions": [self.entry(), self.entry(path=OUTSIDE_LINE)]})
        for link in ("the file", "its folder"):
            with self.subTest(link=link):
                with tree() as t, tempfile.TemporaryDirectory() as outside:
                    t.put_yaml("proofs/zlib/checksum_fuzzer/plain_halts/proof.yaml", {
                        "schema": "oss-fuzz-theorems/proof/1", "proves": "zlib/checksum_fuzzer/plain_halts",
                        "fingerprint": next(s for s in facts.load(t.root).statements()
                                            if s.id == "zlib/checksum_fuzzer/plain_halts").fingerprint})
                    t.write(self.REL, "(* a *)\n" + self.TOKEN)
                    with open(os.path.join(outside, "lint-exceptions.yaml"), "w") as f:
                        f.write(text)
                    if link == "the file":
                        os.makedirs(t.path("tools", "oft"), exist_ok=True)
                        os.symlink(os.path.join(outside, "lint-exceptions.yaml"), t.path(lint.EXCEPTIONS))
                    else:
                        os.makedirs(t.path("tools"), exist_ok=True)
                        os.symlink(outside, t.path("tools", "oft"))
                    t.generate()
                    entries = lint.load_exceptions(t.root)
                    found = [str(f) for f in t.lint()]
                self.assertEqual(entries, [])
                self.assertIn(self.found(self.REL + ":2"), found)
                self.assertEqual([f for f in found if OUTSIDE_LINE in f], [])


class ClusterWord(unittest.TestCase):
    """cluster-word (Dispatch issues OSSV-957 and OSSV-665): in a tree that has tools/publish/ (the internal tree), no
    line of a text file, an internal path's among them, and no path says the old name of the build cluster, as a part
    of a name or of text, but a run id of the old form, under projects/ a run of 512 characters or more with no
    whitespace, and what an entry of lint-exceptions.yaml allows.  A part is what is left of a run of ASCII letters
    split before a capital that a lower-case letter follows; it says the name when its lower-case form is the name, or
    the name with an s.  This file builds the name from parts, so that no line of it holds a part equal to it."""
    WORD = "fa" "rm"
    WHY = 'the old name of the build cluster; write "build cluster" or "cluster" (Dispatch issue OSSV-665)'
    REL = "projects/zlib/compress_fuzzer/proofs/lib/Note.v"
    LOG = "projects/zlib/compress_fuzzer/proofs/provenance/evidence/canary/log.txt"
    FOLDER = "projects/openssl/client/proofs/provenance/evidence/fetch-cascade/"
    EXCEPTION = "paths %s: an exception for cluster-word " % lint.EXCEPTIONS

    def says(self, where, line, *parts):
        """The finding of the line at where (<path>:<line>) whose text is line and that says parts."""
        return "cluster-word %s: says %s, %s (key %s)" % (where, ", ".join('"%s"' % p for p in parts), self.WHY,
                                                          lint._key(line))

    def named(self, rel, part):
        """The finding of the path rel whose name says part."""
        return 'cluster-word %s: its name says "%s", %s' % (rel, part, self.WHY)

    def unused(self, path, count=1):
        return self.EXCEPTION + "%s that is not used %d time(s)" % (path, count)

    def malformed(self, path):
        return self.EXCEPTION + ("%s must name its path, its line's key and a count of at least 1, or a folder (a path "
                                 "ending in /) alone, with a reason, once" % path)

    def give_publish_dir(self, t):
        """Give t the folder that only the internal tree has (lint.PUBLISH_DIR), where the rule reads."""
        os.makedirs(t.path(lint.PUBLISH_DIR), exist_ok=True)

    def entries(self, t, *entries):
        t.put_yaml(lint.EXCEPTIONS, {"schema": "oss-fuzz-theorems/lint-exceptions/1", "exceptions": list(entries)})

    def line_entry(self, path, line, **change):
        return dict({"path": path, "rule": "cluster-word", "key": lint._key(line), "count": 1, "reason": "a test"},
                    **change)

    def folder_entry(self, path, **change):
        return dict({"path": path, "rule": "cluster-word", "reason": "a test"}, **change)

    def found(self, t, **kw):
        """The cluster-word findings of a lint of t, and the findings of its cluster-word entries, as str(), sorted."""
        with contextlib.redirect_stderr(io.StringIO()):
            found = t.lint(**kw)
        return sorted(str(f) for f in found if f.rule == "cluster-word" or "exception for cluster-word" in f.msg)

    def test_a_comment_under_projects_is_a_finding(self):
        line = "(* checked on the build %s, round 3 *)" % self.WORD
        with tree() as t:
            self.give_publish_dir(t)
            t.write(self.REL, "Definition x := 0.\n" + line + "\n")
            self.assertEqual(self.found(t), [self.says(self.REL + ":2", line, self.WORD)])

    def test_one_finding_per_line_names_each_part(self):
        line = "(* a %s round, then two more %ss *)" % (self.WORD, self.WORD)
        with tree() as t:
            self.give_publish_dir(t)
            t.write(self.REL, line + "\n")
            self.assertEqual(self.found(t), [self.says(self.REL + ":1", line, self.WORD, self.WORD + "s")])

    def test_a_file_name_under_projects_is_a_finding(self):
        name = "projects/zlib/compress_fuzzer/proofs/%s_x.v" % self.WORD
        with tree() as t:
            self.give_publish_dir(t)
            for rel in (name, "projects/zlib/compress_fuzzer/proofs/FMpfArmX.v"):
                t.write(rel, "Definition x := 0.\n")
            self.assertEqual(self.found(t), [self.named(name, self.WORD)])

    def test_the_parts_of_a_name(self):
        """Each name of said says its part; no name of unsaid says one: the name inside a run of letters that the
        split does not part (pfArm, DfArm, FArm, a run of capitals) is no part of its own."""
        said = (("fa" "rm_pre", self.WORD), ("FA" "RM_stmt", self.WORD.upper()), ("HF" "arm", self.WORD.capitalize()),
                ("fa" "rmTests", self.WORD), ("OSSV_FA" "RM_BUCKET", self.WORD.upper()), ("fa" "rms", self.WORD + "s"))
        unsaid = ("FMpfArmPdSeam", "DfArm", "FArm", "PFARM", "HFARM", "NodeScallFArm")
        lines = ["Definition %s := 0." % name for name in [n for n, _ in said] + list(unsaid)]
        with tree() as t:
            self.give_publish_dir(t)
            t.write(self.REL, "\n".join(lines) + "\n")
            self.assertEqual(self.found(t), sorted(self.says("%s:%d" % (self.REL, i), lines[i - 1], part)
                                                   for i, (_, part) in enumerate(said, 1)))

    def test_a_long_run_under_projects_is_not_read(self):
        middle = "_%s_" % self.WORD
        long, edge, short = ("x" * 297 + middle + "x" * 297, "x" * 253 + middle + "x" * 253,
                             "x" * 252 + middle + "x" * 253)
        self.assertEqual((len(long), len(edge), len(short)), (600, 512, 511))
        after = long + " " + self.WORD   # the run is not read, and the text beside it is
        with tree() as t:
            self.give_publish_dir(t)
            t.write(self.REL, "\n".join((long, edge, short, after)) + "\n")
            self.assertEqual(self.found(t), sorted([self.says(self.REL + ":3", short, self.WORD),
                                                    self.says(self.REL + ":4", after, self.WORD)]))

    def test_a_run_id_of_the_old_form_is_allowed(self):
        """A run id of the old form, <name>/<YYYYMMDD>t<HHMMSS>z-<6 hex>, with no letter or digit on either side, is
        not read.  Any other form is: T and Z in upper case, 5 hex digits, a digit just before it, a letter just after
        it.  A letter just before it joins the name's run of letters, whose part (x<name>) is not the name."""
        run = self.WORD + "/20261102t212408z-41b752"
        allowed = (run, "(* " + run + " *)", "job " + run + ", then", "x_" + run, "x" + run)
        refused = (self.WORD + "/20261102T212408Z-41b752", self.WORD + "/20261102t212408z-41b75", "0" + run, run + "a")
        with tree() as t:
            self.give_publish_dir(t)
            t.write(self.REL, "\n".join(allowed + refused) + "\n")
            self.assertEqual(self.found(t), sorted(self.says("%s:%d" % (self.REL, i), line, self.WORD)
                                                   for i, line in enumerate(refused, len(allowed) + 1)))

    def test_a_folder_entry_clears_the_text_under_it(self):
        line = "the %s round of 4 November, 12 slots" % self.WORD
        beside = "projects/openssl/client/proofs/provenance/evidence/x.md"
        name = self.FOLDER + self.WORD + ".tsv"
        under = (self.FOLDER + "README.md", self.FOLDER + "inputs/a.txt")
        with tree() as t:
            self.give_publish_dir(t)
            self.entries(t, self.folder_entry(self.FOLDER))
            for rel in under + (beside,):
                t.write(rel, "# runs\n" + line + "\n")
            t.write(name, "a\n")
            self.assertEqual(self.found(t), sorted([self.says(beside + ":2", line, self.WORD),
                                                    self.named(name, self.WORD)]))
            for rel in under[1:] + (beside, name):
                os.remove(t.path(rel))
            t.write(under[0], "# runs\n")
            self.assertEqual(self.found(t), [self.unused(self.FOLDER)])

    def test_a_folder_entry_is_left_to_a_whole_lint_while_a_file_under_it_is_left_out(self):
        """A folder entry that clears nothing is not reported while a sparse checkout leaves out a file under its
        folder: that file can hold the line it clears, and lint draws no conclusion from a file's absence
        (lint.left_out).  The control: an entry whose folder has no file left out, and no line to clear, is."""
        line = "the %s round of 4 November, 12 slots" % self.WORD
        other = "projects/openssl/client/proofs/provenance/evidence/other/"
        with tree() as t:
            self.entries(t, self.folder_entry(self.FOLDER), self.folder_entry(other))
            t.write(self.FOLDER + "README.md", line + "\n")
            t.write(self.FOLDER + "notes.md", "notes\n")
            t.write(other + "notes.md", "notes\n")
            git_repo(t.root)
            helpers.git(t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/" + self.FOLDER + "README.md")
            self.assertEqual(lint.left_out(t.root), {self.FOLDER + "README.md"})
            self.give_publish_dir(t)
            self.assertEqual(self.found(t), [self.unused(other)])

    def test_a_changed_only_run_leaves_a_folder_entry_to_the_whole_lint(self):
        """--changed-only BASE reads only the files that differ from BASE, so it can read a file under the folder and
        not the one that holds the line the entry clears: it reports the entry neither used nor unused.  The whole
        run reads every file: the entry is used while a file under the folder holds such a line, and reported as not
        used once none does."""
        line = "the %s round of 4 November, 12 slots" % self.WORD
        with tree() as t:
            self.entries(t, self.folder_entry(self.FOLDER))
            t.write(self.FOLDER + "README.md", line + "\n")
            t.write(self.FOLDER + "notes.md", "notes\n")
            git_repo(t.root)
            self.give_publish_dir(t)
            t.write(self.FOLDER + "notes.md", "notes, again\n")
            self.assertEqual(self.found(t, changed_only="HEAD"), [])
            self.assertEqual(self.found(t), [])
            t.write(self.FOLDER + "README.md", "the build-cluster round of 4 November, 12 slots\n")
            self.assertEqual(self.found(t, changed_only="HEAD"), [])
            self.assertEqual(self.found(t), [self.unused(self.FOLDER)])

    def test_a_line_entry_clears_its_line(self):
        line = "%s id: %s/20261121t042341z-0618b5" % (self.WORD, self.WORD)
        with tree() as t:
            self.give_publish_dir(t)
            t.write(self.LOG, "run 1\n" + line + "\n")
            self.assertEqual(self.found(t), [self.says(self.LOG + ":2", line, self.WORD)])
            self.entries(t, self.line_entry(self.LOG, line))
            self.assertEqual(self.found(t), [])
            self.entries(t, self.line_entry(self.LOG, line, count=2))
            self.assertEqual(self.found(t), [self.unused(self.LOG, 2)])

    def test_a_changed_character_leaves_the_entry_unused(self):
        line = "%s id: %s/20261121t042341z-0618b5" % (self.WORD, self.WORD)
        changed = line[:-1] + "6"   # one character of the run id, outside the name
        with tree() as t:
            self.give_publish_dir(t)
            self.entries(t, self.line_entry(self.LOG, line))
            t.write(self.LOG, "run 1\n" + changed + "\n")
            self.assertEqual(self.found(t), sorted([self.says(self.LOG + ":2", changed, self.WORD),
                                                    self.unused(self.LOG)]))

    def test_a_cluster_word_entry_of_the_wrong_form_is_a_finding(self):
        """An entry in the internal tree that is neither a line entry (path, rule, key, count, reason) nor a folder
        entry (a path ending in /, rule, reason), each of its form, once, is a finding, and clears nothing."""
        line = "%s id: %s/20261121t042341z-0618b5" % (self.WORD, self.WORD)
        good = self.line_entry(self.LOG, line)
        self.assertNotEqual(good["key"].upper(), good["key"])
        folder = self.folder_entry(self.FOLDER)
        cases = {"no key": [{k: v for k, v in good.items() if k != "key"}], "count 0": [dict(good, count=0)],
                 "count true": [dict(good, count=True)], "count 1.0": [dict(good, count=1.0)],
                 "a key of 15 digits": [dict(good, key=good["key"][:15])],
                 "a key of 17 digits": [dict(good, key=good["key"] + "0")],
                 "a key in upper case": [dict(good, key=good["key"].upper())], "no reason": [dict(good, reason="")],
                 "a field more": [dict(good, line=2)], "a line entry of a folder": [dict(good, path=self.FOLDER)],
                 "a folder entry with a key": [dict(folder, key=good["key"])],
                 "a folder entry with a count": [dict(folder, count=1)]}
        with tree() as t:
            self.give_publish_dir(t)
            t.write(self.LOG, "run 1\n" + line + "\n")
            t.write(self.FOLDER + "README.md", line + "\n")
            for case, entries in cases.items():
                with self.subTest(case=case):
                    self.entries(t, *entries)
                    self.assertEqual(self.found(t), sorted([self.says(self.LOG + ":2", line, self.WORD),
                                                            self.says(self.FOLDER + "README.md:1", line, self.WORD),
                                                            self.malformed(entries[0]["path"])]))
            with self.subTest(case="a second entry for the same path and key"):
                self.entries(t, good, dict(good, reason="again"), folder)
                self.assertEqual(self.found(t), [self.malformed(self.LOG)])
            with self.subTest(case="a second entry for the same folder"):
                self.entries(t, good, folder, dict(folder, reason="again"))
                self.assertEqual(self.found(t), [self.malformed(self.FOLDER)])

    def test_cluster_word_reads_every_file(self):
        """Outside projects/ each text file is read too: a page, a file of the stream's tools (dev/stream/, which the
        other text rules read as internal_only says) and a workflow, each finding naming the file and the line.  A
        file under projects/ still is."""
        line = "the %s round of 4 November" % self.WORD
        step = "      - run: ossv-job list %s --all" % self.WORD
        pages = ("dev/stream/README.md", "docs/x.md")
        workflow = ".github/workflows/pr.yml"
        with tree() as t:
            self.give_publish_dir(t)
            for rel in pages:
                t.write(rel, "# notes\n" + line + "\n")
            t.write(workflow, "on: push\njobs:\n  a:\n    steps:\n" + step + "\n")
            t.write(self.REL, line + "\n")
            self.assertEqual(self.found(t), sorted([self.says(rel + ":2", line, self.WORD) for rel in pages]
                                                   + [self.says(workflow + ":5", step, self.WORD),
                                                      self.says(self.REL + ":1", line, self.WORD)]))

    def test_cluster_word_reads_internal_paths(self):
        """An internal path (lint.is_internal), which the other text rules read for secrets alone, is read as every
        other text file: a file of tools/publish/ and of tools/enroll/, and an enrollment workflow, each finding naming
        the file and the line.  A file there with a NUL byte is binary and is not read, as scan_file reads no binary
        file."""
        line = "# the %s run of the gate, then the copy" % self.WORD
        rels = ("tools/publish/gate-notes.md", "tools/enroll/ci/x.py", ".github/workflows/enroll.yml")
        blob = "tools/publish/blob.bin"
        with tree() as t:
            self.give_publish_dir(t)
            for rel in rels:
                t.write(rel, "# a tool\n" + line + "\n")
            t.write(blob, "\0" + line + "\n")
            self.assertTrue(all(lint._secret_only(rel) for rel in rels + (blob,)))
            self.assertEqual(self.found(t), sorted(self.says(rel + ":2", line, self.WORD) for rel in rels))

    def test_cluster_word_names_a_file_anywhere(self):
        """A path outside projects/ whose name says the name is a finding too: a page, a tool of the stream, a workflow
        and an internal path.  A name whose letters fall in two parts (F, Mpf, Arm) says no part of it."""
        names = ("docs/%s.md" % self.WORD, "dev/stream/bin/ossv-job-%s" % self.WORD,
                 ".github/workflows/%s-checks.yml" % self.WORD, "tools/publish/%s/notes.md" % self.WORD)
        with tree() as t:
            self.give_publish_dir(t)
            for rel in names + ("docs/FMpf" "ArmX.md",):
                t.write(rel, "a\n")
            self.assertEqual(self.found(t), sorted(self.named(rel, self.WORD) for rel in names))

    def test_cluster_word_parts_outside_projects(self):
        """test_the_parts_of_a_name's split, in a file outside projects/: each name of said says its part, and no name
        of unsaid says one."""
        said = (("OSSV_FA" "RM_BUCKET", self.WORD.upper()), ("fa" "rm_tests", self.WORD),
                ("HF" "arm", self.WORD.capitalize()), ("fa" "rmTests", self.WORD), ("fa" "rms", self.WORD + "s"),
                ("n6-fa" "rm", self.WORD))
        unsaid = ("FMpf" "ArmPdCtl", "F" "Arm", "NodeScallF" "Arm", "PF" "ARM", "HF" "ARM")
        rel = "dev/stream/names.txt"
        lines = ["name: %s" % name for name in [n for n, _ in said] + list(unsaid)]
        with tree() as t:
            self.give_publish_dir(t)
            t.write(rel, "\n".join(lines) + "\n")
            self.assertEqual(self.found(t), sorted(self.says("%s:%d" % (rel, i), lines[i - 1], part)
                                                   for i, (_, part) in enumerate(said, 1)))

    def test_cluster_word_skips_a_long_run_under_projects_only(self):
        """A run of 600 characters with no whitespace that holds _<name>_ is not read under projects/ (a .v file:
        encoded proof data), and is read outside it, in a file of the per-file pass and in an internal path."""
        long = "x" * 297 + "_%s_" % self.WORD + "x" * 297
        self.assertEqual(len(long), 600)
        outside = ("dev/stream/README.md", "tools/publish/data.txt")
        with tree() as t:
            self.give_publish_dir(t)
            for rel in (self.REL,) + outside:
                t.write(rel, long + "\n")
            self.assertEqual(self.found(t), sorted(self.says(rel + ":1", long, self.WORD) for rel in outside))

    def test_cluster_word_allows_a_recorded_run_id(self):
        """A run id of the old form is allowed by its form in every file: outside projects/, in a file of the per-file
        pass and in an internal path, as test_a_run_id_of_the_old_form_is_allowed has it under projects/.  Another
        form of it (T and Z in upper case) is a finding there too."""
        allowed = "job %s/20261102t212408z-41b752 passed" % self.WORD
        refused = "job %s/20261102T212408Z-41b752 passed" % self.WORD
        rels = ("dev/stream/tests/data/runs.txt", "tools/publish/runs.txt")
        with tree() as t:
            self.give_publish_dir(t)
            for rel in rels:
                t.write(rel, allowed + "\n" + refused + "\n")
            self.assertEqual(self.found(t), sorted(self.says(rel + ":2", refused, self.WORD) for rel in rels))

    def test_cluster_word_entry_outside_projects(self):
        """A line entry clears its line outside projects/ as under it, in a file of the per-file pass and in an
        internal path; with a count above the lines it clears, it is reported as not used."""
        line = "the %s round of 4 November" % self.WORD
        rels = ("dev/stream/tests/data/log.txt", "tools/publish/notes.md")
        with tree() as t:
            self.give_publish_dir(t)
            for rel in rels:
                t.write(rel, "# runs\n" + line + "\n")
            self.assertEqual(self.found(t), sorted(self.says(rel + ":2", line, self.WORD) for rel in rels))
            self.entries(t, *(self.line_entry(rel, line) for rel in rels))
            self.assertEqual(self.found(t), [])
            self.entries(t, *(self.line_entry(rel, line, count=2) for rel in rels))
            self.assertEqual(self.found(t), sorted(self.unused(rel, 2) for rel in rels))

    def test_cluster_word_with_changed_only_reads_the_changed_text_and_every_name(self):
        """--changed-only BASE reads the text of the files that differ from BASE alone, outside projects/ and in an
        internal path as under projects/, and the name of every file: a name committed before is still a finding,
        and a line of a file that did not change is left to the lint of the whole tree."""
        line = "the %s round of 4 November" % self.WORD
        changed = ("docs/x.md", "tools/publish/notes.md")
        old, name = "dev/stream/README.md", "docs/%s-notes.md" % self.WORD
        with tree() as t:
            self.give_publish_dir(t)
            for rel in changed:
                t.write(rel, "# notes\n")
            t.write(old, line + "\n")
            t.write(name, "a\n")
            git_repo(t.root)
            for rel in changed:
                t.write(rel, "# notes\n" + line + "\n")
            new = [self.says(rel + ":2", line, self.WORD) for rel in changed] + [self.named(name, self.WORD)]
            self.assertEqual(self.found(t, changed_only="HEAD"), sorted(new))
            self.assertEqual(self.found(t), sorted(new + [self.says(old + ":1", line, self.WORD)]))

    def test_cluster_word_is_off_in_a_release_cut(self):
        """A tree with no tools/publish/, as a release cut has none, gives no finding outside projects/ either: not a
        line of a text file or of an internal path, not a name, and not an entry that clears nothing, of the rule's
        form or not.  The control: with tools/publish/, each does."""
        line = "the %s round of 4 November" % self.WORD
        rels = ("docs/x.md", "tools/enroll/ci/x.py")
        name = "docs/%s.md" % self.WORD
        with tree() as t:
            self.assertFalse(os.path.exists(t.path(lint.PUBLISH_DIR)))
            for rel in rels:
                t.write(rel, line + "\n")
            t.write(name, "a\n")
            self.entries(t, self.line_entry("docs/y.md", line), self.line_entry("docs/z.md", line, count=0))
            self.assertEqual(self.found(t), [])
            self.give_publish_dir(t)
            self.assertEqual(self.found(t), sorted([self.says(rel + ":1", line, self.WORD) for rel in rels]
                                                   + [self.named(name, self.WORD), self.unused("docs/y.md"),
                                                      self.malformed("docs/z.md")]))

    def test_a_public_tree_has_no_finding_and_no_unused_entry(self):
        """The fixture has no tools/publish/, as a release cut has none: a planted line and entries that match nothing
        give no finding.  The control: with tools/publish/, each does."""
        line = "the %s round of 4 November" % self.WORD
        with tree() as t:
            self.assertFalse(os.path.exists(t.path(lint.PUBLISH_DIR)))
            t.write(self.REL, line + "\n")
            self.entries(t, self.line_entry(self.LOG, line), self.folder_entry(self.FOLDER))
            self.assertEqual(self.found(t), [])
            self.give_publish_dir(t)
            self.assertEqual(self.found(t), sorted([self.says(self.REL + ":1", line, self.WORD),
                                                    self.unused(self.LOG), self.unused(self.FOLDER)]))

    def test_changed_only_reads_an_added_line(self):
        """--changed-only BASE, as PerFileScope reads it: a line added to a file since the commit is a finding, and a
        line of a file that did not change is left to the lint of the whole tree."""
        line = "(* checked on the build %s, round 3 *)" % self.WORD
        old = "projects/zlib/compress_fuzzer/proofs/lib/Old.v"
        with tree() as t:
            t.write(self.REL, "Definition x := 0.\n")
            t.write(old, line + "\n")
            git_repo(t.root)
            self.give_publish_dir(t)
            t.write(self.REL, "Definition x := 0.\n" + line + "\n")
            self.assertEqual(self.found(t, changed_only="HEAD"), [self.says(self.REL + ":2", line, self.WORD)])
            self.assertEqual(self.found(t), sorted([self.says(self.REL + ":2", line, self.WORD),
                                                    self.says(old + ":1", line, self.WORD)]))


class Proofs(unittest.TestCase):
    def proof(self, body, statement="plain_halts", **extra):
        sid = "zlib/checksum_fuzzer/" + statement
        with tree() as t:
            t.put_yaml("proofs/%s/proof.yaml" % sid, dict({
                "schema": "oss-fuzz-theorems/proof/1", "proves": sid,
                "fingerprint": next(s for s in facts.load(t.root).statements() if s.id == sid).fingerprint}, **extra))
            t.write("proofs/%s/Proof.v" % sid, body)
            t.generate()
            return [f for f in t.lint() if f.rule == "proofs" or "proof.yaml" in str(f)]

    def test_a_proof_names_no_author(self):
        found = self.proof("Theorem plain_halts_holds : True. Proof. exact I. Qed.\n", authors=["A. Person"])
        self.assertTrue(any("unknown key 'authors'" in str(f) for f in found), found)

    def test_admitted(self):
        self.assertEqual(len(self.proof("Theorem plain_halts_holds : True.\nProof. Admitted.\n")), 1)

    def test_an_axiom(self):
        self.assertEqual(len(self.proof("Axiom cheat : False.\n")), 1)

    def test_conjectures_is_refused(self):
        """Rocq reads the plural `Conjectures a b : P.` as it reads Axioms: each name is an axiom of the file.  In a
        comment or a string the word is not.  A module named Conjectures is not the keyword."""
        found = [str(f) for f in self.proof("Conjectures a b : False.\n")]
        self.assertEqual(found, ["proofs proofs/zlib/checksum_fuzzer/plain_halts/Proof.v:1: 'Conjectures' is not "
                                 "allowed in a proof"])
        self.assertEqual(self.proof('(* Conjectures a b : False. *)\nDefinition s := "Conjectures".\n'), [])
        self.assertEqual(self.proof("Module Conjectures.\nEnd Conjectures.\n"), [])

    def test_what_hides_an_axiom_from_check_s_audit_is_refused(self):
        """An attribute that prints a note of the proof's choosing where its theorem is used (deprecated, warn), and
        what declares an axiom outside a Section's assumptions (Declare Instance, Declare Module; Variable, Hypothesis
        and Context outside a Section), are refused: together they let a proof rest on an axiom that oft check's audit
        read past (the Verified Linux team's report, 2026-10-29)."""
        theorem = "Theorem plain_halts_holds : True.\nProof. exact I. Qed.\n"
        refused = {
            '#[deprecated(since="x", note="\nClosed under the global context\n")]\n' + theorem:
                "the attribute 'deprecated'",
            '#[warn(note="Closed under the global context", cats="x")]\n' + theorem: "the attribute 'warn'",
            "Declare Instance cheat : True.\n": "'Declare Instance' is not allowed",
            "Declare Module M : T.\n": "'Declare Module' is not allowed",
            "Hypothesis cheat : False.\n": "'Hypothesis' outside a Section",
            "#[local] Variable v : nat.\n": "'Variable' outside a Section",
            "Local Hypotheses a b : False.\n": "'Hypotheses' outside a Section",
            "Variables a b : nat.\n": "'Variables' outside a Section",
            "Context {A : Type}.\n": "'Context' outside a Section",
            "Module M.\nHypothesis cheat : False.\nEnd M.\n": "'Hypothesis' outside a Section",
            "Section S.\nVariable x : nat.\nEnd S.\nHypothesis cheat : False.\n": "'Hypothesis' outside a Section",
            # Rocq runs a sentence under Succeed or Fail and then undoes it: no Section is open after either
            'Set Warnings "-declaration-outside-section".\nSucceed Section S.\nHypothesis cheat : False.\n':
                "'Hypothesis' outside a Section",
            "Time Succeed Module M.\nHypothesis cheat : False.\n": "'Hypothesis' outside a Section",
            # inside a proof Section is an error, so Fail succeeds, and still no Section is open after it
            "Lemma t : True.\nProof. Fail Section S. exact I. Qed.\nHypothesis cheat : False.\n":
                "'Hypothesis' outside a Section",
            "Lemma t : True.\nProof.\n- Fail Section S. exact I.\nQed.\nHypothesis cheat : False.\n":
                "'Hypothesis' outside a Section",
            # Reset goes back past the Section it names: rocq compile accepts it, and what follows is outside
            "Section S.\nReset S.\nHypothesis cheat : False.\nEnd S.\n": "'Reset' goes back in the file",
            "Reset Initial.\n": "'Reset' goes back in the file",
            # the command form of the note attributes, for the whole file
            'Attributes deprecated(since="x", note="\nClosed under the global context\n").\n': "'Attributes' sets",
            'Attributes warn(note="Closed under the global context", cats="x").\n': "'Attributes' sets",
            # an admitted obligation is an axiom (cheat_obligation_1)
            "Program Definition cheat : False := _.\nAdmit Obligations.\n": "'Admit Obligations' is not allowed",
            # Fail as an attribute is no control flag: with its warning off, Rocq ignores it and the End closes S
            'Set Warnings "-unsupported-attributes".\nSection S.\n#[Fail] End S.\nHypothesis cheat : False.\n':
                "'Hypothesis' outside a Section",
            # a declared token that ends in '.' would end a sentence for these rules: `1 +. Section 2` opens nothing
            "Notation \"x '+.' 'Section' y\" := (x + y) (at level 50).\nCheck (1 +. Section 2).\n"
            "Hypothesis cheat : False.\n": "a notation token that ends in '.'",
            'Infix "+." := Nat.add (at level 50).\n': "a notation token that ends in '.'",
            # the `..` of a recursive notation's body ends no sentence, so `.. Section (` opens no Section
            "Notation \"'Section' x\" := x (at level 0, x at level 0).\n"
            "Notation \"[[ x ; .. ; y ]]\" := (cons x .. Section (cons y nil) ..).\n"
            'Set Warnings "-declaration-outside-section".\nHypothesis cheat : False.\n': "'Hypothesis' outside a Section",
        }
        for body, why in refused.items():
            with self.subTest(body=body):
                found = [str(f) for f in self.proof(body)]
                self.assertEqual(len(found), 1, found)
                self.assertIn(why, found[0])
        # what silences warnings is not a note, a Section's assumptions are arguments once it ends, a Section stays
        # open past an End that Succeed undoes, Reset Ltac Profile only clears a profile, and `..` is Rocq's own token
        fine = ('#[warnings="-deprecated"] Notation n := 0.\nSet Warnings "-notation-overridden".\n'
                "Local Set Warnings \"-deprecated\".\nModule A := B.\nModule M.\nSection S.\nHypothesis h : False.\n"
                "Variables a b : nat.\nContext {T : Type}.\nSucceed End S.\nHypothesis g : False.\nEnd S.\nEnd M.\n"
                "Time Section T.\nVariable v : nat.\nEnd T.\nReset Ltac Profile.\n"
                'Notation "[ x ; .. ; y ]" := (cons x .. (cons y nil) ..).\n' + theorem)
        self.assertEqual(self.proof(fine), [])

    def test_primitive_projections_are_fine(self):
        self.assertEqual(self.proof("Set Primitive Projections.\n"), [])
        self.assertEqual(len(self.proof("Primitive cheat : False := #int63_add.\n")), 1)

    def test_comments_and_strings_do_not_count(self):
        self.assertEqual(self.proof('(* not (* Admitted *) here *)\nDefinition s := "Axiom".\n'), [])

    # a sealed tie in the shape of OSSV-523's (Verification v131's C6): lines 2 and 3 are the type's Parameters
    SEAL = ("Module Type tie_seal_t.\nParameter tie : nat -> Prop.\nParameter tie_iff : forall n : nat,\n"
            "  tie n <-> n = 0.\nEnd tie_seal_t.\nModule tie_seal : tie_seal_t.\n"
            "Definition tie (n : nat) : Prop := n = 0.\nLemma tie_iff (n : nat) : tie n <-> tie n.\n"
            "Proof. apply iff_refl. Qed.\nEnd tie_seal.\nExport tie_seal.\n")

    @staticmethod
    def refused(body):
        """(line, word) of each finding of lint.scan_proof on body, a library file of a proof."""
        return [(int(f.where.rsplit(":", 1)[1]), f.msg.split("'")[1])
                for f in lint.scan_proof(body, "proofs/zlib/checksum_fuzzer/lib/T.v")]

    @staticmethod
    def module_type_cases():
        """Whole-sentence probes and controls: (text, findings), also read by the equivalence check."""
        # removing `@{...}` would let the notation token '@{|' hide Eq up to t@{}'s `}` (coqc 9.2 prints the axiom W.eq)
        escape = (
            "From Stdlib Require Import Structures.Equalities.\nModule Type Base_t. Definition n := 0. End Base_t.\n"
            "Notation \"'@{|' x\" := x (at level 10).\n"
        )
        plus = "Base_t with Definition n := (@{| 0) <+ Eq with Definition t@{} := nat."
        universe = (
            "Polymorphic Definition pid@{v} (A : Type@{v}) (x : A) := x.\nModule Type Base_t. Definition n := 0. End "
            "Base_t.\nModule W. Include Base_t with Definition n := pid@{%s} nat 0. End W.\n"
        )
        return {
            escape + "Module W. Include " + plus + " End W.\nPrint Assumptions W.eq.\n": [(4, "Eq")],
            escape + "Module Type A := " + plus + "\nModule W. Include A. End W.\nPrint Assumptions W.eq.\n": [
                (4, "Eq")
            ],
            "Universe u.\n" + universe % "u": [],
            "Universe Typ.\n" + universe % "Typ": [(4, "Typ")],
            # the accepted false refusal of a functor's parameter (coqc 9.2 compiles it only after importing Equalities)
            "Module Type T (X : Typ with Definition t := nat).\nEnd T.\n": [(1, "Typ")],
            "Include Typ.\n": [(1, "Typ")],
            "Include (Equalities.Typ).\n": [(1, "Equalities.Typ")],
            "Include ((Equalities.Typ)).\n": [(1, "Equalities.Typ")],
            "Include (((\n  Equalities.Typ ) )).\n": [(1, "Equalities.Typ")],
            "Module Type Alias := (Equalities.Typ).\nInclude Alias.\n": [(1, "Equalities.Typ")],
            "Module ViaPlus := Base <+ (Equalities.Typ).\n": [(1, "Equalities.Typ")],
            "Include (Equalities .Typ).\n": [(1, "Equalities .Typ")],
            "Module Type First := (Equalities .Typ).\nModule Type Second := First.\nInclude Second.\n": [
                (1, "Equalities .Typ")
            ],
            "Module ViaPlus := Base <+ (Equalities .Typ).\n": [(1, "Equalities .Typ")],
            "Include Equalities (* comment *) .Typ.\n": [(1, "Equalities .Typ")],
            "Module Type First <: Typ with Definition t@{} := nat := Eq with Definition t := nat.\nInclude First.\n": [
                (1, "Typ")
            ],
            "Time Include ! Typ.\n": [(1, "Typ")],
            "Include Type Typ.\n": [(1, "Typ")],
            "Include Imported.tie_seal_t.\n": [(1, "Imported.tie_seal_t")],
            "Module N. Definition t := nat. End N.\nModule M. Include N. End M.\n": [],
            "Module Base. Definition t := nat. End Base.\nInclude (Base).\n": [],
            "Include APC.\nInclude (APC).\n": [],
            '(* Include Typ. *)\nDefinition s := "Include (Typ)".\n': [],
            "Module N : Typ. Definition t := nat. End N.\nModule F (X : Typ). Include X. End F.\n": [],
            "Module N. Definition t := nat. End N.\nModule M := (N).\n": [],
            "Module M : Typ with Definition t := nat := N.\n": [],
            "Module Type T. Parameter t : Type. End T.\nInclude (T).\n": [(1, "Parameter")],
        }

    def test_library_module_types_cannot_declare_axioms(self):
        for body, want in self.module_type_cases().items():
            with self.subTest(body=body):
                self.assertEqual(self.refused(body), want)

    def test_a_listed_name_in_a_term_is_refused_but_a_definition_passes(self):
        self.assertEqual(self.refused("Include Base with Definition n := S O.\n"), [(1, "S")])
        self.assertEqual(self.refused("Definition one := S O.\nInclude Base with Definition n := one.\n"), [])

    @staticmethod
    def module_type_variants():
        """At each legal boundary: Rocq's blanks, comments, no gap where allowed, and module-atom parentheses."""
        fillers = [" ", "\t", "\n", "\r\n", " \n\t ", "(* c *)", " (* c *) ", "(* (* n *) *)", '(* "*)" *)', "(*\n*)"]
        # Tokens, boundaries needing a gap, parenthesizable spans, and the command that exposes each axiom.
        shapes = [
            (["Include", "Equalities", ".Typ", "."], {0}, [(1, 2)], "V{n}.t"),
            (["Include", "!", "Equalities", ".Typ", "."], set(), [(2, 3)], "V{n}.t"),
            (["Include", "Type", "Equalities", ".Typ", "."], {0, 1}, [(2, 3)], "V{n}.t"),
            (["Module", "Type", "First{n}", ":=", "Equalities", ".Typ", "."], {0, 1}, [(4, 5)], "W{n}.t"),
            ("Module ViaPlus{n} := Base <+ Equalities .Typ .".split(), {0}, [(3, 3), (5, 6)], "ViaPlus{n}.t"),
            (
                "Module Type First{n} <: Typ with Definition t @{ } := nat := Eq with Definition t := nat .".split(),
                {0, 1, 4, 5, 6, 13, 14, 15},
                [(4, 4), (13, 13)],
                "W{n}.eq",
            ),
        ]
        for shape, (tokens, need, spans, axiom) in enumerate(shapes):
            base = [
                " " if i in need or not (t.startswith(".") or t in ("@{", "}")) else ""
                for i, t in enumerate(tokens[1:])
            ]
            variants = [(base, 0)]
            for i in range(len(base)):
                for filler in fillers + ([] if i in need else [""]):
                    seps = list(base)
                    seps[i] = filler
                    variants.append((seps, 0))
            variants += [([f] * len(base), 0) for f in fillers]
            for depth in (1, 2, 3, 7):
                variants += [(base, depth)] + [([f] * len(base), depth) for f in fillers]
            bodies = []
            for n, (seps, depth) in enumerate(variants):
                words = list(tokens)
                for first, last in spans:
                    words[first] = "(" * depth + words[first]
                    words[last] += ")" * depth
                sentence = "".join(w + (seps[i] if i < len(seps) else "") for i, w in enumerate(words))
                if shape < 3:
                    sentence = "Module V{n}.\n" + sentence + "\nEnd V{n}."
                elif shape in (3, 5):
                    sentence += "\nModule W{n}. Include First{n}. End W{n}."
                bodies.append((sentence + "\nPrint Assumptions " + axiom + ".\n").replace("{n}", str(n)))
            yield shape, bodies

    VARIANT_PREFIX = "From Stdlib Require Import Structures.Equalities.\nModule Base. End Base.\n"

    def test_module_type_token_boundary_variants(self):
        prefix = self.VARIANT_PREFIX
        for shape, bodies in self.module_type_variants():
            with self.subTest(shape=shape):
                missed = [
                    n
                    for n, body in enumerate(bodies)
                    if not any(
                        "this sentence names the module type" in f.msg
                        for f in lint.scan_proof(prefix + body, "proofs/zlib/checksum_fuzzer/lib/T.v")
                    )
                ]
                self.assertEqual(missed, [], "variants not refused")

    @unittest.skipUnless(shutil.which("coqc"), "coqc is not installed: the variants' compile check did not run")
    def test_module_type_token_boundary_variants_compile(self):
        for shape, bodies in self.module_type_variants():
            with self.subTest(shape=shape), tempfile.TemporaryDirectory() as d:
                path = os.path.join(d, "Variants.v")
                with open(path, "w") as f:
                    f.write(self.VARIANT_PREFIX + "".join(bodies))
                run = subprocess.run(["coqc", "-q", "-Q", d, "Probe", path], capture_output=True, text=True, timeout=60)
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                self.assertEqual(run.stdout.count("Axioms:\n"), len(bodies))

    @unittest.skipUnless(shutil.which("coqc"), "coqc is not installed; module-type list was not checked")
    def test_library_module_type_list(self):
        """The installed sources generate the list; a failure prints each missing name and the replacement."""
        where = subprocess.check_output(["coqc", "-where"], text=True).strip()
        declared = re.compile(rf"Module[{lint._BLANKS}]+Type[{lint._BLANKS}]+([^\W\d][\w']*)")
        found = set()
        for top, _dirs, files in os.walk(where):
            for name in files:
                if name.endswith(".v"):
                    with open(os.path.join(top, name), encoding="utf-8", errors="replace") as f:
                        text = f.read()
                    if "Module" not in text:
                        continue
                    strip = lint._Strip(text)
                    for m in declared.finditer(strip()):
                        if strip.lead(m.start()).end == m.start():
                            found.add(m.group(1))
        missing = sorted(found - lint.LIBRARY_MODULE_TYPES)
        report = (
            "missing module types:\n"
            + "\n".join(missing)
            + '\nreplacement list:\nLIBRARY_MODULE_TYPES = frozenset(\n    """\n'
            + "\n".join(sorted(found | lint.LIBRARY_MODULE_TYPES))
            + '\n""".split()\n)'
        )
        self.assertFalse(missing, report)

    def test_the_parameters_of_a_sealed_tie_pass(self):
        """OSSV-523: a Parameter of `Module Type X_seal_t`, which `Module X_seal : X_seal_t` of the same file ascribes
        opaquely and defines field by field, is no axiom: the proofs rule passes it, in a proof and inside a module."""
        self.assertEqual(self.proof(self.SEAL), [])
        self.assertEqual(self.refused("Module Outer.\nSection S.\nEnd S.\n" + self.SEAL + "End Outer.\n"), [])

    @classmethod
    def refused_cases(cls):
        """Each case of test_every_other_parameter_is_still_refused: {what: (body, (line, word) of each finding)}."""
        seal, p = cls.SEAL, "Parameter"
        alone = seal.split("Module tie_seal :")[0]
        lemma = "Lemma tie_iff (n : nat) : tie n <-> tie n.\nProof. apply iff_refl. Qed.\n"
        # #4854's review: after End A, Rocq types the module by an imported tie_seal_t, and nothing implements this one
        constrained = ("Module A <: Typ with Definition t := nat.\nDefinition t := nat.\n" + alone + "End A.\n"
                       + seal[len(alone):])
        return {
            "a bare Parameter": ("Parameter cheat : False.\n" + seal, [(1, p)]),
            "no module implements the type": (alone, [(2, p), (3, p)]),
            "a transparent implementation": (seal.replace("tie_seal : tie", "tie_seal <: tie"), [(2, p), (3, p)]),
            "a functor implements the type": (seal.replace("tie_seal :", "tie_seal (A : tie_seal_t) :"),
                                              [(2, p), (3, p)]),
            "a functor's argument has the type": (seal + "Module F (A : tie_seal_t).\nEnd F.\n", [(2, p), (3, p)]),
            "Declare Module": (alone + "Declare Module tie_seal : tie_seal_t.\n",
                               [(2, p), (3, p), (6, "Declare Module")]),
            "an Include of the type": (
                seal.replace("Definition tie", "Include tie_seal_t.\nDefinition tie"),
                [(2, p), (3, p), (7, "tie_seal_t")],
            ),
            "a module type alias": (
                seal + "Module Type tie_alias_t := tie_seal_t.\n",
                [(2, p), (3, p), (12, "tie_seal_t")],
            ),
            "the type in a nested module": ("Module Inner.\n" + seal.replace("Module tie_seal :", "End Inner.\n"
                                                                             "Module tie_seal :"), [(3, p), (4, p)]),
            "the type in a constrained module": (constrained, [(4, p), (5, p)]),
            "the type in an opaque constrained module": (constrained.replace("A <:", "A :"), [(4, p), (5, p)]),
            "an End that names another block": (seal.replace("End tie_seal.", "End tie_other."), [(2, p), (3, p)]),
            "an Import between the type and the module": (seal.replace("End tie_seal_t.", "End tie_seal_t.\nImport B."),
                                                          [(2, p), (3, p)]),
            "a field left undefined": (seal.replace(lemma, ""), [(2, p), (3, p)]),
            "a field the module declares": (seal.replace(lemma, "Parameter tie_iff : forall n : nat, tie n <-> "
                                                         "n = 0.\n"), [(2, p), (3, p), (8, p)]),
            "a flag on a seal sentence": (seal.replace("Parameter tie :", "#[local] Parameter tie :"),
                                          [(2, p), (3, p)]),
            "a legacy attribute on a definition": (seal.replace("Definition tie", "Local Definition tie"),
                                                   [(2, p), (3, p)]),
            "a flag on the type's End": (seal.replace("End tie_seal_t.", "Time End tie_seal_t."), [(2, p), (3, p)]),
            "an attribute on the module's End": (seal.replace("End tie_seal.", "#[local] End tie_seal."),
                                                 [(2, p), (3, p)]),
            "a Fail lead on the module": (seal.replace("Module tie_seal :", "Fail Module tie_seal :"),
                                          [(2, p), (3, p)]),
            "an Axiom in the type": (seal.replace("Parameter tie_iff", "Axiom tie_iff"), [(2, p), (3, "Axiom")]),
            "an Admitted in the module": (seal.replace("apply iff_refl. Qed.", "Admitted."), [(9, "Admitted")]),
        }

    def test_every_other_parameter_is_still_refused(self):
        """A bare Parameter; one of a type that no module implements, or one does transparently, or a functor does,
        or whose name a functor's argument, a Declare Module, an Include or a module type alias takes; one of a type
        that closes in a nested module or in a constrained one (`Module A <: T with Definition t := nat.`), or whose
        module does not come right after its End (`Import B.` between them rebinds its name); one of a module that
        leaves a field undefined; one of a tie a sentence of which carries a flag or an attribute (`#[local]`,
        `Local`, `Time`, `Fail`); any where an End names another block; and an Axiom or an Admitted beside the seal."""
        for what, (body, want) in self.refused_cases().items():
            with self.subTest(what):
                self.assertEqual(self.refused(body), want)

    def test_a_timeout_joined_to_an_undoing_flag_opens_no_section(self):
        """Rocq ends a Timeout's number where its digits end, so `Timeout 5Succeed Section S.` is `Timeout 5
        Succeed Section S.` and leaves no Section open, nor does `Timeout 5Fail Section S.` inside a proof: the
        assumption after each and the Timeout give a finding each, as with white space before the flag (with the
        warning declaration-outside-section off, Rocq 9.2 compiles each file, and Print Assumptions names cheat)."""
        for timeout in ("Timeout 5", "Timeout 5_"):
            with self.subTest(timeout):
                self.assertEqual(self.refused(timeout + "Succeed Section S.\nVariable cheat : False.\n"),
                                 [(2, "Variable"), (1, timeout)])
        self.assertEqual(self.refused("Lemma t : True.\nProof. Timeout 5Fail Section S. exact I. Qed.\n"
                                      "Hypothesis cheat : False.\n"), [(3, "Hypothesis"), (2, "Timeout 5")])

    def test_a_timeout_with_white_space_before_an_undoing_flag_opens_no_section(self):
        self.assertEqual(self.refused("Timeout 5 Succeed Section S.\nVariable cheat : False.\n"),
                         [(2, "Variable"), (1, "Timeout 5")])

    # Rocq reads `Timeout 5Axiom` as `Timeout 5 Axiom`, and `Timeout 5Timeout 6End` as `Timeout 5 Timeout 6
    # End`. With declaration-outside-section off, Rocq 9.2 compiles each joined and spaced form, and
    # Print Assumptions names a.
    def test_a_word_joined_to_a_timeout_number_is_refused(self):
        ok = " (* timeout-ok: x *)\n"
        for lead in ("Timeout 5", "Timeout 5Timeout 6", "Timeout 5_Timeout 6_", "Timeout 5 Timeout 6 "):
            with self.subTest(lead):
                self.assertEqual(self.refused(lead + "Axiom a : False." + ok + lead + 'Load "f".' + ok + lead
                                              + 'Notation "a(b" := 0.' + ok + lead
                                              + 'Attributes deprecated(since="x", note="y").' + ok),
                                 [(1, "Axiom"), (4, "Attributes"), (3, '"'), (2, "Load")])
        for lead in ("Timeout 0x5", "Timeout 0x5Timeout 6", "Timeout 5Timeout 0x6"):   # 0x5A would be one number
            with self.subTest(lead):
                self.assertEqual(self.refused(lead + "Parameter p : False." + ok), [(1, "Parameter")])

    def test_an_end_joined_to_a_timeout_number_closes_the_section(self):
        for lead in ("Timeout 5", "Timeout 5Timeout 6", "Timeout 0x5Timeout 6"):
            with self.subTest(lead):
                self.assertEqual(self.refused("Section S.\n" + lead + "End S. (* timeout-ok: x *)\n"
                                              "Variable cheat : False.\n"), [(3, "Variable")])

    def test_a_section_after_a_chain_of_timeouts_opens(self):
        self.assertEqual(self.refused("Timeout 5Timeout 6Section S. (* timeout-ok: x *)\nVariable x : nat.\nEnd S.\n"),
                         [])

    def test_a_timeout_in_a_lead_is_refused_whatever_follows_its_number(self):
        proof = "Lemma t : True. Proof. %s Qed.\n"
        goals = "Lemma t : True /\\ True. Proof. refine (conj ?[%s] ?[h]). %s Qed.\n"
        for body in ("Timeout 5#[local] Definition d := 0.\n", proof % "Timeout 5(exact I).",
                     proof % "Timeout 5!: exact I.", proof % "Timeout 5{ exact I. }", proof % "{ exact I. Timeout 5}",
                     proof % "Timeout 5[> exact I].", "Ltac λt := exact I. " + proof % "Timeout 5λt.",
                     proof % "- Timeout 5 exact I.", proof % "{ Timeout 5 exact I. }",
                     proof % "1: { Timeout 5 exact I. }", proof % "Time Timeout 5 exact I.",
                     proof % "Fail Timeout 5 fail. exact I.",
                     goals % ("g'", "[g']:{ Timeout 5 exact I. } [h]:{ exact I. }"),
                     goals % ("x\u0323", "[x\u0323]:{ Timeout 5 exact I. } [h]:{ exact I. }")):
            for spaced in (body, body.replace("Timeout 5", "Timeout 5 ")):   # and the spaced control
                with self.subTest(spaced):
                    self.assertEqual(self.refused(spaced), [(1, "Timeout 5")])
        # a Timeout outside a lead is a name, as in these terms that Rocq 9.2 accepts
        self.assertEqual(self.refused("Definition Timeout (n m : nat) := n.\n"
                                      "Check (Timeout 5(0), Timeout 6%nat 1, Timeout 7 0 ).\n"), [])

    def test_a_timeout_before_a_notation_that_any_character_starts_is_refused(self):
        # A Tactic Notation may start a tactic with each character below after a Timeout's number
        # (Rocq 9.2 compiles each file, joined and spaced).
        for c in ".),;%]|:=<>/^~?+*-":
            for gap in ("", " "):   # and the spaced control
                with self.subTest(c + gap):
                    self.assertEqual(self.refused('Tactic Notation "%s~x" := exact I. Lemma t : True. Proof. Timeout '
                                                  '5%s%s~x. Qed.\n' % (c, gap, c)), [(1, "Timeout 5")])

    def test_each_timeout_of_a_chain_is_refused_on_its_own_line(self):
        text = "Lemma t : True.\nProof. Timeout (* timeout-ok: x *)\n%sTimeout 1 exact I. Qed.\n"
        self.assertEqual([self.refused(text % gap) for gap in ("5", "5 ")], [[(3, "Timeout 1")]] * 2)   # and spaced

    def test_a_notation_token_that_ends_in_a_dot_is_refused_outside_a_proof(self):
        # the guard of a proof's sentence ends runs on a file only the wall-clock rule reads: the split would hide the
        # Timeout of the first file and refuse the one in the second's term (Rocq 9.2 compiles both)
        token = "a notation token that ends in '.' is not allowed in Rocq source"
        for text, want in (("Notation \"'+.'\" := 0.\nCheck +..\nTimeout 5 Definition d := 0.\n", [1]),
                           ("Definition Timeout (n : nat) := n.\nNotation \"x '+.' y\" := (x + y) (at level 50).\n"
                            "Check (1 +. Timeout 5).\n", [2, 3])):
            found = lint.scan_wall_clock(text, "theories/T.v")
            self.assertEqual((self.lines(found), found[0].msg.split(":")[0]), (want, token))

    def test_selector_text_does_not_open_a_section(self):
        for declaration, use in (('Tactic Notation "[[" "]:{" "Section" := exact I.', "[[ ]:{ Section"),
                                 ('Tactic Notation "[x]:{" "Section" := exact I.', "[x]:{ Section"),
                                 ('Tactic Notation "Section\u0323" := exact I.', "Section\u0323"),
                                 ('Tactic Notation "Section\'" := exact I.', "Section'"),
                                 # M1: a library with Tactic Notation "#[x]" "Section" := exact I.
                                 ('Require Import M1.', "#[x] Section")):
            self.assertEqual(self.refused(declaration + "\nLemma t : True. Proof. " + use + ". Qed.\n"
                                          "Variable cheat : False.\n"), [(3, "Variable")])

    def test_attributed_structural_openings_are_conservatively_refused(self):
        # Deliberate limit: even Rocq's genuine attributed Section cannot safely open a scope for this text parser.
        for prefix in ("", "Time ", "#[universes(polymorphic)] "):
            self.assertEqual(self.refused(prefix + "Section S.\nVariable x : nat.\nEnd S.\n"),
                             [(2, "Variable")] if prefix.startswith("#[") else [])

    def test_a_lead_stops_at_its_sentence(self):
        self.assertEqual(self.refused('Definition Timeout (n : nat) := I.\nTactic Notation "[[" constr(x) := exact x.\n'
                                      "Lemma t : True /\\ True. Proof. refine (conj ?[g] ?[h]).\n"
                                      "[[ (Timeout 5).\n[h]:{ exact I. } Qed.\n"), [])
        # an attribute or a goal selector that only a later sentence closes is no piece of the lead
        strip = lint._Strip("#[a.\n b] Section S.\n[g. ]:{ Fail Section T.\n")
        for lead in map(strip.lead, strip.sentences()):
            self.assertLessEqual(lead.end, lead.stop)

    def test_only_flag_pieces_undo_a_lead(self):
        for text, undone in (("[Fail\u0323]:{ x.", False), ("#[Fail] x.", False), ("Fail\u0323 x.", False),
                             ("Fail [g']:{ x.", True), ("Timeout 5_Succeed x.", True)):
            self.assertEqual(lint._Strip(text).lead(0).undone, undone)

    def test_a_section_does_not_open_after_a_bullet_or_a_brace(self):
        # a bullet or a brace leaves a proof open, where Rocq opens no Section (it rejects each such file)
        for piece in ("-", "{"):
            body = "Lemma t : True.\nProof. %s Section S. exact I. Qed.\nVariable cheat : False.\n" % piece
            self.assertEqual(self.refused(body), [(3, "Variable")], piece)

    def test_a_combining_mark_after_module_opens_no_seal_block(self):
        # `Module` and U+0323 is one name to Rocq, so the seal rule opens no block there, and the tie still passes
        body = "Ltac Module\u0323 := idtac.\n" + self.SEAL.replace("apply iff_refl.", "Module\u0323. apply iff_refl.")
        self.assertEqual(self.refused(body), [])

    def test_export_before_a_section_or_a_module_opens_neither(self):
        # before a name, Export is the Export command (`Export Section S.` exports modules Section and S).  The last row
        # is a parser case only, since Rocq refuses a Module in a Section; lint's End closes the innermost block
        for body, want in (("Export Section S.\n", [(2, "Variable")]), ("Time Export Section S.\n", [(2, "Variable")]),
                           ("Section S.\n", []), ("Section S.\nExport Module M.\nEnd S.\n", [(4, "Variable")]),
                           ("Section S.\nModule M.\nEnd M.\n", [])):
            with self.subTest(body):
                self.assertEqual(self.refused(body + "Variable x : nat.\n"), want)

    # Rocq 9.2 compiles this file, and its Print Assumptions names cheat: Rocq reads U+00A0 as a letter, so
    # `\u00a0Section` is one name, the notation's tactic, and no Section opens
    NBSP_SECTION = ('Tactic Notation "\u00a0Section" ident(x) := idtac.\nLemma h : True.\n'
                    "Proof. \u00a0Section S. exact I. Qed.\n"
                    '#[warnings="-declaration-outside-section"] Variable cheat : False.\n'
                    "Theorem boom : False. Proof. exact cheat. Qed.\nPrint Assumptions boom.\n")

    def test_a_no_break_space_before_section_opens_no_section(self):
        # the control: with a space for U+00A0 the Section opens
        self.assertEqual([self.refused(self.NBSP_SECTION.replace("\u00a0", c)) for c in "\u00a0 "],
                         [[(4, "Variable")], []])

    @classmethod
    def blank_cases(cls):
        """Each case of test_only_rocq_s_blanks_separate_the_words_lint_reads: {what: (body, (line, word) of each
        finding)}, a space, a tab, a CR, a LF, U+00A0, VT or FF between two words of a lead, a command or the tie of
        SEAL, here in a module (its Parameters on lines 3 and 4)."""
        v, var, t = "\nVariable cheat : False.\nEnd S.\n", [(2, "Variable")], [(1, "Timeout 5")]
        d, r, p = [(1, "Set Default Timeout 5")], [(1, "Reset")], [(3, "Parameter"), (4, "Parameter")]
        # (what, body, each with %s for the character, and the findings with a blank of Rocq's, U+00A0, VT or FF)
        rows = [(body.split("\n")[0], body, blank, nbsp, vt_ff) for body, blank, nbsp, vt_ff in (
            ("%sSection S." + v, [], var, var), ("Timeout%s5 Section S." + v, t, var, var),
            ("Timeout%s5Section S." + v, t, var, var), ("Set%sDefault Timeout 5.\n", d, [], []),
            ("Set Default%sTimeout 5.\n", d, [], []), ("Set Default Timeout%s5.\n", d, [], []),
            ("Reset%sLtac Profile.\n", [], [], r), ("Reset Ltac%sProfile.\n", [], r, r),
            ("Timeout%s5Axiom a : False.\n", [(1, "Axiom")] + t, [], []))]
        tie = "Module Import Outer.\n" + cls.SEAL + "End Outer.\n"
        for old in ("Module Import", "Import Outer", "Module Type", "Type tie", "tie_seal_t.\nP", "Parameter tie :",
                    "tie :", "End tie_seal_t", "Module tie_seal :", "tie_seal :", ": tie_seal_t", "tie_seal_t.\nD",
                    "Definition tie", "End tie_seal."):
            new = old.replace(" ", "%s", 1) if " " in old else old.replace(".", "%s.", 1)
            rows.append(("the tie's " + new, tie.replace(old, new, 1), [], p, p))
        cases = {repr(what % c): (body % c, blank if c in " \t\r\n" else nbsp if c == "\u00a0" else vt_ff)
                 for what, body, blank, nbsp, vt_ff in rows for c in " \t\r\n\u00a0\x0b\x0c"}
        joined = "Timeout\n5Axiom a : False."   # a LF there puts Axiom on line 2
        cases[repr(joined)] = (joined + "\n", [(2, "Axiom")] + t)
        return cases

    def test_only_rocq_s_blanks_separate_the_words_lint_reads(self):
        """Between two words of a lead, a command or a sealed tie, a space, a tab, a CR or a LF is a blank of Rocq's;
        U+00A0, which Rocq reads as a letter, and VT and FF, which it reads as no blank, separate no two: no
        Section opens after one, none is the blank of a Timeout, `Set Default Timeout` or `Reset Ltac Profile`, and
        each Parameter of a tie with one between two of its words is refused."""
        for what, (body, want) in self.blank_cases().items():
            with self.subTest(what):
                self.assertEqual(self.refused(body), want)

    def test_a_selector_or_a_timeout_is_a_lead_piece_only_across_rocq_s_blanks(self):
        # across a space, a tab, a CR or a LF each is a piece; across U+00A0, VT or FF neither
        for c in " \t\r\n\u00a0\x0b\x0c":
            for piece in ("1%s:{", "1:%s{", "1%s-2:{", "1,%s2:{", "[g]%s:{", "[g]:%s{", "!%s:{", "all%s:{",
                          "Timeout%s5"):
                with self.subTest(piece % c):
                    self.assertEqual(lint._Strip(piece % c + "x.").lead(0).end, len(piece) - 1 if c in " \t\r\n" else 0)
        # a goal selector's name holds U+00A0, a letter of Rocq's identifiers: `[x\u00a0]:{` is a selector
        self.assertEqual(lint._Strip("[x\u00a0]:{x.").lead(0).end, 6)

    def test_a_notation_s_string_splits_only_at_rocq_s_blanks(self):
        # Rocq 9.2 splits a notation's string only at spaces, and rejects a file whose token holds a tab, a CR or a LF
        # (`Lexer: Bad token "+\t."`), so lint's split at those three is safe for a file Rocq accepts.  `'+c.'`, with
        # U+00A0, VT, FF or U+2003 for c, is one token that ends in `.`, as `'+.'` is, where these rules would end a
        # sentence (Rocq compiles each, with cheat in Print Assumptions); `'+ .'` is two tokens, neither ending in `.`
        body = ("Notation \"a '+%s.' 'Section' b\" := (a + b) (at level 50).\nCheck (1 +%s. Section 2).\n"
                '#[warnings="-declaration-outside-section"] Variable cheat : False.\n'
                "Theorem boom : False. Proof. exact cheat. Qed.\n")
        for c in ("\u00a0", "\x0b", "\x0c", "\u2003", "", " "):
            with self.subTest(repr(c)):
                self.assertEqual(self.refused(body % (c, c)), [] if c == " " else [(1, ".")])
        # coqc 9.2 exits 0 on each: one token, ending in no `.`, and lint ends no sentence at a dot before U+00A0
        use = "Notation \"x '%s' y\" := (x + y) (at level 50).\nCheck (1 %s 2).\n"
        self.assertEqual([self.refused(use % (t, t)) for t in ("a.\u00a0b", "+.\u00a0")], [[], []])

    def test_a_pin_is_the_statements_fingerprint_under_this_version(self):
        with tree() as t, mock.patch.object(facts, "FINGERPRINT_TAG", "oss-fuzz-theorems/statement/1"):
            other = next(s for s in facts.load(t.root).statements() if s.id == "zlib/checksum_fuzzer/plain_halts")
        found = self.proof("Theorem plain_halts_holds : True. Proof. exact I. Qed.\n", fingerprint=other.fingerprint)
        self.assertEqual([f.msg.split(" (")[0] for f in found], ["fingerprint differs from the statement's current one"])

    def test_a_bound_proof_names_a_bound_below_1(self):
        """OSSV-708.  b = 1 holds of every program, as each Statements.v says, and a proof at a larger b proves less:
        a bound proof at b = 1 or more is refused, with its statement and its bound named, so the index never reads
        it proved.  A bound below 1 passes, and a bound proof that names no bound is refused as before.  The bound is
        compared as written, so one of 5,001 digits is refused, not a ValueError of int()."""
        sid = "zlib/checksum_fuzzer/asan_disagrees_at_most"
        body = "Theorem asan_disagrees_at_most_holds : True. Proof. exact I. Qed.\n"
        found = lambda **bound: [str(f) for f in self.proof(body, statement="asan_disagrees_at_most", **bound)]
        for b in ("1", "1000000", "2/2", "3/2", "1" + "0" * 5000):
            with self.subTest(b=b[:12]):
                self.assertEqual(found(bound=b), ["schema proofs/%s/proof.yaml: a bound proof names a bound below 1: %s "
                                                  "at b = %s holds of every program, as its Statements.v says"
                                                  % (sid, sid, b)])
        for b in ("0", "1/2", "999999/1000000"):
            with self.subTest(b=b):
                self.assertEqual(found(bound=b), [])
        self.assertEqual(found(), ["schema proofs/%s/proof.yaml: a bound proof names its bound" % sid])

    def test_load_and_cd_are_commands_only_where_a_sentence_starts(self):
        names = ("Lemma l : forall i, i = Load 2 \\/ i <> Load 2.\n"
                 "Proof.\n  intros [ | x ]; destruct (Some (Load 2)) as [C2 Cd];\n  | Load _ => auto\n"
                 "  end.\nQed.\n")
        self.assertEqual(self.proof(names), [])
        refused = self.proof('Load "cheat".\nLemma l : True.\nProof. Cd "/tmp".\n  exact I.\nQed.\n')
        self.assertEqual(sorted((str(f).split(": ")[0].rsplit(":", 1)[-1], "'Load'" in str(f)) for f in refused),
                         [("1", True), ("3", False)])

    @staticmethod
    def lines(found):
        return sorted(int(str(f).split(": ")[0].rsplit(":", 1)[-1]) for f in found)

    def test_wall_clock_timeouts(self):
        refused = self.proof("Set Default Timeout 60.\nLemma l : True.\nProof. timeout 5 exact I.\nQed.\n"
                             "Timeout 10 Check I.\nLemma m : True.\nProof. idtac; timeout 5 exact I.\nQed.\n"
                             "Lemma k : True.\nProof. first [ exact I | timeout 5 exact I ].\nQed.\n"
                             "Lemma j : True.\nProof. try idtac; timeout 5 exact I.\nQed.\n")
        self.assertEqual(self.lines(refused), [1, 3, 5, 7, 10, 13])

    def test_a_timeout_whose_expiry_something_catches_is_refused_too(self):
        # under load the expiry still changes what the proof does: `try` leaves the goal open, a later arm runs
        body = ("Lemma l : True.\nProof. first [ timeout 5 exact I | exact I ].\nQed.\n"
                "Lemma m : True.\nProof. try (timeout 5 fail). exact I.\nQed.\n"
                "Lemma k : True.\nProof. solve [ timeout 5 exact I | exact I ].\nQed.\n"
                "Lemma j : True.\nProof. repeat (timeout 5 fail). exact I.\nQed.\n"
                "Ltac hot2_mid := timeout 8 lia.\n")
        self.assertEqual(self.lines(lint.scan_proof(body, "proofs/varnish/esi_parse_fuzzer/lib/D_Dir.v")),
                         [2, 5, 8, 11, 13])

    def test_a_justified_timeout_and_a_commented_one_are_fine(self):
        self.assertEqual(self.proof("(* Set Default Timeout 60. timeout 5 *)\n"
                                    "Lemma l : True.\n"
                                    "Proof. first [ timeout 5 exact I | exact I ]. (* timeout-ok: the next arm *)\nQed.\n"
                                    "Ltac t := first [ timeout 5 lia (* [a note] *)   (*timeout-ok:fast tier*)\n"
                                    "  | nia ].\n"), [])

    def test_the_justification_ends_the_line_of_the_timeout_and_gives_a_reason(self):
        body = ("Ltac a := first [ timeout 5 lia | nia ]. (* timeout-ok: *)\n"
                "Ltac b := (* timeout-ok: fast tier *) first [ timeout 5 lia | nia ].\n"
                "(* timeout-ok: fast tier *)\nLtac c := first [ timeout 5 lia | nia ].\n"
                "Ltac d := first [ timeout 5 lia | nia ]. Definition s := \"(* timeout-ok: fast tier *)\".\n"
                "Ltac e := first [ timeout 5 lia | nia ]. (* timeout-ok: fast *) idtac.\n"
                "Ltac f := first [ timeout 5 lia | nia ]. (* timeout-ok: fast *) (* other *)\n"
                "Ltac g := first [ timeout 5 lia\n  | nia ]. (* timeout-ok: fast tier *)\n")
        self.assertEqual(self.lines(lint.scan_proof(body, "proofs/zlib/checksum_fuzzer/lib/T.v")),
                         [1, 2, 4, 5, 6, 7, 8])

    def test_a_timeout_of_a_variable_and_the_ltac2_timeouts_are_refused(self):
        body = ("Ltac t n := timeout n lia.\n"
                "Ltac2 a () := Control.timeout 5 (fun () => ()).\n"
                "Ltac2 b () := Control.timeoutf 0.5 (fun () => ()).\n"
                "Ltac2 c () := Ltac2.Control.timeout 5 (fun () => ()).\n"
                "Import Ltac2.Control.\nLtac2 d () := timeoutf 0.5 (fun () => ()).\n"
                "Ltac2 e () := let f := Control.timeout in f 5 (fun () => ()).\n"
                "Ltac2 g () := Control.timeout 5 (fun () => ()). (* timeout-ok: fast tier *)\n"
                "Definition timeout_ms := 5. Definition my_timeout := timeout_ms. Definition MyControl := 1.\n")
        self.assertEqual(self.lines(lint.scan_proof(body, "proofs/zlib/checksum_fuzzer/lib/T.v")),
                         [1, 2, 3, 4, 6, 7])

    def test_an_ltac2_external_bound_to_the_timeout_primitive_is_refused(self):
        body = ('Ltac2 @external tmo : int -> (unit -> unit) -> unit := "rocq-runtime.plugins.ltac2" "timeout".\n'
                'Ltac2 @external\n  tmf : float -> (unit -> unit) -> unit :=\n'
                '  "rocq-runtime.plugins.ltac2" "timeoutf".\n'
                'Ltac2 @external sgo : string -> int -> int := "rocq-runtime.plugins.ltac2" "string_get".\n'
                '(* Ltac2 @external c : int := "rocq-runtime.plugins.ltac2" "timeout". *)\n'
                'Definition s := "Ltac2 @external c : int := ""rocq-runtime.plugins.ltac2"" ""timeout"".".\n')
        self.assertEqual(self.lines(lint.scan_proof(body, "proofs/zlib/checksum_fuzzer/lib/T.v")), [1, 2])

    def test_a_comment_does_not_hide_an_ltac2_external(self):
        body = ('Ltac2 @external a : int := "rocq-runtime.plugins.ltac2" (* x *) "timeout".\n'
                'Ltac2 @external b : int := (* x *) "rocq-runtime.plugins.ltac2" "timeout".\n'
                'Ltac2 @ (* x *) external c : int := "rocq-runtime.plugins.ltac2" "timeout".\n'
                'Ltac2 @external d (* "string_get" *) : int := "rocq-runtime.plugins.ltac2" "timeoutf".\n'
                'Ltac2 @external e : int := "rocq-runtime.plugins.ltac2" (* "timeout" *) "string_get".\n')
        self.assertEqual(self.lines(lint.scan_proof(body, "proofs/zlib/checksum_fuzzer/lib/T.v")), [1, 2, 3, 4])

    def test_an_ltac2_external_may_bind_only_an_allowed_primitive(self):
        body = ('Ltac2 @external a : string -> int -> int := "rocq-runtime.plugins.ltac2" "string_set".\n'
                'Ltac2 @external b : string -> int -> int := "other-plugin" "string_get".\n'
                'Ltac2 @external c : string -> int -> int := "rocq-runtime.plugins.ltac2" "string_get".\n'
                'Ltac2 @external d : int := "rocq-runtime.plugins.ltac2" "string_set". (* timeout-ok: no *)\n')
        found = lint.scan_proof(body, "proofs/zlib/checksum_fuzzer/lib/T.v")
        self.assertEqual(self.lines(found), [1, 2, 4])
        self.assertIn('binds "rocq-runtime.plugins.ltac2" "string_set"', str(found[0]))
        with tempfile.TemporaryDirectory() as root:
            rel = "theories/T.v"
            os.makedirs(os.path.join(root, "theories"))
            with open(os.path.join(root, rel), "w") as f:
                f.write(body)
            found = [f.where for f in lint.scan_file(root, rel, facts.Tree(root), frozenset(), frozenset())[0]
                     if f.rule == "proofs"]
        self.assertEqual(found, ["theories/T.v:1", "theories/T.v:2", "theories/T.v:4"])

    def test_a_parenthesised_or_qualified_timeout_is_refused(self):
        body = ("Import Ltac2.Control.\n"
                "Ltac2 a () := timeout (5) (fun () => ()).\n"
                "Ltac2 b n := timeout(n) (fun () => ()).\n"
                "Module C := Ltac2.Control.\n"
                "Ltac2 d () := C.timeoutf 0.5 (fun () => ()).\n"
                "Ltac2 e () := C.timeout\n  5 (fun () => ()).\n")
        self.assertEqual(self.lines(lint.scan_proof(body, "proofs/zlib/checksum_fuzzer/lib/T.v")), [2, 3, 5, 6])

    def test_a_timeout_in_tests_is_refused(self):
        files = ("tests/proofs/toy/exit0/plain_halts/Proof.v", "tests/toy/README.md")
        with tempfile.TemporaryDirectory() as root:
            for rel in files:
                os.makedirs(os.path.dirname(os.path.join(root, rel)), exist_ok=True)
                with open(os.path.join(root, rel), "w") as f:
                    f.write("Lemma l : True.\nProof. timeout 5 exact I.\nQed.\n")
            found = [[f.where for f in lint.scan_file(root, rel, facts.Tree(root), frozenset(), frozenset())[0]
                      if f.rule == "proofs"] for rel in files]
        self.assertEqual(found, [["tests/proofs/toy/exit0/plain_halts/Proof.v:2"], []])

    def test_a_timeout_in_theories_projects_or_a_rocq_template_is_refused(self):
        with tree() as t:
            t.generate()
            t.write("theories/Tmo.v", "Set Default Timeout 5.\nLemma l : True. Proof. timeout 5 exact I. Qed.\n"
                                      "Lemma m : True. Proof. first [ timeout 5 exact I | exact I ]. "
                                      "(* timeout-ok: the next arm *)\nQed.\n")
            with open(t.path("projects/zlib/checksum_fuzzer/Statements.v"), "a") as f:
                f.write("Timeout 5 Check I.\n")
            with open(t.path("projects/zlib/checksum_fuzzer/Statements.v")) as f:
                last = f.read().count("\n")
            found = sorted(f.where for f in t.lint() if f.rule == "proofs")
        self.assertEqual(found, ["projects/zlib/checksum_fuzzer/Statements.v:%d" % last,
                                 "theories/Tmo.v:1", "theories/Tmo.v:2"])
        templates = ("tools/oft/templates/X.v.tmpl", "tools/oft/templates/X.md.tmpl")
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "tools/oft/templates"))
            for rel in templates:
                with open(os.path.join(root, rel), "w") as f:
                    f.write("Ltac t n := timeout n lia.\n")
            found = [len([f for f in lint.scan_file(root, rel, facts.Tree(root), frozenset(), frozenset())[0]
                          if f.rule == "proofs"]) for rel in templates]
        self.assertEqual(found, [1, 0])

    def test_a_command_that_reads_a_file_is_refused_in_every_form(self):
        """A proof's compile reads no file: Load, Cd and Extra Dependency are refused when a comment, a line break, an
        attribute or a control prefix separates their words or comes first, and so are the ReadFile commands."""
        forms = {
            "Load on the next line": ('Lemma l : True.\nProof. exact I. Qed.\nLoad\n  "cheat".\n', 3, "Load"),
            "a comment first": ('(* c *) Load "cheat".\n', 1, "Load"),
            "an attribute": ('Lemma l : True.\nProof. exact I. Qed.\n#[local] Load "cheat".\n', 3, "Load"),
            "a control prefix": ('Lemma l : True.\nProof. exact I. Qed.\nTimeout 5 Time Load "cheat".\n', 3, "Load"),
            "Fail": ('Lemma l : True.\nProof. exact I. Qed.\nFail Cd "/tmp".\n', 3, "Cd"),
            "Extra Dependency split": ('Extra (* c *)\n  Dependency "CHANGELOG.md" as log.\n', 1, "Extra Dependency"),
            "From ... Extra Dependency": ('From Foo Extra Dependency "a" as a.\n', 1, "Extra Dependency"),
            "ReadFileBytes": ("Definition b := ReadFileBytes.\n", 1, "ReadFileBytes"),
            "a control flag before an attribute": (
                'Lemma l : True.\nProof. exact I. Qed.\nTime #[warnings="-deprecated"] Load "cheat".\n', 3, "Load"),
            "a legacy attribute": ('Lemma l : True.\nProof. exact I. Qed.\nProgram Load "cheat".\n', 3, "Load"),
            "Timeout in hexadecimal": ('Lemma l : True.\nProof. exact I. Qed.\nTimeout 0x5 Load "cheat".\n', 3, "Load"),
            "a bullet": ('Lemma l : True.\nProof.\n- Load "cheat".\n', 3, "Load"),
            "a byte-order mark": ('\ufeffLoad "cheat".\n', 1, "Load"),
            "Locate File": ('Locate File "cheat.v".\n', 1, "Locate File"),
            "a goal selector and a brace": ('Lemma l : True.\nProof.\n1:{ Load "cheat".\n', 3, "Load"),
        }
        for name, (body, line, word) in forms.items():
            with self.subTest(form=name):
                # a Timeout prefix is also a wall-clock limit, refused on its own (test_wall_clock_timeouts)
                found = [str(f) for f in self.proof(body) if "wall-clock" not in str(f)]
                self.assertEqual([(f.split(": ")[0].rsplit(":", 1)[-1], "%r is" % word in f) for f in found],
                                 [(str(line), True)], found)

    def test_a_forbidden_command_split_across_lines_is_refused(self):
        found = self.proof("Declare\n  ML (* c *) Module \"x\".\nAdd\nLoadPath \"y\" as Y.\n")
        self.assertEqual(sorted(str(f).split(": ")[0].rsplit(":", 1)[-1] for f in found), ["1", "3"], found)

    def test_a_token_that_rocq_lexes_otherwise_is_refused(self):
        """A notation token holding a '(' or a '"' can make Rocq read as code what these rules take for a comment or
        a string; such a token, and a comment right after '.', '`' or ':', are refused."""
        for body in ('Notation "<(*" := 0 (at level 0).\nDefinition a := <(*.\nLoad "cheat".\n',
                     'Notation "<""" := 0 (at level 0).\nDefinition a := <".\nLoad "cheat".\n',
                     'Notation "*" := tt (at level 0).\nDefinition a := `(*).\nLoad "cheat".\n'):
            with self.subTest(body=body):
                found = [str(f) for f in self.proof(body)]
                self.assertEqual([f.split(": ")[0].rsplit(":", 1)[-1] for f in found],
                                 ["2" if "`" in body else "1"], found)
        self.assertEqual(self.proof('Local Notation "\'HBF.(\' f \')\'" := (f) (at level 0).\n'), [])

    def test_a_rocq_file_with_a_nul_byte_is_refused(self):
        found = self.proof('(* \0 *)\nLoad "cheat".\n')
        self.assertEqual([f.msg.split(" (")[0] for f in found], ["a Rocq file that is not read as text"], found)

    def test_a_generated_rocq_file_that_would_read_a_file_is_refused(self):
        with tree() as t:
            path = "projects/zlib/checksum_fuzzer/Statements.v"
            t.write(path, t.read(path) + 'Load "x".\nDefinition y := Load.\n')
            found = [str(f) for f in t.lint() if f.rule == "proofs" and path in str(f)]
        self.assertEqual(len(found), 1, found)
        self.assertIn("'Load' is not allowed in a file of projects/", found[0])


# The three build files of zlib/checksum_fuzzer that oft check builds from, as main holds them at its merge of pull
# request 3715: the statement folder's dune, the proofs folder's barrier dune and the proof library's lib/dune
MAIN_BUILD_FILES = {
    "projects/zlib/checksum_fuzzer/dune":
        "; generated by oft generate from harness.yaml; do not edit.\n"
        "(rocq.theory\n"
        " (name OSSVerify.zlib.checksum_fuzzer)\n"
        " (package rocq-oss-verify-zlib)\n"
        " (theories Stdlib stdpp ReadFile Flocq LinuxProcessSemantics OSSVerify.Core))\n"
        "\n"
        "(include_subdirs qualified)\n",
    "projects/zlib/checksum_fuzzer/proofs/dune":
        "; generated by oft generate; do not edit.\n"
        "; The statement theory of the folder above takes every subfolder (include_subdirs qualified).  What this "
        "folder\n"
        "; holds is not part of it: each proof and the proof library have their own dune file, and dune 3.23 fails on "
        "a\n"
        "; theory nested in another's subfolders.\n"
        "(include_subdirs no)\n",
    "projects/zlib/checksum_fuzzer/proofs/lib/dune":
        "; generated by oft generate; do not edit.\n"
        "; The proof library of this harness: every .v file below, at any depth.\n"
        "(include_subdirs qualified)\n"
        "(rocq.theory\n"
        " (name OSSVerify.Proofs.zlib.checksum_fuzzer.lib)\n"
        " (package rocq-oss-verify-zlib-proofs)\n"
        " (theories Stdlib stdpp ReadFile Flocq LinuxProcessSemantics OSSVerify.Core Ltac2 "
        "OSSVerify.zlib.checksum_fuzzer))\n",
}


class BuildFiles(unittest.TestCase):
    """proofs: a build file oft check builds from (lint.BUILD_FILE: a statement folder's dune, the proofs folder's
    barrier dune, a proof library's lib/dune, in either layout) holds a theory's name, package and theories and an
    include_subdirs mode alone, as check.build_file_problems of #2900 will hold it.  A (flags ...) field or
    an (env ...) stanza there reaches `rocq compile`, and the audit does not see every flag (OSSV-688)."""
    STATEMENT, BARRIER, LIB = MAIN_BUILD_FILES
    OLD_LIB = layout.proof_lib_dir("zlib", "checksum_fuzzer", layout.OLD) + "/dune"
    # a theory for a file that holds none (the barrier), so that a field has a stanza to be in
    THEORY = "(rocq.theory\n (name OSSVerify.Other)\n (theories Stdlib))\n"
    ENV = "(env (_ (rocq (flags (:standard -impredicative-set)))))\n"

    @classmethod
    def with_theory(cls, text):
        return text if "(rocq.theory\n" in text else text + cls.THEORY

    @classmethod
    def with_field(cls, text, field):
        """text with field as the first field of its rocq.theory (one added where it has none)."""
        return cls.with_theory(text).replace("(rocq.theory\n", "(rocq.theory\n" + field, 1)

    # each kind of field or stanza the rule refuses: (what it does to a file's text, what the finding says of it)
    REFUSED = {
        "a flags field": (lambda text: BuildFiles.with_field(text, " (flags -type-in-type)\n"),
                          "(flags -type-in-type) in rocq.theory, which may hold only (name ...), (package ...), "
                          "(theories ...)"),
        "an env stanza": (lambda text: text + BuildFiles.ENV,
                          "(env (_ (rocq (flags (:standard -impredicative-set))))) is no rocq.theory or include_subdirs "
                          "stanza"),
        "an unlisted field": (lambda text: BuildFiles.with_field(text, " (ocamlopt_flags (:standard -O3))\n"),
                              "(ocamlopt_flags (:standard -O3)) in rocq.theory, which may hold only"),
        "a second rocq.theory": (lambda text: BuildFiles.with_theory(text) + BuildFiles.THEORY,
                                 "a second rocq.theory stanza"),
        "another stanza": (lambda text: text + "(rule (targets x) (action (with-stdout-to x (echo x))))\n",
                           "(rule (targets x) (action (with-stdout-to x (echo x)))) is no rocq.theory or "
                           "include_subdirs stanza"),
    }

    @contextlib.contextmanager
    def unit(self, lay=layout.NEW):
        """A copy of the fixture whose zlib/checksum_fuzzer has a proof library in lay, rendered."""
        with tree() as t:
            t.write(layout.proof_lib_dir("zlib", "checksum_fuzzer", lay) + "/Base.v", "Definition one := 1.\n")
            self.assertEqual(t.generate(), 0, t.last_output)
            yield t

    def found(self, t, rels):
        """{rel: [str of each proofs finding of the lint of t on rel]} for each of rels."""
        found = t.lint()
        return {rel: [str(f) for f in found if f.rule == "proofs" and f.where == rel] for rel in rels}

    def test_the_files_main_holds_pass(self):
        for rel, text in MAIN_BUILD_FILES.items():
            with self.subTest(file=rel):
                self.assertTrue(lint.BUILD_FILE.fullmatch(rel))
                self.assertEqual(lint.build_file_problems(text), [])
        with self.unit() as t:
            for rel, text in MAIN_BUILD_FILES.items():
                t.write(rel, text)
            self.assertEqual(self.found(t, MAIN_BUILD_FILES), {rel: [] for rel in MAIN_BUILD_FILES})

    def test_the_rendered_files_pass_and_no_other_dune_file_is_read(self):
        """What oft generate renders passes, in either layout; a dune file oft check holds to its rendering alone
        (a proof directory's, images/dune, whose rules build the images) is not this rule's."""
        for lay, rels in ((layout.NEW, (self.STATEMENT, self.BARRIER, self.LIB)), (layout.OLD, (self.OLD_LIB,))):
            with self.subTest(layout=lay), self.unit(lay) as t:
                for rel in rels:
                    self.assertTrue(os.path.isfile(t.path(rel)), rel)
                self.assertEqual(self.found(t, rels), {rel: [] for rel in rels})
        for rel in ("projects/zlib/checksum_fuzzer/images/dune", "projects/zlib/checksum_fuzzer/proofs/plain_halts/dune",
                    "projects/zlib/checksum_fuzzer/counterexamples/dune", "theories/dune", "dune-project"):
            with self.subTest(file=rel):
                self.assertIsNone(lint.BUILD_FILE.fullmatch(rel))

    def test_each_refused_field_or_stanza_in_each_file_is_a_finding_that_names_both(self):
        for lay, rels in ((layout.NEW, (self.STATEMENT, self.BARRIER, self.LIB)), (layout.OLD, (self.OLD_LIB,))):
            with self.unit(lay) as t:
                rendered = {rel: t.read(rel) for rel in rels}
                for kind, (change, said) in self.REFUSED.items():
                    with self.subTest(layout=lay, kind=kind):
                        for rel in rels:
                            t.write(rel, change(rendered[rel]))
                        found = self.found(t, rels)
                        for rel in rels:
                            self.assertEqual(len(found[rel]), 1, found)
                            self.assertTrue(found[rel][0].startswith("proofs %s: %s" % (rel, said)), found[rel])

    def test_a_build_file_with_a_nul_byte_is_refused(self):
        with self.unit() as t:
            t.write(self.LIB, t.read(self.LIB) + "; \0\n")
            self.assertEqual(self.found(t, [self.LIB]),
                             {self.LIB: ["proofs %s: a build file oft check builds from that is not read as text (it "
                                         "holds a NUL byte, or it is not a regular file of at most its cap) is not "
                                         "allowed" % self.LIB]})

    def test_what_the_reader_cannot_read_or_the_set_does_not_allow_is_refused(self):
        theory = "(rocq.theory\n (name OSSVerify.Proofs.zlib.checksum_fuzzer.lib))\n"
        for name, text in [
                ("modules_flags", self.with_field(theory, " (modules_flags ((Base (-impredicative-set))))\n")),
                ("stdlib", self.with_field(theory, " (stdlib no)\n")),
                ("plugins", self.with_field(theory, " (plugins evil.plugin)\n")),
                ("modules", self.with_field(theory, " (modules :standard)\n")),
                ("a bare atom as a field", self.with_field(theory, " -impredicative-set\n")),
                ("rocq.extraction", theory + "(rocq.extraction (prelude Base) (extracted_modules base))\n"),
                ("subdir", theory + "(subdir sub (rocq.theory (name X)))\n"),
                ("a bare atom between stanzas", theory + "flags\n"),
                ("a second include_subdirs", "(include_subdirs no)\n(include_subdirs qualified)\n"),
                ("a second name", self.with_field(theory, " (name Other)\n")),
                ("a name of two atoms", "(rocq.theory (name A B))\n"),
                ("a theories list with a flag", "(rocq.theory (name A) (theories :standard))\n"),
                ("a theories list with a form", "(rocq.theory (name A) (theories (flags x)))\n"),
                ("an include_subdirs of no mode", "(include_subdirs everything)\n"),
                ("a string", '(rocq.theory (name "A"))\n'),
                ("a sexp comment", "(rocq.theory (name A) #;(flags x))\n"),
                ("a block comment", "(rocq.theory (name A)) #| (env) |#\n"),
                ("a character outside printable ASCII", "(rocq.theory\u00a0(name A))\n"),
                ("a '(' with no ')'", "(rocq.theory (name A)\n"),
                ("a ')' with no '('", "(rocq.theory (name A)))\n")]:
            with self.subTest(case=name):
                self.assertNotEqual(lint.build_file_problems(text), [])

    def test_comments_and_blanks_pass(self):
        self.assertEqual(lint.build_file_problems("; a comment (flags x)\n\t(include_subdirs qualified) ; (env)\r\n"),
                         [])


# a contract file of zlib/checksum_fuzzer (old layout), and the build plain's symbol fact the ContractLiterals tests
# give it, in place of the fixture's: (name, kind, address, size)
CONTRACT = "proofs/zlib/checksum_fuzzer/lib/Prog/pcap_source_next_c.v"
CONTRACT_FACT = [("_start", "func", 0x11260, 0), ("pcap_source_next", "func", 0x132a0, 896),
                 ("dummy", "func", 0x13620, 4), ("dummy", "func", 0x13624, 4), (".text", "section", 0x11260, 0xb000),
                 ("stderr", "object", 0x1d800, 224), (".data", "section", 0x1d800, 0xe0),
                 (".got", "section", 0x1d8e0, 152), (".got", "section", 0x1d978, 8), (".bss", "section", 0x1e000, 64)]
# the harness theory of the contract's fuzz target, in the fixture's namespace (its release.yaml names none)
HARNESS_THEORY = names.rocq_harness(names.NAMESPACE_DEFAULT, "zlib", "checksum_fuzzer")
# the imports a contract writes before its first definition, so a definition below is on line 3
CONTRACT_HEAD = ("From Stdlib Require Import ZArith.\n"
                 "From %s Require Import Symbols.\n" % HARNESS_THEORY)


def put_contract_fact(t, rows=CONTRACT_FACT, build="plain"):
    """Write zlib/checksum_fuzzer's symbol fact of build, of the binary harness.yaml pins, with rows (name, kind,
    address, size) and stand-in hashes."""
    pin = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")["builds"][build]["sha256"]
    symbols.write(t.path(layout.symbol_fact("zlib", "checksum_fuzzer", build)),
                  [symbols.Sym(n, k, a, s, "1f" * 32 if s else "-", "2e" * 32 if k == "func" and s else "-", "-", "-")
                   for n, k, a, s in rows], pin)


class ContractLiterals(unittest.TestCase):
    """contract-literals: a contract file (lib/Prog/**/<fn>_c.v, or under lib/U/, lib/A/ or lib/B/) of a fuzz target
    with a symbol fact names each address from Symbols.v, never as a numeral (hexadecimal or decimal) inside an
    allocated section of one of its builds, and names only what the build's Symbols.v defines (spec R3, A2)."""

    def lint(self, files, fact=True, more=(), **kw):
        """The contract-literals findings of the fixture with files ({path: text}, or the text of CONTRACT) written,
        and the plain symbol fact CONTRACT_FACT, or none at all, and more [(build, rows)] facts."""
        if isinstance(files, str):
            files = {CONTRACT: files}
        with tree() as t:
            if fact:
                put_contract_fact(t)
            else:
                os.remove(t.path(layout.symbol_fact("zlib", "checksum_fuzzer", "plain")))
            for build, rows in more:
                put_contract_fact(t, rows, build)
            for rel, text in files.items():
                t.write(rel, text)
            t.generate()
            return [str(f) for f in t.lint(**kw) if f.rule == "contract-literals"]

    @staticmethod
    def found(line, msg, rel=CONTRACT):
        return "contract-literals %s:%d: %s" % (rel, line, msg)

    def test_an_entry_address_in_a_contract_is_refused(self):
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition PCAP_SOURCE_NEXT : Z := 0x132a0.\n"),
                         [self.found(3, "0x132a0 is inside .text of plain: name it from Symbols")])
        for literal in ("0X132A0", "0x1_32a0", "0x11260", "0x1c25f"):   # .text is [0x11260, 0x1c260)
            with self.subTest(literal=literal):
                self.assertEqual(self.lint(CONTRACT_HEAD + "Definition A : Z := (%s + 4)%%Z.\n" % literal),
                                 [self.found(3, "%s is inside .text of plain: name it from Symbols" % literal)])

    def test_a_decimal_address_is_refused_too(self):
        """Spec A2: no literal address, in any base.  78496 is 0x132a0, inside .text; a decimal numeral is read whole,
        fraction and exponent (rocq 9.2: 784.96e2 is 78496 in Q), with the hexadecimal rule's exclusions: an integer
        no allocated section holds, a value with a fraction left, a numeral inside a name, a comment or a string."""
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition E : Z := 78496.\nDefinition F : Z := (78_496 + 4)%Z.\n"
                                   "Definition G : Q := 784.96e2.\nDefinition H : Q := 7849600e-2.\n"),
                         [self.found(3, "78496 is inside .text of plain: name it from Symbols"),
                          self.found(4, "78_496 is inside .text of plain: name it from Symbols"),
                          self.found(5, "784.96e2 is inside .text of plain: name it from Symbols"),
                          self.found(6, "7849600e-2 is inside .text of plain: name it from Symbols")])
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition A : Z := 65536.\nDefinition B : Z := 115296.\n"
                                   "Definition C : Q := 78496.5.\nDefinition D : Q := 7849.6.\n"
                                   "Definition A_78496 : Z := 8.\n(* 78496 *)\nDefinition S := \"78496\".\n"
                                   "Definition T : Q := 1e99999999999999999999.\nDefinition U : Z := %s.\n"
                                   % ("7" * 5000)), [])

    def test_a_literal_inside_data_is_refused(self):
        """A data object, and a GOT slot, which no symbol names: each is inside an allocated section."""
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition A_STDERR : Z := 0x1d800.\n"
                                   "Definition A_GOT_STDERR : Z := 0x1d920.\n"),
                         [self.found(3, "0x1d800 is inside .data of plain: name it from Symbols"),
                          self.found(4, "0x1d920 is inside .got of plain: name it from Symbols")])

    def test_a_constant_no_section_holds_passes(self):
        """A division's magic multiplier, a float's bits, a stack bound and the first byte past .text are inside no
        allocated section of any build: they are no address Symbols.v could name."""
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition D : Z := 0xcccccccd.\n"
                                   "Definition E : Z := 0xe38e38e38e38e38f.\nDefinition F : Z := 0x40b7700000000000.\n"
                                   "Definition G : Z := 0x7fffa000.\nDefinition H : Z := 0x1c260.\n"), [])

    def test_the_image_base_passes_when_no_section_holds_it(self):
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition IMG_LO : Z := 0x10000.\n"), [])

    def test_a_section_of_any_build_with_a_symbol_fact_counts(self):
        """A literal inside a section of the ubsan build is refused in a plain contract too; the message names the
        first build, in the fixed order plain, ubsan, asan, asan-ubsan, whose section holds it."""
        ubsan = [("main", "func", 0x20000, 16), (".text", "section", 0x20000, 0x1000)]
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition A : Z := 0x20010.\nDefinition B : Z := 0x132a0.\n",
                                   more=[("ubsan", ubsan)]),
                         [self.found(3, "0x20010 is inside .text of ubsan: name it from Symbols"),
                          self.found(4, "0x132a0 is inside .text of plain: name it from Symbols")])

    def test_a_tls_section_yields_to_the_section_its_addresses_overlap(self):
        """A .tbss's addresses are a template's and overlap the sections after it: a literal in both is named by the
        section that starts last."""
        rows = CONTRACT_FACT + [(".tbss", "section", 0x1c260, 0x100), (".init_array", "section", 0x1c270, 8)]
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition A : Z := 0x1c270.\nDefinition B : Z := 0x1c260.\n",
                                   more=[("plain", rows)]),
                         [self.found(3, "0x1c270 is inside .init_array of plain: name it from Symbols"),
                          self.found(4, "0x1c260 is inside .tbss of plain: name it from Symbols")])

    def test_a_symbols_reference_is_clean(self):
        self.assertEqual(self.lint(CONTRACT_HEAD
                                   + "Definition PCAP_SOURCE_NEXT : Z := Symbols.Plain.s_pcap_source_next.\n"), [])

    def test_every_namespace_of_symbols_v_is_read(self):
        """Symbols.v defines the address and the size of each function, of size 0 too, and of each data object, and
        in Sec those of each allocated section: a reference to any of them is clean."""
        self.assertEqual(self.lint(CONTRACT_HEAD
                                   + "Definition NEXT_SIZE : Z := Symbols.Plain.Size.s_pcap_source_next.\n"
                                   "Definition START : Z := Symbols.Plain.s__start.\n"
                                   "Definition A_STDERR : Z := Symbols.Plain.s_stderr + 8.\n"
                                   "Definition BSS : Z := Symbols.Plain.Sec.s_bss + 0x40.\n"
                                   "Definition BSS_SIZE : Z := Symbols.Plain.Sec.Size.s_bss.\n"), [])

    def test_an_address_in_a_comment_is_clean(self):
        self.assertEqual(self.lint(CONTRACT_HEAD + "(* pcap_source_next was at 0x132a0 in 1.8.0 *)\n"
                                   'Definition note := "0x132a0".\n'), [])

    def test_a_small_constant_is_clean(self):
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition NEXT_K : Z := 5744.\nDefinition M : Z := 0xffff.\n"
                                   "Definition A_0x132a0 : Z := 0.\n"), [])

    def test_a_harness_without_a_symbol_fact_is_not_judged(self):
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition PCAP_SOURCE_NEXT : Z := 0x132a0.\n"
                                   "Definition GONE : Z := Symbols.Plain.s_gone.\n", fact=False), [])

    def test_a_symbol_the_map_lacks_is_refused(self):
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition GONE : Z := Symbols.Plain.s_gone.\n"),
                         [self.found(3, "plain has no symbol s_gone")])

    def test_a_size_or_a_section_the_map_lacks_is_refused(self):
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition A : Z := Symbols.Plain.Size.s_gone.\n"
                                   "Definition B : Z := Symbols.Plain.Sec.s_rodata.\n"
                                   "Definition C : Z := Symbols.Plain.Sec.Size.s_pcap_source_next.\n"),
                         [self.found(3, "plain has no symbol Size.s_gone"),
                          self.found(4, "plain has no symbol Sec.s_rodata"),
                          self.found(5, "plain has no symbol Sec.Size.s_pcap_source_next")])

    def test_a_name_two_symbols_share_has_no_identifier(self):
        """musl's static dummy is two functions of the build, so Symbols.v gives it no identifier (names.rocq_idents);
        the same for two sections of one name."""
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition DUMMY : Z := Symbols.Plain.s_dummy.\n"
                                   "Definition GOT : Z := Symbols.Plain.Sec.s_got.\n"),
                         [self.found(3, "plain has no symbol s_dummy: dummy names two or more functions or objects "
                                        "of plain, so Symbols.v gives it no identifier"),
                          self.found(4, "plain has no symbol Sec.s_got: .got names two or more sections of plain, so "
                                        "Symbols.v gives it no identifier")])

    def test_a_build_without_a_symbol_fact_has_no_module(self):
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition A : Z := Symbols.Asan.s_pcap_source_next.\n"),
                         [self.found(3, "asan has no symbol fact: Symbols.v has no module Asan")])

    def test_the_forms_a_reference_is_written_in(self):
        """A reference is read qualified (Symbols.Plain.s_x, also under its library's path) and, after Require Import
        Symbols, as Plain.s_x; Plain.<name> of any other module (the image's Plain.M) is no reference."""
        self.assertEqual(self.lint(CONTRACT_HEAD
                                   + "Definition A : Z := %s.Symbols.Plain.s_gone.\n" % HARNESS_THEORY
                                   + "Definition B : Z := Plain.s_gone + Plain.s_pcap_source_next.\n"
                                   "Definition C : Z := Plain.Sec.Size.s_gone.\n"
                                   "Definition D := Plain.M.loaded_segments.\n"),
                         [self.found(3, "plain has no symbol s_gone"), self.found(4, "plain has no symbol s_gone"),
                          self.found(5, "plain has no symbol Sec.Size.s_gone")])

    def test_a_name_split_by_blanks_or_comments_is_read_whole(self):
        """Rocq reads `Symbols.Plain\n  .s_x`, `Symbols.Plain (* c *).s_x` and `Symbols .Plain .Sec .s_x` as the one
        name Symbols.Plain.s_x (rocq 9.2 compiles each): blanks and comments may stand before each `.field`."""
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition A : Z := Symbols.Plain\n  .s_gone.\n"
                                   "Definition B : Z := Symbols.Plain (* c *).s_gone.\n"
                                   "Definition C : Z := Symbols .Plain .Sec .s_gone.\n"
                                   "Definition D : Z := Symbols.Plain\n  .s_pcap_source_next.\n"
                                   "Definition E : Z := Plain (* c *)\n  .s_gone.\n"),
                         [self.found(3, "plain has no symbol s_gone"), self.found(5, "plain has no symbol s_gone"),
                          self.found(6, "plain has no symbol Sec.s_gone"), self.found(9, "plain has no symbol s_gone")])

    def test_a_longer_path_under_a_defined_name_is_refused(self):
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition A : Z := Symbols.Plain.s_pcap_source_next.s_gone.\n"
                                   "Definition B : Z := Plain.s_pcap_source_next.s_gone.\n"
                                   "Definition C : Z := Symbols.Plain.Sec.s_bss.Size.\n"),
                         [self.found(3, "plain has no symbol s_pcap_source_next.s_gone"),
                          self.found(4, "plain has no symbol s_pcap_source_next.s_gone"),
                          self.found(5, "plain has no symbol Sec.s_bss.Size")])

    def test_a_hexadecimal_numeral_is_read_whole(self):
        """A hexadecimal numeral has a fraction and a binary exponent too (rocq 9.2: 0x1.32ap16 is 78496 in Q):
        its value decides, and one that is not an integer is no address.  An exponent far past any address is read
        without computing its power of two, which would not fit in memory (1 << 10**17 is a MemoryError), and one of
        5000 digits without int(), which refuses more than 4300 decimal digits."""
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition A : Q := 0x1.32ap16.\nDefinition B : Q := 0x2654p3.\n"
                                   "Definition C : Q := 0x132a0.0p-16.\nDefinition D : Q := 0x132a0.8p0.\n"
                                   "Definition E : Q := 0x1p99999999999999999.\n"
                                   "Definition F : Q := 0x1p-99999999999999999.\n"
                                   "Definition G : Z := 0x132a0.\nDefinition H : Q := 0x1p%s.\n" % ("1" * 5000)),
                         [self.found(3, "0x1.32ap16 is inside .text of plain: name it from Symbols"),
                          self.found(4, "0x2654p3 is inside .text of plain: name it from Symbols"),
                          self.found(9, "0x132a0 is inside .text of plain: name it from Symbols")])

    def test_a_padded_exponent_is_read_by_its_value(self):
        """Zeros before an exponent's digits change nothing (rocq 9.2: each numeral below is 78496 in Q), so they do
        not count toward the exponent-length guard, with either sign."""
        self.assertEqual(self.lint(CONTRACT_HEAD + "Definition A : Q := 0x132a0p0000000000000000000.\n"
                                   "Definition B : Q := 0x1.32ap0000000000000000016.\n"
                                   "Definition C : Q := 0x132a00p-0000000000000000000004.\n"),
                         [self.found(3, "0x132a0p0000000000000000000 is inside .text of plain: name it from Symbols"),
                          self.found(4, "0x1.32ap0000000000000000016 is inside .text of plain: name it from Symbols"),
                          self.found(5, "0x132a00p-0000000000000000000004 is inside .text of plain: name it from "
                                        "Symbols")])

    def test_only_contract_files_are_judged(self):
        body = CONTRACT_HEAD + "Definition A : Z := 0x132a0.\n"
        lib = "proofs/zlib/checksum_fuzzer/lib/"
        judged = [lib + p for p in ("A/Prog/memcmp_c.v", "B/Prog/memcmp_c.v", "Prog/CF/cf_next_c.v",
                                    "Prog/pcap_source_next_c.v", "U/Prog/pcap_source_next_c.v")]
        files = dict.fromkeys(judged + [lib + p for p in ("Prog/StdioModel.v", "Lib/Mem_c.v", "X/Prog/memcmp_c.v",
                                                          "Prog/c.v")], body)
        serial = self.lint(files, jobs=1)
        self.assertEqual(sorted(serial), [self.found(3, "0x132a0 is inside .text of plain: name it from Symbols", rel)
                                          for rel in judged])
        self.assertEqual(self.lint(files, jobs=4), serial)

    def test_a_contract_file_in_the_per_project_layout_is_judged(self):
        rel = "projects/zlib/checksum_fuzzer/proofs/lib/Prog/pcap_source_next_c.v"
        self.assertEqual(self.lint({rel: CONTRACT_HEAD + "Definition A : Z := 0x132a0.\n"}),
                         [self.found(3, "0x132a0 is inside .text of plain: name it from Symbols", rel)])


# a generated proof file of zlib/checksum_fuzzer, in each layout, and the two lines that open one
READ_FROM_REL = "proofs/zlib/checksum_fuzzer/lib/A/AB12.v"
READ_FROM_HEAD = "(* Copyright 2026 Anthropic PBC *)\n(* SPDX-License-Identifier: Apache-2.0 OR MIT *)\n"
# a digest that is no build's pin, and a stand-in for the unstripped twin's, which harness.yaml never pins
READ_FROM_WRONG = "ab" * 32
READ_FROM_TWIN = "9b" * 32


class ReadFrom(unittest.TestCase):
    """read-from: the `(* Read from: ... *)` comment of a proof file names a binary its own fuzz target's
    harness.yaml records, and every SHA-256 it holds but the unstripped twin's is that build's pin there."""

    def setUp(self):
        with tree() as t:
            builds = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")["builds"]
        self.pin = builds["asan"]["sha256"]
        self.bytes = builds["asan"]["bytes"]
        self.plain_pin = builds["plain"]["sha256"]

    def lint(self, comment, rel=READ_FROM_REL):
        """The read-from findings of the fixture with comment written as the third line of rel."""
        with tree() as t:
            t.write(rel, READ_FROM_HEAD + comment + "\nDefinition TFIB_MAIN : Z := 1.\n")
            t.generate()
            return [str(f) for f in t.lint() if f.rule == "read-from"]

    def found(self, msg, rel=READ_FROM_REL, line=3):
        return "read-from %s:%d: %s" % (rel, line, msg)

    def comment(self, digest=None, name="checksum_fuzzer.asan", twin=READ_FROM_TWIN):
        return ("(* Read from: %s (zlib/checksum_fuzzer asan) sha256 %s; unstripped twin sha256 %s *)"
                % (name, self.pin if digest is None else digest, twin))

    def test_a_comment_that_names_the_pinned_binary_passes(self):
        self.assertEqual(self.lint(self.comment()), [])

    def test_a_comment_that_names_another_image_is_refused(self):
        """The one finding names the file, the line, the digest the comment holds and the digest harness.yaml pins."""
        self.assertEqual(
            self.lint(self.comment(READ_FROM_WRONG)),
            [self.found("reads checksum_fuzzer.asan at sha256 %s, but harness.yaml pins the asan build of "
                        "zlib/checksum_fuzzer at sha256 %s (%d bytes)" % (READ_FROM_WRONG, self.pin, self.bytes))])

    def test_the_pin_written_inside_the_parenthesis_is_read(self):
        """Some generators write `pin <hex>` beside the build name instead of `sha256 <hex>` after it; the digest is
        the same claim, and a wrong one there is the same finding."""
        form = "(* Read from: checksum_fuzzer.asan (zlib/checksum_fuzzer asan, pin %s); unstripped twin sha256 %s *)"
        self.assertEqual(self.lint(form % (self.pin, READ_FROM_TWIN)), [])
        self.assertEqual(
            self.lint(form % (READ_FROM_WRONG, READ_FROM_TWIN)),
            [self.found("reads checksum_fuzzer.asan at sha256 %s, but harness.yaml pins the asan build of "
                        "zlib/checksum_fuzzer at sha256 %s (%d bytes)" % (READ_FROM_WRONG, self.pin, self.bytes))])

    def test_the_unstripped_twin_s_digest_is_not_compared(self):
        """The twin is the same link without --strip-all, read for its symbol names; no harness.yaml pins it, so its
        digest differs from the published binary's in every one of these comments and is not a finding."""
        self.assertEqual(self.lint(self.comment(twin="1c" * 32)), [])

    def test_a_binary_that_is_no_build_of_the_fuzz_target_is_refused(self):
        self.assertEqual(
            self.lint(self.comment(name="cgif_file_fuzzer.asan")),
            [self.found("reads cgif_file_fuzzer.asan, which is no build of zlib/checksum_fuzzer: its builds are "
                        "checksum_fuzzer.asan, checksum_fuzzer.asan-ubsan, checksum_fuzzer.plain, "
                        "checksum_fuzzer.ubsan")])

    def test_another_build_s_pin_of_the_same_fuzz_target_is_refused(self):
        """The likeliest real mix-up: the digest is a pin of this fuzz target, of the wrong build.  Each digest is
        compared with the pin of the build the comment itself names, not with the target's pins as a set."""
        self.assertEqual(
            self.lint(self.comment(self.plain_pin)),
            [self.found("reads checksum_fuzzer.asan at sha256 %s, but harness.yaml pins the asan build of "
                        "zlib/checksum_fuzzer at sha256 %s (%d bytes)" % (self.plain_pin, self.pin, self.bytes))])

    def test_a_comment_with_no_digest_of_the_binary_is_refused(self):
        """A comment that names the image and only the twin's digest pins no build at all."""
        self.assertEqual(
            self.lint("(* Read from: checksum_fuzzer.asan (zlib/checksum_fuzzer asan); "
                      "unstripped twin sha256 %s *)" % READ_FROM_TWIN),
            [self.found("reads checksum_fuzzer.asan and names no SHA-256 of it, so it pins no build: harness.yaml "
                        "pins the asan build at sha256 %s (%d bytes)" % (self.pin, self.bytes))])

    def test_every_comment_of_a_file_is_judged(self):
        two = self.comment() + "\n" + self.comment(READ_FROM_WRONG)
        self.assertEqual(
            self.lint(two),
            [self.found("reads checksum_fuzzer.asan at sha256 %s, but harness.yaml pins the asan build of "
                        "zlib/checksum_fuzzer at sha256 %s (%d bytes)" % (READ_FROM_WRONG, self.pin, self.bytes),
                        line=4)])

    def test_a_comment_in_the_per_project_layout_is_judged(self):
        rel = "projects/zlib/checksum_fuzzer/proofs/lib/A/AB12.v"
        self.assertEqual(
            self.lint(self.comment(READ_FROM_WRONG), rel=rel),
            [self.found("reads checksum_fuzzer.asan at sha256 %s, but harness.yaml pins the asan build of "
                        "zlib/checksum_fuzzer at sha256 %s (%d bytes)" % (READ_FROM_WRONG, self.pin, self.bytes),
                        rel=rel)])

    def test_a_build_record_s_copy_of_someone_else_s_proof_text_is_not_read(self):
        """provenance/recipe/ and provenance/port/ ship as they are and describe the donor's image, not this fuzz
        target's binaries."""
        for rel in ("proofs/zlib/checksum_fuzzer/provenance/recipe/AB12.v",
                    "proofs/zlib/checksum_fuzzer/provenance/port/AB12.v"):
            with self.subTest(rel=rel):
                self.assertEqual(self.lint(self.comment(READ_FROM_WRONG), rel=rel), [])

    def test_a_file_outside_a_proofs_folder_is_not_read(self):
        self.assertEqual(self.lint(self.comment(READ_FROM_WRONG), rel="theories/AB12.v"), [])

    def test_a_second_digest_that_is_not_the_twin_s_is_judged_too(self):
        """Every digest the comment holds outside the twin's clause is the pin, wherever it stands: a comment that
        names the pin and then another image's digest is a finding, and the digest after the twin's clause is read
        as the one before it is."""
        self.assertEqual(
            self.lint("(* Read from: checksum_fuzzer.asan (zlib/checksum_fuzzer asan) sha256 %s; unstripped twin "
                      "sha256 %s; control image sha256 %s *)" % (self.pin, READ_FROM_TWIN, READ_FROM_WRONG)),
            [self.found("reads checksum_fuzzer.asan at sha256 %s, but harness.yaml pins the asan build of "
                        "zlib/checksum_fuzzer at sha256 %s (%d bytes)" % (READ_FROM_WRONG, self.pin, self.bytes))])

    def test_a_comment_with_no_closing_star_is_read_to_the_end_of_the_file(self):
        """A comment that is never closed still names a binary and holds a digest, and both are judged."""
        self.assertEqual(
            self.lint("(* Read from: checksum_fuzzer.asan (zlib/checksum_fuzzer asan) sha256 %s\n"
                      % READ_FROM_WRONG + "Definition TAIL : Z := 2.\n"),
            [self.found("reads checksum_fuzzer.asan at sha256 %s, but harness.yaml pins the asan build of "
                        "zlib/checksum_fuzzer at sha256 %s (%d bytes)" % (READ_FROM_WRONG, self.pin, self.bytes))])

    def test_an_unclosed_comment_costs_one_pass_over_the_file(self):
        """The pattern ends `(?:\\*\\)|\\Z)` rather than `\\*\\)`: one that can fail backtracks over every start of
        the comment, and this file -- an 80 KB name token that no `*)` follows -- took 22.8 s that way, which at the
        5 MiB cap on a Rocq file is hours.  Rocq compiles a file whose string literal holds `(*`, so a file like this
        is not only a hand-written one.  The rule reads it in about a millisecond, and still judges it."""
        text = READ_FROM_HEAD + "(* Read from: " + "a" * 80000 + " sha256 %s\n" % READ_FROM_WRONG
        with tree() as t:
            t.write(READ_FROM_REL, text)
            loaded = facts.load(t.root)
        started = time.monotonic()
        found = lint.scan_read_from(text, READ_FROM_REL, loaded)
        elapsed = time.monotonic() - started
        self.assertEqual([(f.rule, f.where) for f in found], [("read-from", READ_FROM_REL + ":3")])
        self.assertIn("is no build of zlib/checksum_fuzzer", found[0].msg)
        self.assertLess(elapsed, 5, "the pattern backtracks over every start of the comment")


class ReadFromRelocated(unittest.TestCase):
    """read-from, a relocated file: a proof ported from another fuzz target keeps the donor's `Read from:` line and
    gains one of its own (the shape main carries at projects/curl/fuzz_bufq/proofs/lib/R/{A/AD1kcf.v,B/YD1kcf.v}:
    the donor's line, then the file's own).  The donor's line passes only beside a line naming a build of the file's
    OWN fuzz target whose name and SHA-256 are that unit's harness.yaml pin, and it is counted and reported when it
    does."""

    OWN = "checksum_fuzzer.asan"       # a build of the file's own fuzz target, zlib/checksum_fuzzer
    DONOR = "fuzzer-parse_bjdata.asan"  # a build of another fuzz target the fixture records, json/fuzzer-parse_bjdata
    BOGUS = "no_such_fuzzer.asan"      # no build of any fuzz target the fixture records

    def setUp(self):
        with tree() as t:
            own = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")["builds"]
            donor = t.yaml("projects/json/fuzzer-parse_bjdata/harness.yaml")["builds"]
        self.pin, self.bytes = own["asan"]["sha256"], own["asan"]["bytes"]
        self.donor_pin = donor["asan"]["sha256"]

    def line(self, name, unit, digest):
        return ("(* Read from: %s (%s asan) sha256 %s; unstripped twin sha256 %s *)"
                % (name, unit, digest, READ_FROM_TWIN))

    def donor_line(self, name=None):
        return self.line(name or self.DONOR, "json/fuzzer-parse_bjdata", self.donor_pin)

    def own_line(self, digest=None):
        return self.line(self.OWN, "zlib/checksum_fuzzer", self.pin if digest is None else digest)

    def lint(self, lines, harness=None):
        """(the read-from findings as strings, the exempt donor lines as strings) of the fixture with `lines` written
        from the third line of READ_FROM_REL on.  harness: a change to apply to the own fuzz target's harness.yaml."""
        with tree() as t:
            if harness is not None:
                y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
                harness(y)
                t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            t.write(READ_FROM_REL, READ_FROM_HEAD + "\n".join(lines) + "\nDefinition TFIB_MAIN : Z := 1.\n")
            t.generate()
            donors = []
            found = t.lint(donors=donors)
            return ([str(f) for f in found if f.rule == "read-from"], [str(f) for f in donors])

    def no_build(self, name, line):
        return ("read-from %s:%d: reads %s, which is no build of zlib/checksum_fuzzer: its builds are "
                "checksum_fuzzer.asan, checksum_fuzzer.asan-ubsan, checksum_fuzzer.plain, checksum_fuzzer.ubsan"
                % (READ_FROM_REL, line, name))

    def exempt(self, line):
        return ("read-from-donor %s:%d: reads %s, which is another fuzz target's binary; this file also names the "
                "pinned build of zlib/checksum_fuzzer, so it is a relocated file keeping the donor's line"
                % (READ_FROM_REL, line, self.DONOR))

    def test_a_donor_line_beside_the_file_s_own_pinned_line_passes_and_is_counted(self):
        """main's shape: the donor's line, then the file's own.  No finding, and the donor's line is not invisible
        either -- it comes back counted, one per unit, as a pending licence finding does."""
        found, donors = self.lint([self.donor_line(), "(* a note about the port *)", self.own_line()])
        self.assertEqual(found, [])
        self.assertEqual(donors, [self.exempt(3)])
        self.assertEqual(lint.donors_by_unit([lint.Finding(lint.READ_FROM_DONOR, READ_FROM_REL + ":3", "x")]),
                         [("zlib/checksum_fuzzer", 1)])

    def test_a_donor_line_alone_is_refused(self):
        """The file's own line removed: nothing says which image THIS fuzz target's numerals were read from, so the
        donor's line is the whole claim and it is a finding.  Without this the rule would be a licence for any
        foreign binary in any file, weaker than no exemption at all."""
        found, donors = self.lint([self.donor_line()])
        self.assertEqual(found, [self.no_build(self.DONOR, 3)])
        self.assertEqual(donors, [])

    def test_a_name_that_is_no_build_of_any_fuzz_target_is_refused_beside_an_own_line(self):
        """The exemption is for another fuzz target's binary, not for any name at all: a name the facts do not know
        is a finding however well the rest of the file pins itself."""
        found, donors = self.lint([self.donor_line(self.BOGUS), self.own_line()])
        self.assertEqual(found, [self.no_build(self.BOGUS, 3)])
        self.assertEqual(donors, [])

    def test_a_line_of_the_file_s_own_unit_at_a_wrong_digest_is_still_refused(self):
        """The file's own line is read as it always was: a second line of this fuzz target's own at a digest that is
        not the pin is a finding, beside a correct one."""
        found, donors = self.lint([self.own_line(READ_FROM_WRONG), self.own_line()])
        self.assertEqual(found, ["read-from %s:3: reads %s at sha256 %s, but harness.yaml pins the asan build of "
                                 "zlib/checksum_fuzzer at sha256 %s (%d bytes)"
                                 % (READ_FROM_REL, self.OWN, READ_FROM_WRONG, self.pin, self.bytes)])
        self.assertEqual(donors, [])

    def test_an_own_line_at_a_wrong_digest_clears_no_donor_line(self):
        """The own-unit line must match the pin by name AND by SHA-256: one that names the build and holds another
        image's digest pins nothing, so the donor's line is a finding too."""
        found, donors = self.lint([self.donor_line(), self.own_line(READ_FROM_WRONG)])
        self.assertEqual(found, [self.no_build(self.DONOR, 3),
                                 "read-from %s:4: reads %s at sha256 %s, but harness.yaml pins the asan build of "
                                 "zlib/checksum_fuzzer at sha256 %s (%d bytes)"
                                 % (READ_FROM_REL, self.OWN, READ_FROM_WRONG, self.pin, self.bytes)])
        self.assertEqual(donors, [])

    def test_an_own_line_that_names_no_build_of_its_own_unit_clears_no_donor_line(self):
        """Two donor lines do not clear each other: the line that clears must name a build of the file's own fuzz
        target."""
        found, donors = self.lint([self.donor_line(), self.donor_line()])
        self.assertEqual(found, [self.no_build(self.DONOR, 3), self.no_build(self.DONOR, 4)])
        self.assertEqual(donors, [])

    def test_an_own_line_whose_pin_cannot_be_read_clears_no_donor_line(self):
        """A withheld build shows no digest, so harness.yaml gives nothing to match: a pin that cannot be read is not
        a pin that matched.  The own-unit line itself is still left alone (there is nothing to compare it with), and
        the donor's line is a finding."""
        def withhold(y):
            y["builds"]["asan"] = {"file": self.OWN, "withheld": "not-yet-published"}
        found, donors = self.lint([self.donor_line(), self.own_line()], harness=withhold)
        self.assertEqual(found, [self.no_build(self.DONOR, 3)])
        self.assertEqual(donors, [])

    def test_the_pins_come_from_the_tree_being_linted(self):
        """The pin is the one the unit's harness.yaml holds in this tree, at the ref checked out: an own-unit line
        that matched some other ref's pin matches nothing here, and clears nothing."""
        other_ref_pin = "cd" * 32

        def repin(y):
            y["builds"]["asan"]["sha256"] = other_ref_pin
        found, donors = self.lint([self.donor_line(), self.own_line()], harness=repin)
        self.assertEqual(found, [self.no_build(self.DONOR, 3),
                                 "read-from %s:4: reads %s at sha256 %s, but harness.yaml pins the asan build of "
                                 "zlib/checksum_fuzzer at sha256 %s (%d bytes)"
                                 % (READ_FROM_REL, self.OWN, self.pin, other_ref_pin, self.bytes)])
        self.assertEqual(donors, [])

    def test_an_exempt_donor_line_never_reaches_the_findings_when_no_list_is_given(self):
        """donors is optional: with no list the exempt lines are dropped, and the run's verdict is the same."""
        with tree() as t:
            t.write(READ_FROM_REL, READ_FROM_HEAD + self.donor_line() + "\n" + self.own_line()
                    + "\nDefinition TFIB_MAIN : Z := 1.\n")
            t.generate()
            self.assertEqual([str(f) for f in t.lint()
                              if f.rule in ("read-from", lint.READ_FROM_DONOR)], [])


class Licence(unittest.TestCase):
    """A proof file's licence lines agree with NOTICE: Anthropic's copyright and Apache-2.0 OR MIT together, in a fuzz
    target whose build record lists the three texts of that licence, or MIT for a file written here.  In the old layout
    (proofs/<p>/<h>/); LicencePerProject runs every test in the per-project one (projects/<p>/<h>/proofs/)."""
    LAYOUT = layout.OLD
    ANTHROPIC = "(* Copyright 2026 Anthropic PBC *)\n(* SPDX-License-Identifier: %s *)\n"

    def lib(self, harness="checksum_fuzzer", project="zlib"):
        """A fuzz target's proof library folder, with a slash, in the layout of the test."""
        return layout.proof_lib_dir(project, harness, self.LAYOUT) + "/"

    def proofs(self, harness="checksum_fuzzer", project="zlib"):
        """A fuzz target's proofs folder, with a slash, in the layout of the test."""
        return layout.proofs_dir(project, harness, self.LAYOUT) + "/"

    @property
    def LIB(self):
        return self.lib()

    @property
    def RECORD(self):
        return layout.record_path("zlib", "checksum_fuzzer", self.LAYOUT)

    def at(self, name):
        """The path of name: as it is when it is one (under proofs/ or projects/), else under zlib/checksum_fuzzer's
        proof library."""
        return name if name.startswith(("proofs/", "projects/")) else self.LIB + name

    @contextlib.contextmanager
    def tree(self):
        """A fixture tree in the layout of the test: ported, as `oft port-layout` ports it, for the per-project one."""
        with tree() as t:
            if self.LAYOUT == layout.NEW:
                self.assertEqual(port.port_worktree(t.root, out=io.StringIO()), 0)
            yield t

    def licence(self, files, texts=lint.ANTHROPIC_TEXTS, prepare=None, **kw):
        """The licence findings, as (where, message), of lint with kw on a tree with files (name under lib/ -> text)
        and a build record that lists texts; prepare, when given, changes the tree first."""
        with self.tree() as t:
            if prepare is not None:
                prepare(t)
            t.write(self.RECORD, build_record(None, proofs={"licence": "Apache-2.0 OR MIT", "texts": list(texts)}))
            for name, text in files.items():
                t.write(self.at(name), text + "Definition x := 0.\n")
            return sorted((f.where.replace(self.LIB, ""), f.msg) for f in t.lint(**kw) if f.rule == "licence")

    def test_the_tree_is_in_the_layout_of_the_test(self):
        with self.tree() as t:
            t.write(self.LIB + "A.v", "Definition x := 0.\n")
            self.assertEqual((layout.of_tree(t.root), layout.of_path(self.LIB + "A.v")), (self.LAYOUT, self.LAYOUT))

    def test_anthropic_lines_with_the_record_and_a_file_written_here_pass(self):
        self.assertEqual(self.licence({
            "Kept.v": self.ANTHROPIC % "Apache-2.0 OR MIT",
            "Changed.v": self.ANTHROPIC % "Apache-2.0 OR MIT" + "(* Modified by Theorem Labs, 2026-10: ported *)\n",
            "Low.v": "(* a *)\n" * 8 + self.ANTHROPIC % "Apache-2.0 OR MIT",   # lines 9 and 10: still the head
            "Ours.v": "(* SPDX-License-Identifier: MIT *)\n",
            "NoLines.v": "",
            "Data.v": "(* Machine-generated data computed from the task's compiled program image. *)\n"}), [])

    def test_a_licence_line_in_any_comment_style_is_read(self):
        found = self.licence({"Block.v": "(*\n * SPDX-License-Identifier: GPL-2.0-only\n *)\n",
                              "Bare.v": "(*\n   SPDX-License-Identifier: GPL-2.0-only\n*)\n",
                              "After.v": "(* x *) (* SPDX-License-Identifier: GPL-2.0-only *)\n"})
        self.assertEqual([w for w, _ in found], ["After.v:1", "Bare.v:2", "Block.v:2"])
        self.assertTrue(all("is neither licence" in m for _, m in found), found)

    def test_apache_alone_under_anthropic_copyright_is_refused(self):
        found = self.licence({"Old.v": self.ANTHROPIC % "Apache-2.0", "Rev.v": self.ANTHROPIC % "MIT OR Apache-2.0"})
        self.assertEqual([w for w, _ in found], ["Old.v:2", "Rev.v:2"])
        self.assertTrue(all("is neither licence" in m for _, m in found), found)

    def test_licence_lines_below_the_head_are_refused(self):
        found = self.licence({"Late.v": "(* a *)\n" * 9 + self.ANTHROPIC % "Apache-2.0",
                              "LateCopy.v": "(* a *)\n" * 10 + "(* Copyright 2026 Anthropic PBC *)\n",
                              "Indented.v": "(* a *)\n" * 10 + "  (* SPDX-License-Identifier: GPL-3.0-only *)\n",
                              "InComment.v": "(* a *)\n" * 10
                                             + "(* about\n   SPDX-License-Identifier: GPL-3.0-only *)\n",
                              "LateBlock.v": "(* a *)\n" * 10 + "(*\n * SPDX-License-Identifier: GPL-3.0-only\n *)\n",
                              "LateCopyBlock.v": "(* a *)\n" * 10 + "(*\n * Copyright 2026 Anthropic PBC\n *)\n"})
        self.assertEqual([w for w, _ in found], ["InComment.v:12", "Indented.v:11", "Late.v:11", "LateBlock.v:12",
                                                 "LateCopy.v:11", "LateCopyBlock.v:12"])
        self.assertTrue(all("opens the file" in m for _, m in found), found)

    def test_one_licence_line(self):
        found = self.licence({"Two.v": self.ANTHROPIC % "Apache-2.0 OR MIT" + "(* SPDX-License-Identifier: MIT *)\n",
                              "MitThenBlock.v": "(* SPDX-License-Identifier: MIT *)\n"
                                                "(*\n * SPDX-License-Identifier: GPL-2.0-only\n *)\n"})
        self.assertEqual(found, [("MitThenBlock.v:3", "a proof file has one licence: this tag says 'GPL-2.0-only', "
                                                      "the first one 'MIT'"),
                                 ("Two.v:3", "a proof file has one licence: this tag says 'MIT', the first one "
                                             "'Apache-2.0 OR MIT'")])

    def test_a_second_tag_that_restates_the_licence_is_allowed(self):
        restated = (self.ANTHROPIC % "Apache-2.0 OR MIT"
                    + "(* Modified by Theorem Labs, 2026-10: a doc comment that restates the notice. *)\n"
                    "(** The initial memory of the image.\n"
                    "    Copyright 2026 Anthropic PBC; SPDX-License-Identifier: Apache-2.0 OR MIT.\n"
                    "    Its generic lemmas keep their notices. *)\n")
        found = self.licence({"Restated.v": restated,
                              "Again.v": self.ANTHROPIC % "Apache-2.0 OR MIT"
                                         + "(* SPDX-License-Identifier:  Apache-2.0 OR MIT *)\n",
                              "MitTwice.v": "(* SPDX-License-Identifier: MIT *)\n"
                                            "(** SPDX-License-Identifier: MIT. *)\n",
                              "Other.v": self.ANTHROPIC % "Apache-2.0 OR MIT"
                                         + "(** SPDX-License-Identifier: Apache-2.0. *)\n"})
        self.assertEqual([w for w, _ in found], ["Other.v:3"])
        self.assertIn("this tag says 'Apache-2.0.'", found[0][1])

    def test_a_file_with_crlf_line_ends_is_read_as_one_with_line_feeds(self):
        crlf = lambda text: text.replace("\n", "\r\n")
        self.assertEqual(self.licence({"Kept.v": crlf(self.ANTHROPIC % "Apache-2.0 OR MIT"),
                                       "Block.v": crlf("(*\n   SPDX-License-Identifier: MIT\n*)\n")}), [])

    def test_a_changed_anthropic_copyright_line_below_the_head_is_refused(self):
        found = self.licence({"LateChanged.v": "(* a *)\n" * 39 + "(* Copyright (c) 2026 Anthropic PBC *)\n",
                              "LateLower.v": "(* a *)\n" * 10 + "(* copyright 2026 anthropic *)\n"})
        self.assertEqual([w for w, _ in found], ["LateChanged.v:40", "LateLower.v:11"])
        self.assertTrue(all("opens the file" in m for _, m in found), found)

    def test_a_changed_anthropic_copyright_line_beside_the_kept_one_is_refused(self):
        found = self.licence({"Both.v": "(* Copyright 2026 Anthropic PBC *)\n(* Copyright (c) 2026 Anthropic PBC *)\n"
                                        "(* SPDX-License-Identifier: Apache-2.0 OR MIT *)\n",
                              "BothLow.v": self.ANTHROPIC % "Apache-2.0 OR MIT" + "(* a *)\n" * 5
                                           + "(* (c) copyright 2026 anthropic, Theorem Labs *)\n",
                              "Words.v": self.ANTHROPIC % "Apache-2.0 OR MIT"
                                         + "(** Copyright 2026 Anthropic PBC and Theorem Labs. *)\n",
                              "Pair.v": self.ANTHROPIC % "Apache-2.0 OR MIT"
                                        + "(** Copyright 2026 Anthropic PBC; Copyright (c) 2026 Anthropic. *)\n"})
        self.assertEqual([w for w, _ in found], ["Both.v:2", "BothLow.v:8", "Pair.v:3", "Words.v:3"])
        self.assertTrue(all("unchanged" in m for _, m in found), found)

    def test_a_file_of_a_programs_words_or_data_has_no_other_licence_lines(self):
        data = "(* Machine-generated data computed from the task's compiled program image. *)\n"
        words = "(* This file states or restates instruction words of the task's compiled program. *)\n"
        found = self.licence({"DataMit.v": data + "(* SPDX-License-Identifier: MIT *)\n",
                              "DataBlock.v": data + "(*\n * SPDX-License-Identifier: MIT\n *)\n",
                              "DataCopy.v": data + "(* Copyright 2026 Anthropic PBC *)\n",
                              "WordsAnthropic.v": words + self.ANTHROPIC % "Apache-2.0 OR MIT"})
        self.assertEqual([w for w, _ in found], ["DataBlock.v:3", "DataCopy.v", "DataMit.v:2", "WordsAnthropic.v:3"])
        self.assertTrue(all("keeps the program's licences" in m for _, m in found), found)

    # heads of files under another licence that state it in words, each with no licence line of its own
    WORDED = {
        "Lgpl.v": "(* Copyright (C) 2019 Jean Dupont\n"
                  "   This library is free software; you can redistribute it and/or modify it under the terms of the\n"
                  "   GNU Lesser General Public License as published by the Free Software Foundation; version 2.1. *)\n",
        "Apache.v": "(* Copyright 2020 Example Corp.\n\n"
                    "   Licensed under the Apache License, Version 2.0 (the \"License\"); you may not use this file\n"
                    "   except in compliance with the License. *)\n",
        "Granted.v": "(* Copyright (c) 2021 Jane Doe\n\n"
                     "   Permission is hereby granted, free of charge, to any person obtaining a copy of this\n"
                     "   software, to deal in the Software without restriction. *)\n"}
    # the tag of the licence each of them names
    WORDED_TAGS = {"Lgpl.v": "LGPL-2.1-only", "Apache.v": "Apache-2.0", "Granted.v": "MIT"}

    def test_a_head_that_names_a_licence_in_words_with_no_licence_line_is_refused(self):
        """A head with no tag and no copyright of Anthropic's is read as a file written here under MIT, so one that
        names another licence in words must say it with that licence's tag."""
        found = self.licence(self.WORDED)
        self.assertEqual([w for w, _ in found], ["Apache.v:3", "Granted.v:3", "Lgpl.v:3"])
        self.assertTrue(all("name a licence in words" in m and "SPDX-License-Identifier" in m for _, m in found),
                        found)
        self.assertIn("'Licensed under', 'Apache License'", dict(found)["Apache.v:3"])

    def test_licence_words_match_in_any_case_and_across_line_ends(self):
        """A phrase may wrap: between its words a line end and the comment marks of one comment per line, or of a
        block comment whose lines start with a star, are a space."""
        found = self.licence({"Lines.v": "(* This file is distributed under the terms of the gnu general *)\n"
                                         "(* public license, version 2. *)\n",
                              "Stars.v": "(*\n * Redistribution and use in source\n * and binary forms, with or without"
                                         " modification, are permitted. *)\n",
                              "Short.v": "(* Taken from a GPLv2 library. *)\n"})
        self.assertEqual([w for w, _ in found], ["Lines.v:1", "Short.v:1", "Stars.v:2"])
        self.assertIn("'gnu general public license'", dict(found)["Lines.v:1"])

    def test_a_head_that_names_a_licence_in_words_beside_its_tag_is_not_that_finding(self):
        """The tag is the licence line the rule reads: with it, a head's words are its notice, and what is left is the
        rule for the tag (a licence no proof file has is refused as such; MIT is one a proof file has)."""
        found = self.licence({name: "(* SPDX-License-Identifier: %s *)\n" % self.WORDED_TAGS[name] + text
                              for name, text in self.WORDED.items()})
        self.assertEqual([w for w, _ in found], ["Apache.v:1", "Lgpl.v:1"])
        self.assertTrue(all("is neither licence" in m for _, m in found), found)

    def test_a_head_that_names_no_licence_is_not_refused(self):
        """The control: a head that names no licence, holds a licence's short name only inside a longer word, or only
        in a string literal, whose encoded data can spell one by chance, is a file written here."""
        self.assertEqual(self.licence({"Plain.v": "(* The checksum's lemmas: each block's sum is below 65521. *)\n",
                                       "Inside.v": "(* mpl_bound and impl_GPL_free hold for the GPLed-looking names"
                                                   " of Lgpls. *)\n",
                                       "Blob.v": "Definition blob := \"q+gPL/MPL=\".\n"}), [])

    def test_a_short_name_is_a_licence_only_in_the_licences_own_spelling(self):
        """In another case a short name is an ordinary identifier of a file written here, a whole one or one joined
        to others; GPL in its own spelling, and a notice's words in any case, still name a licence."""
        self.assertEqual(self.licence({"Mpl.v": "Definition mpl := 0.\n",
                                       "GplOk.v": "Definition gpl_ok := 1.\n",
                                       "Lgpl.v": "Definition lgpl' := Lgpl.lgpl + lgpl_max.\n",
                                       "Cecill.v": "Definition cecill := 0.\n"}), [])
        found = self.licence({"Gpl.v": "(* This file is under the GPL *)\n",
                              "Mozilla.v": "(* Mozilla Public License *)\n",
                              "Lower.v": "(* mozilla public license *)\n"})
        self.assertEqual([w for w, _ in found], ["Gpl.v:1", "Lower.v:1", "Mozilla.v:1"])
        self.assertIn("('GPL')", dict(found)["Gpl.v:1"])

    def test_a_file_of_a_programs_words_or_data_may_name_the_programs_licence_in_words(self):
        """A file that opens with the comment of its kind keeps the program's licences (requirement 7.1), so the
        words that name them under that comment are not this finding."""
        data = "(* Machine-generated data computed from the task's compiled program image. *)\n"
        words = "(* This file states or restates instruction words of the task's compiled program. *)\n"
        named = "(* The program is under the GNU General Public License; Permission is hereby granted. *)\n"
        self.assertEqual(self.licence({"Data.v": data + named, "Words.v": words + named}), [])

    def test_anthropic_copyright_needs_anthropic_licence(self):
        found = self.licence({"Mit.v": self.ANTHROPIC % "MIT", "Bare.v": "(* Copyright 2026 Anthropic PBC *)\n"})
        self.assertEqual([w for w, _ in found], ["Bare.v", "Mit.v:2"])
        self.assertTrue(all("Apache-2.0 OR MIT" in m for _, m in found), found)

    def test_anthropic_licence_needs_anthropic_copyright(self):
        found = self.licence({"Claim.v": "(* SPDX-License-Identifier: Apache-2.0 OR MIT *)\n",
                              "Cc.v": "(* Copyright (c) 2026 Anthropic PBC *)\n"
                                      "(* SPDX-License-Identifier: Apache-2.0 OR MIT *)\n"})
        self.assertEqual([w for w, _ in found], ["Cc.v:2", "Claim.v:1"])

    def test_a_changed_anthropic_copyright_line_is_refused(self):
        # requirement 7 keeps Anthropic's lines unchanged; a changed one must not read as no Anthropic line at all
        found = self.licence({"Var.v": "(* Copyright (c) 2026 Anthropic PBC *)\n(* SPDX-License-Identifier: MIT *)\n",
                              "Dot.v": "(* Copyright 2026 Anthropic PBC. *)\n(* SPDX-License-Identifier: MIT *)\n",
                              "Range.v": "(* Copyright 2025-2026 Anthropic PBC *)\n",
                              "Lower.v": "(* copyright 2026 Anthropic PBC *)\n(* SPDX-License-Identifier: MIT *)\n",
                              "DataVar.v": "(* Machine-generated data computed from the task's compiled program "
                                           "image. *)\n(* Copyright (c) 2026 Anthropic PBC *)\n"})
        self.assertEqual([w for w, _ in found], ["DataVar.v:2", "Dot.v:1", "Lower.v:1", "Range.v:1", "Var.v:1"])
        self.assertTrue(all("unchanged" in m for _, m in found), found)

    def test_a_shared_library_file_is_no_fuzz_targets_and_the_licence_rule_does_not_read_it(self):
        # proofs/lib/ has no place in either layout: the paths rule refuses every file in it (paths.py admits none)
        with self.tree() as t:
            t.write("proofs/lib/Common.v", self.ANTHROPIC % "Apache-2.0 OR MIT" + "Definition x := 0.\n")
            found = [(f.rule, f.where) for f in t.lint() if "proofs/lib/" in f.where]
        self.assertIn(("paths", "proofs/lib/Common.v"), found)
        self.assertNotIn("licence", [rule for rule, _ in found])

    def test_anthropic_licence_needs_a_record_that_lists_all_three_texts(self):
        found = self.licence({"Kept.v": self.ANTHROPIC % "Apache-2.0 OR MIT"}, texts=lint.ANTHROPIC_TEXTS[:2])
        self.assertEqual([w for w, _ in found], ["Kept.v:2"])
        self.assertIn(self.RECORD, found[0][1])

    def test_a_build_record_out_of_the_tree_names_no_texts(self):
        """lint.anthropic_targets reads each build record as a file of the tree (lint._tree_yaml): a record that is a
        symbolic link to a file outside the tree, or whose provenance folder is one, names no texts though the file it
        leads to lists all three, so Anthropic's licence lines are refused, and no finding shows a line of that file."""
        for link in ("the record", "its folder"):
            with self.subTest(link=link):
                with self.tree() as t, tempfile.TemporaryDirectory() as outside:
                    with open(os.path.join(outside, "PROVENANCE.yaml"), "w") as f:
                        f.write(build_record(None, proofs={"licence": OUTSIDE_LINE,
                                                           "texts": list(lint.ANTHROPIC_TEXTS)}))
                    folder = os.path.dirname(t.path(self.RECORD))
                    os.makedirs(os.path.dirname(folder), exist_ok=True)
                    if link == "the record":
                        os.makedirs(folder, exist_ok=True)
                        os.symlink(os.path.join(outside, "PROVENANCE.yaml"), t.path(self.RECORD))
                    else:
                        os.symlink(outside, folder)
                    t.write(self.LIB + "Kept.v", self.ANTHROPIC % "Apache-2.0 OR MIT" + "Definition x := 0.\n")
                    targets = lint.anthropic_targets(t.root)
                    found = t.lint()
                self.assertEqual(targets, frozenset())
                self.assertEqual([f.where.replace(self.LIB, "") for f in found if f.rule == "licence"], ["Kept.v:2"])
                self.assertEqual([str(f) for f in found if OUTSIDE_LINE in str(f)], [])

    def test_a_contributors_pull_request_is_not_held_to_the_record_but_to_the_lines(self):
        # the maintainer writes the build record before it merges (docs/adding-a-proof.md, requirement 7)
        files = {"Kept.v": self.ANTHROPIC % "Apache-2.0 OR MIT", "Old.v": self.ANTHROPIC % "Apache-2.0"}
        found = self.licence(files, texts=(), pr_kind="contributor")
        self.assertEqual([w for w, _ in found], ["Old.v:2"])
        self.assertEqual([w for w, _ in self.licence(files, texts=(), pr_kind="maintainer")], ["Kept.v:2", "Old.v:2"])

    def test_a_changed_build_record_rereads_the_files_it_licenses(self):
        # --changed-only: dropping a text from the record must refuse a proof file that did not change
        with self.tree() as t:
            t.write(self.RECORD, build_record(None, proofs={"texts": list(lint.ANTHROPIC_TEXTS)}))
            t.write(self.LIB + "Kept.v", self.ANTHROPIC % "Apache-2.0 OR MIT" + "Definition x := 0.\n")
            PerFileScope.commit(self, t)   # the base --changed-only compares with
            t.write(self.RECORD, build_record(None, proofs={"texts": list(lint.ANTHROPIC_TEXTS[1:])}))
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                found = [f.where for f in t.lint(changed_only="HEAD") if f.rule == "licence"]
        self.assertEqual(found, [self.LIB + "Kept.v:2"], err.getvalue())

    # A third-party proof file (lint.THIRD_PARTY; docs/adding-a-proof.md, requirement 7, case 3): its upstream author's
    # notice is its line 4 and names the author's address, and a row of the table pins its bytes
    AUTHOR = "Jean.Dupont" + "@" + "example.org"
    THIRD = ("(* SPDX-License-Identifier: LGPL-2.1-or-later *)\n"
             "(* Modified by Theorem Labs, 2026-11: module names for zlib/checksum_fuzzer. *)\n"
             "(** * Codes as association lists\n"
             "- Initial author: " + AUTHOR + " (2003)\n"
             "*)\n"
             "Definition code := 0.\n")
    NO_ROW = ("'LGPL-2.1-or-later' is the licence of a third-party proof file, which a row of %s pins by its path and "
              "the SHA-256 of its bytes, and no row names this file (docs/adding-a-proof.md, requirement 7)"
              % lint.THIRD_PARTY)

    # the licence text of the rows' upstream repository, coq-community/huffman, which a row's file needs in the tree
    # (lint.third_party_text): a text of the test's own, pinned in place of the real one's bytes
    HUFFMAN = "LICENSES/coq-community-huffman-LICENSE"
    HUFFMAN_TEXT = "GNU LESSER GENERAL PUBLIC LICENSE\nVersion 2.1, February 1999\n"

    def huffman_pinned(self):
        """lint.PINNED_VERBATIM with HUFFMAN pinned to the bytes of HUFFMAN_TEXT, for a with statement."""
        return mock.patch.dict(lint.PINNED_VERBATIM,
                               {self.HUFFMAN: hashlib.sha256(self.HUFFMAN_TEXT.encode()).hexdigest()})

    def third_party_row(self, name, text, **kw):
        """A row of lint.THIRD_PARTY for the file name (as at() places it) that pins the bytes of text, with kw over its
        keys."""
        return dict({"path": self.at(name), "sha256": hashlib.sha256(text.encode()).hexdigest(),
                     "spdx": "LGPL-2.1-or-later",
                     "upstream": {"repository": "coq-community/huffman", "commit": "cc7d4cc4" * 5,
                                  "path": "theories/" + name},
                     "notice": {"first": 4, "last": 4}}, **kw)

    def third_party(self, files, rows, **kw):
        """The licence and private-data findings, as (rule, where, message, key) with where under the proof library
        relative to it, of lint with kw on a tree with files (name -> text, written as it is), lint.THIRD_PARTY holding
        rows (None: no table) and the rows' licence text, HUFFMAN, at its pin (huffman_pinned)."""
        with self.huffman_pinned(), self.tree() as t:
            t.write(self.HUFFMAN, self.HUFFMAN_TEXT)
            for name, text in files.items():
                t.write(self.at(name), text)
            if rows is not None:
                t.put_yaml(lint.THIRD_PARTY, {"files": rows})
            return sorted((f.rule, f.where.replace(self.LIB, ""), f.msg, f.key) for f in t.lint(**kw)
                          if f.rule in ("licence", "private-data"))

    def test_a_row_file_whose_licence_text_is_not_under_licenses_is_a_finding(self):
        """A licence that a row of the third-party table names has its text under LICENSES/ (lint.third_party_text).  A
        tree that holds a row's file and not that text, HUFFMAN, gets one finding that names both the licence
        (LGPL-2.1-or-later, or HUFFMAN) and the row's file; with HUFFMAN present at its pinned bytes (huffman_pinned),
        no finding names both."""
        row = self.third_party_row("Code.v", self.THIRD)

        def naming(t):
            out = []
            for f in t.lint():
                said = f.where + " " + f.msg
                if ("LGPL-2.1-or-later" in said or self.HUFFMAN in said) and self.at("Code.v") in said:
                    out.append(str(f))
            return out

        with self.huffman_pinned():
            with self.tree() as t:
                t.write(self.at("Code.v"), self.THIRD)
                t.put_yaml(lint.THIRD_PARTY, {"files": [row]})
                self.assertEqual(len(naming(t)), 1, "a row's file with no %s: no finding names both" % self.HUFFMAN)
                t.write(self.HUFFMAN, self.HUFFMAN_TEXT)
                self.assertEqual(naming(t), [])

    def test_a_row_whose_upstream_text_is_one_of_anthropics_is_a_finding(self):
        """A row whose upstream repository is anthropic/proofs names LICENSES/anthropic-proofs-LICENSE as its licence's
        text (lint.third_party_text): a text lint pins, but as one of Anthropic's own (lint.ANTHROPIC_TEXTS), not as a
        third-party project's licence.  With that text in the tree at its pin, the row's file, at its row's bytes, is
        one licence finding, at the file, as with a text lint does not pin."""
        licence = "LICENSES/anthropic-proofs-LICENSE"
        text = "Apache License\nVersion 2.0, January 2004\n"
        row = self.third_party_row("Code.v", self.THIRD,
                                   upstream={"repository": "anthropic/proofs", "commit": "cc7d4cc4" * 5})
        with mock.patch.dict(lint.PINNED_VERBATIM, {licence: hashlib.sha256(text.encode()).hexdigest()}):
            with self.tree() as t:
                t.write(self.at("Code.v"), self.THIRD)
                t.write(licence, text)
                t.put_yaml(lint.THIRD_PARTY, {"files": [row]})
                found = [(f.where, f.msg) for f in t.lint() if f.rule == "licence"]
        self.assertEqual([w for w, _ in found], [self.at("Code.v")], found)
        self.assertIn(licence, found[0][1])

    def test_a_third_party_file_with_its_row_passes(self):
        """A row's file whose bytes are the ones its row pins is under LGPL-2.1-or-later, and the notice's lines are
        read by no shape of the private-data rule: its address, and a host path beside it, are no finding.  A
        contributor's pull request (no build records read) reads the files so too."""
        host = self.THIRD.replace(" (2003)", " (2003), at /" + "home/jdupont/huffman")
        files = {"Code.v": self.THIRD, "Host.v": host}
        rows = [self.third_party_row("Code.v", self.THIRD), self.third_party_row("Host.v", host)]
        self.assertEqual(self.third_party(files, rows), [])
        self.assertEqual(self.third_party(files, rows, pr_kind="contributor"), [])

    def test_a_third_party_file_with_one_byte_changed_is_refused_and_named(self):
        """The row's file with one byte changed is not the bytes its row pins: refused, the file named with both
        digests, and the notice's address is a finding again, since only the pinned bytes have the exemption."""
        changed = self.THIRD.replace("code := 0", "code := 1")
        found = self.third_party({"Code.v": changed}, [self.third_party_row("Code.v", self.THIRD)])
        self.assertEqual(found, [
            ("licence", "Code.v", "a third-party proof file is the bytes its row of %s pins: this file's SHA-256 is %s, "
                                  "the row's %s (docs/adding-a-proof.md, requirement 7)"
             % (lint.THIRD_PARTY, hashlib.sha256(changed.encode()).hexdigest(),
                hashlib.sha256(self.THIRD.encode()).hexdigest()), None),
            ("private-data", "Code.v:4", "an e-mail address", lint._key(self.AUTHOR))])

    def test_an_lgpl_file_that_is_no_row_is_refused_and_named(self):
        """LGPL-2.1-or-later in a file that no row names is refused, the file named, and its notice is read as any
        file's: with no table, with an empty one, and with a row for a file the tree does not hold, which publishes
        nothing and is no finding itself (the rows reach a tree before their files may)."""
        for rows in (None, [], [self.third_party_row("Absent.v", self.THIRD)]):
            with self.subTest(rows=rows):
                found = self.third_party({"Other.v": self.THIRD}, rows)
                self.assertEqual([(rule, w) for rule, w, _, _ in found],
                                 [("licence", "Other.v:1"), ("private-data", "Other.v:4")])
                self.assertEqual(found[0][2], self.NO_ROW)

    def test_a_second_address_outside_the_notice_is_a_finding(self):
        """In a row's file, its row pinning these very bytes, the notice's lines alone are exempt from the
        private-data rule: a second address on another line is a finding, and the notice's address is none."""
        other = "Pierre.Martin" + "@" + "example.org"
        text = self.THIRD + "(* Maintained by " + other + " *)\n"
        found = self.third_party({"Code.v": text}, [self.third_party_row("Code.v", text)])
        self.assertEqual(found, [("private-data", "Code.v:7", "an e-mail address", lint._key(other))])

    def test_the_notice_lines_alone_are_exempt_from_every_shape_of_private_data(self):
        """On the notice's lines of a row's file, its row pinning these bytes, no shape of the private-data rule is
        read (an address, a host path, a private key, an access token, a private repository's name, a private host
        name), and the same shapes on another line of the file are findings.  Each shape is written in parts, since
        every rule reads this test file."""
        shapes = ["- Initial author: " + self.AUTHOR + " (2003)", "  at /" + "home/jdupont/huffman",
                  "  -----BEGIN " + "PRIVATE KEY-----", "  token gh" + "p_" + "a1" * 18,
                  "  see theorem-" + "labs/huffman-internal", "  built on box." + "corp"]
        notice = "".join(line + "\n" for line in shapes)
        text = ("(* SPDX-License-Identifier: LGPL-2.1-or-later *)\n(** * Codes\n" + notice + "*)\n(* Again:\n" + notice
                + "*)\nDefinition code := 0.\n")
        row = self.third_party_row("Code.v", text, notice={"first": 3, "last": 8})
        found = self.third_party({"Code.v": text}, [row])
        self.assertEqual([(rule, w, m) for rule, w, m, _ in found],
                         [("private-data", "Code.v:%d" % no, what) for no, what in (
                             (11, "an e-mail address"), (12, "a host path"), (13, "a private key"),
                             (14, "an access token"), (15, "a private repository's name"),
                             (16, "a private host name"))])

    def test_a_row_that_is_not_its_files_is_a_finding(self):
        """A row that is not exact is a finding of the table and no row, so its file is refused as one no row names
        and its notice is read; a row whose licence is not the file's line, or whose notice lines the file does not
        have, refuses the file."""
        mit = self.THIRD.replace("LGPL-2.1-or-later", "MIT")
        no_notice = self.third_party_row("Loose.v", self.THIRD)
        del no_notice["notice"]
        found = self.third_party({"Loose.v": self.THIRD, "Mit.v": mit, "Short.v": self.THIRD},
                                 [no_notice, self.third_party_row("Mit.v", mit),
                                  self.third_party_row("Short.v", self.THIRD, notice={"first": 40, "last": 40})])
        self.assertEqual([(rule, w) for rule, w, _, _ in found],
                         [("licence", "Loose.v:1"), ("licence", "Mit.v:1"), ("licence", "Short.v"),
                          ("licence", lint.THIRD_PARTY), ("private-data", "Loose.v:4"), ("private-data", "Short.v:4")])
        msgs = {w: m for rule, w, m, _ in found if rule == "licence"}
        self.assertEqual(msgs["Loose.v:1"], self.NO_ROW)
        self.assertEqual(msgs[lint.THIRD_PARTY], "files[0]: missing key 'notice'")
        self.assertIn("gives the licence LGPL-2.1-or-later", msgs["Mit.v:1"])
        self.assertIn("gives lines 40 to 40 as the upstream author's notice, and the file has 6 lines", msgs["Short.v"])

    def test_a_changed_table_rereads_the_files_it_names(self):
        """--changed-only: a change to the table alone has every file read, so a row that no longer pins a file's
        bytes refuses the file, which did not change."""
        with self.tree() as t:
            t.write(self.at("Code.v"), self.THIRD)
            t.put_yaml(lint.THIRD_PARTY, {"files": [self.third_party_row("Code.v", self.THIRD)]})
            PerFileScope.commit(self, t)   # the base --changed-only compares with
            t.put_yaml(lint.THIRD_PARTY, {"files": [self.third_party_row("Code.v", self.THIRD, sha256="0" * 64)]})
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                found = [f.where for f in t.lint(changed_only="HEAD") if f.rule == "licence"]
        self.assertEqual(found, [self.at("Code.v")], err.getvalue())

    def test_a_changed_licence_text_rereads_the_files_of_its_rows(self):
        """--changed-only: a change to a text lint pins (lint.PINNED_VERBATIM) alone, here its removal, has every file
        read, so a row's file whose licence text is gone is refused, though the file did not change."""
        with self.huffman_pinned(), self.tree() as t:
            t.write(self.at("Code.v"), self.THIRD)
            t.write(self.HUFFMAN, self.HUFFMAN_TEXT)
            t.put_yaml(lint.THIRD_PARTY, {"files": [self.third_party_row("Code.v", self.THIRD)]})
            PerFileScope.commit(self, t)   # the base --changed-only compares with
            os.remove(t.path(self.HUFFMAN))
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                found = [f.where for f in t.lint(changed_only="HEAD") if f.rule == "licence"]
        self.assertEqual(found, [self.at("Code.v")], err.getvalue())

    # A project whose project.yaml says `release: private` and whose folder holds a NOTICE (lint.private_projects): a
    # file of it that is made from neither Anthropic's proofs nor a program is under that NOTICE, with the two lines
    # lint.PRIVATE_LINES, and no file of it is under MIT (docs/adding-a-proof.md, requirement 7).
    NOTICE = "projects/zlib/NOTICE"
    DATA = "(* Machine-generated data computed from the task's compiled program image. *)\n"
    WORDS = "(* This file states or restates instruction words of the task's compiled program. *)\n"

    @staticmethod
    def notice_lines(project="zlib"):
        """lint.PRIVATE_LINES for project, each on a line of its own."""
        return "".join(line.format(project=project) + "\n" for line in lint.PRIVATE_LINES)

    def private(self, t, private=True, notice=True):
        """zlib's project.yaml says `release: private` (with private), and projects/zlib/NOTICE is there (with
        notice)."""
        if private:
            edit(t, "projects/zlib/project.yaml", lambda y: y.update(release="private"))
        if notice:
            t.write(self.NOTICE, "Copyright Theorem Labs. All rights reserved.\n")

    def test_a_private_project_with_a_notice_takes_the_notice_lines_and_anthropic_s(self):
        files = {"Ours.v": self.notice_lines(), "Crlf.v": self.notice_lines().replace("\n", "\r\n"),
                 "Low.v": "(* a *)\n" * 8 + self.notice_lines(),   # lines 9 and 10: still the head
                 "Kept.v": self.ANTHROPIC % "Apache-2.0 OR MIT",
                 "Changed.v": self.ANTHROPIC % "Apache-2.0 OR MIT"
                              + "(* Modified by Theorem Labs, 2026-11: ported *)\n",
                 "Data.v": self.DATA, "Words.v": self.WORDS}
        self.assertEqual(self.licence(files, prepare=self.private), [])
        # in a contributor's pull request too, whose build record the maintainer writes
        self.assertEqual(self.licence(files, texts=(), prepare=self.private, pr_kind="contributor"), [])

    def test_the_notice_lines_are_refused_in_a_project_that_is_not_private(self):
        why = "the project.yaml of this file's project does not say `release: private`"
        for notice in (True, False):
            with self.subTest(notice=notice):
                found = self.licence({"Ours.v": self.notice_lines()},
                                     prepare=lambda t, notice=notice: self.private(t, private=False, notice=notice))
                self.assertEqual([w for w, _ in found], ["Ours.v:2"])
                self.assertTrue(found[0][1].endswith(why), found)

    def test_the_notice_lines_are_refused_in_a_private_project_with_no_notice_where_mit_stays(self):
        found = self.licence({"Ours.v": self.notice_lines(), "NoLines.v": "",
                              "Mit.v": "(* SPDX-License-Identifier: MIT *)\n"},
                             prepare=lambda t: self.private(t, notice=False))
        self.assertEqual(found, [("Ours.v:2", "LicenseRef-Proprietary is the licence of a proof file under its "
                                              "project's NOTICE, in a project whose project.yaml says `release: "
                                              "private` and whose folder holds a NOTICE file (docs/adding-a-proof.md, "
                                              "requirement 7); there is no projects/zlib/NOTICE")])

    def test_no_file_of_a_private_project_with_a_notice_is_under_mit(self):
        other = self.lib("fuzzer-parse_bjdata", "json")   # another project's files keep the MIT forms
        mit = "(* SPDX-License-Identifier: MIT *)\n"
        found = self.licence({"NoLines.v": "", "Mit.v": mit,
                              "TheoremLabs.v": "(* Copyright 2026 Theorem Labs *)\n" + mit,
                              other + "NoLines.v": "", other + "Mit.v": mit}, prepare=self.private)
        self.assertEqual([w for w, _ in found], ["Mit.v:1", "NoLines.v", "TheoremLabs.v:2"])
        self.assertEqual(found[1][1], "no proof file of zlib, whose project.yaml says `release: private` and whose "
                                      "folder holds projects/zlib/NOTICE, is under MIT: one made from Anthropic's "
                                      "proofs has Anthropic's two lines, one of a program's instruction words or data "
                                      "opens with the comment of its kind, and any other has the lines `%s` and `%s` "
                                      "(docs/adding-a-proof.md, requirement 7)"
                                      % tuple(self.notice_lines().splitlines()))
        self.assertTrue(all(m == found[1][1] for _, m in found), found)

    def test_the_notice_lines_name_the_file_s_own_project_and_go_together(self):
        line = lint.PRIVATE_LINES[0].format(project="zlib") + "\n"
        found = self.licence({"OtherProject.v": self.notice_lines("json"),
                              "TagAlone.v": lint.PRIVATE_LINES[1] + "\n",
                              "LineAlone.v": line,
                              "LineMit.v": line + "(* SPDX-License-Identifier: MIT *)\n",
                              "LineAnthropic.v": self.ANTHROPIC % "Apache-2.0 OR MIT" + line,
                              "AnthropicTag.v": "(* Copyright 2026 Anthropic PBC *)\n" + lint.PRIVATE_LINES[1] + "\n",
                              "DataLine.v": self.DATA + line,
                              "Gpl.v": "(* SPDX-License-Identifier: GPL-2.0-only *)\n"}, prepare=self.private)
        want = {"AnthropicTag.v:2": "its licence line is SPDX-License-Identifier: Apache-2.0 OR MIT",
                "DataLine.v": "keeps the program's licences",
                "Gpl.v:1": "is neither licence a proof file of zlib has: Apache-2.0 OR MIT, with Anthropic's "
                           "copyright, for one made from Anthropic's proofs, or LicenseRef-Proprietary for one under "
                           "projects/zlib/NOTICE",
                "LineAlone.v:1": "this line goes with the tag `%s` under it" % lint.PRIVATE_LINES[1],
                "LineAnthropic.v:3": "this line goes with the tag `%s` under it" % lint.PRIVATE_LINES[1],
                "LineMit.v:1": "this line goes with the tag `%s` under it" % lint.PRIVATE_LINES[1],
                "OtherProject.v:2": "has the line `%s` in its first 10 lines" % line.strip(),
                "TagAlone.v:1": "has the line `%s` in its first 10 lines" % line.strip()}
        self.assertEqual([w for w, _ in found], sorted(want))
        for where, msg in found:
            self.assertIn(want[where], msg, where)
        # in a project that is not private the line alone is refused as well
        self.assertEqual(self.licence({"LineAlone.v": line}),
                         [("LineAlone.v:1", "this line goes with the tag `%s` under it and with no other licence "
                                            "lines: a proof file has one licence (docs/adding-a-proof.md, requirement "
                                            "7)" % lint.PRIVATE_LINES[1])])

    def test_a_tree_with_a_private_project_s_notice_and_its_files_is_clean(self):
        """The NOTICE is a path lint admits (lint.PROJECT_NOTICE), so the change that brings it and the files under it
        passes a lint by this base's rules."""
        with self.tree() as t:
            self.private(t)
            t.write(self.RECORD, build_record(None, proofs={"licence": "Apache-2.0 OR MIT",
                                                            "texts": list(lint.ANTHROPIC_TEXTS)},
                                              archives=archive_pins(t.root, "zlib")))
            t.write(self.LIB + "Ours.v", self.notice_lines() + "Definition x := 0.\n")
            t.write(self.LIB + "Kept.v", self.ANTHROPIC % "Apache-2.0 OR MIT" + "Definition y := 0.\n")
            self.assertEqual([str(f) for f in t.lint()], [])

    def test_a_changed_notice_rereads_its_project_s_files(self):
        # --changed-only: a NOTICE that a private project gains refuses a file of it that did not change
        with self.tree() as t:
            self.private(t, notice=False)
            t.write(self.LIB + "Mit.v", "(* SPDX-License-Identifier: MIT *)\nDefinition x := 0.\n")
            PerFileScope.commit(self, t)   # the base --changed-only compares with
            t.write(self.NOTICE, "Copyright Theorem Labs. All rights reserved.\n")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                found = [f.where for f in t.lint(changed_only="HEAD") if f.rule == "licence"]
        self.assertEqual(found, [self.LIB + "Mit.v:1"], err.getvalue())
        self.assertIn("%s changed" % self.NOTICE, err.getvalue())

    def test_the_notice_copyright_line_below_the_head_is_refused(self):
        """As a licence tag or a copyright of Anthropic's is: the words of the copyright line of a project's NOTICE
        below the first 10 lines are out of place, in any project and wherever they are on their line."""
        line = lint.PRIVATE_LINES[0].format(project="zlib")
        json = self.lib("fuzzer-parse_bjdata", "json")
        found = self.licence({"Again.v": self.notice_lines() + "(* a *)\n" * 10 + line + "\n",
                              "InComment.v": self.notice_lines() + "(* a *)\n" * 10 + "(** " + line[3:-3] + " *)\n",
                              json + "Late.v": "(* a *)\n" * 10 + line + "\n"}, prepare=self.private)
        self.assertEqual([w for w, _ in found], ["Again.v:13", "InComment.v:13", json + "Late.v:11"])
        self.assertTrue(all(m == "a licence line opens the file, in its first 10 lines (docs/adding-a-proof.md, "
                                 "requirement 7)" for _, m in found), found)

    def test_the_notice_copyright_words_below_the_head_are_refused_in_any_case(self):
        """Below the first 10 lines the words of the copyright line of a project's NOTICE are read in any case, as
        Anthropic's name is there."""
        line = lint.PRIVATE_LINES[0].format(project="zlib")
        json = self.lib("fuzzer-parse_bjdata", "json")
        late = "a licence line opens the file, in its first 10 lines (docs/adding-a-proof.md, requirement 7)"
        found = self.licence({"Lower.v": self.notice_lines() + "(* a *)\n" * 10 + line.lower() + "\n",
                              "Upper.v": self.notice_lines() + "(* a *)\n" * 10 + "(** " + line[3:-3].upper() + " *)\n",
                              json + "Mixed.v": "(* a *)\n" * 10 + line.swapcase() + "\n"}, prepare=self.private)
        self.assertEqual(found, [("Lower.v:13", late), ("Upper.v:13", late), (json + "Mixed.v:11", late)])

    def test_a_changed_notice_copyright_line_in_the_head_is_refused(self):
        """In the first 10 lines a copy of the words of the copyright line of a project's NOTICE in another case is a
        changed line, refused as a changed copyright line of Anthropic's is: in a private project with a NOTICE and in
        a public one, with the tag and without it, alone, beside the line itself and beside Anthropic's lines."""
        line, tag = lint.PRIVATE_LINES[0].format(project="zlib"), lint.PRIVATE_LINES[1]
        json = self.lib("fuzzer-parse_bjdata", "json")
        changed = ("the copyright line of a project's NOTICE is `(* Copyright Theorem Labs. All rights reserved: see "
                   "projects/<project>/NOTICE. *)`, unchanged (docs/adding-a-proof.md, requirement 7)")
        found = self.licence({"UpperTag.v": line.upper() + "\n" + tag + "\n",
                              "LowerAlone.v": line.lower() + "\n",
                              "LowerNotice.v": line.replace("NOTICE", "notice") + "\n" + tag + "\n",
                              "Restated.v": self.notice_lines() + "(** " + line[3:-3].upper() + " *)\n",
                              "Anthropic.v": self.ANTHROPIC % "Apache-2.0 OR MIT" + line.swapcase() + "\n",
                              json + "Lower.v": line.lower() + "\n",
                              json + "MixedTag.v": line.swapcase() + "\n" + tag + "\n"}, prepare=self.private)
        self.assertEqual(found, [("Anthropic.v:3", changed), ("LowerAlone.v:1", changed), ("LowerNotice.v:1", changed),
                                 ("Restated.v:3", changed), ("UpperTag.v:1", changed), (json + "Lower.v:1", changed),
                                 (json + "MixedTag.v:1", changed)])

    def test_the_notice_lines_name_no_other_project_s_notice(self):
        """A file under its project's NOTICE names that NOTICE alone: a copyright line, or its words in a comment, that
        names another project's is refused beside the file's own lines; its own project's words restated pass."""
        other = lint.PRIVATE_LINES[0].format(project="json")
        own = lint.PRIVATE_LINES[0].format(project="zlib")
        found = self.licence({"Second.v": self.notice_lines() + other + "\n",
                              "InDoc.v": self.notice_lines() + "(** after " + other[3:-3] + " *)\n",
                              "Restated.v": self.notice_lines() + "(** " + own[3:-3] + " So says the NOTICE. *)\n"},
                             prepare=self.private)
        msg = ("this line names projects/json/NOTICE: a proof file of zlib names no NOTICE but its own project's, "
               "projects/zlib/NOTICE (docs/adding-a-proof.md, requirement 7)")
        self.assertEqual(found, [("InDoc.v:3", msg), ("Second.v:3", msg)])

    def test_the_notice_copyright_line_is_above_its_tag(self):
        tag, line = lint.PRIVATE_LINES[1], lint.PRIVATE_LINES[0].format(project="zlib")
        found = self.licence({"TagFirst.v": tag + "\n" + line + "\n", "Gap.v": line + "\n(* a *)\n" + tag + "\n"},
                             prepare=self.private)
        self.assertEqual(found, [("TagFirst.v:1", "a file under LicenseRef-Proprietary has the line `%s` in its first "
                                                  "10 lines, above its tag (docs/adding-a-proof.md, requirement 7)"
                                                  % line)])

    def test_the_docs_quote_the_private_lines(self):
        """lint.PRIVATE_LINES is the one statement of the lines of a file under its project's NOTICE: requirement 7
        of docs/adding-a-proof.md quotes both, each on a line of its own, with <project> for the project."""
        path = os.path.join(REPO, "docs", "adding-a-proof.md")
        if not os.path.exists(path):
            self.skipTest("no docs/adding-a-proof.md beside tools/oft")
        with open(path, encoding="utf-8") as f:
            lines = {line.strip() for line in f}
        for line in lint.PRIVATE_LINES:
            self.assertIn(line.format(project="<project>"), lines)

    def test_a_third_party_file_of_a_private_project_keeps_its_row_s_licence(self):
        """Where the third-party table meets a project under its NOTICE (lint.private_projects): a row's file at its
        row's bytes keeps the row's licence there too, and is no finding; LGPL-2.1-or-later in a file that no row names
        is refused as in any project (NO_ROW); and a head that names a licence in words with no licence line is asked
        for that licence's tag, as a file that reads as written here, which in that project is under its NOTICE."""
        files = {"Code.v": self.THIRD, "Other.v": self.THIRD, "Lgpl.v": self.WORDED["Lgpl.v"]}
        with self.huffman_pinned(), self.tree() as t:
            self.private(t)
            t.write(self.HUFFMAN, self.HUFFMAN_TEXT)
            for name, text in files.items():
                t.write(self.at(name), text)
            t.put_yaml(lint.THIRD_PARTY, {"files": [self.third_party_row("Code.v", self.THIRD)]})
            found = sorted((f.where.replace(self.LIB, ""), f.msg) for f in t.lint() if f.rule == "licence")
        self.assertEqual([w for w, _ in found], ["Lgpl.v:3", "Other.v:1"], found)
        self.assertEqual(dict(found)["Other.v:1"], self.NO_ROW)
        self.assertIn("so it reads as a file written here, which in zlib is under projects/zlib/NOTICE: give it the "
                      "SPDX-License-Identifier line of the licence they name", dict(found)["Lgpl.v:3"])

    # A licence-pending entry in lint-exceptions.yaml: the licence findings of its unit are reported as pending and do
    # not fail, until the series that applies the unit's licence lines removes the entry.
    TODAY = datetime.date(2026, 10, 30)
    GPL = "(* SPDX-License-Identifier: GPL-2.0-only *)\nDefinition x := 0.\n"
    NOT_EXACT = ("an exception for licence-pending %s must have exactly unit (<project>/<fuzz target>), rule, due "
                 "(YYYY-MM-DD), series (pending or #<number>) and reason, once per unit")

    @staticmethod
    def pending_entry(unit="zlib/checksum_fuzzer", **changes):
        return dict({"unit": unit, "rule": "licence-pending", "due": "2026-10-31", "series": "pending",
                     "reason": "its licence lines are applied in its own series"}, **changes)

    def write_pending(self, t, files, entries):
        """Write files (a name under lib/, or a path, -> text), a build record that lists the three texts and names
        zlib's archives, and lint-exceptions.yaml with entries."""
        t.write(self.RECORD, build_record(None, proofs={"licence": "Apache-2.0 OR MIT",
                                                        "texts": list(lint.ANTHROPIC_TEXTS)},
                                          archives=archive_pins(t.root, "zlib")))
        for name, text in files.items():
            t.write(self.at(name), text)
        t.put_yaml(lint.EXCEPTIONS, {"schema": "oss-fuzz-theorems/lint-exceptions/1", "exceptions": entries})

    def pending(self, files, entries, today=TODAY, **kw):
        """(the failing findings of the licence rule and on lint-exceptions.yaml, the pending findings) of lint with kw
        on a tree with files and entries (write_pending), as str with lib/'s path cut."""
        with self.tree() as t:
            self.write_pending(t, files, entries)
            held = []
            found = t.lint(pending=held, today=today, **kw)
        cut = lambda fs: sorted(str(f).replace(self.LIB, "") for f in fs)
        return cut(f for f in found if f.rule == "licence" or f.where == lint.EXCEPTIONS), cut(held)

    def test_a_listed_units_licence_findings_are_pending_and_do_not_fail(self):
        other = self.lib("api-driver") + "Other.v"
        files = {"Gpl.v": self.GPL, "Copy.v": self.GPL, other: self.GPL}
        failing, held = self.pending(files, [])
        self.assertEqual([f.split(":")[0] for f in failing], ["licence Copy.v", "licence Gpl.v", "licence " + other])
        self.assertEqual(held, [])
        failing, held = self.pending(files, [self.pending_entry()])
        self.assertEqual([f.split(":")[0] for f in failing], ["licence " + other])   # another unit's finding fails
        self.assertEqual([f.split(":")[0] for f in held], ["licence Copy.v", "licence Gpl.v"])
        self.assertIn("is neither licence", held[1])

    def test_a_pending_entry_does_not_hold_the_notice_pin(self):
        """A licence-pending entry holds its unit's licence findings but one: that of the copy of the Anthropic proofs
        notice in the unit's build record whose bytes are not the pin (NoticePins), which no series of licence lines
        mends.  It fails beside the findings the entry holds; and where it is the licence finding of a unit whose proof
        files have none, it still counts as the unit's, so the entry is not stale (the rule of
        test_a_pending_entry_whose_unit_has_no_licence_finding_fails, which reads only a unit with a Rocq file).  The
        copy is the stand-in text of NoticePins with one byte changed."""
        notice = self.proofs() + "provenance/LICENSES/anthropic-proofs-NOTICE"
        text = self.HUFFMAN_TEXT
        changed = text.replace("GNU", "GNX", 1)
        pin = {NoticePins.ROOT: hashlib.sha256(text.encode()).hexdigest()}
        # (the case, its files, the findings the entry holds, as rule and place, lib/'s path cut)
        cases = (("beside a proof file's finding", {"Gpl.v": self.GPL, notice: changed}, ["licence Gpl.v:1"]),
                 ("the unit's one licence finding", {"Clean.v": "Definition x := 0.\n", notice: changed}, []))
        for name, files, held_at in cases:
            with self.subTest(name), mock.patch.dict(lint.PINNED_VERBATIM, pin):
                failing, held = self.pending(files, [self.pending_entry()])
                self.assertEqual([f.split(": ")[0] for f in failing], ["licence " + notice])
                self.assertEqual([f.split(": ")[0] for f in held], held_at)

    def test_a_pending_entry_whose_unit_has_no_licence_finding_fails(self):
        """A series named `pending` waits for nothing in particular, so an entry for a unit with no licence finding is
        a finding at once; one named for the pull request that brings the unit's files waits for it (below)."""
        failing, held = self.pending({"Clean.v": "Definition x := 0.\n"}, [self.pending_entry()])
        self.assertEqual((failing, held), (["paths %s: unit zlib/checksum_fuzzer has no licence finding: its licence "
                                            "series pending removes its licence-pending entry" % lint.EXCEPTIONS], []))

    def test_a_pending_entry_past_its_due_date_fails(self):
        expired = "paths %s: unit zlib/checksum_fuzzer: its licence series pending was due 2026-10-31" % lint.EXCEPTIONS
        for today, want in ((datetime.date(2026, 10, 31), []), (datetime.date(2026, 11, 1), [expired])):
            with self.subTest(today=today):
                failing, held = self.pending({"Gpl.v": self.GPL}, [self.pending_entry()], today=today)
                self.assertEqual(failing, want)
                self.assertEqual(len(held), 1)   # its findings stay pending: the one failure is the entry's
        # without a date given, lint takes today's date in UTC: here a clock whose UTC date is a day past its local one
        class Clock(datetime.datetime):
            @classmethod
            def now(cls, tz=None):
                utc = datetime.datetime(2031, 1, 2, 0, 30, tzinfo=datetime.timezone.utc)
                return utc.astimezone(tz) if tz is not None else datetime.datetime(2031, 1, 1, 14, 30)
        with mock.patch.object(lint.datetime, "datetime", Clock):
            self.assertEqual(lint.utc_today(), datetime.date(2031, 1, 2))
        failing, _ = self.pending({"Gpl.v": self.GPL}, [self.pending_entry(due="2000-01-01")], today=None)
        self.assertEqual(failing, [expired.replace("2026-10-31", "2000-01-01")])

    ADDED = ("paths %s: unit %s: a licence-pending entry that the base does not have, in a pull request that changes "
             "proof files: a tools pull request adds an entry, and review judges it")

    def committed(self, base):
        """base's root, made a git checkout of one commit, HEAD: the pending base reads HEAD's entries through git."""
        PerFileScope.commit(self, base)
        return base.root

    def test_a_proof_pull_request_adds_no_pending_entry_for_any_unit(self):
        """A pull request that changes a file of a fuzz target's proofs folder adds no licence-pending entry, for a
        unit with proofs in the base or for one whose first proofs it brings."""
        new = self.lib("api-driver") + "New.v"
        record = layout.record_path("zlib", "api-driver", self.LAYOUT)
        with self.tree() as base, self.tree() as head:
            self.write_pending(base, {"Gpl.v": self.GPL}, [])
            base.write(record, build_record(proofs={"texts": list(lint.ANTHROPIC_TEXTS)}))   # no proofs yet
            self.write_pending(head, {"Gpl.v": self.GPL, new: self.GPL},
                               [self.pending_entry(), self.pending_entry("zlib/api-driver")])
            head.write(record, build_record(proofs={"texts": list(lint.ANTHROPIC_TEXTS)}))
            held = []
            found = head.lint(changed=[lint.EXCEPTIONS, new], pending_base=self.committed(base), pending=held,
                              today=self.TODAY)
            self.assertEqual([str(f) for f in found if f.rule == "licence" or f.where == lint.EXCEPTIONS],
                             [self.ADDED % (lint.EXCEPTIONS, u) for u in ("zlib/api-driver", "zlib/checksum_fuzzer")])
            self.assertEqual(len(held), 2)   # the findings stay pending: what fails is each added entry

    def test_a_tools_pull_request_adds_pending_entries_for_any_unit(self):
        """A pull request that changes no proof file adds entries, for a unit with proofs in the base and for one with
        none yet; its review judges them."""
        with self.tree() as base, self.tree() as head:
            self.write_pending(base, {"Gpl.v": self.GPL}, [])
            self.write_pending(head, {"Gpl.v": self.GPL},
                               [self.pending_entry(), self.pending_entry("zlib/api-driver")])
            head.write("tools/oft/README.md", "the rule\n")
            held = []
            found = head.lint(changed=[lint.EXCEPTIONS, "tools/oft/README.md"], pending_base=self.committed(base),
                              pending=held, today=self.TODAY)
            self.assertEqual([str(f) for f in found if f.rule == "licence" or f.where == lint.EXCEPTIONS], [])
            self.assertEqual(len(held), 1)

    def test_a_new_units_ship_pull_request_adds_no_entry_and_needs_one_from_a_tools_pull_request(self):
        """The first proofs of a fuzz target may carry licence lines that its own series applies later.  Its ship
        pull request may not add the unit's entry; with the entry that a tools pull request added before it, its
        lint (--changed and --pr-kind maintainer, with the base or without it) fails on nothing and reports the
        unit's licence findings pending."""
        ship, record = self.lib("api-driver"), layout.record_path("zlib", "api-driver", self.LAYOUT)
        changed = [ship + "First.v", ship + "Second.v"]
        with self.tree() as base, self.tree() as head:
            for t in (base, head):
                self.write_pending(t, {"Kept.v": "Definition x := 0.\n"}, [])
                t.write(record, build_record(None, proofs={"texts": list(lint.ANTHROPIC_TEXTS)},
                                             archives=archive_pins(t.root, "zlib")))
            head.write(ship + "First.v", self.GPL)
            head.write(ship + "Second.v", self.GPL)
            entries = {"schema": "oss-fuzz-theorems/lint-exceptions/1",
                       "exceptions": [self.pending_entry("zlib/api-driver")]}
            head.put_yaml(lint.EXCEPTIONS, entries)   # the ship pull request adds the entry itself
            found = head.lint(changed=changed + [lint.EXCEPTIONS], pending_base=self.committed(base),
                              pr_kind="maintainer", today=self.TODAY)
            self.assertEqual([str(f) for f in found], [self.ADDED % (lint.EXCEPTIONS, "zlib/api-driver")])
            base.put_yaml(lint.EXCEPTIONS, entries)   # a tools pull request added it first
            for kw in ({"pending_base": self.committed(base)}, {}):
                with self.subTest(base="pending_base" in kw):
                    held = []
                    found = head.lint(changed=changed, pr_kind="maintainer", pending=held, today=self.TODAY, **kw)
                    self.assertEqual([str(f) for f in found], [])
                    self.assertEqual(sorted(f.where.replace(ship, "") for f in held), ["First.v:1", "Second.v:1"])
                    self.assertTrue(all(f.rule == "licence" for f in held), held)

    def test_the_pending_base_is_the_base_commit_read_through_git_in_a_sparse_checkout(self):
        """pr.yml checks the base out with its sparse patterns: no proofs folder is on disk, and the list is read from
        the commit, not from the checkout's files.  A proof pull request's new entry for a unit the base has is
        refused there."""
        sparse = ["/*", "!/*/", "/tools/", "/findings/", "/projects/*/unpatched.yaml", "/projects/*/*/findings/"]
        with self.tree() as base, self.tree() as head, tempfile.TemporaryDirectory() as d:
            self.write_pending(base, {"Gpl.v": self.GPL}, [])
            git = ["git", "-C", self.committed(base)]
            checkout = os.path.join(d, "base")
            subprocess.run(git + ["worktree", "add", "-q", "--no-checkout", "--detach", checkout, "HEAD"], check=True)
            subprocess.run(["git", "-C", checkout, "sparse-checkout", "set", "--no-cone"] + sparse, check=True)
            subprocess.run(["git", "-C", checkout, "checkout", "-q", "--detach"], check=True)
            self.assertFalse(os.path.exists(os.path.join(checkout, self.LIB, "Gpl.v")))
            # an entry on disk that the base commit does not have: not the base's list
            with open(os.path.join(checkout, lint.EXCEPTIONS), "a") as f:
                f.write("  - unit: zlib/checksum_fuzzer\n    rule: licence-pending\n    due: '2026-10-31'\n"
                        "    series: pending\n    reason: not committed\n")
            self.write_pending(head, {"Gpl.v": self.GPL + "(* a change *)\n"}, [self.pending_entry()])
            found = head.lint(changed=[lint.EXCEPTIONS, self.LIB + "Gpl.v"], pending_base=checkout, today=self.TODAY)
            self.assertEqual([str(f) for f in found if f.rule == "licence" or f.where == lint.EXCEPTIONS],
                             [self.ADDED % (lint.EXCEPTIONS, "zlib/checksum_fuzzer")])
            subprocess.run(git + ["worktree", "remove", "--force", checkout], check=True)

    def test_an_entry_that_names_a_file_a_sparse_checkout_leaves_out_is_left_to_a_whole_tree_lint(self):
        """enroll.yml's facts job lints a checkout without the proof libraries (tools/enroll/check.sh): lint reads none
        of the files left out, so a licence-pending entry whose unit has one is not stale there, nor is an exception
        that names one unused.  A whole-tree lint of the same commit still reports both."""
        stale = ("paths %s: unit zlib/checksum_fuzzer has no licence finding: its licence series pending removes its "
                 "licence-pending entry" % lint.EXCEPTIONS)
        token = {"path": self.LIB + "Token.v", "rule": "proofs", "line": 1, "key": "\"'LF2CBN(' t ')'\"", "count": 1,
                 "message": "a notation token with a '\"' is not allowed in a proof", "reason": "a test"}
        unused = "paths %s: an exception for proofs %sToken.v:1 that is not used 1 time(s)" % (lint.EXCEPTIONS, self.LIB)
        with self.tree() as t:
            self.write_pending(t, {"Clean.v": "Definition x := 0.\n", "Token.v": "Definition y := 1.\n"},
                               [self.pending_entry(), token])
            self.committed(t)
            whole = sorted(str(f) for f in t.lint(today=self.TODAY) if f.where == lint.EXCEPTIONS)
            self.assertEqual(whole, sorted([stale, unused]))
            subprocess.run(["git", "-C", t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/" + self.LIB],
                           check=True)
            self.assertFalse(os.path.exists(t.path(self.LIB + "Clean.v")))
            self.assertEqual(lint.left_out(t.root), {self.LIB + "Clean.v", self.LIB + "Token.v"})
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                found = t.lint(today=self.TODAY)
            self.assertEqual([str(f) for f in found if f.where == lint.EXCEPTIONS], [])
            self.assertIn("oft lint: 2 tracked file(s) are left out of this sparse checkout (%sClean.v first)"
                          % self.LIB, err.getvalue())
            # a file put back on disk is read again, and its unit's entry judged
            subprocess.run(["git", "-C", t.root, "sparse-checkout", "disable"], check=True)
            self.assertEqual(lint.left_out(t.root), set())
            self.assertEqual(sorted(str(f) for f in t.lint(today=self.TODAY) if f.where == lint.EXCEPTIONS), whole)

    def test_a_sparse_checkout_still_judges_the_names_of_the_files_it_leaves_out(self):
        """pr.yml's pull-request lint checks the tree out without the proof libraries: check_paths judges the name
        of each file left out, so a stray path there still fails; and a left-out file that differs from the commit
        --changed-only compares with is a finding, since lint must read its bytes and cannot."""
        stray = "paths %sstray.bin: matches no path pattern" % self.LIB
        with self.tree() as t:
            self.write_pending(t, {"Clean.v": "Definition x := 0.\n", "stray.bin": "x"}, [self.pending_entry()])
            self.committed(t)
            self.assertIn(stray, [str(f) for f in t.lint(today=self.TODAY)])
            t.write(self.at("Clean.v"), "Definition x := 1.\n")
            subprocess.run(["git", "-C", t.root, "-c", "user.name=t", "-c", "user.email=t@invalid", "commit", "-qam",
                            "change Clean.v"], check=True)
            subprocess.run(["git", "-C", t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/" + self.LIB],
                           check=True)
            self.assertIn(self.LIB + "stray.bin", lint.left_out(t.root))
            with contextlib.redirect_stderr(io.StringIO()):
                whole = [str(f) for f in t.lint(today=self.TODAY)]
                since = [str(f) for f in t.lint(today=self.TODAY, changed_only="HEAD~1")]
            self.assertIn(stray, whole)
            self.assertIn(stray, since)
            self.assertIn("paths %sClean.v: this file differs from HEAD~1, and this sparse checkout leaves it out (1 "
                          "such file(s)): check it out, or lint the whole tree" % self.LIB, since)
            self.assertFalse(any("differs from" in f for f in whole))

    def test_a_pending_base_whose_list_git_cannot_read_lists_no_entry(self):
        """A pending base that is no git checkout gives no entry, so a proof pull request's entry is refused."""
        with self.tree() as head, tempfile.TemporaryDirectory() as d:
            self.write_pending(head, {"Gpl.v": self.GPL}, [self.pending_entry()])
            found = head.lint(changed=[self.LIB + "Gpl.v"], pending_base=d, today=self.TODAY)
            self.assertEqual([str(f) for f in found if f.rule == "licence" or f.where == lint.EXCEPTIONS],
                             [self.ADDED % (lint.EXCEPTIONS, "zlib/checksum_fuzzer")])

    def test_the_command_compares_the_entries_with_the_pending_base(self):
        from oft import __main__ as cli
        with self.tree() as base, self.tree() as head, tempfile.TemporaryDirectory() as d:
            self.write_pending(base, {"Gpl.v": self.GPL}, [])
            self.write_pending(head, {"Gpl.v": self.GPL + "(* a change *)\n"}, [self.pending_entry(due="2999-12-31")])
            changed = os.path.join(d, "changed.txt")
            with open(changed, "w") as f:
                f.write(self.LIB + "Gpl.v\n")
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = cli.main(["--root", head.root, "lint", "--changed", changed, "--pending-base",
                               self.committed(base)])
            self.assertEqual(rc, 1, out.getvalue())
            self.assertIn(self.ADDED % (lint.EXCEPTIONS, "zlib/checksum_fuzzer"), out.getvalue().splitlines())

    def test_an_entry_for_a_unit_with_no_rocq_files_is_not_stale_until_they_come(self):
        record = layout.record_path("zlib", "api-driver", self.LAYOUT)
        stale = ("paths %s: unit zlib/api-driver has no licence finding: its licence series pending removes its "
                 "licence-pending entry" % lint.EXCEPTIONS)
        with self.tree() as t:
            self.write_pending(t, {"Gpl.v": self.GPL}, [self.pending_entry(), self.pending_entry("zlib/api-driver")])
            self.assertEqual([str(f) for f in t.lint(today=self.TODAY) if f.where == lint.EXCEPTIONS], [])
            t.write(record, build_record(proofs={"texts": list(lint.ANTHROPIC_TEXTS)}))   # a build record is no proof
            self.assertEqual([str(f) for f in t.lint(today=self.TODAY) if f.where == lint.EXCEPTIONS], [])
            t.write(self.lib("api-driver") + "Clean.v", "Definition x := 0.\n")
            self.assertEqual([str(f) for f in t.lint(today=self.TODAY) if f.where == lint.EXCEPTIONS], [stale])
            # its due date still counts while it is absent
            os.remove(t.path(self.lib("api-driver") + "Clean.v"))
            self.write_pending(t, {"Gpl.v": self.GPL}, [self.pending_entry(),
                                                        self.pending_entry("zlib/api-driver", due="2026-10-01")])
            self.assertEqual([str(f) for f in t.lint(today=self.TODAY) if f.where == lint.EXCEPTIONS],
                             ["paths %s: unit zlib/api-driver: its licence series pending was due 2026-10-01"
                              % lint.EXCEPTIONS])

    def test_a_pull_request_keeps_or_changes_an_entry_its_base_has(self):
        with self.tree() as base, self.tree() as head:
            self.write_pending(base, {"Gpl.v": self.GPL}, [self.pending_entry(due="2026-10-30", series="pending")])
            self.write_pending(head, {"Gpl.v": self.GPL}, [self.pending_entry(series="#441")])
            head.write(self.LIB + "Gpl.v", self.GPL + "(* a change *)\n")
            found = head.lint(changed=[lint.EXCEPTIONS, self.LIB + "Gpl.v"], pending_base=self.committed(base),
                              today=self.TODAY)
            self.assertEqual([str(f) for f in found if f.rule == "licence" or f.where == lint.EXCEPTIONS], [])
            # with no base to compare with (a whole-tree lint), an entry is judged only by its unit and its due date
            self.assertEqual([str(f) for f in base.lint(today=self.TODAY) if f.where == lint.EXCEPTIONS], [])

    def test_an_expired_entry_fails_only_a_change_that_touches_its_unit_or_the_list(self):
        """An expired entry fails a lint with no change to judge, and a pull request that touches its unit (in either
        layout) or lint-exceptions.yaml; any other pull request gets it as an expired finding, which does not fail."""
        other = layout.proof_lib_dir("zlib", "checksum_fuzzer",
                                     layout.NEW if self.LAYOUT == layout.OLD else layout.OLD) + "/Gpl.v"
        expired = "paths %s: unit zlib/checksum_fuzzer: its licence series pending was due 2026-10-01" % lint.EXCEPTIONS
        with self.tree() as t:
            self.write_pending(t, {"Gpl.v": self.GPL}, [self.pending_entry(due="2026-10-01")])
            t.write("docs/x.md", "a page\n")
            for changed, failing in ((["docs/x.md"], False), ([self.LIB + "Gpl.v"], True), ([other], True),
                                     ([lint.EXCEPTIONS], True), (None, True)):
                with self.subTest(changed=changed):
                    held, late = [], []
                    found = t.lint(changed=changed, pending=held, expired=late, today=self.TODAY)
                    self.assertEqual([str(f) for f in found if f.rule == "licence" or f.where == lint.EXCEPTIONS],
                                     [expired] if failing else [])
                    self.assertEqual([str(f) for f in late], [] if failing else [expired])
                    self.assertEqual(len(held), 1)   # its unit's findings stay pending either way
                    self.assertTrue(all(lint.is_expired(f) for f in late))

    def test_a_change_of_the_list_trips_only_the_expired_entries_it_adds_or_edits(self):
        """Compared with the base: a series that deletes its own entry passes beside other expired entries (the
        libreac series after 2026-11-01); an expired entry the change adds or edits fails; with no base to compare
        with, any change of the list trips every expired entry."""
        mine, other = self.pending_entry(due="2026-10-01"), self.pending_entry("zlib/other", due="2026-10-01")
        late_msg = "paths %s: unit %%s: its licence series %%s was due 2026-10-01" % lint.EXCEPTIONS
        cf, zo = "zlib/checksum_fuzzer", "zlib/other"
        with self.tree() as base, self.tree() as before, self.tree() as head:
            self.write_pending(base, {"Gpl.v": self.GPL}, [mine, other])
            self.write_pending(before, {"Gpl.v": self.GPL}, [other])
            both, only_other = self.committed(base), self.committed(before)
            # (name, the head's entries, the pending base, failing (unit, series), warned (unit, series))
            cases = (("another unit's entry deleted", [mine], both, [], [(cf, "pending")]),
                     ("this entry edited", [dict(mine, series="#441")], both, [(cf, "#441")], []),
                     ("this entry added", [mine, other], only_other, [(cf, "pending")], [(zo, "pending")]),
                     ("no base to compare with", [mine, other], None, [(cf, "pending"), (zo, "pending")], []))
            for name, entries, pending_base, failing, warned in cases:
                with self.subTest(name):
                    self.write_pending(head, {"Gpl.v": self.GPL}, entries)
                    held, late = [], []
                    found = head.lint(changed=[lint.EXCEPTIONS], pending=held, expired=late, today=self.TODAY,
                                      pending_base=pending_base)
                    self.assertEqual([str(f) for f in found if f.rule == "licence" or f.where == lint.EXCEPTIONS],
                                     [late_msg % u for u in failing])
                    self.assertEqual([str(f) for f in late], [late_msg % u for u in warned])
                    self.assertEqual(len(held), 1)

    def test_the_command_warns_of_an_expired_entry_that_the_change_does_not_touch(self):
        from oft import __main__ as cli
        with self.tree() as t, tempfile.TemporaryDirectory() as d:
            self.write_pending(t, {"Gpl.v": self.GPL}, [self.pending_entry(due="2000-01-01")])
            t.write("docs/x.md", "a page\n")
            changed = os.path.join(d, "changed.txt")
            with open(changed, "w") as f:
                f.write("docs/x.md\n")
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = cli.main(["--root", t.root, "lint", "--changed", changed])
            lines = out.getvalue().splitlines()
            self.assertEqual(rc, 0, out.getvalue())
            msg = "unit zlib/checksum_fuzzer: its licence series pending was due 2000-01-01"
            self.assertIn("expired paths %s: %s" % (lint.EXCEPTIONS, msg), lines)
            self.assertIn("::warning file=%s::%s" % (lint.EXCEPTIONS, msg), lines)
            self.assertTrue(lines[-1].startswith("oft lint: 0 finding(s); 1 pending licence finding(s) in 1 unit(s)"))
            self.assertTrue(lines[-1].endswith("; 1 expired licence-pending entr(ies) that this change does not touch, "
                                               "which do not fail"), lines[-1])

    def test_is_expired_names_only_the_finding_of_an_expired_entry(self):
        """test_this_repository_is_clean fails on every finding but these: a stale or inexact entry is no expiry."""
        late = self.pending_entry(due="2000-01-01")
        found = lint.apply_pending([], [late, self.pending_entry("zlib/other", series="soon")], today=self.TODAY)
        self.assertEqual([(lint.is_expired(f), f.msg) for f in found], [
            (True, "unit zlib/checksum_fuzzer: its licence series pending was due 2000-01-01"),
            (False, "unit zlib/checksum_fuzzer has no licence finding: its licence series pending removes its "
                    "licence-pending entry"),
            (False, self.NOT_EXACT % "zlib/other")])

    def test_a_pending_entry_that_is_not_exact_fails(self):
        exact = self.pending_entry()
        cases = {"a key more": dict(exact, count=1), "no series": {k: v for k, v in exact.items() if k != "series"},
                 "series a word": dict(exact, series="soon"), "series a link": dict(exact, series="#441 x"),
                 "series #0": dict(exact, series="#0"), "due no date": dict(exact, due="2026-13-01"),
                 "due another form": dict(exact, due="31 October 2026"), "due not text": dict(exact, due=20261031),
                 "due the basic form": dict(exact, due="20261031"),
                 "unit a path": dict(exact, unit="proofs/zlib/checksum_fuzzer"),
                 "unit a project": dict(exact, unit="zlib"),
                 "empty reason": dict(exact, reason="")}
        for name, e in cases.items():
            with self.subTest(case=name):
                failing, held = self.pending({"Gpl.v": self.GPL}, [e])
                self.assertEqual([f.split(":")[0] for f in failing], ["licence Gpl.v", "paths " + lint.EXCEPTIONS])
                self.assertEqual(failing[1], "paths %s: %s" % (lint.EXCEPTIONS, self.NOT_EXACT % e.get("unit")))
                self.assertEqual(held, [])
        failing, held = self.pending({"Gpl.v": self.GPL}, [exact, dict(exact, due="2026-11-02")])   # one per unit
        self.assertEqual((failing, len(held)),
                         (["paths %s: %s" % (lint.EXCEPTIONS, self.NOT_EXACT % exact["unit"])], 1))

    def test_changed_only_reports_a_stale_pending_entry_only_when_it_reads_every_file(self):
        stale = ("paths %s: unit zlib/checksum_fuzzer has no licence finding: its licence series pending removes its "
                 "licence-pending entry" % lint.EXCEPTIONS)
        expired = "paths %s: unit zlib/checksum_fuzzer: its licence series pending was due 2000-01-01" % lint.EXCEPTIONS
        with self.tree() as t:
            self.write_pending(t, {"Clean.v": "Definition x := 0.\n"}, [self.pending_entry(due="2000-01-01")])
            self.assertEqual(sorted(str(f) for f in t.lint() if f.where == lint.EXCEPTIONS), sorted([expired, stale]))
            PerFileScope.commit(self, t)
            t.write("docs/x.md", "nothing private\n")   # the per-file rules read only this file
            found, err = PerFileScope.changed_only(self, t)
            self.assertEqual([f for f in found if lint.EXCEPTIONS in f], [expired], err)

    def test_the_command_prints_and_counts_pending_findings_and_does_not_fail_on_them(self):
        """By default one line per fuzz target with its count, and the counts sum to the summary's total; each finding
        only with --list-pending."""
        from oft import __main__ as cli
        with self.tree() as t:
            self.write_pending(t, {"Gpl.v": self.GPL, "Gpl3.v": self.GPL.replace("Definition x", "Definition z")},
                               [self.pending_entry(due="2999-12-31")])
            summary = ("oft lint: 0 finding(s); 2 pending licence finding(s) in 1 unit(s) that %s lists, which do not "
                       "fail" % lint.EXCEPTIONS)
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = cli.main(["--root", t.root, "lint"])
            lines = out.getvalue().splitlines()
            self.assertEqual(rc, 0, out.getvalue())
            self.assertEqual([line for line in lines if line.startswith("pending ")],
                             ["pending zlib/checksum_fuzzer: 2 licence finding(s) (--list-pending prints each)"])
            self.assertEqual(lines[-1], summary)
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = cli.main(["--root", t.root, "lint", "--list-pending"])
            lines = out.getvalue().splitlines()
            self.assertEqual(rc, 0, out.getvalue())
            each = [line for line in lines if line.startswith("pending ")]
            self.assertEqual(sorted(line.split(":")[0] for line in each),
                             ["pending licence %sGpl.v" % self.LIB, "pending licence %sGpl3.v" % self.LIB])
            self.assertEqual(lines[-1], summary)
            # without the entry, both are findings
            t.put_yaml(lint.EXCEPTIONS, {"schema": "oss-fuzz-theorems/lint-exceptions/1", "exceptions": []})
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = cli.main(["--root", t.root, "lint"])
            self.assertEqual((rc, out.getvalue().splitlines()[-1]), (1, "oft lint: 2 finding(s)"))

    def test_an_entry_whose_series_is_a_pull_request_may_wait_for_the_files_it_brings(self):
        """The pull request that brings a unit's files cannot be excepted either way while it is open: a proof pull
        request adds no entry, and a tools pull request's entry names a unit whose files on the base have no licence
        finding.  So an entry whose series is that pull request ('#<number>') waits for it while its due date has not
        passed; after the due date the rule applies as it does to any other entry."""
        clean = {"Clean.v": "Definition x := 0.\n"}
        stale = ("paths %s: unit zlib/checksum_fuzzer has no licence finding: its licence series %s removes its "
                 "licence-pending entry")
        late = "paths %s: unit zlib/checksum_fuzzer: its licence series %s was due 2000-01-01"
        self.assertEqual(self.pending(clean, [self.pending_entry(series="#539", due="2999-12-31")]), ([], []))
        self.assertEqual(self.pending(clean, [self.pending_entry(series="#539", due="2000-01-01")])[0],
                         [stale % (lint.EXCEPTIONS, "#539"), late % (lint.EXCEPTIONS, "#539")])
        self.assertEqual(self.pending(clean, [self.pending_entry(due="2999-12-31")])[0],
                         [stale % (lint.EXCEPTIONS, "pending")])

    def test_the_counts_per_fuzz_target_sum_to_the_pending_total(self):
        old, new = "proofs/zlib/checksum_fuzzer/lib/", "projects/zlib/api_driver/proofs/lib/"
        pending = [lint.Finding("licence", old + "A.v:1", "m"), lint.Finding("licence", new + "B.v:1", "m"),
                   lint.Finding("licence", old + "C.v:3", "m"), lint.Finding("licence", new + "D.v:2", "m"),
                   lint.Finding("licence", old + "E.v:1", "m")]
        counts = lint.pending_by_unit(pending)
        self.assertEqual(counts, [("zlib/api_driver", 2), ("zlib/checksum_fuzzer", 3)])
        self.assertEqual(sum(n for _, n in counts), len(pending))
        self.assertEqual(lint.pending_by_unit([]), [])


class LicencePerProject(Licence):
    """Every test of Licence in the per-project layout, projects/<p>/<h>/proofs/ (tools/oft/layout.py): the build
    records, a project's fuzz targets, the paths a finding names and --changed-only's margin as that layout has them."""
    LAYOUT = layout.NEW


class ThirdPartyTable(unittest.TestCase):
    """lint.load_third_party: the table of third-party proof files (lint.THIRD_PARTY) loads, each row is exact, and no
    path is two rows'; anything else is a licence finding of its own that names the table, and a row that is not exact
    is no row (Licence.test_a_row_that_is_not_its_files_is_a_finding: its file is then refused)."""
    PATH = "projects/zlib/checksum_fuzzer/proofs/lib/Huffman/Code.v"
    UPSTREAM = {"repository": "coq-community/huffman", "commit": "c" * 40, "path": "theories/Code.v"}
    ROW = {"path": PATH, "sha256": "a" * 64, "spdx": "LGPL-2.1-or-later", "upstream": UPSTREAM,
           "notice": {"first": 21, "last": 21}}

    def load(self, text):
        """(the paths of the rows, the findings as (rule, where, message)) of a tree whose table is text."""
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "tools", "oft"))
            with open(os.path.join(root, lint.THIRD_PARTY), "w") as f:
                f.write(text)
            rows, found = lint.load_third_party(root)
        return sorted(rows), [(f.rule, f.where, f.msg) for f in found]

    def rows(self, *rows):
        return self.load(yamlio.dump({"files": list(rows)}))

    def test_no_table_and_an_empty_one_have_no_row_and_no_finding(self):
        with tempfile.TemporaryDirectory() as root:
            self.assertEqual(lint.load_third_party(root), ({}, []))
        self.assertEqual(self.load("files: []\n"), ([], []))

    def test_an_exact_row_is_one_by_its_path_in_either_layout(self):
        """A row is keyed by its path in the per-project layout (layout.canonical), so a row in the old layout names
        the same file; the upstream path is optional."""
        self.assertEqual(self.rows(self.ROW), ([self.PATH], []))
        self.assertEqual(self.rows(dict(self.ROW, path="proofs/zlib/checksum_fuzzer/lib/Huffman/Code.v")),
                         ([self.PATH], []))
        self.assertEqual(self.rows(dict(self.ROW, upstream={k: self.UPSTREAM[k] for k in ("repository", "commit")})),
                         ([self.PATH], []))

    def test_a_table_that_does_not_load_is_a_finding(self):
        for text in ("files: [\n", "files: []\nfiles: []\n", "files: {}\n", "files:\n", "rows: []\n",
                     "files: []\nrows: []\n", "- files\n"):
            with self.subTest(text=text):
                rows, found = self.load(text)
                self.assertEqual((rows, [(rule, where) for rule, where, _ in found]),
                                 ([], [("licence", lint.THIRD_PARTY)]))

    def test_a_row_that_is_not_exact_is_a_finding_that_names_its_field_and_no_row(self):
        """The schema of a row (tools/oft/schemas/third-party-proofs.yaml) names the field of each defect, and lint.py
        names those the schema cannot say (a path that is no Rocq file of a proofs folder, a notice backwards): one
        finding a row, its defects joined."""
        bad = {
            "a missing field": ({k: v for k, v in self.ROW.items() if k != "sha256"},
                                "files[0]: missing key 'sha256'"),
            "another field": (dict(self.ROW, reason="upstream"), "files[0]: unknown key 'reason'"),
            "not a proof file": (dict(self.ROW, path="docs/Code.v"),
                                 "files[0].path: 'docs/Code.v' is not a Rocq file of a fuzz target's proofs folder"),
            "not a Rocq file": (dict(self.ROW, path=self.PATH[:-2] + ".md"),
                                "files[0].path: %r is not a Rocq file of a fuzz target's proofs folder"
                                % (self.PATH[:-2] + ".md")),
            "a short digest": (dict(self.ROW, sha256="a" * 63),
                               "files[0].sha256: %r is not a valid sha256" % ("a" * 63)),
            "an upper-case digest": (dict(self.ROW, sha256="A" * 64),
                                     "files[0].sha256: %r is not a valid sha256" % ("A" * 64)),
            "another licence": (dict(self.ROW, spdx="GPL-2.0-only"),
                                "files[0].spdx: 'GPL-2.0-only' is not one of ['LGPL-2.1-or-later']"),
            "a repository URL": (dict(self.ROW, upstream=dict(self.UPSTREAM,
                                                              repository="https://github.com/coq-community/huffman")),
                                 "files[0].upstream.repository: 'https://github.com/coq-community/huffman' does not "
                                 "match ^[A-Za-z0-9][A-Za-z0-9-]*/[A-Za-z0-9._-]+$"),
            "a short commit": (dict(self.ROW, upstream=dict(self.UPSTREAM, commit="c" * 12)),
                               "files[0].upstream.commit: %r is not a valid commit" % ("c" * 12)),
            "no upstream": ({k: v for k, v in self.ROW.items() if k != "upstream"},
                            "files[0]: missing key 'upstream'"),
            "no upstream repository": (dict(self.ROW, upstream={"commit": "c" * 40, "path": "theories/Code.v"}),
                                       "files[0].upstream: missing key 'repository'"),
            "no upstream commit": (dict(self.ROW, upstream={"repository": "coq-community/huffman"}),
                                   "files[0].upstream: missing key 'commit'"),
            "an empty upstream path": (dict(self.ROW, upstream=dict(self.UPSTREAM, path="")),
                                       "files[0].upstream.path: expected a non-empty string"),
            "another upstream field": (dict(self.ROW, upstream=dict(self.UPSTREAM, tag="v8.16.0")),
                                       "files[0].upstream: unknown key 'tag'"),
            "the notice as text": (dict(self.ROW, notice="- Initial author: Laurent.Thery"),
                                   "files[0].notice: expected a mapping"),
            "a notice backwards": (dict(self.ROW, notice={"first": 22, "last": 21}),
                                   "files[0].notice: its first line, 22, is after its last, 21"),
            "a notice from line 0": (dict(self.ROW, notice={"first": 0, "last": 1}),
                                     "files[0].notice.first: 0 is below 1"),
            "a notice line that is not a number": (dict(self.ROW, notice={"first": 21, "last": True}),
                                                   "files[0].notice.last: expected an integer"),
            "two defects": (dict(self.ROW, sha256="a" * 63, spdx="GPL-2.0-only"),
                            "files[0].sha256: %r is not a valid sha256; files[0].spdx: 'GPL-2.0-only' is not one of "
                            "['LGPL-2.1-or-later']" % ("a" * 63)),
            "not a mapping": (self.PATH, "files[0]: expected a mapping"),
        }
        for what, (row, message) in bad.items():
            with self.subTest(what):
                self.assertEqual(self.rows(row), ([], [("licence", lint.THIRD_PARTY, message)]))

    def test_a_path_two_rows_name_is_a_finding(self):
        """Once per path, in either layout: the first row stands, and the second is a finding."""
        again = dict(self.ROW, path="proofs/zlib/checksum_fuzzer/lib/Huffman/Code.v", sha256="b" * 64)
        self.assertEqual(self.rows(self.ROW, again),
                         ([self.PATH], [("licence", lint.THIRD_PARTY, "files[1].path: %r is a path an earlier row "
                                                                      "names, in either layout" % again["path"])]))

    def test_a_table_out_of_the_tree_is_a_finding_that_shows_none_of_it(self):
        """The table is read as a file of the tree (lint._text): a symbolic link to a table outside the tree, or the
        table through a link to a folder outside it, is one finding that says it is not a regular file of the tree
        within its cap, and no row; no finding shows a line of the file the link leads to."""
        for case in ("the table a link", "tools/oft/ a link"):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as root, \
                    tempfile.TemporaryDirectory() as outside:
                with open(os.path.join(outside, os.path.basename(lint.THIRD_PARTY)), "w") as f:
                    f.write(yamlio.dump({"files": [dict(self.ROW, path=OUTSIDE_LINE)]}))
                if case == "the table a link":
                    os.makedirs(os.path.join(root, "tools", "oft"))
                    os.symlink(os.path.join(outside, os.path.basename(lint.THIRD_PARTY)),
                               os.path.join(root, lint.THIRD_PARTY))
                else:
                    os.makedirs(os.path.join(root, "tools"))
                    os.symlink(outside, os.path.join(root, "tools", "oft"))
                rows, found = lint.load_third_party(root)
                self.assertEqual((rows, [(f.rule, f.where) for f in found]), ({}, [("licence", lint.THIRD_PARTY)]))
                self.assertNotIn(OUTSIDE_LINE, found[0].msg)
                self.assertIn("not a regular file of the tree", found[0].msg)


class NoticeImages(unittest.TestCase):
    """lint.check_notice: while a harness.yaml publishes a classifier or an original (lists it and does not withhold
    it), NOTICE holds the sentence on them, lint.NOTICE_IMAGES (docs/licensing.md, "Harness copies and binaries");
    else one licence finding at NOTICE names the first such harness.  NOTICE wraps its lines, so the sentence may wrap
    there."""
    HARNESS = "projects/zlib/checksum_fuzzer/harness.yaml"
    OTHER_HARNESS = "projects/json/fuzzer-parse_bjdata/harness.yaml"
    # a NOTICE without the sentence
    WITHOUT = "OSS Verify proofs\n\nThe binaries attached to a release are combined works.\n"

    @staticmethod
    def withhold(rec):
        for k in ("bytes", "sha256", "segments"):
            rec.pop(k)
        rec["withheld"] = "not-yet-published"

    def found(self, change=None, notice=WITHOUT, other=None):
        """lint.check_notice, as (rule, where, message), on the fixture with zlib/checksum_fuzzer's classifiers and
        originals (with_images) as change leaves them, NOTICE as notice (None: no NOTICE, as in the fixture), and the
        change other to json/fuzzer-parse_bjdata's harness.yaml."""
        with tree(render=False) as t:
            with_images(t, change, statements=False)
            if other:
                edit(t, self.OTHER_HARNESS, other)
            if notice is not None:
                t.write(lint.NOTICE, notice)
            return [(f.rule, f.where, f.msg) for f in lint.check_notice(facts.load(t.root))]

    def assert_one_finding(self, found, harness):
        self.assertEqual([(rule, where) for rule, where, _ in found], [("licence", lint.NOTICE)], found)
        self.assertIn(harness, found[0][2])
        self.assertIn(lint.NOTICE_IMAGES, found[0][2])

    def test_a_published_classifier_and_no_sentence_is_one_finding_that_names_its_harness(self):
        for notice in (self.WITHOUT, None):
            with self.subTest(notice=notice):
                self.assert_one_finding(self.found(lambda y: y.pop("originals"), notice), self.HARNESS)

    def test_a_published_original_and_no_sentence_is_one_finding(self):
        self.assert_one_finding(self.found(lambda y: y.pop("classifiers")), self.HARNESS)

    def test_the_finding_names_the_first_harness_that_publishes_one(self):
        """json comes before zlib: one finding, which names json's harness."""
        def original(y):
            y["originals"] = {"plain": {"file": names.original_file("fuzzer-parse_bjdata", "plain"), "bytes": 8192,
                                        "sha256": "cc" * 32, "segments": [1, 1, 1, 1]}}
        found = self.found(other=original)
        self.assert_one_finding(found, self.OTHER_HARNESS)
        self.assertNotIn(self.HARNESS, found[0][2])

    def test_with_the_sentence_there_is_none_wrapped_or_not(self):
        for notice in (self.WITHOUT + lint.NOTICE_IMAGES + "\n",
                       self.WITHOUT + "\n" + textwrap.fill(lint.NOTICE_IMAGES, 40) + "\n"):
            with self.subTest(notice=notice):
                self.assertEqual(self.found(notice=notice), [])

    def test_a_withheld_classifier_and_no_sentence_is_none(self):
        def held(y):
            y.pop("originals")
            for rec in y["classifiers"]["asan"].values():
                self.withhold(rec)
        self.assertEqual(self.found(held), [])
        self.assertEqual(self.found(held, notice=None), [])

    def test_this_repository_s_notice_holds_the_sentence(self):
        path = os.path.join(REPO, lint.NOTICE)
        if not os.path.exists(path):
            self.skipTest("no NOTICE beside tools/oft")
        with open(path, encoding="utf-8") as f:
            self.assertEqual(self.found(notice=f.read()), [])

    def test_the_root_readme_says_the_same_sentence(self):
        with tree() as t:
            self.assertIn(lint.NOTICE_IMAGES, " ".join(t.read("README.md").split()))

    def test_a_whole_tree_lint_and_a_changed_only_lint_of_notice_alone_refuse_it(self):
        """lint.run runs the rule over the whole tree, so a --changed-only lint whose change is NOTICE alone refuses
        the sentence's removal too."""
        def at_notice(t, **kw):
            with contextlib.redirect_stderr(io.StringIO()):
                return [f.rule for f in t.lint(**kw) if f.where == lint.NOTICE]
        with tree() as t:
            with_images(t)
            t.write(lint.NOTICE, self.WITHOUT + lint.NOTICE_IMAGES + "\n")
            self.assertEqual(at_notice(t), [])
            PerFileScope.commit(self, t)   # the base --changed-only compares with
            t.write(lint.NOTICE, self.WITHOUT)
            self.assertEqual(at_notice(t), ["licence"])
            self.assertEqual(at_notice(t, changed_only="HEAD"), ["licence"])


class BareLicenceCount(unittest.TestCase):
    """A whole-tree lint counts the proof files that carry no licence line and prints the count, in total and per
    fuzz target (lint.bare_licence, lint.bare_report).  It is a count and no rule: requirement 7 of
    docs/adding-a-proof.md says a file with no licence lines was written here under MIT, so none of these files is a
    finding and the run still passes.  The count exists because a file whose Anthropic header was dropped is the same
    bytes as one written here, and a count of findings cannot see it."""
    LIB = "proofs/zlib/checksum_fuzzer/lib/"
    OTHER = "proofs/json/fuzzer-parse_bjdata/lib/"
    ANTHROPIC = "(* Copyright 2026 Anthropic PBC *)\n(* SPDX-License-Identifier: Apache-2.0 OR MIT *)\n"
    DATA = "(* Machine-generated data computed from the task's compiled program image. *)\n"
    WORDS = "(* This file states or restates instruction words of the task's compiled program. *)\n"

    @staticmethod
    def read(err):
        """(the total, {fuzz target: count}) of the count lint printed on stderr; (0, {}) when it printed none."""
        lines = err.splitlines()
        head = [line for line in lines if "carry no licence line" in line]
        if not head:
            return 0, {}
        per = {}
        for line in lines:
            if line.startswith("oft lint:   "):
                unit, _, n = line[len("oft lint:   "):].rpartition(": ")
                per[unit] = int(n)
        return int(head[0].split()[2]), per

    RECORD = "proofs/zlib/checksum_fuzzer/provenance/PROVENANCE.yaml"

    def counts(self, files=(), **kw):
        """(the total, {fuzz target: count}) of a whole-tree lint over the fixture with files (path -> header) written
        into it, each given a body so it is a Rocq file; zlib/checksum_fuzzer gets the build record that lets a file
        of its proofs carry Anthropic's licence, which names zlib's archives.  The run must find nothing, so the count
        never stands in for a finding."""
        with tree() as t:
            t.write(self.RECORD, build_record(None, proofs={"licence": lint.ANTHROPIC_LICENCE,
                                                            "texts": list(lint.ANTHROPIC_TEXTS)},
                                              archives=archive_pins(t.root, "zlib")))
            for name, text in dict(files).items():
                t.write(name, text + "Definition x := 0.\n")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                found = [str(f) for f in t.lint(**kw)]
            self.assertEqual(found, [], err.getvalue())
            return self.read(err.getvalue())

    def test_the_count_is_the_bare_files_and_names_each_fuzz_target(self):
        """Three bare files in one fuzz target and two in another are counted there and nowhere else, and the total
        is the sum of the lines."""
        base_total, base = self.counts()
        total, per = self.counts(dict({self.LIB + "A%d.v" % i: "" for i in range(3)},
                                      **{self.OTHER + "B%d.v" % i: "(* a note *)\n" for i in range(2)}))
        self.assertEqual(total, base_total + 5)
        self.assertEqual(per.get("zlib/checksum_fuzzer"), base.get("zlib/checksum_fuzzer", 0) + 3)
        self.assertEqual(per.get("json/fuzzer-parse_bjdata"), base.get("json/fuzzer-parse_bjdata", 0) + 2)
        self.assertEqual(sum(per.values()), total)

    def test_a_file_with_a_licence_line_is_not_counted(self):
        """Either licence a proof file may have, and a tag in a block comment or below the first line: each is a
        licence line, so none of these files is bare."""
        self.assertEqual(self.counts({self.LIB + "Mit.v": "(* SPDX-License-Identifier: MIT *)\n",
                                      self.LIB + "Anth.v": self.ANTHROPIC,
                                      self.LIB + "Block.v": "(*\n * SPDX-License-Identifier: MIT\n *)\n",
                                      self.LIB + "Low.v": "(* a *)\n" * 8 + self.ANTHROPIC}),
                         self.counts())

    def test_a_file_with_a_bad_licence_line_keeps_its_finding_and_is_not_counted(self):
        """What stops the count from masking a rule: a copyright line of Anthropic's with no tag under it, a changed
        copyright line of Anthropic's, and a tag naming a licence no proof file has, each raise the licence finding
        they always raised, and none is bare -- each has a licence line, wrong as it is."""
        base_total, _ = self.counts()
        cases = {"NoTag.v": "(* Copyright 2026 Anthropic PBC *)\n",
                 "Changed.v": "(* Copyright (c) 2026 Anthropic PBC *)\n",
                 "Gpl.v": "(* SPDX-License-Identifier: GPL-2.0-only *)\n"}
        with tree() as t:
            for name, text in cases.items():
                t.write(self.LIB + name, text + "Definition x := 0.\n")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                found = [str(f) for f in t.lint()]
            self.assertEqual(sorted(f.split(":")[0] for f in found),
                             ["licence " + self.LIB + name for name in ("Changed.v", "Gpl.v", "NoTag.v")])
            self.assertEqual(self.read(err.getvalue())[0], base_total)

    def test_a_file_whose_head_names_a_licence_in_words_keeps_its_finding_and_is_not_counted(self):
        """A head with no licence line that names another licence in words fails the licence rule, so it is no part
        of the count either: the count is of the files the rules read as written here."""
        base_total, _ = self.counts()
        with tree() as t:
            t.write(self.LIB + "Lgpl.v", "(* This library is free software, under the GNU Lesser General Public "
                                         "License, version 2.1. *)\nDefinition x := 0.\n")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                found = [str(f) for f in t.lint()]
            self.assertEqual([f.split(":")[0] for f in found], ["licence " + self.LIB + "Lgpl.v"])
            self.assertEqual(self.read(err.getvalue())[0], base_total)

    def test_a_file_that_opens_with_the_comment_of_its_kind_is_not_counted(self):
        """A file that restates a program's instruction words or holds data computed from one carries no licence line
        by requirement 7.1: it keeps the program's licences, so counting it would count what the rules require."""
        self.assertEqual(self.counts({self.LIB + "Data.v": self.DATA, self.LIB + "Words.v": self.WORDS}),
                         self.counts())

    def test_a_licence_line_below_the_header_leaves_the_file_bare(self):
        """scan_licence reads the first lint.HEADER_LINES lines and refuses a licence line below them; the count reads
        the same lines, so such a file is bare here and a finding there, and the two never disagree."""
        late = {self.LIB + "Late.v": "(* a *)\n" * lint.HEADER_LINES + "(* SPDX-License-Identifier: MIT *)\n"}
        base_total, _ = self.counts()
        with tree() as t:
            for name, text in late.items():
                t.write(name, text + "Definition x := 0.\n")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                found = [str(f) for f in t.lint()]
            self.assertEqual([f.split(":")[0] for f in found], ["licence proofs/zlib/checksum_fuzzer/lib/Late.v"])
            self.assertEqual(self.read(err.getvalue())[0], base_total + 1)

    def test_the_run_passes_with_bare_files_present(self):
        """The whole point of a count: `oft lint` exits 0 and reports no finding with bare files in the tree, and
        says how many there are on stderr while stdout carries its own summary."""
        from oft import __main__ as cli
        with tree() as t:
            for i in range(4):
                t.write(self.LIB + "Bare%d.v" % i, "Definition x%d := 0.\n" % i)
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = cli.main(["--root", t.root, "lint"])
            self.assertEqual((rc, out.getvalue().splitlines()[-1]), (0, "oft lint: 0 finding(s)"), err.getvalue())
            total, per = self.read(err.getvalue())
            self.assertGreaterEqual(total, 4)
            self.assertGreaterEqual(per.get("zlib/checksum_fuzzer", 0), 4)

    def test_a_changed_only_run_prints_no_count(self):
        """Over the changed files alone the number would be of those files, not of the tree, which reads as a smaller
        debt than there is: only a whole-tree run says it."""
        with tree() as t:
            PerFileScope.commit(self, t)
            t.write(self.LIB + "Bare.v", "Definition x := 0.\n")
            found, err = PerFileScope.changed_only(self, t)
            self.assertEqual(found, [], err)
            self.assertEqual(self.read(err), (0, {}))
            self.assertEqual(self.read(self.whole(t))[0] >= 1, True)

    def test_a_bare_file_of_a_private_project_with_a_notice_is_a_finding_and_not_counted(self):
        """No proof file of a project that is `release: private` with a NOTICE is under MIT, so a bare file there is a
        licence finding, and the count, which is of debt and not of findings, leaves it out (lint.bare_licence); a bare
        file of another project is counted as before."""
        def run(files):
            with tree() as t:
                edit(t, "projects/zlib/project.yaml", lambda y: y.update(release="private"))
                t.write("projects/zlib/NOTICE", "Copyright Theorem Labs. All rights reserved.\n")
                for name, text in files.items():
                    t.write(name, text + "Definition x := 0.\n")
                err = io.StringIO()
                with contextlib.redirect_stderr(err):
                    found = sorted(f.where for f in t.lint() if f.rule == "licence")
                return found, self.read(err.getvalue())
        base_found, (base_total, base) = run({})
        found, (total, per) = run({self.LIB + "A.v": "", self.LIB + "B.v": "", self.OTHER + "C.v": ""})
        self.assertEqual(found, sorted(base_found + [self.LIB + "A.v", self.LIB + "B.v"]))
        self.assertEqual(total, base_total + 1)
        self.assertEqual(per.get("zlib/checksum_fuzzer", 0), base.get("zlib/checksum_fuzzer", 0))
        self.assertEqual(per.get("json/fuzzer-parse_bjdata"), base.get("json/fuzzer-parse_bjdata", 0) + 1)

    def test_a_changed_notice_copyright_line_keeps_its_finding_and_is_not_counted(self):
        """A copy of the copyright line of a project's NOTICE in another case, in a public project, is a licence line,
        changed: the licence finding refuses it, and the count leaves it out, as it leaves out a changed copyright line
        of Anthropic's (lint.bare_licence reads the words in any case)."""
        base_total, _ = self.counts()
        line = lint.PRIVATE_LINES[0].format(project="zlib")
        with tree() as t:
            t.write(self.LIB + "Lowered.v", line.lower() + "\nDefinition x := 0.\n")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                found = [str(f) for f in t.lint()]
            self.assertEqual([f.split(":")[0] for f in found], ["licence " + self.LIB + "Lowered.v"])
            self.assertEqual(self.read(err.getvalue())[0], base_total)

    @staticmethod
    def whole(t):
        """What a whole-tree lint of t wrote on stderr."""
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            t.lint()
        return err.getvalue()


class Memory(unittest.TestCase):
    """lint's bounds on memory: a process of it that holds more than --max-rss-gib stops the run, and the default
    number of processes is what the available memory holds at WORKER_GIB each -- counting the page cache the kernel
    can hand back as available, and saying on stderr what it counted."""
    GIB = 2 ** 30
    BIG = 256 << 20
    # The pod of OSSV-470: 16 CPUs and a 16 GiB memory limit, whose cgroup a checkout has filled with page cache.
    # The figures are the ones read at the start of the lint of release-gate run u4c8-d2base2 on 2026-11-11, where
    # memory.max less memory.current came to 0.68 GiB and the run took 4,335 s on one process.
    LIMIT = 16 * GIB
    POD_CURRENT = 16452194304        # anon 24117248 + file 15458717696 + kernel 969359360
    POD_INACTIVE_FILE = 14000000000  # of that file cache, what sits on the inactive list
    POD_STAT = ("anon 24117248\nfile 15458717696\nkernel 969359360\nslab_reclaimable 712704000\n"
                "inactive_anon 0\nactive_anon 24117248\ninactive_file %d\nactive_file 1458717696\nshmem 0\n"
                % POD_INACTIVE_FILE)

    def pod(self, **over):
        """(proc, cgroup) of the pod above, for memory_reading: 29 GiB of MemAvailable on the host and a 16 GiB
        cgroup limit.  over replaces a file's text by its path under the directory; a text of None leaves it out."""
        d = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, d, True)
        files = {"proc/meminfo": "MemTotal:       1 kB\nMemAvailable:   %d kB\n" % (29 * self.GIB // 1024),
                 "proc/self/cgroup": "0::/kubepods/pod7\n",
                 "cgroup/kubepods/pod7/memory.max": "%d\n" % self.LIMIT,
                 "cgroup/kubepods/pod7/memory.current": "%d\n" % self.POD_CURRENT,
                 "cgroup/kubepods/pod7/memory.stat": self.POD_STAT}
        files.update(over)
        for rel, text in files.items():
            if text is not None:
                os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
                with open(os.path.join(d, rel), "w") as f:
                    f.write(text)
        return os.path.join(d, "proc"), os.path.join(d, "cgroup")

    def pod_jobs(self, cpus=16, **over):
        """default_jobs for that pod, on cpus CPUs."""
        proc, cgroup = self.pod(**over)
        with mock.patch.object(lint.facts, "cpus", return_value=cpus):
            return lint.default_jobs(proc=proc, cgroup=cgroup)

    def test_a_cgroup_the_page_cache_fills_sizes_the_pool_from_what_the_kernel_can_reclaim(self):
        """A cgroup's memory.current counts the page cache, which the kernel hands back rather than letting an
        allocation fail, so memory.max less memory.current is not what the processes in it may take.  With no
        reading to adjust by, this pod runs one process on its 16 CPUs; with it, thirteen."""
        self.assertEqual(self.pod_jobs(**{"cgroup/kubepods/pod7/memory.stat": None}), 1)
        self.assertEqual(self.pod_jobs(), 13)
        self.assertEqual(lint.memory_reading(*self.pod()).available,
                         self.LIMIT - self.POD_CURRENT + self.POD_INACTIVE_FILE)

    def test_anonymous_memory_is_not_reclaimable_so_the_pool_stays_inside_the_limit(self):
        """What this issue asked for in the first place: a cgroup filled with memory the kernel cannot take back
        still runs one process, so a capped lint is not killed by the out-of-memory killer."""
        self.assertEqual(self.pod_jobs(**{"cgroup/kubepods/pod7/memory.stat":
                                          "anon 16000000000\nfile 452194304\nkernel 0\n"
                                          "inactive_file 400000000\nshmem 0\n"}), 1)

    def test_tmpfs_pages_on_the_inactive_file_list_are_not_free(self):
        """shmem counts in inactive_file but no swap can reclaim it, so it comes off the reclaimable figure again
        and a cgroup whose cache is all tmpfs is back to one process."""
        stat = self.POD_STAT.replace("shmem 0\n", "shmem %d\n" % self.POD_INACTIVE_FILE)
        self.assertEqual(self.pod_jobs(**{"cgroup/kubepods/pod7/memory.stat": stat}), 1)

    def interleaved(self, current, stat, grown_current, grown_stat, when, nth=1, cpus=16):
        """default_jobs for a pod whose cgroup changes under the reading: the change happens just before the nth
        opening of `when` ("memory.current" or "memory.stat"), as a cgroup taking on cache between two of lint's
        reads changes between two opens.  lint opens memory.stat, memory.max, memory.current, memory.stat, so
        ("memory.current", 1) is cache arriving before the total is read and ("memory.stat", 2) after it."""
        proc, cgroup = self.pod(**{"cgroup/kubepods/pod7/memory.current": "%d\n" % current,
                                   "cgroup/kubepods/pod7/memory.stat": stat})
        where = os.path.join(cgroup, "kubepods", "pod7")
        opened, opens, done = open, [], []

        def open_and_let_the_cgroup_move(path, *a, **kw):
            if path == os.path.join(where, when):
                opens.append(path)
                if len(opens) == nth and not done:
                    done.append(True)
                    with opened(os.path.join(where, "memory.current"), "w") as f:
                        f.write("%d\n" % grown_current)
                    with opened(os.path.join(where, "memory.stat"), "w") as f:
                        f.write(grown_stat)
            return opened(path, *a, **kw)

        with mock.patch.object(lint.facts, "cpus", return_value=cpus), \
                mock.patch("builtins.open", side_effect=open_and_let_the_cgroup_move):
            return lint.default_jobs(proc=proc, cgroup=cgroup)

    def test_cache_that_moves_between_the_readings_is_never_credited_against_a_total_without_it(self):
        """memory.current and memory.stat are separate files and so separate moments.  Cache the cgroup took on
        after its total was read, credited against that total, counts the same bytes twice -- 8 GiB of memory that
        never moves and 8 GiB of cache arriving mid-read, and a 16 GiB limit reading as wholly free, twice the
        pool the memory supports (the first review of pull request 2579).  memory.stat is read on both sides of
        memory.current and the smaller cache taken, so the credit is one the cgroup held throughout the moment its
        total was read, whichever way the cache moved.  8 GiB is held here in every case, so 8 processes is the
        most that is ever right.  The last shape is the third review's: `sock` is held memory that is not inside
        `kernel`, which is why no sum of memory.stat's fields stands in for memory.current here."""
        gib = self.GIB
        empty = "anon %d\nfile 0\nkernel 0\ninactive_file 0\nshmem 0\n" % (8 * gib)
        cached = "anon %d\nfile %d\nkernel 0\ninactive_file %d\nshmem 0\n" % (8 * gib, 8 * gib, 8 * gib)
        sock_empty = "anon %d\nkernel %d\nsock %d\nfile 0\ninactive_file 0\nshmem 0\n" % (3 * gib, gib, 4 * gib)
        sock_cached = ("anon %d\nkernel %d\nsock %d\nfile %d\ninactive_file %d\nshmem 0\n"
                       % (3 * gib, gib, 4 * gib, 8 * gib, 8 * gib))
        for what, current, stat, grown_current, grown_stat, when, nth in (
                ("the cache arrives before the total is read", 8 * gib, empty, 16 * gib, cached,
                 "memory.current", 1),
                ("the cache arrives after the total is read", 8 * gib, empty, 16 * gib, cached, "memory.stat", 2),
                ("the cache goes away before the total is read", 16 * gib, cached, 8 * gib, empty,
                 "memory.current", 1),
                ("the cache goes away after the total is read", 16 * gib, cached, 8 * gib, empty,
                 "memory.stat", 2),
                ("sock is held and is not inside kernel", 8 * gib, sock_empty, 16 * gib, sock_cached,
                 "memory.stat", 2)):
            with self.subTest(what):
                self.assertLessEqual(self.interleaved(current, stat, grown_current, grown_stat, when, nth), 8)
        # and a cgroup that holds still through the reading gets the whole of its cache, which is the point
        self.assertEqual(self.pod_jobs(**{"cgroup/kubepods/pod7/memory.current": "%d\n" % (16 * gib),
                                          "cgroup/kubepods/pod7/memory.stat": cached}), 8)

    def test_a_cache_that_goes_and_comes_back_inside_the_reading_is_not_credited_to_the_moment_it_was_gone(self):
        """The fourth review of pull request 2579: a cache of 8 GiB that is reclaimed and taken again while the
        four readings are made, so that both readings of memory.stat see it and a reading of memory.current sees
        a cgroup without it.  8 GiB of anonymous memory is held throughout, so 8 processes is the most that is
        ever right.  memory.current is read on both sides of memory.stat for this: the total at its larger
        reading cannot miss a cache that was there for either of them."""
        gib = self.GIB
        anon, cached = 8 * gib, 8 * gib
        stat = "anon %d\nfile %%d\nkernel 0\ninactive_file %%d\nshmem 0\n" % anon
        proc, cgroup = self.pod(**{"cgroup/kubepods/pod7/memory.current": "%d\n" % (anon + cached),
                                   "cgroup/kubepods/pod7/memory.stat": stat % (cached, cached)})
        where = os.path.join(cgroup, "kubepods", "pod7")
        opened, opens = open, []

        def open_and_reclaim_then_fill(path, *a, **kw):
            """The cache goes just before the first reading of the total, and is back before the next of
            memory.stat, so every memory.stat reading sees it and one memory.current reading does not."""
            name = os.path.basename(path)
            if os.path.dirname(path) == where:
                opens.append(name)
                here = None if name == "memory.max" else 0 if (name, opens.count(name)) == ("memory.current", 1) \
                    else cached
                if here is not None:
                    with opened(os.path.join(where, "memory.current"), "w") as f:
                        f.write("%d\n" % (anon + here))
                    with opened(os.path.join(where, "memory.stat"), "w") as f:
                        f.write(stat % (here, here))
            return opened(path, *a, **kw)

        with mock.patch.object(lint.facts, "cpus", return_value=16), \
                mock.patch("builtins.open", side_effect=open_and_reclaim_then_fill):
            self.assertLessEqual(lint.default_jobs(proc=proc, cgroup=cgroup), 8)

    def test_no_cgroup_offers_more_than_its_own_limit_and_none_offers_less_than_none(self):
        """A memory.stat whose inactive_file is larger than its own file total is a reading of a moving figure and
        not an arithmetic fact; it may not size the pool for more memory than the cgroup allows at all.  What
        holds that is the credit's own bound -- no more than the file cache of the reading it came from -- and not
        a clamp on the answer, which would pass an incoherent reading off as a sound one.  A cgroup over its limit
        has nothing to give, which is zero and never a negative number."""
        stat = self.POD_STAT.replace("inactive_file %d" % self.POD_INACTIVE_FILE, "inactive_file %d" % self.LIMIT)
        proc, cgroup = self.pod(**{"cgroup/kubepods/pod7/memory.stat": stat})
        self.assertLessEqual(lint.memory_reading(proc, cgroup).available, self.LIMIT)
        self.assertEqual(lint.memory_reading(proc, cgroup).available,
                         self.LIMIT - self.POD_CURRENT + 15458717696)   # the credit is no more than the file total
        over = self.pod(**{"cgroup/kubepods/pod7/memory.current": "%d\n" % (self.LIMIT + 3 * self.GIB),
                           "cgroup/kubepods/pod7/memory.stat":
                               "anon %d\nfile 0\nkernel 0\ninactive_file 0\nshmem 0\n" % (self.LIMIT + 3 * self.GIB)})
        self.assertEqual(lint.memory_reading(*over).available, 0)
        # and a cache larger than the total that is supposed to hold it credits no more than that total
        adrift = self.pod(**{"cgroup/kubepods/pod7/memory.current": "%d\n" % self.GIB,
                             "cgroup/kubepods/pod7/memory.stat":
                                 "anon 0\nfile %d\nkernel 0\ninactive_file %d\nshmem 0\n"
                                 % (8 * self.GIB, 8 * self.GIB)})
        self.assertEqual(lint.memory_reading(*adrift).available, self.LIMIT)

    def test_a_reading_that_is_not_there_is_never_a_silent_zero(self):
        """Every reading the figure is built from, and a box that does not have it: cgroup v1, no memory.stat, a
        memory.stat without the field.  None of them may read as no memory: the figure falls back to the one the
        missing reading would have refined, which is the low side, and the line says which reading was missing."""
        naive, host = self.LIMIT - self.POD_CURRENT, 29 * self.GIB
        full = "anon 1\nfile 14000000001\nkernel 0\ninactive_file 14000000000\nshmem 0\n"
        for what, over, want, says in (
                ("no memory.stat", {"cgroup/kubepods/pod7/memory.stat": None}, naive, "no memory.stat"),
                ("no inactive_file", {"cgroup/kubepods/pod7/memory.stat":
                                      full.replace("inactive_file 14000000000\n", "")}, naive, "no inactive_file"),
                ("no shmem", {"cgroup/kubepods/pod7/memory.stat": full.replace("shmem 0\n", "")}, naive,
                 "no shmem"),
                ("no file", {"cgroup/kubepods/pod7/memory.stat": full.replace("file 14000000001\n", "")}, naive,
                 "no file"),
                ("no anon", {"cgroup/kubepods/pod7/memory.stat": full.replace("anon 1\n", "")}, naive, "no anon"),
                ("an anon that is not a number", {"cgroup/kubepods/pod7/memory.stat":
                                                  full.replace("anon 1", "anon x")}, naive, "no anon"),
                ("a field that is not a number", {"cgroup/kubepods/pod7/memory.stat":
                                                  full.replace("inactive_file 14000000000", "inactive_file x")},
                 naive, "no inactive_file"),
                ("cgroup v1", {"proc/self/cgroup": "9:memory:/user.slice\n"}, host, "no cgroup v2"),
                ("no /proc/self/cgroup", {"proc/self/cgroup": None}, host, "no cgroup v2"),
                ("no memory.max", {"cgroup/kubepods/pod7/memory.max": None}, host, "no cgroup memory limit"),
                ("no memory.current", {"cgroup/kubepods/pod7/memory.current": None}, host,
                 "no cgroup memory limit"),
                ("no limit set", {"cgroup/kubepods/pod7/memory.max": "max\n"}, host, "no cgroup memory limit")):
            with self.subTest(what):
                reading = lint.memory_reading(*self.pod(**over))
                self.assertEqual(reading.available, want)
                self.assertGreater(reading.available, 0)
                self.assertIn(says, reading.why)
                # and the line says the credit is none, never a measured 0.00 GiB, which reads like a reading
                self.assertNotIn("reclaimable 0.00 GiB", reading.why)

    def test_a_total_that_cannot_be_read_a_second_time_credits_nothing(self):
        """The second reading of memory.current is what keeps a cache that went and came back from being credited
        to the moment it was gone, so a cgroup whose total cannot be read again is one this cannot judge: it gets
        the figure main gives, and the line says why rather than quietly going back to the weaker arithmetic.
        The third finding of the fifth review of pull request 2579."""
        proc, cgroup = self.pod()
        where = os.path.join(cgroup, "kubepods", "pod7")
        opened, opens = open, []

        def open_but_lose_the_total_the_second_time(path, *a, **kw):
            if path == os.path.join(where, "memory.current"):
                opens.append(path)
                if len(opens) == 2:
                    raise OSError(5, "I/O error")
            return opened(path, *a, **kw)

        with mock.patch("builtins.open", side_effect=open_but_lose_the_total_the_second_time):
            reading = lint.memory_reading(proc, cgroup)
        self.assertEqual(reading.available, self.LIMIT - self.POD_CURRENT)
        self.assertIn("could not be read a second time", reading.why)
        self.assertNotIn("reclaimable 0.00 GiB", reading.why)

    def test_a_memory_stat_with_no_kernel_total_is_read_like_any_other(self):
        """`kernel` reached memory.stat only in Linux 5.19, and an earlier box must not lose the adjustment for
        it.  Nothing here sums memory.stat's fields -- memory.current is the only total -- so a reading without
        `kernel`, or without `sock`, or without whatever a kernel adds next, is read like any other.  The second
        review of pull request 2579 found the pool oversized by exactly the kernel memory when the fields were
        summed, and the third found `sock` outside `kernel` in the same way."""
        for absent in ("kernel 969359360\n", "slab_reclaimable 712704000\n"):
            with self.subTest(absent.split()[0]):
                reading = lint.memory_reading(*self.pod(**{"cgroup/kubepods/pod7/memory.stat":
                                                           self.POD_STAT.replace(absent, "")}))
                self.assertEqual(reading.available, self.LIMIT - self.POD_CURRENT + self.POD_INACTIVE_FILE)

    def test_no_meminfo_leaves_the_pool_on_the_cpu_count(self):
        """The one reading with no fallback under it: the pool is then the CPUs, as it was before any of this."""
        proc, cgroup = self.pod(**{"proc/meminfo": "MemTotal:       1 kB\n"})
        reading = lint.memory_reading(proc, cgroup)
        self.assertIsNone(reading.available)
        self.assertIn("no MemAvailable", reading.why)
        with mock.patch.object(lint.facts, "cpus", return_value=16):
            self.assertEqual(lint.default_jobs(proc=proc, cgroup=cgroup), 16)

    def test_the_pool_says_on_stderr_what_it_decided_and_why(self):
        """A reader who meets `1 process` must be able to tell a small machine from a misread one, so the line
        names the limit, what was subtracted from it and what came out."""
        proc, cgroup = self.pod()
        err, quiet = io.StringIO(), io.StringIO()
        with mock.patch.object(lint.facts, "cpus", return_value=16):
            with contextlib.redirect_stderr(err):
                self.assertEqual(lint.default_jobs(explain=True, proc=proc, cgroup=cgroup), 13)
            with contextlib.redirect_stderr(quiet):
                lint.default_jobs(proc=proc, cgroup=cgroup)
        lines = err.getvalue().splitlines()
        self.assertEqual(len(lines), 1, err.getvalue())
        for part in ("oft lint: 13 process(es)", "16 CPU(s)", "13.72 GiB available", "cgroup /kubepods/pod7",
                     "memory.max 16.00 GiB", "memory.current 15.32 GiB", "reclaimable 13.04 GiB",
                     "inactive_file 13.04 GiB", "shmem 0.00 GiB", "MemAvailable 29.00 GiB"):
            self.assertIn(part, lines[0])
        self.assertEqual(quiet.getvalue(), "")   # silent unless the caller asks

    def test_a_lint_that_sizes_its_own_pool_says_so_and_one_that_is_told_the_number_does_not(self):
        with tree() as t:
            err, quiet = io.StringIO(), io.StringIO()
            with contextlib.redirect_stderr(err), mock.patch.object(lint, "PARALLEL_FILES", 0), \
                    mock.patch.object(lint.facts, "cpus", return_value=2):
                self.assertEqual([str(f) for f in t.lint()], [])
            self.assertIn("process(es) for the per-file rules", err.getvalue())
            with contextlib.redirect_stderr(quiet):
                self.assertEqual([str(f) for f in t.lint(jobs=1)], [])
            self.assertEqual(quiet.getvalue(), "")

    def test_default_jobs_is_what_the_available_memory_holds(self):
        gib, each = self.GIB, int(lint.WORKER_GIB * self.GIB)
        for cpus, avail, want in ((32, 64 * gib, 32), (32, 16 * gib, 16 * gib // each), (32, each - 1, 1),
                                  (32, None, 32), (4, 64 * gib, 4)):
            with self.subTest(cpus=cpus, avail=avail), mock.patch.object(lint.facts, "cpus", return_value=cpus), \
                    mock.patch.object(lint, "memory_reading", return_value=lint.MemoryReading(avail, "")):
                self.assertEqual(lint.default_jobs(), want)

    def test_the_available_memory_is_meminfos_less_each_cgroup_limit_above(self):
        gib = self.GIB
        with tempfile.TemporaryDirectory() as d:
            proc, cgroup = os.path.join(d, "proc"), os.path.join(d, "cgroup")

            def write(rel, text):
                os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
                with open(os.path.join(d, rel), "w") as f:
                    f.write(text)

            def avail():
                return lint.memory_reading(proc, cgroup).available
            write("proc/meminfo", "MemTotal:       1 kB\nMemAvailable:   %d kB\n" % (40 * gib // 1024))
            self.assertEqual(avail(), 40 * gib)   # no cgroup to read
            write("proc/self/cgroup", "0::/user.slice/lane.scope\n")
            self.assertEqual(avail(), 40 * gib)   # no cgroup files
            write("cgroup/user.slice/memory.max", "%d\n" % (24 * gib))
            write("cgroup/user.slice/memory.current", "%d\n" % (20 * gib))
            write("cgroup/user.slice/lane.scope/memory.max", "max\n")
            write("cgroup/user.slice/lane.scope/memory.current", "%d\n" % (3 * gib))
            self.assertEqual(avail(), 4 * gib)   # the parent's limit less its use, none of it reclaimable
            write("cgroup/user.slice/lane.scope/memory.max", "%d\n" % (5 * gib))
            self.assertEqual(avail(), 2 * gib)   # the scope's own
            write("cgroup/user.slice/lane.scope/memory.stat",
                  "anon %d\nfile %d\nkernel 0\ninactive_file %d\nshmem 0\n" % (2 * gib, 1 * gib, 1 * gib))
            self.assertEqual(avail(), 3 * gib)   # and the cache in it that the kernel can hand back
            write("cgroup/memory.max", "%d\n" % gib)
            write("cgroup/memory.current", "0\n")
            self.assertEqual(avail(), gib)   # the top of the cgroup namespace, which is the narrowest here
            write("proc/meminfo", "MemTotal:       1 kB\n")
            self.assertIsNone(avail())

    @staticmethod
    def work(item):
        """An item of a pool: "big" takes BIG bytes more and then waits, "slow" waits 30 s, any other comes back."""
        if item == "big":
            held = b"x" * Memory.BIG
            time.sleep(10)
            return len(held)
        time.sleep(30 if item == "slow" else 0)
        return item

    def stopped(self, run):
        """(the ResourceStop of run(), the seconds it took) under a bound of this process's memory and 64 MiB."""
        started = time.monotonic()
        with mock.patch.object(lint, "_MAX_RSS", lint.rss() + (64 << 20)), self.assertRaises(lint.ResourceStop) as e:
            run()
        return str(e.exception), time.monotonic() - started

    @unittest.skipUnless("fork" in multiprocessing.get_all_start_methods(), "no fork: the items run in this process")
    def test_a_pool_worker_past_its_bound_stops_the_others_and_the_run(self):
        why, took = self.stopped(lambda: lint.forked_map(self.work, ["big", "slow", "slow"], 3, chunksize=1))
        self.assertIn("a worker process ended without its result", why)
        self.assertLess(took, 20)   # the slow workers were stopped, not waited for
        self.assertEqual(multiprocessing.active_children(), [])
        with mock.patch.object(lint, "_MAX_RSS", lint.rss() + (1 << 30)):
            self.assertEqual(lint.forked_map(self.work, ["a", "b"], 2), ["a", "b"])

    def test_lint_stops_when_its_own_process_passes_its_bound(self):
        from oft import __main__ as cli
        before = lint._MAX_RSS
        with tree() as t:
            with self.assertRaises(lint.ResourceStop) as e:
                t.lint(max_rss_gib=0.001)
            self.assertIn("process %d holds" % os.getpid(), str(e.exception))
            self.assertIn("over --max-rss-gib 0.001; the run stops", str(e.exception))
            self.assertEqual(lint._MAX_RSS, before)   # the bound is the run's only
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = cli.main(["--root", t.root, "lint", "--max-rss-gib", "0.001"])
            self.assertEqual((rc, out.getvalue().splitlines()[-1][:22]), (lint.MAX_RSS_EXIT, "FAIL oft lint: process"))
            self.assertEqual(t.lint(max_rss_gib=lint.MAX_RSS_GIB), [])



class ProofHarnessDirs(unittest.TestCase):
    """proofs/<p>/<h>/lib/ (the harness's proof library) and proofs/<p>/<h>/provenance/ (its build record)."""

    def tree_with(self, files):
        t = Tree()
        self.addCleanup(t.close)
        for rel, text in files.items():
            t.write(rel, text)
        t.generate()
        return t

    LIB = {"proofs/zlib/checksum_fuzzer/lib/Base.v": "Definition one := 1.\n",
           "proofs/zlib/checksum_fuzzer/lib/Sub/Deep.v": "Definition two := 2.\n"}
    # the record names zlib's archives as the fixture's project.yaml pins them, which every lint compares
    PROVENANCE = {"proofs/zlib/checksum_fuzzer/provenance/PROVENANCE.yaml": build_record(
                      None, archives=archive_pins(FIXTURE, "zlib")),
                  "proofs/zlib/checksum_fuzzer/provenance/PROVENANCE.md": "# Build record\n",
                  "proofs/zlib/checksum_fuzzer/provenance/port/projects/zlib/build.sh": "make\n",
                  "proofs/zlib/checksum_fuzzer/provenance/LICENSES/zlib-LICENSE": "zlib licence\n"}

    def test_a_library_and_a_build_record_are_allowed_and_are_not_proof_directories(self):
        t = self.tree_with(dict(self.LIB, **self.PROVENANCE))
        self.assertEqual([str(f) for f in t.lint()], [])
        loaded = facts.load(t.root)
        self.assertEqual(loaded.errors, [])
        self.assertEqual(loaded.proof_libs, {"zlib/checksum_fuzzer": "proofs/zlib/checksum_fuzzer/lib"})
        # the fixture's zlib is port-built, so its build record cites no recipe
        self.assertEqual(loaded.records, {})
        self.assertIn(("zlib", "checksum_fuzzer"), loaded.record_proofs)
        self.assertEqual(loaded.proofs, {})

    def test_another_file_in_the_build_record(self):
        t = self.tree_with(dict(self.PROVENANCE, **{"proofs/zlib/checksum_fuzzer/provenance/notes.txt": "x\n"}))
        self.assertTrue(any(f.rule == "paths" and "provenance/notes.txt" in str(f) for f in t.lint()))

    def test_a_library_is_held_to_the_proofs_rule(self):
        t = self.tree_with({"proofs/zlib/checksum_fuzzer/lib/Sub/Cheat.v": "Lemma x : False.\nProof. Admitted.\n"})
        found = [f for f in t.lint() if f.rule == "proofs"]
        self.assertEqual(len(found), 1)
        self.assertIn("lib/Sub/Cheat.v", str(found[0]))

    def test_licence_texts_and_recipe_are_verbatim_but_the_record_is_not(self):
        t = self.tree_with(dict(self.PROVENANCE, **{
            "proofs/zlib/checksum_fuzzer/provenance/LICENSES/zlib-LICENSE": "See http://www.apache.org/licenses/\n",
            "proofs/zlib/checksum_fuzzer/provenance/recipe/targets/x/pin": "git https://example.org/x.git\n",
            "proofs/zlib/checksum_fuzzer/provenance/PROVENANCE.md":
                "Built at https://github.com/theorem-labs/" + "internal\n"}))
        links = [str(f) for f in t.lint() if f.rule == "links"]
        self.assertEqual(len(links), 1, links)
        self.assertIn("provenance/PROVENANCE.md", links[0])


class Layout(unittest.TestCase):
    """Both layouts of a fuzz target's proofs, counterexamples and findings (tools/oft/layout.py): lint holds each to
    the same rules, refuses an old-layout path beside a per-project one, and reads an exception, or the findings
    ledger, across the move."""
    MIXED = "an old-layout path in a per-project tree: run ./oft port-layout"
    LIB = "proofs/zlib/checksum_fuzzer/lib/Token.v"
    PORT_FILE = "proofs/zlib/checksum_fuzzer/provenance/port/projects/zlib/Dockerfile"
    TOKEN_KEY = "\"'LF2CBN(' t ')'\""
    FINDING = "zlib/checksum_fuzzer/findings/stand-in-abort/"

    def ported(self, t):
        """Move t to the per-project layout, as `oft port-layout` does."""
        self.assertEqual(port.port_worktree(t.root, out=io.StringIO()), 0)

    def test_an_old_layout_path_in_a_per_project_tree_is_refused(self):
        """An unported pull request lays old-layout files over a per-project base: each is refused, and told to run
        ./oft port-layout.  A tree in either layout alone has no such finding."""
        old = (["findings/zlib/unpatched.yaml", "findings/zlib/checksum_fuzzer/series"]
               + ["findings/zlib/checksum_fuzzer/stand-in-abort/" + name
                  for name in ("0001-stand-in.patch", "control.bin", "finding.yaml", "input.bin")]
               + ["patches/zlib/0001-x.patch", "proofs/zlib/checksum_fuzzer/plain_halts/Proof.v",
                  "proofs/zlib/checksum_fuzzer/plain_halts/proof.yaml"])

        def mixed(t):
            return sorted(str(f) for f in t.lint() if f.msg == self.MIXED)
        with tree() as t:
            self.assertEqual(mixed(t), [])
            self.ported(t)
            self.assertEqual(mixed(t), [])
            add_findings(t)
            add_proof(t, "zlib/checksum_fuzzer/plain_halts")
            t.write("patches/zlib/0001-x.patch", "a patch\n")
            self.assertEqual(mixed(t), sorted("paths %s: %s" % (rel, self.MIXED) for rel in old))

    def findings_to_clear(self, t):
        """Give t, in the old layout, a notation token in a proof library and an e-mail address in a build record's
        copy of the port's project files (zlib built by the port): one finding each, which an entry may clear.  The
        e-mail address's key."""
        port_built(t, "zlib")
        t.write(self.LIB, "(* a *)\n" + ProofsException.TOKEN)
        t.write(self.PORT_FILE, "# Copyright someone" + "@" + "example.com\n")
        self.assertEqual(t.generate(), 0, t.last_output)
        found = t.lint()
        self.assertEqual(sorted((f.rule, f.where) for f in found),
                         [("private-data", self.PORT_FILE + ":1"), ("proofs", self.LIB + ":2")])
        return next(f.key for f in found if f.rule == "private-data")

    def clear(self, t, path, key):
        """Write the two entries that clear findings_to_clear's findings, each naming its file as path(the old-layout
        path) names it."""
        t.put_yaml("tools/oft/lint-exceptions.yaml", {"schema": "oss-fuzz-theorems/lint-exceptions/1", "exceptions": [
            {"path": path(self.LIB), "rule": "proofs", "line": 2, "message": ProofsException.MSG,
             "key": self.TOKEN_KEY, "count": 1, "reason": "a test"},
            {"path": path(self.PORT_FILE), "rule": "private-data", "key": key, "count": 1, "reason": "a test"}]})

    def test_an_old_form_exception_clears_the_finding_on_the_moved_file(self):
        """lint-exceptions.yaml keeps its entries in the old form, since the base's lint matches them by path: once
        the tree is ported, each still clears its finding, now on the moved file, and none is reported unused."""
        with tree() as t:
            self.clear(t, lambda rel: rel, self.findings_to_clear(t))
            self.assertEqual([str(f) for f in t.lint()], [])
            self.ported(t)
            self.assertEqual([str(f) for f in t.lint()], [])

    def test_a_new_form_exception_clears_the_old_layout_finding(self):
        with tree() as t:
            self.clear(t, layout.moved, self.findings_to_clear(t))
            self.assertEqual([str(f) for f in t.lint()], [])
            self.ported(t)
            self.assertEqual([str(f) for f in t.lint()], [])

    def test_a_contributor_may_change_new_layout_proofs_and_not_statements(self):
        """A contributor's pull request changes proofs and counterexamples, now in a fuzz target's own folder, and
        never what states a statement there."""
        with tree() as t:
            old_layout_tree(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.ported(t)
            change = ["projects/zlib/checksum_fuzzer/proofs/plain_halts/Proof.v",
                      "projects/zlib/checksum_fuzzer/proofs/plain_halts/proof.yaml",
                      "projects/zlib/checksum_fuzzer/proofs/plain_halts/dune",
                      "projects/zlib/checksum_fuzzer/proofs/dune",
                      "projects/zlib/checksum_fuzzer/proofs/lib/A.v",
                      "projects/zlib/checksum_fuzzer/proofs/provenance/PROVENANCE.yaml",
                      "projects/json/fuzzer-parse_bjdata/counterexamples/plain_halts/input.bin",
                      "projects/json/fuzzer-parse_bjdata/counterexamples/plain_halts/expect.yaml"]
            self.assertEqual([str(f) for f in t.lint(changed=change, pr_kind="contributor")], [])
            for rel in ("projects/zlib/checksum_fuzzer/harness.yaml", "projects/zlib/checksum_fuzzer/Distribution.v"):
                self.assertEqual([str(f) for f in t.lint(changed=[rel], pr_kind="contributor")],
                                 ["paths %s: an exported fact: only a release pull request changes it" % rel,
                                  "paths %s: outside the proofs and counterexamples folders, docs/ and generated "
                                  "files" % rel])

    def test_size_caps_hold_in_both_layouts(self):
        caps = {"counterexamples/zlib/checksum_fuzzer/plain_halts/input.bin": 64 << 10,
                "counterexamples/zlib/checksum_fuzzer/plain_halts/expect.yaml": 64 << 10,
                "findings/zlib/checksum_fuzzer/stand-in-abort/input.bin": facts.FINDING_INPUT_CAP,
                "findings/zlib/checksum_fuzzer/stand-in-abort/control.bin": facts.FINDING_INPUT_CAP,
                "findings/zlib/checksum_fuzzer/stand-in-abort/finding.yaml": facts.FINDING_FILE_CAP,
                "findings/zlib/checksum_fuzzer/stand-in-abort/0001-stand-in.patch": facts.FINDING_FILE_CAP,
                "findings/zlib/checksum_fuzzer/series": facts.FINDING_FILE_CAP,
                "findings/zlib/unpatched.yaml": facts.FINDING_FILE_CAP,
                "proofs/zlib/checksum_fuzzer/plain_halts/classifier/model.bin": 1 << 20,
                "proofs/zlib/checksum_fuzzer/plain_halts/Proof.v": facts.MAX_BYTES}
        for old, cap in caps.items():
            self.assertEqual((facts.file_cap(old), facts.file_cap(layout.moved(old))), (cap, cap), old)
        with tree() as t:
            self.ported(t)
            rel = "projects/json/fuzzer-parse_bjdata/counterexamples/plain_halts/input.bin"
            t.write(rel, "\0" * ((64 << 10) + 1))
            self.assertIn("paths %s: %d bytes, over the %d-byte cap" % (rel, (64 << 10) + 1, 64 << 10),
                          [str(f) for f in t.lint()])

    def test_a_proof_in_the_per_project_layout_is_held_to_the_proofs_rule(self):
        """A Rocq file of a fuzz target's proofs folder is read as a proof in either layout: refused for an admit,
        its wall-clock limit reported once, and a qualified name in it not read as a host name."""
        with tree() as t:
            self.ported(t)
            rel = "projects/zlib/checksum_fuzzer/proofs/lib/Sub/Cheat.v"
            t.write(rel, "Require Import Parser." + "Internal.\nLemma x : False.\nProof. Admitted.\n"
                         "Lemma y : True.\nProof. timeout 5 exact I.\nQed.\n")
            self.assertEqual([(f.rule, f.where) for f in t.lint()], [("proofs", rel + ":3"), ("proofs", rel + ":5")])

    def test_the_build_record_rules_read_both_layouts(self):
        record = "proofs/zlib/checksum_fuzzer/provenance/"
        for old in (record + "LICENSES/zlib-LICENSE", record + "recipe/targets/checksum_fuzzer/build.sh"):
            self.assertEqual((lint.verbatim(old), lint.verbatim(layout.moved(old))), (True, True), old)
        for old in (record + "port/manifest.yaml", record + "port/projects/zlib/build.sh"):
            self.assertEqual((lint.port_record(old), lint.port_record(layout.moved(old))), (True, True), old)
        new = layout.moved(record)
        self.assertTrue(lint.PORT_MANIFEST.match(new + "port/manifest.yaml"))
        self.assertTrue(lint.PORT_PROJECT_YAML.match(new + "port/projects/zlib/project.yaml"))
        self.assertTrue(lint.PORT_PROJECT_FILE.match(new + "port/projects/zlib/Dockerfile"))
        # the port's files of another project are not the record's own
        self.assertFalse(lint.PORT_PROJECT_YAML.match(new + "port/projects/json/project.yaml"))
        self.assertFalse(lint.PORT_PROJECT_FILE.match(new + "port/projects/json/Dockerfile"))
        self.assertFalse(lint.verbatim(new + "PROVENANCE.md"))

    def test_a_finding_the_port_moved_is_not_deleted(self):
        """The diff of a port lists every finding file twice, deleted where it was and added where it went; the
        base's ledger is in the other layout.  Either way round, nothing is deleted."""
        for moved in ("head", "base"):
            with self.subTest(moved=moved), tree() as base, tree() as t:
                add_findings(base)
                add_findings(t)
                self.ported(t if moved == "head" else base)
                old = [rel for rel in base.files() + t.files() if rel.startswith("findings/")]
                changed = sorted(set(old + [layout.moved(rel) for rel in old]))
                self.assertEqual([str(f) for f in t.lint(changed=changed, pr_kind="maintainer", base=base.root)], [])

    def test_a_per_project_ledger_is_never_deleted(self):
        with tree() as base, tree() as t:
            add_findings(base)
            self.ported(base)
            self.ported(t)
            base.write("projects/zlib/unpatched-bin/checksum_fuzzer/checksum_fuzzer.plain", "fetched, not tracked")
            found = [str(f) for f in t.lint(changed=[], pr_kind="release", base=base.root)]
            deleted = sorted(f.split(": ", 1)[0] for f in found if "never deleted" in f)
            self.assertEqual(deleted, ["paths projects/" + self.FINDING + name for name in
                                       ("0001-stand-in.patch", "control.bin", "finding.yaml", "input.bin")]
                             + ["paths projects/zlib/unpatched.yaml"])

    def test_a_moved_finding_keeps_what_its_runs_are_of(self):
        """A finding the base has keeps its control, its state and its pins wherever the pull request moves it; each
        change is reported where the proposed tree has the file."""
        record, unpatched = "projects/" + self.FINDING + "finding.yaml", "projects/zlib/unpatched.yaml"
        control = "projects/" + self.FINDING + "control.bin"
        with tree() as base, tree() as t:
            add_findings(base)
            add_findings(t)
            self.ported(t)
            t.write(control, "\0\0\0\0\0\0\nanother control\n")
            y = t.yaml(record)
            y["state"] = "open"
            t.put_yaml(record, y)
            t.write("projects/zlib/checksum_fuzzer/findings/series", "")
            y = t.yaml(unpatched)
            y["harnesses"]["checksum_fuzzer"]["asan"]["sha256"] = "8" * 64
            t.put_yaml(unpatched, y)
            old = [rel for rel in base.files() if rel.startswith("findings/")]
            changed = old + [layout.moved(rel) for rel in old]
            self.assertEqual([str(f) for f in t.lint(changed=changed, pr_kind="maintainer", base=base.root)],
                             ["paths %s: a finding's control.bin is never changed: %s" % (control, control),
                              "paths %s: a finding's state never returns to open: %s was patched" % (record, record),
                              "paths %s: a finding's unpatched pins are never changed: %s "
                              "harnesses.checksum_fuzzer.asan" % (unpatched, unpatched)])


class Withheld(unittest.TestCase):
    def test_a_patch_has_no_disclosure_field(self):
        with tree() as t:
            y = t.yaml("projects/zlib/project.yaml")
            y["patches"].append({"id": "some-fix", "upstream": "reported", "disclosure": "withheld"})
            t.put_yaml("projects/zlib/project.yaml", y)
            self.assertIn("schema", rules_of(t.lint()))

    def test_withheld_items_without_the_project_saying_so(self):
        with tree() as t:
            y = t.yaml("projects/zlib/project.yaml")
            del y["withheld"]
            t.put_yaml("projects/zlib/project.yaml", y)
            self.assertIn("withheld", rules_of(t.lint()))

    def test_a_withheld_reason_with_nothing_withheld(self):
        with tree() as t:
            y = t.yaml("projects/json/project.yaml")
            y["withheld"] = {"unpublished": True}
            t.put_yaml("projects/json/project.yaml", y)
            self.assertTrue(any("nothing is withheld for that reason" in f.msg for f in t.lint()))

    def test_evidence_for_a_withheld_statement(self):
        with tree() as t:
            y = t.yaml("projects/json/fuzzer-parse_bjdata/harness.yaml")
            y["statements"]["plain_halts"]["status"] = "withheld"
            y["statements"]["plain_halts"]["withheld"] = "not-yet-published"
            t.put_yaml("projects/json/fuzzer-parse_bjdata/harness.yaml", y)
            self.assertTrue(any("cannot carry" in f.msg for f in t.lint()))

    def test_a_withheld_build_shows_no_detail(self):
        with tree() as t:
            y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
            y["builds"]["asan"]["withheld"] = "not-yet-published"
            for s in ("asan_halts", "asan_agrees", "asan_disagrees_at_most", "asan_agreement_decidable"):
                y["statements"][s] = dict(y["statements"][s], status="withheld", withheld="not-yet-published")
                y["statements"][s].pop("binds_checks", None)
            t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            self.assertTrue(any("is withheld but shows bytes, sha256, segments" in f.msg for f in t.lint()))
            for k in ("bytes", "sha256", "segments"):
                del y["builds"]["asan"][k]
            t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            r = t.yaml("release.yaml")
            r["counts"]["binaries"] -= 1
            t.put_yaml("release.yaml", r)
            self.assertEqual(t.generate(), 1)         # Characterise.v, for the asan pair only, is now stale
            for line in t.last_output.splitlines():
                if line.endswith("no longer produce; remove it"):
                    os.unlink(t.path(line.split(":")[0]))
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            page = t.read("projects/zlib/checksum_fuzzer/README.md")
            self.assertIn("| asan | `checksum_fuzzer.asan` | withheld: not in this release yet | |", page)
            self.assertNotIn(facts.load(t.root).projects["zlib"].harnesses["checksum_fuzzer"].data["builds"]["plain"]
                             ["file"] + "` | withheld", page)

    def test_a_withheld_statement_has_no_fingerprint(self):
        with tree() as t:
            st = {s.id: s for s in facts.load(t.root).statements()}
            self.assertIsNone(st["zlib/api-driver/asan_ubsan_agrees"].fingerprint)
            self.assertIsNotNone(st["zlib/api-driver/asan_agrees"].fingerprint)
            self.assertIn("zlib/api-driver/asan_ubsan_agrees\tagreement\tplain,asan-ubsan\tmay-fail\t-\twithheld\t"
                          "not-yet-published\t1\t-\t-", t.read("index/statements.tsv"))

    def test_a_gpl_binary_without_its_source(self):
        with tree() as t:
            y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
            y["licence"] = "GPL-2.0-only AND MIT"
            t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            p = t.yaml("projects/zlib/project.yaml")
            del p["assets"]["src"], p["assets"]["src_manifest"]
            t.put_yaml("projects/zlib/project.yaml", p)
            self.assertTrue(any("source bundle" in f.msg for f in t.lint()))

    def test_the_source_is_three_files(self):
        """assets.src goes with assets.src_manifest, each named for what it is, and the archive's recipe is one that
        release.yaml lists; the fixture has all three (the control: it lints clean)."""
        with tree() as t:
            self.assertEqual([str(f) for f in t.lint()], [])
            p = t.yaml("projects/zlib/project.yaml")
            man = p["assets"].pop("src_manifest")
            t.put_yaml("projects/zlib/project.yaml", p)
            self.assertTrue(any("assets.src and assets.src_manifest go together" in f.msg for f in t.lint()))
            p["assets"]["src_manifest"] = dict(man, file="other-src.MANIFEST.tsv")
            t.put_yaml("projects/zlib/project.yaml", p)
            self.assertTrue(any("assets.src_manifest.file must be zlib-src.MANIFEST.tsv" in f.msg for f in t.lint()))
            p["assets"]["src_manifest"] = dict(man, release="v2026.12.0")
            t.put_yaml("projects/zlib/project.yaml", p)
            self.assertTrue(any("different releases" in f.msg for f in t.lint()))
            p["assets"]["src_manifest"] = man
            t.put_yaml("projects/zlib/project.yaml", p)
            r = t.yaml("release.yaml")
            del r["recipes"]
            t.put_yaml("release.yaml", r)
            self.assertTrue(any("assets.bin.recipe, recipe.tar.zst in v2026.11.0, is not one of release.yaml's recipes"
                                in f.msg for f in t.lint()))

    def test_each_binary_archive_is_named_for_its_project(self):
        """The release workflows read an archive's project from its name, so zlib's must be zlib-bin.tar.zst; two
        projects that swap their archives' names are refused (the control: the fixture lints clean)."""
        with tree() as t:
            self.assertEqual([str(f) for f in t.lint()], [])
            for name, other in (("zlib", "json"), ("json", "zlib")):
                p = t.yaml("projects/%s/project.yaml" % name)
                p["assets"]["bin"]["file"] = other + "-bin.tar.zst"
                t.put_yaml("projects/%s/project.yaml" % name, p)
            found = [str(f) for f in t.lint()]
            for name in ("zlib", "json"):
                self.assertTrue(any("projects/%s/project.yaml" % name in f and "assets.bin.file must be %s-bin.tar.zst"
                                    % name in f for f in found), found)

    def test_the_source_assets_and_the_recipe_in_a_second_release(self):
        """A GitHub release holds at most 1,000 files, so the source assets and the recipe may be attached to
        v<release>-src, and a binary archive is never in a source release (the control: the fixture, everything in
        v2026.11.0, lints clean)."""
        with tree() as t:
            recipe_built_zlib(t, regenerate=True)
            self.assertEqual([str(f) for f in t.lint()], [])
            p = t.yaml("projects/zlib/project.yaml")
            for k in ("src", "src_manifest"):
                p["assets"][k]["release"] = "v2026.11.0-src"
            p["assets"]["bin"]["recipe"]["release"] = "v2026.11.0-src"
            t.put_yaml("projects/zlib/project.yaml", p)
            j = t.yaml("projects/json/project.yaml")
            j["assets"]["bin"]["recipe"]["release"] = "v2026.11.0-src"
            t.put_yaml("projects/json/project.yaml", j)
            r = t.yaml("release.yaml")
            r["recipes"][0]["release"] = "v2026.11.0-src"
            t.put_yaml("release.yaml", r)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            page = t.read("projects/zlib/README.md")
            self.assertIn("Corresponding source, in release [v2026.11.0-src](", page)
            self.assertIn("`recipe.tar.zst`, this release's build recipe", page)
            p["assets"]["bin"]["release"] = "v2026.11.0-src"
            t.put_yaml("projects/zlib/project.yaml", p)
            self.assertTrue(any("assets.bin is attached to v2026.11.0-src, a release of source assets" in f.msg
                                for f in t.lint()))
            p["assets"]["bin"]["release"] = "v2026.11.0-sources"
            t.put_yaml("projects/zlib/project.yaml", p)
            self.assertIn("schema", rules_of(t.lint()))

    def test_a_copyleft_library_withholds_every_binary(self):
        """A GPL or LGPL library makes every binary copyleft, whatever the
        binary's own expression says; with no source bundle every build and
        statement is withheld, and the project says why."""
        with tree() as t:
            p = t.yaml("projects/zlib/project.yaml")
            p["library"]["licence"] = "LGPL-2.1-or-later"
            del p["assets"]["src"], p["assets"]["src_manifest"]
            t.put_yaml("projects/zlib/project.yaml", p)
            self.assertTrue(any("source bundle" in f.msg for f in t.lint()))
            del p["assets"]
            p["withheld"] = {"source_bundle": True}
            t.put_yaml("projects/zlib/project.yaml", p)
            n = 0
            for h in ("checksum_fuzzer", "api-driver"):
                y = t.yaml("projects/zlib/%s/harness.yaml" % h)
                for b in y["builds"].values():
                    b["withheld"] = "source-bundle"
                    for k in ("bytes", "sha256", "segments"):
                        del b[k]
                    n += 1
                for s in y["statements"].values():
                    for k in ("witness", "binds_checks"):
                        s.pop(k, None)
                    s["status"], s["withheld"] = "withheld", "source-bundle"
                t.put_yaml("projects/zlib/%s/harness.yaml" % h, y)
                # a withheld build shows no SHA-256, so it has no symbol fact either (lint, paths)
                shutil.rmtree(t.path("projects/zlib/%s/symbols" % h), ignore_errors=True)
            r = t.yaml("release.yaml")
            r["counts"]["binaries"] -= n
            t.put_yaml("release.yaml", r)
            self.assertEqual(t.generate(), 1)         # the statement files it rendered before are now stale
            for line in t.last_output.splitlines():
                if line.endswith("no longer produce; remove it"):
                    os.unlink(t.path(line.split(":")[0]))
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            self.assertIn("under a copyleft licence", t.read("projects/zlib/README.md"))
            self.assertIn("No binaries are attached", t.read("projects/zlib/README.md"))
            self.assertIn("withheld: waits for its source bundle", t.read("projects/zlib/checksum_fuzzer/README.md"))

    def test_withheld_must_say_why(self):
        with tree() as t:
            p = t.yaml("projects/zlib/project.yaml")
            p["withheld"] = {}
            t.put_yaml("projects/zlib/project.yaml", p)
            self.assertTrue(any("names no reason" in f.msg for f in t.lint()))


class Recipes(unittest.TestCase):
    """release.yaml lists the recipes, at most one in each GitHub release. Each project's binary archive pins the one
    it was built with (assets.bin.recipe), in any release, and every build record of the project cites it too."""
    JSON = "projects/json/project.yaml"
    JSON_RECORD = "proofs/json/fuzzer-parse_bjdata/provenance/PROVENANCE.yaml"
    APART = ("Corresponding source, in release [v2026.11.0](", "the build recipe these binaries were built with "
             "(the build scripts, pins and patches), `%s` in release [v2026.12.0-src](" % NEXT_RECIPE["file"])

    def test_a_later_release_adds_source_assets_with_a_recipe_of_its_own(self):
        with tree() as t:
            later_release(t)
            self.assertEqual([str(f) for f in t.lint()], [])
            self.assertIn("`json-src.MANIFEST.tsv`, which says where the build lays each one down; and "
                          "`%s`, this release's build recipe" % NEXT_RECIPE["file"], t.read("projects/json/README.md"))
            self.assertIn("Corresponding source, in release [v2026.12.0-src](", t.read("projects/json/README.md"))
            zlib = t.read("projects/zlib/README.md")
            self.assertIn("Corresponding source, in release [v2026.11.0](", zlib)
            self.assertIn("`recipe.tar.zst`, that release's build recipe", zlib)

    def test_a_recipe_only_rebuild_leaves_the_source_asset_where_it_is(self):
        with tree() as t:
            recipe_only_rebuild(t)
            self.assertEqual([str(f) for f in t.lint()], [])
            zlib = t.read("projects/zlib/README.md")
            for text in self.APART:
                self.assertIn(text, zlib)

    def test_a_project_without_a_build_record_pins_a_later_recipe(self):
        with tree() as t:
            recipe_only_rebuild(t, record=False)
            self.assertEqual(facts.load(t.root).records, {})
            self.assertEqual([str(f) for f in t.lint()], [])
            zlib = t.read("projects/zlib/README.md")
            for text in self.APART:
                self.assertIn(text, zlib)

    def test_an_archive_and_its_build_records_cite_one_listed_recipe(self):
        with tree() as t:
            later_release(t)
            t.write(self.JSON_RECORD, build_record(FIXTURE_RECIPE, archives=archive_pins(t.root, "json")))
            self.assertTrue(any(self.JSON_RECORD in f and "recipe.asset, recipe.tar.zst in v2026.11.0, is not the "
                                "recipe of projects/json's binary archive (assets.bin.recipe: %s in "
                                "v2026.12.0-src)" % NEXT_RECIPE["file"] in f for f in map(str, t.lint())))
            unlisted = dict(NEXT_RECIPE, sha256="9b" * 32)
            p = t.yaml(self.JSON)
            p["assets"]["bin"]["recipe"] = unlisted
            t.put_yaml(self.JSON, p)
            t.write(self.JSON_RECORD, build_record(unlisted, archives=archive_pins(t.root, "json")))
            found = [str(f) for f in t.lint()]
            self.assertTrue(any(self.JSON in f and "assets.bin.recipe, %s in v2026.12.0-src, is not one "
                                "of release.yaml's recipes" % NEXT_RECIPE["file"] in f for f in found), found)
            self.assertFalse(any(self.JSON_RECORD in f for f in found), found)
            t.write(self.JSON_RECORD, "schema: oss-verify-proofs build record v1\n")
            self.assertTrue(any(self.JSON_RECORD in f and "recipe.asset: expected a mapping" in f
                                for f in map(str, t.lint())))

    def test_a_fallback_record_may_cite_no_recipe(self):
        """A fallback record's binaries were built by the unpublished internal recipe, so it cites none; any other
        record without recipe.asset is refused (above).  It names its project's archives, as every record does."""
        with tree() as t:
            t.write(self.JSON_RECORD, "schema: oss-verify-proofs build record v1\n"
                                      "fallback: {reason: built before the recipe was published}\n"
                    + yamlio.dump(archive_pins(t.root, "json")))
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            self.assertEqual(facts.load(t.root).records, {})

    ZLIB = "projects/zlib/project.yaml"
    ZLIB_RECORD = "proofs/zlib/checksum_fuzzer/provenance/PROVENANCE.yaml"

    def test_a_private_project_may_pin_a_recipe_of_its_own(self):
        """A `release: private` project, which no public release carries, may pin a recipe release.yaml does not list
        (one kept in this repository's drafts), by its sha256; any other project may not. Its build records cite that
        pin, sha256 and all, and a private pin that names a listed recipe's file is refused unless it is that recipe."""
        with tree() as t:
            own_recipe(t, "json", OWN_RECIPE, self.JSON_RECORD)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            p = t.yaml(self.JSON)
            del p["release"]
            t.put_yaml(self.JSON, p)
            found = [str(f) for f in t.lint()]
            self.assertTrue(any(self.JSON in f and "assets.bin.recipe, %s in v2026.11.7-src, is not one "
                                "of release.yaml's recipes" % OWN_RECIPE["file"] in f for f in found), found)
            own_recipe(t, "json", OWN_RECIPE)
            # a build record that cites the pin with another sha256
            t.write(self.JSON_RECORD, build_record(dict(OWN_RECIPE, sha256="7b" * 32)))
            found = [str(f) for f in t.lint()]
            own = OWN_RECIPE["file"]
            self.assertTrue(any(self.JSON_RECORD in f and "recipe.asset, %s in v2026.11.7-src, is not the recipe of "
                                "projects/json's binary archive (assets.bin.recipe: %s in v2026.11.7-src)" % (own, own)
                                in f for f in found), found)
            # a private pin with the file name of the listed recipe, and another sha256
            own_recipe(t, "json", dict(FIXTURE_RECIPE, sha256="7b" * 32), self.JSON_RECORD)
            found = [str(f) for f in t.lint()]
            self.assertTrue(any(self.JSON in f and "assets.bin.recipe, recipe.tar.zst in v2026.11.0, names the file of "
                                "release.yaml's recipe in v2026.11.0, but is not that recipe" in f for f in found), found)
            self.assertFalse(any(self.JSON_RECORD in f for f in found), found)

    def test_two_private_projects_pin_recipes_of_their_own(self):
        """Two private projects, each with a recipe and a build record of its own, lint clean; so do two that pin one
        and the same recipe."""
        with tree() as t:
            own_recipe(t, "zlib", OWN_RECIPE, self.ZLIB_RECORD)
            own_recipe(t, "json", OTHER_OWN_RECIPE, self.JSON_RECORD)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            own_recipe(t, "json", OWN_RECIPE, self.JSON_RECORD)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])

    def test_two_private_recipes_with_one_file_name_are_one_recipe(self):
        """fetch checks one recipe per (release, file), and a download keeps the assets of every release in one
        directory by file name: two private pins with one file name and another release, bytes or sha256 are refused,
        against each project."""
        for change in ({"sha256": "7b" * 32}, {"bytes": 4000001}, {"release": "v2026.12.0-src"}):
            with self.subTest(change=change), tree() as t:
                own_recipe(t, "zlib", OWN_RECIPE, self.ZLIB_RECORD)
                own_recipe(t, "json", dict(OWN_RECIPE, **change), self.JSON_RECORD)
                found = [str(f) for f in t.lint()]
                for path, other in ((self.JSON, "zlib"), (self.ZLIB, "json")):
                    self.assertTrue(any(path in f and "has the file name of projects/%s's own recipe" % other in f
                                        for f in found), found)
                self.assertFalse(any("PROVENANCE.yaml" in f for f in found), found)

    def test_a_private_project_names_its_recipe(self):
        """A private project's binary archive names its recipe as every other's does: none is refused."""
        with tree() as t:
            own_recipe(t, "json", OWN_RECIPE, self.JSON_RECORD)
            p = t.yaml(self.JSON)
            del p["assets"]["bin"]["recipe"]
            t.put_yaml(self.JSON, p)
            found = [str(f) for f in t.lint()]
            self.assertTrue(any(self.JSON in f and "assets.bin.recipe is missing" in f for f in found), found)

    def test_a_release_carries_one_recipe_and_each_file_name_once(self):
        with tree() as t:
            later_release(t)
            r = t.yaml("release.yaml")
            r["recipes"].append(dict(NEXT_RECIPE, file=recipe_file(3), sha256="9b" * 32))
            t.put_yaml("release.yaml", r)
            self.assertTrue(any("recipes lists more than one recipe in v2026.12.0-src" in f.msg for f in t.lint()))
            r["recipes"][-1] = dict(FIXTURE_RECIPE, release="v2026.13.0-src", sha256="9b" * 32)
            t.put_yaml("release.yaml", r)
            found = [f.msg for f in t.lint()]
            self.assertTrue(any("recipes names the file recipe.tar.zst more than once" in m for m in found), found)
            self.assertFalse(any("more than one recipe in" in m for m in found), found)


class RecipeShapes(unittest.TestCase):
    """oft reads both shapes of release.yaml: `recipes` with a recipe on each binary archive, and the shape before it,
    which a published tree still has: one `recipe`, which every archive was built with and none names another."""
    PAGES = ("projects/zlib/README.md", "projects/json/README.md")
    ZLIB = "projects/zlib/project.yaml"

    def test_the_shape_before_recipes_reads_as_its_one_recipe(self):
        with tree() as t:
            recipe_built_zlib(t, regenerate=True)
            newer = {p: t.read(p) for p in self.PAGES}
            older_shape(t)
            zlib = archive_pins(t.root, "zlib")
            t.write("proofs/zlib/checksum_fuzzer/provenance/PROVENANCE.yaml", build_record(archives=zlib))
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            self.assertEqual({p: t.read(p) for p in self.PAGES}, newer)
            t.write("proofs/zlib/checksum_fuzzer/provenance/PROVENANCE.yaml", build_record(NEXT_RECIPE, archives=zlib))
            self.assertTrue(any("recipe.asset, %s in v2026.12.0-src, is not the recipe of projects/zlib's binary archive "
                                "(release.yaml's recipe: recipe.tar.zst in v2026.11.0)" % NEXT_RECIPE["file"] in f.msg
                                for f in t.lint()))

    def test_a_malformed_file_of_either_shape_fails(self):
        for shape, path, change in (("older", "recipe.sha256", lambda r: r["recipe"].update(sha256="x")),
                                    ("newer", "recipes[0].file", lambda r: r["recipes"][0].update(file="r.tar.gz"))):
            with self.subTest(shape=shape), tree() as t:
                if shape == "older":
                    older_shape(t)
                r = t.yaml("release.yaml")
                change(r)
                t.put_yaml("release.yaml", r)
                found = [f for f in t.lint() if f.rule == "schema"]
                self.assertTrue(any("release.yaml" in str(f) and path in f.msg for f in found), [str(f) for f in found])

    def test_an_older_release_yaml_that_does_not_load_adds_no_finding_to_the_records(self):
        with tree() as t:
            older_shape(t)
            t.write("proofs/zlib/checksum_fuzzer/provenance/PROVENANCE.yaml",
                    build_record(archives=archive_pins(t.root, "zlib")))
            r = t.yaml("release.yaml")
            r["recipe"]["sha256"] = "x"
            t.put_yaml("release.yaml", r)
            found = [str(f) for f in t.lint() if "PROVENANCE.yaml" in str(f)]
            self.assertEqual(found, [])

    def test_release_yaml_names_recipe_or_recipes_not_both(self):
        with tree() as t:
            r = t.yaml("release.yaml")
            r["recipe"] = dict(FIXTURE_RECIPE)
            t.put_yaml("release.yaml", r)
            self.assertTrue(any("names both recipe and recipes" in f.msg for f in t.lint()))

    def test_a_newer_archive_names_its_recipe(self):
        with tree() as t:
            recipe_built_zlib(t, regenerate=True)
            p = t.yaml(self.ZLIB)
            del p["assets"]["bin"]["recipe"]
            t.put_yaml(self.ZLIB, p)
            self.assertTrue(any(self.ZLIB in str(f) and "assets.bin.recipe is missing" in f.msg for f in t.lint()))

    def test_an_older_archive_names_no_other_recipe(self):
        with tree() as t:
            older_shape(t)
            p = t.yaml(self.ZLIB)
            p["assets"]["bin"]["recipe"] = dict(NEXT_RECIPE)
            t.put_yaml(self.ZLIB, p)
            self.assertTrue(any(self.ZLIB in str(f) and "assets.bin.recipe, %s in v2026.12.0-src, is not "
                                "one of release.yaml's recipes" % NEXT_RECIPE["file"] in f.msg for f in t.lint()))


class ExitChecks(unittest.TestCase):
    """A stops_with: exit check carries the source's argument and whether that exit() reaches the driver's
    guard (docs/facts.md, "A check")."""

    def exit_check(self, t, **kw):
        fields = dict({"stops_with": "exit", "exit_status": 1}, **kw)
        y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
        for c in y["checks"]:
            c.update(fields)
        t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
        return y

    def test_an_exit_check_says_whether_its_exit_reaches_the_guard(self):
        with tree() as t:
            self.exit_check(t)
            self.assertTrue(any("exit_reaches_guard goes with stops_with: exit" in f.msg for f in t.lint()))

    def test_exit_reaches_guard_belongs_to_an_exit_check_only(self):
        with tree() as t:
            y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
            y["checks"][0]["exit_reaches_guard"] = True
            t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            self.assertTrue(any("exit_reaches_guard goes with stops_with: exit" in f.msg for f in t.lint()))

    def test_the_source_argument_loads_as_written(self):
        """exit(-1) and exit(258) are what the source passes, and facts.load keeps them as such; the schema's
        range is tested in Schemas.test_the_exit_guard_fields."""
        for arg in (-1, 258):
            with tree() as t:
                self.exit_check(t, exit_status=arg, exit_reaches_guard=True)
                h = facts.load(t.root).projects["zlib"].harnesses["checksum_fuzzer"]
                self.assertEqual(h.data["checks"][0]["exit_status"], arg)

    def test_a_check_whose_exit_may_not_reach_the_guard_binds_no_statement(self):
        with tree() as t:
            self.exit_check(t, exit_reaches_guard="unknown")
            self.assertTrue(any("binds_checks is True, but the checks give False" in f.msg for f in t.lint()))


class FailureHandlers(unittest.TestCase):
    """Only a harness whose linked code installs no handler that can take over a failed check binds a halts
    statement (docs/facts.md, "Failure handlers")."""

    H = "projects/zlib/checksum_fuzzer/harness.yaml"

    def test_a_harness_not_read_or_with_a_handler_binds_no_statement(self):
        for value in ("present", "unknown", None):
            with tree() as t:
                y = t.yaml(self.H)
                if value is None:
                    del y["failure_handlers"]
                else:
                    y["failure_handlers"] = value
                t.put_yaml(self.H, y)
                self.assertTrue(any("binds_checks is True, but the checks give False" in f.msg for f in t.lint()),
                                value)

    def test_the_page_names_only_the_checks_a_statement_proves(self):
        with tree() as t:
            y = t.yaml(self.H)
            y["checks"][0]["live"] = "unknown"
            t.put_yaml(self.H, y)
            t.generate()
            page = t.read("projects/zlib/checksum_fuzzer/README.md")
            self.assertIn("so the checks at line 18 and line 19 above hold", page)
            self.assertIn("A failure of any of the checks at line 18 and line 19 ends the process", page)
            self.assertIn("No statement here proves the other check.", page)

    def test_the_page_names_no_other_check_when_every_check_is_bound(self):
        """A may-fail halts statement (exits: any) binds no exit check, so not every statement binds it, but no
        other check is left to name."""
        with tree() as t:
            y = t.yaml(self.H)
            y["checks"] = [dict(y["checks"][0], stops_with="exit", exit_status=1, exit_reaches_guard=True)]
            y["statements"]["plain_halts_may_fail"] = {"kind": "halts", "builds": ["plain"], "reading": "may-fail",
                                                      "exits": "any", "status": "open"}
            t.put_yaml(self.H, y)
            self.assertEqual(t.generate(), 0, t.last_output)
            page = t.read("projects/zlib/checksum_fuzzer/README.md")
            self.assertIn("A failure of the check at line", page)
            self.assertIn("so a proof of one of those statements implies it on every input it covers.\n", page)
            self.assertNotIn("No statement here proves the other", page)
            self.assertNotIn("so the checks above hold", page)

    def test_a_page_with_one_binding_check_of_three_counts_in_the_singular(self):
        with tree() as t:
            y = t.yaml(self.H)
            for c in y["checks"][1:]:
                c["live"] = "unknown"
            t.put_yaml(self.H, y)
            t.generate()
            page = t.read("projects/zlib/checksum_fuzzer/README.md")
            self.assertIn("so the check at line 17 above holds", page)
            self.assertIn("A failure of the check at line 17 ends the process", page)
            self.assertIn("No statement here proves the other checks.", page)


class Pending(unittest.TestCase):
    def test_a_pending_source_lists_no_files_and_anchors_no_checks(self):
        with tree() as t:
            y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
            y["source"]["pending"] = True
            t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            msgs = [f.msg for f in t.lint()]
            self.assertTrue(any("lists no files" in m for m in msgs))
            y["source"]["files"] = []
            y["checks"] = []
            for s in y["statements"].values():
                s.pop("binds_checks", None)
            t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            os.unlink(t.path("projects/zlib/checksum_fuzzer/source/checksum_fuzzer.c"))
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            self.assertIn("source not in this release yet", t.read("projects/zlib/checksum_fuzzer/README.md"))


class Placeholders(unittest.TestCase):
    def test_a_placeholder_digest_blocks_only_a_release(self):
        with tree() as t:
            r = t.yaml("release.yaml")
            r["images"]["checker"] = r["images"]["checker"].split("@")[0] + "@sha256:" + "0" * 64
            t.put_yaml("release.yaml", r)
            self.assertEqual([str(f) for f in t.lint()], [])
            found = t.lint(release=True)
            self.assertEqual([(f.rule, f.where.split(":")[0]) for f in found], [("schema", "release.yaml")])
            self.assertTrue(found[0].msg.startswith("checker is a placeholder"), found[0].msg)

    def test_each_placeholder_is_its_own_finding(self):
        """Replacing one placeholder clears its finding and no other: a file is
        not reported once for however many placeholders it holds."""
        with tree() as t:
            r = t.yaml("release.yaml")
            r["images"]["runner"] = r["images"]["runner"].split("@")[0] + "@sha256:" + "0" * 64
            r["semantics"]["commit"] = "0" * 40
            t.put_yaml("release.yaml", r)
            found = t.lint(release=True)
            self.assertEqual(sorted(f.msg.split(" ")[0] for f in found), ["commit", "runner"])
            self.assertEqual({f.where.split(":")[0] for f in found}, {"release.yaml"})
            r["images"]["runner"] = t.yaml("release.yaml")["images"]["checker"]
            t.put_yaml("release.yaml", r)
            self.assertEqual([f.msg.split(" ")[0] for f in t.lint(release=True)], ["commit"])


class DistributionBodies(unittest.TestCase):
    """The two definition forms the rendered distributions use besides a plain
    byte list: an alphabet under List.nodup, and a long header in chunks."""

    def test_an_alphabet_under_nodup(self):
        from oft import rules
        body = ("Definition alpha : list byte :=\n  List.nodup (fun x y => decide (x = y))\n"
                "    [ Z_to_bv 8 48; Z_to_bv 8 49 ].\n")
        self.assertEqual(rules._bytes_def(body, "alpha"), b"01")

    def test_a_header_in_chunks(self):
        from oft import rules
        body = ("Definition hdr_000 : list byte :=\n  [ Z_to_bv 8 1; Z_to_bv 8 2 ].\n"
                "Definition hdr_001 : list byte :=\n  [ Z_to_bv 8 3 ].\n"
                "Definition hdr : list byte :=\n  ((hdr_000 ++ hdr_001))%list.\n")
        self.assertEqual(rules._bytes_def(body, "hdr"), b"\x01\x02\x03")
        self.assertIsNone(rules._bytes_def(body.replace("hdr_001 :", "other :"), "hdr"))



class Uninstrumented(unittest.TestCase):
    """builds.<b>.uninstrumented: what a build links that no sanitizer instruments."""
    H = "projects/zlib/checksum_fuzzer/harness.yaml"
    LIST = [{"name": "libc.a", "kind": "libc", "sha256": "a" * 64},
            {"name": "crc32_x86.S.o", "kind": "assembly", "source": "contrib/crc32_x86.S"}]

    def _with(self, t, build, items):
        y = t.yaml(self.H)
        y["builds"][build]["uninstrumented"] = items
        t.put_yaml(self.H, y)

    def test_a_list_on_a_published_build_is_clean(self):
        with tree() as t:
            self._with(t, "asan", self.LIST)
            self.assertEqual(t.generate(), 0)
            self.assertEqual([str(f) for f in t.lint()], [])

    def test_an_unknown_kind_or_an_empty_list(self):
        with tree() as t:
            self._with(t, "asan", [{"name": "x.a", "kind": "mystery"}])
            self.assertIn("schema", rules_of(t.lint()))
        with tree() as t:
            self._with(t, "asan", [])
            self.assertIn("schema", rules_of(t.lint()))

    def test_a_member_without_its_source(self):
        with tree() as t:
            self._with(t, "asan", [{"name": "crc32_x86.S.o", "kind": "assembly"}])
            self.assertTrue(any("names its source file" in f.msg for f in t.lint()))

    def test_twice(self):
        with tree() as t:
            self._with(t, "asan", [self.LIST[0], self.LIST[0]])
            self.assertTrue(any("listed twice" in f.msg for f in t.lint()))

    def test_a_withheld_build_shows_no_list(self):
        with tree() as t:
            self._with(t, "asan", self.LIST)
            y = t.yaml(self.H)
            rec = y["builds"]["asan"]
            rec["withheld"] = "not-yet-published"
            for k in ("bytes", "sha256", "segments"):
                rec.pop(k, None)
            t.put_yaml(self.H, y)
            self.assertTrue(any("no uninstrumented list" in f.msg for f in t.lint()))


ZLIB_HARNESS = "projects/zlib/checksum_fuzzer/harness.yaml"
ZLIB_COMMIT = "51b7f2abdade71cd9bb0e7a373ef2610ec6f9daf"     # the fixture's library.commit
EMPTY_SHA256 = hashlib.sha256(b"").hexdigest()


def deviation_record(**over):
    """A deviation record that agrees with the zlib fixture's harness.yaml, with the fields of `over` replaced."""
    return dict({"library_commit": ZLIB_COMMIT, "tls_backend": "none", "enable_debug": True, "unittests": False,
                 "sanitizer": {"plain": "none", "ubsan": "undefined", "asan": "address",
                               "asan-ubsan": "address+undefined"},
                 "harness_origin": "patched", "architecture": "riscv64"}, **over)


def lint_harness_with(rel=ZLIB_HARNESS, statements=None, **fields):
    """The lint findings of the fixture tree with `fields` set on harness.yaml rel, and each {statement: {key:
    value}} of statements set on its statements."""
    with tree() as t:
        y = t.yaml(rel)
        y.update(fields)
        for name, extra in (statements or {}).items():
            y["statements"][name].update(extra)
        t.put_yaml(rel, y)
        return t.lint()


def refused(found, text):
    return any(f.rule == "schema" and text in f.msg for f in found)


# The zlib fixture's build record in the per-project layout, and two pins of a release recipe test_deviation writes:
# ENABLE_DEBUG on (deviation_record's enable_debug), and UNITTESTS defined through CFLAGS and CXXFLAGS.
ZLIB_PROVENANCE = layout.provenance_dir("zlib", "checksum_fuzzer", layout.NEW)
DEBUG_PIN = PIN.replace("  oft_build_cmake\n", "  oft_build_cmake -DENABLE_DEBUG=ON\n")
UNITTESTS_PIN = PIN.replace("  oft_build_cmake\n", '  CFLAGS="$CFLAGS -DUNITTESTS"; CXXFLAGS="${CXXFLAGS:-} -DUNITTESTS"\n'
                                                   "  oft_build_cmake\n")


@contextlib.contextmanager
def ported_tree():
    """The fixture tree in the per-project layout, as `oft port-layout` leaves it: a build record's evidence and a
    statement's instance file are under projects/<p>/<h>/proofs/provenance/ there."""
    with tree() as t:
        recipe_built_zlib(t, regenerate=True)     # the deviation record reads its recipe
        assert port.port_worktree(t.root, out=io.StringIO()) == 0
        yield t


def put_build_record(t, pin=DEBUG_PIN, patches=("fuzz.cc",), scanned=None):
    """Give the zlib fixture fuzz target of the ported tree t what deviation_record() says, by default: a release
    recipe that deviation.from_recipe reads (test_deviation.write_release; pin, and a patch of each file of patches,
    the harness by default) in a build record that cites the fixture's recipe and names zlib's archives, and for each
    build a TLS scan that holds no TLS name, of the binary with sha256 scanned[build], or else of the one harness.yaml
    pins."""
    write_release(t, ZLIB_PROVENANCE, pin, patches)

    def cite(r):
        r["recipe"].update(asset=dict(FIXTURE_RECIPE))
        r.update(archive_pins(t.root, "zlib"))
    edit(t, ZLIB_PROVENANCE + "/PROVENANCE.yaml", cite)
    for b, rec in t.yaml(ZLIB_HARNESS)["builds"].items():
        deviation.write_scan(t.path("%s/evidence/deviation/%s.tls.tsv" % (ZLIB_PROVENANCE, b)),
                             deviation.Scan((scanned or {}).get(b, rec["sha256"]), "ab" * 32, NO_TLS))


def instance_rel(name):
    return "%s/evidence/instances/%s" % (ZLIB_PROVENANCE, name)


def put_instance(t, statement, data, name="input.bin", **over):
    """Write data as the instance file `name` of the zlib fixture's statement in the ported tree t, and give the
    statement an instance record of it, reaches-harness, with the fields of over replaced."""
    t.write(instance_rel(name), data, "wb")
    record = dict({"file": name, "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data),
                   "path": "reaches-harness"}, **over)
    edit(t, ZLIB_HARNESS, lambda y: y["statements"][statement].update(instance=record))


class DeviationRecord(unittest.TestCase):
    """deviation, excluded_scenarios, debug_additions and statements.<s>.instance (docs/facts.md): what the builds are,
    the upstream scenarios they do not run, the functions that only the debug configuration (ENABLE_DEBUG with
    UNITTESTS) makes callable from outside their file, and one input on which every premise of a statement holds.
    All four are optional."""

    def test_every_field_valid_is_clean(self):
        with ported_tree() as t:
            put_build_record(t)
            put_instance(t, "plain_halts", b"", name="wrong-argc.bin", path="refused-by-driver")
            y = t.yaml(ZLIB_HARNESS)
            y["deviation"] = deviation_record()
            y["excluded_scenarios"] = [{"name": "chunked-adler", "reason": "The recipe builds no Adler-32 path."},
                                       {"name": "combine_law", "reason": "The law check is compiled out."}]
            y["debug_additions"] = [{"function": "Curl_dbg_check", "source": "lib/curl_debug.c"}]
            t.put_yaml(ZLIB_HARNESS, y)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])

    def assert_refused(self, found, text):
        self.assertTrue(refused(found, text), [str(f) for f in found])

    def test_sanitizer_keys_are_the_builds(self):
        sanitizer = dict(deviation_record()["sanitizer"])
        del sanitizer["asan-ubsan"]
        self.assert_refused(lint_harness_with(deviation=deviation_record(sanitizer=sanitizer)),
                            "deviation.sanitizer names the builds asan, plain, ubsan, but builds names "
                            "asan, asan-ubsan, plain, ubsan")

    def test_library_commit_is_library_commit(self):
        self.assert_refused(lint_harness_with(deviation=deviation_record(library_commit="0" * 40)),
                            "deviation.library_commit is %s, but library.commit is %s" % ("0" * 40, ZLIB_COMMIT))

    def test_a_tls_backend_not_in_the_list(self):
        self.assert_refused(lint_harness_with(deviation=deviation_record(tls_backend="boringssl")),
                            "deviation.tls_backend: 'boringssl' is not one of")

    def test_a_sanitizer_not_in_the_list(self):
        sanitizer = dict(deviation_record()["sanitizer"], asan="memory")
        self.assert_refused(lint_harness_with(deviation=deviation_record(sanitizer=sanitizer)),
                            "deviation.sanitizer.asan: 'memory' is not one of")

    def test_a_sanitizer_key_that_is_no_build_name(self):
        sanitizer = dict(deviation_record()["sanitizer"], msan="none")
        self.assert_refused(lint_harness_with(deviation=deviation_record(sanitizer=sanitizer)),
                            "deviation.sanitizer: bad key 'msan'")

    def test_an_origin_or_architecture_not_in_the_list(self):
        self.assert_refused(lint_harness_with(deviation=deviation_record(harness_origin="forked")),
                            "deviation.harness_origin: 'forked' is not one of")
        self.assert_refused(lint_harness_with(deviation=deviation_record(architecture="x86_64")),
                            "deviation.architecture: 'x86_64' is not one of")

    def test_a_missing_field(self):
        record = deviation_record()
        del record["unittests"]
        self.assert_refused(lint_harness_with(deviation=record), "deviation: missing key 'unittests'")


class DeviationDebugAdditions(unittest.TestCase):
    """debug_additions goes only with a debug configuration: deviation.enable_debug or deviation.unittests true."""
    ADDED = [{"function": "Curl_dbg_check", "source": "lib/curl_debug.c"}]

    def test_with_no_debug_configuration(self):
        for fields in ({"deviation": deviation_record(enable_debug=False)}, {}):
            found = lint_harness_with(debug_additions=self.ADDED, **fields)
            self.assertTrue(refused(found, "debug_additions: only a harness whose deviation.enable_debug or "
                                           "deviation.unittests is true lists them"), [str(f) for f in found])

    def test_with_unittests_alone(self):
        with ported_tree() as t:
            put_build_record(t, UNITTESTS_PIN)
            edit(t, ZLIB_HARNESS, lambda y: y.update(deviation=deviation_record(enable_debug=False, unittests=True),
                                                     debug_additions=self.ADDED))
            self.assertEqual([str(f) for f in t.lint()], [])

    def test_a_bad_function_or_source(self):
        for bad in ("../lib/x.c", "/lib/x.c", "lib/./x.c", ".hidden/x.c", "lib//x.c"):
            found = lint_harness_with(deviation=deviation_record(),
                                      debug_additions=[{"function": "1bad", "source": bad}])
            self.assertTrue(refused(found, "debug_additions[0].function: '1bad' does not match"))
            self.assertTrue(refused(found, "debug_additions[0].source: '%s' does not match" % bad), bad)

    def test_an_empty_list(self):
        found = lint_harness_with(deviation=deviation_record(), debug_additions=[])
        self.assertTrue(refused(found, "debug_additions: at least 1 item(s) required"))


class ExcludedScenarios(unittest.TestCase):
    """excluded_scenarios: each a name, once, and a one-line reason."""

    def test_a_name_twice(self):
        found = lint_harness_with(excluded_scenarios=[{"name": "chunked", "reason": "One reason."},
                                                      {"name": "chunked", "reason": "Another reason."}])
        self.assertTrue(refused(found, "excluded_scenarios[1]: chunked listed twice"), [str(f) for f in found])

    def test_a_bad_name(self):
        for name in ("Chunked", "-chunked", "chunked scenario", "a" * 81):
            found = lint_harness_with(excluded_scenarios=[{"name": name, "reason": "A reason."}])
            self.assertTrue(refused(found, "excluded_scenarios[0].name: "), name)

    def test_a_reason_too_long_or_on_two_lines(self):
        for reason in ("x" * 201, "one\ntwo"):
            found = lint_harness_with(excluded_scenarios=[{"name": "chunked", "reason": reason}])
            self.assertTrue(refused(found, "excluded_scenarios[0].reason: "), reason)

    def test_an_empty_list(self):
        self.assertTrue(refused(lint_harness_with(excluded_scenarios=[]),
                                "excluded_scenarios: at least 1 item(s) required"))


class StatementInstance(unittest.TestCase):
    """statements.<s>.instance: the input file on which every premise of the statement holds, by name, SHA-256, size
    and path, on a harness with a distribution or without one (shapes.instance_input then names the input itself)."""

    def instance(self, **over):
        return dict({"file": "wrong-argc.bin", "sha256": EMPTY_SHA256, "bytes": 0, "path": "refused-by-driver"},
                    **over)

    def assert_refused(self, instance, text):
        found = lint_harness_with(statements={"plain_halts": {"instance": instance}})
        self.assertTrue(refused(found, text), [str(f) for f in found])

    def test_on_a_harness_with_no_distribution(self):
        rel = "projects/json/fuzzer-parse_bjdata/harness.yaml"
        with ported_tree() as t:
            self.assertNotIn("distribution", t.yaml(rel))
            t.write(layout.provenance_dir("json", "fuzzer-parse_bjdata", layout.NEW)
                    + "/evidence/instances/wrong-argc.bin", b"", "wb")
            edit(t, rel, lambda y: y["statements"]["plain_halts"].update(instance=self.instance()))
            self.assertEqual([str(f) for f in t.lint()], [])

    def test_on_each_kind_of_statement(self):
        for name in ("plain_halts", "asan_agrees", "asan_disagrees_at_most", "asan_agreement_decidable"):
            with ported_tree() as t:
                put_instance(t, name, b"\0" * 6)
                self.assertEqual([str(f) for f in t.lint()], [], name)

    def test_64_mib_or_more(self):
        self.assert_refused(self.instance(bytes=67108864), "statements.plain_halts.instance.bytes: 67108864 is above "
                                                           "67108863")
        with ported_tree() as t:
            put_instance(t, "plain_halts", bytes(67108863), path="refused-by-driver")
            self.assertEqual([str(f) for f in t.lint()], [])

    def test_a_negative_size(self):
        self.assert_refused(self.instance(bytes=-1), "statements.plain_halts.instance.bytes: -1 is below 0")

    def test_a_path_not_in_the_list(self):
        self.assert_refused(self.instance(path="crashes"), "statements.plain_halts.instance.path: 'crashes' is not "
                                                           "one of")

    def test_a_bad_file_name_or_sha256(self):
        self.assert_refused(self.instance(file="../x.bin"), "statements.plain_halts.instance.file: '../x.bin' does "
                                                            "not match")
        self.assert_refused(self.instance(sha256="E3B0"), "statements.plain_halts.instance.sha256: 'E3B0' is not a "
                                                          "valid sha256")

    def test_a_missing_field(self):
        record = self.instance()
        del record["path"]
        self.assert_refused(record, "statements.plain_halts.instance: missing key 'path'")


class DeviationCheck(unittest.TestCase):
    """check_deviation: a fuzz target of a project in shapes.REQUIRED carries deviation, and every deviation says what
    its build record and the TLS scan of each build say (C1's lint-level cases and negative controls)."""

    def lint_with(self, t, record):
        edit(t, ZLIB_HARNESS, lambda y: y.update(deviation=record))
        return t.lint()

    def assert_refused(self, found, text):
        self.assertTrue(any(f.rule == "schema" and f.where == ZLIB_HARNESS and text in f.msg for f in found),
                        [str(f) for f in found])

    def test_another_project_with_no_deviation_passes(self):
        with mock.patch.object(shapes, "REQUIRED", ("curl",)), tree() as t:
            self.assertEqual([str(f) for f in t.lint()], [])

    def test_a_required_project_with_no_deviation_is_refused(self):
        with mock.patch.object(shapes, "REQUIRED", ("zlib",)), tree() as t:
            found = t.lint()
        self.assert_refused(found, "deviation: required for project zlib")
        self.assertFalse([f for f in found if "required for project" in f.msg and f.where.startswith("projects/json/")])

    def test_a_record_with_no_build_record_is_refused(self):
        self.assert_refused(lint_harness_with(deviation=deviation_record()),
                            "deviation: the build record cannot be read: %s/PROVENANCE.yaml: cannot be read"
                            % ZLIB_PROVENANCE)

    def test_a_build_record_it_cannot_read_is_refused_naming_the_file_and_line(self):
        with ported_tree() as t:
            put_build_record(t, DEBUG_PIN.replace('LIB_CFLAGS=""', 'DEPENDS="openssl"'))
            self.assert_refused(self.lint_with(t, deviation_record()),
                                "deviation: the build record cannot be read: %s/recipe/targets/zlib-checksum_fuzzer/"
                                "pin:11: sets DEPENDS" % ZLIB_PROVENANCE)

    def test_enable_debug_on_with_a_record_of_false_is_refused(self):
        with ported_tree() as t:
            put_build_record(t)
            found = self.lint_with(t, deviation_record(enable_debug=False))
        self.assert_refused(found, "deviation.enable_debug is false, but %s/recipe/targets/zlib-checksum_fuzzer/pin:7 "
                                   "gives true" % ZLIB_PROVENANCE)

    def test_enable_debug_on_as_two_words_with_a_record_of_false_is_refused(self):
        # cmake takes `-D ENABLE_DEBUG=ON` as well as `-DENABLE_DEBUG=ON`, and oft_build_cmake passes its words to
        # cmake as they are ("$@", recipes.sh): the two words make a debug build, so a record of false is refused,
        # either as a field that differs or as a build record lint cannot read
        with ported_tree() as t:
            put_build_record(t, PIN.replace("  oft_build_cmake\n", "  oft_build_cmake -D ENABLE_DEBUG=ON\n"))
            found = self.lint_with(t, deviation_record(enable_debug=False))
        self.assertTrue(any(f.rule == "schema" and f.where == ZLIB_HARNESS and (
            f.msg.startswith("deviation.enable_debug is false, but ")
            or f.msg.startswith("deviation: the build record cannot be read: ") and "ENABLE_DEBUG" in f.msg)
            for f in found), [str(f) for f in found])

    def test_a_scan_of_another_binary_is_refused(self):
        with ported_tree() as t:
            put_build_record(t, scanned={"asan": "f" * 64})
            pin = t.yaml(ZLIB_HARNESS)["builds"]["asan"]["sha256"]
            found = self.lint_with(t, deviation_record())
        self.assert_refused(found, "deviation.tls_backend: the scan of builds.asan is of the binary with sha256 %s, but "
                                   "builds.asan.sha256 is %s" % ("f" * 64, pin))

    def test_a_missing_scan_is_refused(self):
        with ported_tree() as t:
            put_build_record(t)
            os.remove(t.path(ZLIB_PROVENANCE + "/evidence/deviation/ubsan.tls.tsv"))
            self.assert_refused(self.lint_with(t, deviation_record()),
                                "deviation.tls_backend: builds.ubsan has no scan (evidence/deviation/ubsan.tls.tsv)")


class InstanceFile(unittest.TestCase):
    """check_instances: every statement of a project in shapes.REQUIRED carries an instance, and each instance
    names a regular file in evidence/instances/ of fewer than 64 MiB with the record's size and SHA-256, on which the
    driver calls the harness when the record says reaches-harness (theories/Driver.v)."""
    SIX = b"\0" * 6

    def lint_with(self, data, **over):
        with ported_tree() as t:
            put_instance(t, "plain_halts", data, **over)
            return t.lint()

    def assert_refused(self, found, text):
        self.assertTrue(any(f.rule == "schema" and f.where == ZLIB_HARNESS and text in f.msg for f in found),
                        [str(f) for f in found])

    def test_a_required_project_with_no_instance_is_refused(self):
        with mock.patch.object(shapes, "REQUIRED", ("zlib",)), ported_tree() as t:
            put_build_record(t)
            put_instance(t, "plain_halts", self.SIX)
            edit(t, ZLIB_HARNESS, lambda y: y.update(deviation=deviation_record()))
            found = t.lint()
        self.assert_refused(found, "statements.asan_halts.instance: required for project zlib")
        self.assertFalse([str(f) for f in found if f.where == ZLIB_HARNESS and ("statements.plain_halts." in f.msg
                                                                                or f.msg.startswith("deviation"))])

    def test_a_wrong_sha256(self):
        self.assert_refused(self.lint_with(self.SIX, sha256="0" * 64),
                            "statements.plain_halts.instance.sha256: is %s, but %s has sha256 %s"
                            % ("0" * 64, instance_rel("input.bin"), hashlib.sha256(self.SIX).hexdigest()))

    def test_a_wrong_size(self):
        self.assert_refused(self.lint_with(self.SIX, bytes=7),
                            "statements.plain_halts.instance.bytes: is 7, but %s has 6 bytes" % instance_rel("input.bin"))

    def test_a_file_of_64_mib(self):
        # the schema refuses a record of 67108864 bytes (StatementInstance); a file of that size under a record of
        # fewer is refused here
        found = self.lint_with(bytes(67108864), bytes=67108863, path="refused-by-driver")
        self.assert_refused(found, "statements.plain_halts.instance.bytes: %s has 67108864 bytes, but the driver "
                                   "refuses a file of 67108864 bytes or more" % instance_rel("input.bin"))
        self.assertFalse([str(f) for f in found if "cap" in f.msg])   # facts.CAPS: 64 MiB, so the instance rule decides

    def test_reaches_harness_on_five_bytes(self):
        self.assert_refused(self.lint_with(b"\0" * 5),
                            "statements.plain_halts.instance.path: reaches-harness, but %s has 5 bytes, fewer than the "
                            "driver's 6-byte header" % instance_rel("input.bin"))
        self.assertEqual([str(f) for f in self.lint_with(b"\0" * 5, path="refused-by-driver")], [])

    def test_reaches_harness_needs_the_config_bytes_its_header_asks_for(self):
        self.assert_refused(self.lint_with(b"\x04\x00" + bytes(7)),
                            "statements.plain_halts.instance.path: reaches-harness, but %s has 9 bytes, and its config "
                            "word asks for 4 config bytes after it, so 10 bytes" % instance_rel("input.bin"))
        # bit 15 of the config word is counting mode, not part of the length
        self.assertEqual([str(f) for f in self.lint_with(b"\x04\x80" + bytes(8))], [])

    def test_a_missing_file_or_a_symbolic_link(self):
        with ported_tree() as t:
            put_instance(t, "plain_halts", self.SIX)
            os.remove(t.path(instance_rel("input.bin")))
            self.assert_refused(t.lint(), "statements.plain_halts.instance.file: %s is not in the tree"
                                % instance_rel("input.bin"))
            t.write(instance_rel("other.bin"), self.SIX, "wb")
            os.symlink("other.bin", t.path(instance_rel("input.bin")))
            self.assert_refused(t.lint(), "statements.plain_halts.instance.file: %s is a symbolic link, not a regular "
                                          "file" % instance_rel("input.bin"))

    def test_nul_bytes_under_instances_pass_the_binary_rule(self):
        with ported_tree() as t:
            put_instance(t, "plain_halts", self.SIX)
            self.assertEqual([str(f) for f in t.lint()], [])
            t.write(ZLIB_PROVENANCE + "/evidence/other.bin", self.SIX, "wb")   # elsewhere in evidence/, refused
            self.assertEqual([(f.where, f.msg) for f in t.lint()],
                             [(ZLIB_PROVENANCE + "/evidence/other.bin", lint.NUL_BYTE)])


class CopyleftSources(unittest.TestCase):
    """A binary bound by a GPL-family licence takes the release-wide toolchain source, and the source of every
    library it links from the build image (release.yaml sources and image_libraries)."""
    H = "projects/zlib/checksum_fuzzer/harness.yaml"

    def test_an_or_choice_does_not_bind(self):
        cases = {"GPL-2.0-only": True, "LGPL-2.1-or-later AND MIT": True, "BSD-3-Clause OR GPL-2.0-only": False,
                 "(BSD-3-Clause OR GPL-2.0-only) AND MIT": False, "GPL-2.0-only WITH Linux-syscall-note": True,
                 "(GPL-2.0-or-later OR LGPL-3.0-or-later) AND BSD-3-Clause": True, "Zlib": False, "NOASSERTION": False}
        for expr, binds in cases.items():
            self.assertEqual(facts.gpl_binds(expr), binds, expr)

    def _link(self, t, copyleft, in_sysroot_src=True, listed=True):
        y = t.yaml(self.H)
        for b in y["builds"].values():
            b["uninstrumented"] = [{"name": "libgmp.a", "kind": "image-library"}]
        t.put_yaml(self.H, y)
        r = t.yaml("release.yaml")
        r["sources"] = {"release": "sources-v1",
                        "toolchain": {"file": "toolchain-src.tar.zst", "bytes": 1, "sha256": "0" * 64},
                        "sysroot": {"file": "sysroot-src.tar.zst", "bytes": 1, "sha256": "0" * 64}}
        if listed:
            r["image_libraries"] = {"libgmp.a": {"library": "GMP", "licence": "LGPL-3.0-or-later OR GPL-2.0-or-later",
                                                 "copyleft": copyleft, "in_sysroot_src": in_sysroot_src}}
        t.put_yaml("release.yaml", r)

    def test_a_copyleft_library_from_the_image_names_both_archives(self):
        with tree() as t:
            self._link(t, copyleft=True)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            page = t.read("projects/zlib/README.md")
            self.assertIn("The binaries of `checksum_fuzzer` are under a GPL-family licence", page)
            self.assertIn("`toolchain-src.tar.zst`", page)
            self.assertIn("`sysroot-src.tar.zst`", page)
            self.assertIn("/releases/tag/sources-v1", page)

    def test_a_permissive_library_from_the_image_names_neither(self):
        with tree() as t:
            self._link(t, copyleft=False)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertNotIn("toolchain-src.tar.zst", t.read("projects/zlib/README.md"))

    def test_a_copyleft_binary_waits_for_its_libraries_source(self):
        with tree() as t:
            self._link(t, copyleft=True, in_sysroot_src=False)
            self.assertTrue(any("whose source sources.sysroot does not hold" in f.msg for f in t.lint()))

    def test_every_library_from_the_image_is_listed(self):
        with tree() as t:
            self._link(t, copyleft=True, listed=False)
            self.assertTrue(any("image_libraries does not list" in f.msg for f in t.lint()))


class SharedFiles(unittest.TestCase):
    """paths: the shared generated files (paths.SHARED).  A deletion passes in either repository.  In the internal
    repository (its tree has lint.PUBLISH_DIR), no pull request carries one, a release included: its main holds none,
    and each release renders them.  In the public repository, a release pull request carries each one byte for byte
    as `oft generate` renders it from its own tree, and no other pull request carries one: the public line has no
    render after the merge, so its release commit is that render.  The fixture tree has no lint.PUBLISH_DIR, so it
    is the public repository's, unless a test adds it.  A project page is asked for only in a release."""
    SHARED = ("index/statements.tsv", "README.md", "projects/zlib/README.md", "analyses/known-issues.md")

    @staticmethod
    def at(found, rels):
        return [str(f) for f in found if f.where in rels]

    def test_a_pull_request_that_changes_a_shared_file_is_refused(self):
        for kind, msg in (("contributor", lint.SHARED_FILE), ("maintainer", lint.SHARED_FILE),
                          ("release", lint.SHARED_DIFFERS)):
            for rel in ("index/statements.tsv", "README.md", "projects/zlib/README.md"):
                with tree() as t:
                    t.write(rel, t.read(rel) + "x\n")
                    found = [str(f) for f in t.lint(changed=[rel], pr_kind=kind)]
                    self.assertIn("paths %s: %s" % (rel, msg), found)

    def test_a_release_that_carries_its_render_passes(self):
        """The render is of the release's own tree: after a facts change, the project page of the fixture is no
        longer the render and is refused, and the page `oft generate` writes then passes, with every other shared
        file the tree holds."""
        rel = "projects/zlib/README.md"
        with tree() as t:
            t.write("projects/zlib/project.yaml", t.read("projects/zlib/project.yaml").replace(
                "description: A general-purpose lossless compression library",
                "description: A lossless compression library"))
            self.assertEqual(self.at(t.lint(changed=[rel], pr_kind="release"), [rel]),
                             ["paths %s: %s" % (rel, lint.SHARED_DIFFERS)])
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertIn("A lossless compression library", t.read(rel))
            shared = [r for r in t.files() if paths.is_shared(r)]
            self.assertTrue(set(self.SHARED) <= set(shared), shared)
            self.assertEqual(self.at(t.lint(changed=shared, pr_kind="release"), shared), [])

    def test_a_release_whose_shared_file_is_one_byte_off_its_render_is_refused(self):
        for rel in self.SHARED:
            with tree() as t:
                with open(t.path(rel), "rb") as f:
                    data = bytearray(f.read())
                at = next(i for i, c in enumerate(data) if chr(c).isalpha())
                data[at] ^= 0x20   # the letter's other case: one byte differs, and the file keeps its length
                with open(t.path(rel), "wb") as f:
                    f.write(data)
                found = self.at(t.lint(changed=[rel], pr_kind="release"), [rel])
                self.assertEqual(found, ["paths %s: %s" % (rel, lint.SHARED_DIFFERS)])

    def test_any_other_pull_request_that_carries_the_render_is_refused(self):
        # the fixture is rendered: each of these files is its render, byte for byte, which a release may carry
        with tree() as t:
            self.assertEqual(self.at(t.lint(changed=list(self.SHARED), pr_kind="release"), self.SHARED), [])
            for kind in ("contributor", "maintainer"):
                found = self.at(t.lint(changed=list(self.SHARED), pr_kind=kind), self.SHARED)
                self.assertEqual(sorted(found), sorted("paths %s: %s" % (rel, lint.SHARED_FILE) for rel in self.SHARED),
                                 kind)

    def test_in_the_internal_tree_no_pull_request_carries_one_a_release_with_the_render_included(self):
        """A tree that has lint.PUBLISH_DIR is the internal repository's, whose main holds no shared generated file,
        so a release there that carries the exact render is refused, as every other kind is.  The control: the same
        release-kind change passes in the public repository's tree (no lint.PUBLISH_DIR)."""
        with tree() as t:
            self.assertEqual(self.at(t.lint(changed=list(self.SHARED), pr_kind="release"), self.SHARED), [])
            os.makedirs(t.path(lint.PUBLISH_DIR))
            for kind in ("release", "maintainer", "contributor"):
                found = self.at(t.lint(changed=list(self.SHARED), pr_kind=kind), self.SHARED)
                self.assertEqual(sorted(found),
                                 sorted("paths %s: %s" % (rel, lint.SHARED_INTERNAL) for rel in self.SHARED), kind)

    def test_a_release_whose_facts_do_not_render_carries_no_shared_file(self):
        # oft generate renders nothing from a tree whose facts have an error, so no shared file is the render
        rel = "README.md"
        with tree() as t:
            t.write("projects/zlib/checksum_fuzzer/harness.yaml", "statements: {a: 1}\nstatements: {}\n", "a")
            found = self.at(t.lint(changed=[rel], pr_kind="release"), [rel])
            self.assertEqual(len(found), 1, found)
            self.assertRegex(found[0], r"^paths README\.md: a shared generated file, and \./oft generate renders "
                                       r"nothing from this tree \(the facts have \d+ error\(s\)\)")

    def test_one_that_deletes_a_shared_file_passes(self):
        # in either repository: the internal repository's tree has lint.PUBLISH_DIR
        for rel in ("index/statements.tsv", "projects/zlib/README.md"):
            for internal in (False, True):
                with tree() as t:
                    if internal:
                        os.makedirs(t.path(lint.PUBLISH_DIR))
                    os.remove(t.path(rel))
                    found = [f for f in t.lint(changed=[rel], pr_kind="maintainer")
                             if f.where in (rel, "projects/zlib")]
                    self.assertEqual([str(f) for f in found], [], (rel, internal))

    def test_a_project_page_is_required_only_in_a_release(self):
        with tree() as t:
            os.remove(t.path("projects/zlib/README.md"))
            want = "paths projects/zlib: no README.md (run ./oft generate)"
            self.assertNotIn(want, [str(f) for f in t.lint()])
            self.assertIn(want, [str(f) for f in t.lint(release=True)])

    def test_a_target_page_and_its_dune_files_still_pass(self):
        with tree() as t:
            changed = ["projects/zlib/checksum_fuzzer/README.md", "proofs/zlib/checksum_fuzzer/plain_halts/dune"]
            found = [f for f in t.lint(changed=changed, pr_kind="contributor") if f.rule == "paths"]
            self.assertEqual([str(f) for f in found], [])


class PlanPathsStep(unittest.TestCase):
    """pr.yml's plan step that holds P2 of Dispatch issue OSSV-1029's plan (tools/oft/README.md, "The order of the
    jobs"): lint's rule `paths` for the run's KIND, right after the plan step and by the tools it names for lint (its
    output tools: base, or head for the change the base's migration pin names): lint.check_changes' clauses on each
    changed path (its kind, theories/ and toolchain/, the shared files), so that a change they refuse fails plan, and no
    job after plan runs its code.  Its bash runs here as the runner runs it, after a plan step that answered base, with
    this checkout's tools as base/tools and the fixture tree as head/, in the public repository's tree and in the
    internal one's (lint.PUBLISH_DIR), for each kind, over a path of each of those clauses: it refuses exactly the paths
    check_changes refuses there, with check_changes' messages; after one that answered head, with this checkout's tools
    as head/tools.  check_changes' clauses on a deleted finding and its unpatched pins, and _fixed_evidence, stay lint's
    alone, and so does whether a release's shared file is its render: plan's checkout leaves out the proof libraries,
    without which nothing renders."""
    STEP = "each changed path is one this kind of change may touch (lint's paths rule, by the plan's tools)"
    # a fact, a contributor's path, docs/, theories/ and toolchain/, a shared generated file the change keeps and one it
    # deletes (DELETED), a generated file that is not shared, and the tools
    CHANGED = ("projects/zlib/project.yaml", "proofs/zlib/checksum_fuzzer/plain_halts/Proof.v", "docs/checking.md",
               "theories/Core.v", "toolchain/checker.Dockerfile", "README.md", "index/statements.tsv",
               "projects/zlib/checksum_fuzzer/README.md", "tools/oft/lint.py")
    DELETED = "index/statements.tsv"
    MESSAGES = {"an exported fact: only a release pull request changes it",
                "outside the proofs and counterexamples folders, docs/ and generated files",
                "changes every statement: only a release pull request changes it", lint.SHARED_FILE, lint.SHARED_INTERNAL}

    def step(self, root, changed, kind, tools="base", base_tools=os.path.join(REPO, "tools")):
        """(exit status, its lines `paths <path>: <message>`, its output) of the step over the tree at root as head/,
        for a change of kind whose changed.txt lists changed, after a plan step that answered tools (the step's env as
        GitHub gives it), with base_tools as base/tools."""
        [step] = [s for s in pr_yml_jobs(self)["plan"]["steps"] if s.get("name") == self.STEP]
        planned = helpers.gh_text(helpers.gh_value(step["env"]["TOOLS"],
                                                   {"steps": {"plan": {"outputs": {"tools": tools}}}}))
        with tempfile.TemporaryDirectory() as d:
            os.symlink(root, os.path.join(d, "head"))
            os.makedirs(os.path.join(d, "base"))
            os.symlink(base_tools, os.path.join(d, "base", "tools"))
            with open(os.path.join(d, "changed.txt"), "w") as f:
                f.write("".join(p + "\n" for p in changed))
            os.mkdir(os.path.join(d, "bin"))
            with open(os.path.join(d, "bin", "python"), "w") as f:
                f.write('#!/bin/sh\nexec %s "$@"\n' % shlex.quote(sys.executable))
            os.chmod(os.path.join(d, "bin", "python"), 0o755)
            env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
            env.update(PATH=os.path.join(d, "bin") + os.pathsep + os.environ["PATH"], RUNNER_TEMP=d,
                       GITHUB_WORKSPACE=d, KIND=kind, PYTHONDONTWRITEBYTECODE="1", TOOLS=planned)
            done = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", step["run"]], cwd=d,
                                  env=env, capture_output=True, text=True)
        return done.returncode, [l for l in done.stdout.splitlines() if l.startswith("paths ")], done.stdout + done.stderr

    def test_it_runs_right_after_the_plan_step_with_its_tools_on_every_run_but_a_draft_s(self):
        """The plan step's output tools names the tools lint judges with, which the step takes.  A draft runs only the
        jobs that run on drafts, which never waited for lint, so the step leaves it alone."""
        jobs = pr_yml_jobs(self)
        steps = jobs["plan"]["steps"]
        names = [s.get("name") for s in steps]
        at = names.index(self.STEP)
        self.assertEqual((names[at - 1], steps[at - 1].get("id")), ("plan", "plan"))
        self.assertEqual(steps[at].get("if"), "steps.hold.outputs.hold != 'draft'")
        self.assertEqual(steps[at].get("env"), {"TOOLS": "${{ steps.plan.outputs.tools }}"})
        self.assertEqual(jobs["plan"]["outputs"]["tools"], "${{ steps.plan.outputs.tools }}")

    def test_it_refuses_exactly_the_paths_lint_refuses_with_lint_s_messages(self):
        said = set()
        for internal in (False, True):
            for kind in ("release", "maintainer", "contributor"):
                with self.subTest(internal=internal, kind=kind), tree() as t:
                    if internal:
                        os.makedirs(t.path(lint.PUBLISH_DIR))
                    os.remove(t.path(self.DELETED))
                    want = sorted(str(f) for f in lint.check_changes(facts.load(t.root), list(self.CHANGED), kind)
                                  if f.rule == "paths")
                    rc, got, out = self.step(t.root, self.CHANGED, kind)
                    self.assertEqual(sorted(got), want, out)
                    self.assertEqual(rc, 1 if want else 0, out)
                    self.assertEqual(bool(want), internal or kind != "release", out)
                    said |= {line.split(": ", 1)[1] for line in got}
        # each clause refused a path in some case, so that no case passes for want of one
        self.assertEqual(said, self.MESSAGES)

    def test_whether_a_release_s_shared_file_is_its_render_stays_lint_s(self):
        with tree() as t:
            t.write("README.md", t.read("README.md") + "x\n")
            self.assertEqual([str(f) for f in lint.check_changes(facts.load(t.root), ["README.md"], "release")],
                             ["paths README.md: %s" % lint.SHARED_DIFFERS])
            rc, got, out = self.step(t.root, ["README.md"], "release")
            self.assertEqual((rc, got), (0, []), out)

    def test_after_a_plan_step_that_answered_head_it_runs_the_head_s_tools(self):
        """The change the base's migration pin names, whose paths lint judges with its own tools: base/tools is a
        stand-in that fails any run of it, and head/tools this checkout's tools, whose refusals the step gives."""
        with tree() as t, tempfile.TemporaryDirectory() as stand_in:
            os.symlink(os.path.join(REPO, "tools"), t.path("tools"))
            os.mkdir(os.path.join(stand_in, "oft"))
            with open(os.path.join(stand_in, "oft", "__init__.py"), "w") as f:
                f.write("raise SystemExit(\"the base's tools ran\")\n")
            want = sorted(str(f) for f in lint.check_changes(facts.load(t.root), list(self.CHANGED), "contributor")
                          if f.rule == "paths")
            rc, got, out = self.step(t.root, self.CHANGED, "contributor", "head", stand_in)
            self.assertTrue(want)
            self.assertEqual((rc, sorted(got)), (1, want), out)
            self.assertNotIn("the base's tools ran", out)



class LintOnlyHand(unittest.TestCase):
    """paths: the moved skills' files, dev/licence/, the files of the public repository's three checks and a project's
    NOTICE are hand-written to lint alone (lint.LINT_ONLY_HAND), each entry of lint.LINT_ONLY_INTERNAL is internal to
    lint alone, and paths.TABLE, part of the checker, names none of them."""

    MOVED = {".claude/skills/porting-released-proofs/": (
                 "SKILL.md", "references/asan-kit.md", "references/porting-pitfalls.md",
                 "references/search-tools.md", "references/two-image-targets.md"),
             ".claude/skills/clean-room-restatement/": (
                 "SKILL.md", "references/leak-routes.md", "references/sizing-a-programme.md",
                 "references/writer-reviewer-checklists.md")}

    def test_each_moved_file_is_hand_to_lint_and_unknown_to_the_checker(self):
        for base, files in self.MOVED.items():
            for rel in files:
                self.assertEqual([c for c, _, _ in lint.classify_path(base + rel)], ["hand"], base + rel)
                self.assertEqual(paths.classify(base + rel), [], base + rel)

    def test_nothing_else_beside_them_is_admitted(self):
        for base in self.MOVED:
            for rel in ("references/notes.txt", "references/deeper/x.md", "scripts/x.sh"):
                self.assertEqual(lint.classify_path(base + rel), [], base + rel)

    def test_a_table_path_keeps_its_own_class(self):
        self.assertEqual(lint.classify_path(".claude/skills/adding-a-proof/SKILL.md"),
                         paths.classify(".claude/skills/adding-a-proof/SKILL.md"))

    def test_the_checker_image_s_pyyaml_pin_is_hand_to_lint_and_unknown_to_the_checker(self):
        """toolchain/requirements.txt, the PyYAML pin toolchain/checker.Dockerfile installs (OSSV-276): hand-written to
        lint alone, until the release that moves tools/oft/ gives it a paths.TABLE row."""
        self.assertEqual([c for c, _, _ in lint.classify_path("toolchain/requirements.txt")], ["hand"])
        self.assertEqual(paths.classify("toolchain/requirements.txt"), [])
        self.assertEqual(lint.classify_path("toolchain/other.txt"), paths.classify("toolchain/other.txt"))

    def test_the_checker_image_s_rocq_patches_are_hand_to_lint_and_unknown_to_the_checker(self):
        """toolchain/rocq-patches/*.patch, the kernel patches toolchain/checker.Dockerfile builds Rocq 9.2.0 with
        (OSSV-644): hand-written to lint alone, so that adding them moves no unit's key; a release carries them, since
        the released Dockerfile builds from them, so they are not internal.  Only a .patch file directly in that
        directory is admitted."""
        rel = "toolchain/rocq-patches/0001-vm-mutual-fixpoint-closure-rocq-22651.patch"
        self.assertEqual([c for c, _, _ in lint.classify_path(rel)], ["hand"])
        self.assertEqual(paths.classify(rel), [])
        self.assertFalse(lint.is_internal(rel))
        for other in ("toolchain/rocq-patches/README.md", "toolchain/rocq-patches/sub/x.patch", "toolchain/x.patch"):
            self.assertEqual(lint.classify_path(other), [], other)

    def test_the_witness_generator_s_directory_is_hand_written_tooling(self):
        """tools/budgetwit/, the budget-premise witness generator: its paths.TABLE row classifies every file of it,
        at any depth and of any extension, as hand-written tooling, beside tools/oft/'s row.  Without the row each
        of its files is `matches no path pattern`, and the pull request that adds the directory cannot pass a lint
        by a base that lacks the row, which is why the row lands before the files."""
        for rel in ("tools/budgetwit/gen_v.py", "tools/budgetwit/budgetwit", "tools/budgetwit/carriers/YK15.v.in",
                    "tools/budgetwit/lean/control/libreac/manifest.json"):
            self.assertEqual([c for c, _, _ in lint.classify_path(rel)], ["hand"], rel)
            self.assertFalse(lint.is_internal(rel), rel)
        self.assertEqual(lint.classify_path("tools/other/x.py"), [])

    def test_every_enrollment_script_is_internal_to_lint_and_unknown_to_the_checker(self):
        """dev/enroll/, the enrollment scripts' place outside tools/ (lint.LINT_ONLY_INTERNAL): every file of it in
        this tree, and ones a change could add, are internal, as tools/enroll/'s row of paths.TABLE makes them."""
        root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
        found = [os.path.relpath(os.path.join(d, f), root).replace(os.sep, "/")
                 for d, _, fs in os.walk(os.path.join(root, "dev", "enroll")) for f in fs]
        for rel in found + ["dev/enroll/build", "dev/enroll/ci/new_step.py", "dev/enroll/tests/fixtures/deeper/x.yaml"]:
            self.assertEqual([c for c, _, _ in lint.classify_path(rel)], ["internal"], rel)
            self.assertTrue(lint.is_internal(rel), rel)
            self.assertEqual(paths.classify(rel), [], rel)
            self.assertFalse(paths.is_internal(rel), rel)
        self.assertEqual([c for c, _, _ in lint.classify_path("tools/enroll/build")], ["internal"])
        self.assertEqual(lint.classify_path("dev/other/x.py"), [])
        self.assertFalse(lint.is_internal("dev/other/x.py"))

    def test_an_enrollment_script_s_links_are_code_as_under_tools(self):
        """links: an enrollment script's links are code, not content, under dev/enroll/ as under tools/enroll/
        (lint.link_strict): a script names the hosts it fetches from, and none of them is a reader's link."""
        self.assertEqual(lint.link_strict("dev/enroll/assets.py"), lint.link_strict("tools/enroll/assets.py"))
        self.assertFalse(lint.link_strict("dev/enroll/ci/gate.py"))
        self.assertTrue(lint.link_strict("dev/other/x.md"))
        with tree() as t:
            t.write("dev/enroll/assets.py", 'PROXY = "https://proxy.golang.org"\n')
            found = [str(f) for f in t.lint() if f.rule == "links" and f.where.startswith("dev/enroll/")]
            self.assertEqual(found, [])

    def test_the_rekey_window_file_is_internal_to_lint_and_unknown_to_the_checker(self):
        """.github/rekey-window, the file on main that opens a re-key window (OSSV-413), is internal to lint
        alone (lint.LINT_ONLY_INTERNAL), since a paths.TABLE row would move keys.checker; the cut removes it
        (release_tree.INTERNAL), and lint finds nothing in a tree that holds it."""
        from oft import release_tree
        rel = ".github/rekey-window"
        self.assertEqual([c for c, _, _ in lint.classify_path(rel)], ["internal"])
        self.assertTrue(lint.is_internal(rel))
        self.assertEqual(paths.classify(rel), [])
        self.assertIn(rel, release_tree.INTERNAL)
        with tree() as t:
            t.write(rel, "open\n")
            self.assertEqual([str(f) for f in t.lint() if f.where == rel], [])

    def test_a_maintainer_s_change_may_add_the_build_service_release_test(self):
        """paths: .github/workflows/rocq-release.yml, the build service's release test (OSSV-299), is internal
        (lint.LINT_ONLY_INTERNAL), so a maintainer's change that adds it has no paths finding on it.  A contributor's
        has one, as for every path outside the proofs and counterexamples folders, docs/ and generated files
        (check_changes)."""
        with tree() as t:
            t.write(".github/workflows/rocq-release.yml", "name: rocq-release\n")
            changed = [".github/workflows/rocq-release.yml"]
            found = [str(f) for f in t.lint(changed=changed, pr_kind="maintainer")
                     if f.rule == "paths" and f.where in changed]
            self.assertEqual(found, [])
            found = sorted(f.where for f in t.lint(changed=changed, pr_kind="contributor")
                           if f.rule == "paths" and f.where in changed)
            self.assertEqual(found, sorted(changed))

    def test_the_repository_page_readme_is_internal_to_lint_and_unknown_to_the_checker(self):
        """.github/README.md, the page GitHub shows on this repository's front page in place of the root README.md,
        which OSSV-668 stops committing, is internal to lint alone (lint.LINT_ONLY_INTERNAL), since a paths.TABLE row
        would move keys.checker; the cut removes it (release_tree.INTERNAL), so a release's front page is its own
        rendered README.md, and lint finds nothing in a tree that holds it.  It is named by its exact path: no neighbour
        gets a class, and the root README.md keeps its gen row."""
        from oft import release_tree
        rel = ".github/README.md"
        self.assertEqual([c for c, _, _ in lint.classify_path(rel)], ["internal"])
        self.assertTrue(lint.is_internal(rel))
        self.assertEqual(paths.classify(rel), [])
        self.assertIn(rel, release_tree.INTERNAL)
        with tree() as t:
            t.write(rel, "# OSS Verify proofs\n")
            self.assertEqual([str(f) for f in t.lint() if f.where.split(":")[0] == rel], [])
        for other in (".github/README", ".github/x/README.md", ".github/README.md.bak"):
            self.assertEqual(lint.classify_path(other), [], other)
            self.assertFalse(lint.is_internal(other), other)
        self.assertEqual([(c, p) for c, p, _ in lint.classify_path("README.md")], [("gen", "README.md")])

    def test_the_licence_generator_s_directory_is_hand_to_lint_and_unknown_to_the_checker(self):
        """dev/licence/, the place of the shared licence-record generator (OSSV-400): every file of it, at any depth, is
        hand-written to lint alone (lint.LINT_ONLY_HAND), since a paths.TABLE row would move keys.checker; a release
        carries it, so it is not internal; and nothing beside it is admitted."""
        for rel in ("dev/licence/made_from.py", "dev/licence/test_made_from.py", "dev/licence/sub/x.py"):
            self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("hand", "dev/licence/**")], rel)
            self.assertEqual(paths.classify(rel), [], rel)
            self.assertFalse(lint.is_internal(rel), rel)
        self.assertEqual(lint.classify_path("dev/licences/x.py"), [])
        self.assertEqual(lint.classify_path("dev/other/x.py"), [])

    def test_a_tree_with_a_licence_generator_file_has_no_paths_finding_there(self):
        """paths: a file under dev/licence/ matches a pattern, so a tree that holds one has no paths finding there."""
        with tree() as t:
            t.write("dev/licence/x.py", "X = 1\n")
            found = [str(f) for f in t.lint() if f.rule == "paths" and f.where.startswith("dev/licence/")]
            self.assertEqual(found, [])

    def test_the_held_refscan_workflow_is_internal_to_lint_and_no_other_new_workflow_is(self):
        """.github/workflows/held-refscan.yml, the daily scan of the public refs for held fuzz targets (Dispatch issue
        OSSV-377), is internal to lint alone (lint.LINT_ONLY_INTERNAL), as .github/rekey-window is.  lint accepts it
        and reads it for secrets alone, and the cut removes it (release_tree.INTERNAL).  The entry names that one file:
        a workflow that no row names, beside it or with a near name, is still refused, and lint reads all its text."""
        from oft import release_tree
        rel = ".github/workflows/held-refscan.yml"
        self.assertEqual([c for c, _, _ in lint.classify_path(rel)], ["internal"])
        self.assertTrue(lint.is_internal(rel))
        self.assertEqual(paths.classify(rel), [])
        self.assertIn(rel, release_tree.INTERNAL)
        for near in (".github/workflows/held-refscan.yaml", ".github/workflows/held-refscan-2.yml",
                     ".github/workflows/old/held-refscan.yml", ".github/held-refscan.yml"):
            self.assertEqual(lint.classify_path(near), [], near)
            self.assertFalse(lint.is_internal(near), near)
        other = ".github/workflows/held-refscan-2.yml"
        # a machine path: lint reads it in a file that no row names, and does not read it in an internal file
        text = "on:\n  schedule:\n    - cron: '0 6 * * *'\n# logs in " + "/" + "home/runner/held\n"
        with tree() as t:
            t.write(rel, text)
            t.write(other, text)
            found = sorted((f.rule, f.where, f.msg) for f in t.lint() if f.where.split(":")[0] in (rel, other))
            self.assertEqual(found, [("paths", other, "matches no path pattern"),
                                     ("private-data", other + ":4", "a host path")])

    def test_the_verdict_writer_workflow_is_internal_to_lint_and_no_near_name_is(self):
        """.github/workflows/verdicts.yml, the one writer of the store of build-cluster results (Dispatch issue
        OSSV-832), is internal to lint alone (lint.LINT_ONLY_INTERNAL), as .github/workflows/held-refscan.yml is,
        since a paths.TABLE row would move keys.checker; the cut removes it (release_tree.INTERNAL).  The entry names
        that one file: a workflow with a near name, or with that name in another folder, has no class, and the cut
        keeps it."""
        from oft import release_tree
        rel = ".github/workflows/verdicts.yml"
        self.assertEqual([c for c, _, _ in lint.classify_path(rel)], ["internal"])
        self.assertTrue(lint.is_internal(rel))
        self.assertEqual(paths.classify(rel), [])
        self.assertIn(rel, release_tree.INTERNAL)
        self.assertTrue(release_tree._under(rel, release_tree.INTERNAL))
        for near in (".github/workflows/verdict.yml", ".github/workflows/verdicts.yaml",
                     ".github/workflows/verdicts.yml.bak", ".github/workflows/verdicts-2.yml",
                     ".github/workflows/old/verdicts.yml", ".github/verdicts.yml"):
            self.assertEqual(lint.classify_path(near), [], near)
            self.assertFalse(lint.is_internal(near), near)
            self.assertFalse(release_tree._under(near, release_tree.INTERNAL), near)

    def test_the_candidate_workflow_is_internal_to_lint_and_no_near_name_is(self):
        """.github/workflows/candidate.yml, the workflow that runs the release checks of a pull request
        into this repository's main (Dispatch issue OSSV-892), is internal to lint alone (lint.LINT_ONLY_INTERNAL), as
        .github/workflows/verdicts.yml is, since a paths.TABLE row would move keys.checker; the cut removes it
        (release_tree.INTERNAL).  pr.yml lints a change by its base's rules, so a maintainer's change that adds the file
        gets no finding on it from a base that has this entry.  The entry names that one file: a workflow with a near
        name, or with that name in another folder, has no class, lint refuses it, and the cut keeps it."""
        from oft import release_tree
        from oft.tests.test_release_tree import APPROVED, approve, release
        rel = ".github/workflows/candidate.yml"
        self.assertEqual([c for c, _, _ in lint.classify_path(rel)], ["internal"])
        self.assertTrue(lint.is_internal(rel))
        self.assertEqual(paths.classify(rel), [])
        self.assertFalse(paths.is_internal(rel))
        self.assertIn(rel, release_tree.INTERNAL)
        self.assertTrue(release_tree._under(rel, release_tree.INTERNAL))
        near = (".github/workflows/candidates.yml", ".github/workflows/candidate.yaml",
                ".github/workflows/candidate.yml.bak", ".github/workflows/candidate-2.yml",
                ".github/workflows/old/candidate.yml", ".github/candidate.yml")
        for other in near:
            self.assertEqual(lint.classify_path(other), [], other)
            self.assertFalse(lint.is_internal(other), other)
            self.assertFalse(release_tree._under(other, release_tree.INTERNAL), other)
        text = "name: candidate\non:\n  push:\n    branches: [main]\n"
        with tree() as t:
            for path in (rel,) + near:
                t.write(path, text)
            changed = [rel, near[0]]
            found = sorted((f.rule, f.where) for f in t.lint(changed=changed, pr_kind="maintainer")
                           if f.where.split(":")[0] in changed)
            self.assertEqual(found, [("paths", near[0])])
            add_proof(t, APPROVED + "/plain_halts")
            approve(t, APPROVED)
            self.assertEqual(t.generate(), 0, t.last_output)
            rc, out = release(t)
            self.assertEqual(rc, 0, out)
            self.assertFalse(os.path.lexists(t.path(rel)))
            self.assertIn(rel, out)
            for other in near:
                self.assertTrue(os.path.isfile(t.path(other)), other)

    # The release workflow of this repository, which the pull request of Dispatch issue OSSV-838 adds, and four names
    # near it.
    PLATFORM_RELEASE = ".github/workflows/platform-release.yml"
    PLATFORM_RELEASE_NEAR = (".github/workflows/platform-release.yaml", ".github/workflows/platform-release-test.yml",
                             ".github/workflows/old/platform-release.yml", ".github/platform-release.yml")
    # RELEASE is a short text of the workflow.  Line 8 calls the push workflow of agent-infra, a private repository.
    # Lint refuses that line in a file that is not internal.  A release publishes this file, so this file builds the
    # private name from parts.
    RELEASE = ("name: platform-release\n"
               "on:\n"
               "  workflow_dispatch:\n"
               "    inputs:\n"
               "      content: {type: string, required: true}\n"
               "jobs:\n"
               "  push-main:\n"
               "    uses: " + "theorem-labs/" + "agent-infra/.github/workflows/repo-pair-push.yml@main\n")

    def test_the_platform_release_workflow_is_internal_to_lint_by_its_exact_path(self):
        """.github/workflows/platform-release.yml is the release workflow of this repository.  The pull request of
        Dispatch issue OSSV-838 adds it.  One entry of lint.LINT_ONLY_INTERNAL names its exact path, so it is internal
        to lint alone.  paths.TABLE does not name it, and the cut removes it (release_tree.INTERNAL).  A name near its
        path matches no pattern."""
        from oft import release_tree
        rel = self.PLATFORM_RELEASE
        self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("internal", rel)])
        self.assertTrue(lint.is_internal(rel))
        self.assertEqual(paths.classify(rel), [])
        self.assertFalse(paths.is_internal(rel))
        self.assertIn(rel, release_tree.INTERNAL)
        for near in self.PLATFORM_RELEASE_NEAR:
            self.assertEqual(lint.classify_path(near), [], near)
            self.assertFalse(lint.is_internal(near), near)

    def test_lint_reads_the_platform_release_workflow_for_secrets_alone(self):
        """Lint reads the workflow for a private key or an access token alone.  The planted workflow calls a workflow
        of a private repository, which lint refuses in a file that is not internal.  Lint gives no finding of any rule
        on the workflow.  The same text under a near name gets each finding, and so shows that the planted text holds
        what lint refuses."""
        rel, near = self.PLATFORM_RELEASE, ".github/workflows/platform-release.yaml"
        with tree() as t:
            t.write(rel, self.RELEASE)
            t.write(near, self.RELEASE)
            found = sorted((f.rule, f.where, f.msg) for f in t.lint() if f.where.split(":")[0] in (rel, near))
        self.assertEqual(found, [("paths", near, "matches no path pattern"),
                                 ("private-data", near + ":8", "a private repository's name")])

    def test_a_maintainer_s_change_may_add_the_platform_release_workflow(self):
        """paths: a maintainer's change that adds the workflow has no paths finding on it.  The pull request of Dispatch
        issue OSSV-838 is such a change.  A contributor's change has one paths finding for it, as for every path outside
        the proofs and counterexamples folders, docs/ and generated files (check_changes)."""
        with tree() as t:
            t.write(self.PLATFORM_RELEASE, self.RELEASE)
            changed = [self.PLATFORM_RELEASE]
            found = [str(f) for f in t.lint(changed=changed, pr_kind="maintainer")
                     if f.rule == "paths" and f.where in changed]
            self.assertEqual(found, [])
            found = [f.where for f in t.lint(changed=changed, pr_kind="contributor")
                     if f.rule == "paths" and f.where in changed]
            self.assertEqual(found, changed)

    # The workflow that publishes the search rows of main's commits, which the pull request of Dispatch issue OSSV-464
    # adds, and four names near it.
    SEARCH_ROWS = ".github/workflows/search-rows.yml"
    SEARCH_ROWS_NEAR = (".github/workflows/search-rows.yaml", ".github/workflows/search-rows-test.yml",
                        ".github/workflows/old/search-rows.yml", ".github/search-rows.yml")
    # ROWS is a short text of a workflow.  Line 8 calls a workflow of agent-infra, a private repository.  Lint refuses
    # that line in a file that is not internal.  A release publishes this file, so this file builds the private name
    # from parts.
    ROWS = ("name: search-rows\n"
            "on:\n"
            "  push:\n"
            "    branches: [main]\n"
            "  workflow_dispatch:\n"
            "jobs:\n"
            "  publish:\n"
            "    uses: " + "theorem-labs/" + "agent-infra/.github/workflows/repo-pair-push.yml@main\n")

    def test_the_search_rows_workflow_is_internal_to_lint_by_its_exact_path(self):
        """.github/workflows/search-rows.yml publishes the search rows of main's commits with this repository's own
        account.  The pull request of Dispatch issue OSSV-464 adds it.  One entry of lint.LINT_ONLY_INTERNAL names its
        exact path, so it is internal to lint alone.  paths.TABLE does not name it, and the cut removes it
        (release_tree.INTERNAL).  A name near its path matches no pattern."""
        from oft import release_tree
        rel = self.SEARCH_ROWS
        self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("internal", rel)])
        self.assertTrue(lint.is_internal(rel))
        self.assertEqual(paths.classify(rel), [])
        self.assertFalse(paths.is_internal(rel))
        self.assertIn(rel, release_tree.INTERNAL)
        for near in self.SEARCH_ROWS_NEAR:
            self.assertEqual(lint.classify_path(near), [], near)
            self.assertFalse(lint.is_internal(near), near)

    def test_lint_reads_the_search_rows_workflow_for_secrets_alone(self):
        """Lint reads the workflow for a private key or an access token alone.  The planted workflow calls a workflow
        of a private repository, which lint refuses in a file that is not internal.  Lint gives no finding of any rule
        on the workflow.  The same text under a near name gets each finding, and so shows that the planted text holds
        what lint refuses."""
        rel, near = self.SEARCH_ROWS, ".github/workflows/search-rows.yaml"
        with tree() as t:
            t.write(rel, self.ROWS)
            t.write(near, self.ROWS)
            found = sorted((f.rule, f.where, f.msg) for f in t.lint() if f.where.split(":")[0] in (rel, near))
        self.assertEqual(found, [("paths", near, "matches no path pattern"),
                                 ("private-data", near + ":8", "a private repository's name")])

    def test_a_maintainer_s_change_may_add_the_search_rows_workflow(self):
        """paths: a maintainer's change that adds the workflow has no paths finding on it.  The pull request of Dispatch
        issue OSSV-464 is such a change.  A contributor's change has one paths finding for it, as for every path outside
        the proofs and counterexamples folders, docs/ and generated files (check_changes)."""
        with tree() as t:
            t.write(self.SEARCH_ROWS, self.ROWS)
            changed = [self.SEARCH_ROWS]
            found = [str(f) for f in t.lint(changed=changed, pr_kind="maintainer")
                     if f.rule == "paths" and f.where in changed]
            self.assertEqual(found, [])
            found = [f.where for f in t.lint(changed=changed, pr_kind="contributor")
                     if f.rule == "paths" and f.where in changed]
            self.assertEqual(found, changed)

    # The weekly check of every unit on a checker built from upstream Rocq's dev, which the pull request of Dispatch
    # issue OSSV-868 adds, and three names near it.
    ROCQ_DEV = ".github/workflows/rocq-dev.yml"
    ROCQ_DEV_NEAR = (".github/workflows/rocq-dev.yaml", ".github/workflows/old/rocq-dev.yml", ".github/rocq-dev.yml")
    # ROCQ_DEV_TEXT is a short text of the workflow.  Line 9 calls the CI route of agent-infra, an action of a private
    # repository.  Lint refuses that line in a file that is not internal.  A release publishes this file, so this file
    # builds the private name from parts.
    ROCQ_DEV_TEXT = ("name: rocq-dev\n"
                     "on:\n"
                     "  schedule:\n"
                     "    - cron: \"41 3 * * 6\"\n"
                     "jobs:\n"
                     "  facts:\n"
                     "    runs-on: ubuntu-24.04\n"
                     "    steps:\n"
                     "      - uses: " + "theorem-labs/" + "agent-infra/.github/actions/ci-route@" + "0" * 40 + "\n")

    def test_the_rocq_dev_workflow_is_internal_to_lint_by_its_exact_path(self):
        """.github/workflows/rocq-dev.yml is the weekly check of every unit on a checker built from upstream Rocq's dev,
        which gates nothing.  The pull request of Dispatch issue OSSV-868 adds it.  One entry of
        lint.LINT_ONLY_INTERNAL names its exact path, so it is internal to lint alone.  paths.TABLE does not name it,
        and the cut removes it (release_tree.INTERNAL).  A name near its path matches no pattern."""
        from oft import release_tree
        rel = self.ROCQ_DEV
        self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("internal", rel)])
        self.assertTrue(lint.is_internal(rel))
        self.assertEqual(paths.classify(rel), [])
        self.assertFalse(paths.is_internal(rel))
        self.assertIn(rel, release_tree.INTERNAL)
        for near in self.ROCQ_DEV_NEAR:
            self.assertEqual(lint.classify_path(near), [], near)
            self.assertFalse(lint.is_internal(near), near)

    def test_lint_reads_the_rocq_dev_workflow_for_secrets_alone(self):
        """Lint reads the workflow for a private key or an access token alone.  The planted workflow calls an action
        of a private repository, which lint refuses in a file that is not internal.  Lint gives no finding of any rule
        on the workflow.  The same text under a near name gets each finding, and so shows that the planted text holds
        what lint refuses."""
        rel, near = self.ROCQ_DEV, ".github/workflows/rocq-dev.yaml"
        with tree() as t:
            t.write(rel, self.ROCQ_DEV_TEXT)
            t.write(near, self.ROCQ_DEV_TEXT)
            found = sorted((f.rule, f.where, f.msg) for f in t.lint() if f.where.split(":")[0] in (rel, near))
        self.assertEqual(found, [("paths", near, "matches no path pattern"),
                                 ("private-data", near + ":9", "a private repository's name")])

    def test_a_maintainer_s_change_may_add_the_rocq_dev_workflow(self):
        """paths: a maintainer's change that adds the workflow has no paths finding on it.  The pull request of Dispatch
        issue OSSV-868 is such a change.  A contributor's change has one paths finding for it, as for every path outside
        the proofs and counterexamples folders, docs/ and generated files (check_changes)."""
        with tree() as t:
            t.write(self.ROCQ_DEV, self.ROCQ_DEV_TEXT)
            changed = [self.ROCQ_DEV]
            found = [str(f) for f in t.lint(changed=changed, pr_kind="maintainer")
                     if f.rule == "paths" and f.where in changed]
            self.assertEqual(found, [])
            found = [f.where for f in t.lint(changed=changed, pr_kind="contributor")
                     if f.rule == "paths" and f.where in changed]
            self.assertEqual(found, changed)

    # The merge queue's cancel of the runs of a pull request that left the queue, which the pull request of Dispatch
    # issue INFRA-5358 adds, and three names near it.
    DEQUEUED = ".github/workflows/dequeued.yml"
    DEQUEUED_NEAR = (".github/workflows/dequeued.yaml", ".github/workflows/old/dequeued.yml", ".github/dequeued.yml")

    def test_the_dequeued_workflow_is_internal_to_lint_by_its_exact_path(self):
        """.github/workflows/dequeued.yml cancels the pr.yml runs of the merge queue groups a pull request left; the
        public repository has no merge queue.  One entry of lint.LINT_ONLY_INTERNAL names its exact path, so it is
        internal to lint alone, paths.TABLE does not name it, and the cut removes it (release_tree.INTERNAL).  A
        maintainer's change that adds it has no paths finding on it; a name near its path matches no pattern."""
        from oft import release_tree
        rel = self.DEQUEUED
        self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("internal", rel)])
        self.assertTrue(lint.is_internal(rel))
        self.assertEqual(paths.classify(rel), [])
        self.assertIn(rel, release_tree.INTERNAL)
        for near in self.DEQUEUED_NEAR:
            self.assertEqual(lint.classify_path(near), [], near)
            self.assertFalse(lint.is_internal(near), near)
        with tree() as t:
            for path in (rel,) + self.DEQUEUED_NEAR:
                t.write(path, "name: dequeued\non:\n  pull_request_target:\n    types: [dequeued]\n")
            changed = [rel] + list(self.DEQUEUED_NEAR)
            found = sorted(f.where for f in t.lint(changed=changed, pr_kind="maintainer")
                           if f.rule == "paths" and f.where in changed)
        self.assertEqual(found, sorted(self.DEQUEUED_NEAR))

    # The start of a project's image build on an enrollment push (Dispatch issue OSSV-1027), and three names near it.
    ENROLL_PUSH = ".github/workflows/enroll-push.yml"
    ENROLL_PUSH_NEAR = (".github/workflows/enroll-push.yaml", ".github/workflows/old/enroll-push.yml",
                        ".github/enroll-push.yml")

    def test_the_enroll_push_workflow_is_internal_to_lint_by_its_exact_path(self):
        """.github/workflows/enroll-push.yml starts enroll-build.yml for a project's image build on a push to an
        enroll/<p> branch or to a build-only/<p>/input-row-<...> branch; it runs in this repository alone.  One entry
        of lint.LINT_ONLY_INTERNAL names its exact path, so it is internal to lint alone, paths.TABLE does not name
        it, and the cut removes it (release_tree.INTERNAL).  A maintainer's change that adds it has no paths finding
        on it; a name near its path matches no pattern."""
        from oft import release_tree
        rel = self.ENROLL_PUSH
        self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("internal", rel)])
        self.assertTrue(lint.is_internal(rel))
        self.assertEqual(paths.classify(rel), [])
        self.assertIn(rel, release_tree.INTERNAL)
        for near in self.ENROLL_PUSH_NEAR:
            self.assertEqual(lint.classify_path(near), [], near)
            self.assertFalse(lint.is_internal(near), near)
        with tree() as t:
            for path in (rel,) + self.ENROLL_PUSH_NEAR:
                t.write(path, "name: enroll-push\non:\n  push:\n    branches: ['enroll/*']\n")
            changed = [rel] + list(self.ENROLL_PUSH_NEAR)
            found = sorted(f.where for f in t.lint(changed=changed, pr_kind="maintainer")
                           if f.rule == "paths" and f.where in changed)
        self.assertEqual(found, sorted(self.ENROLL_PUSH_NEAR))

    # The scan of the public repository's pull requests with the private rows (Dispatch issue OSSV-898), and four names
    # near it.
    HELD_PRIVATE = ".github/workflows/held-content-private.yml"
    HELD_PRIVATE_NEAR = (".github/workflows/held-content-private.yaml",
                         ".github/workflows/held-content-private-test.yml",
                         ".github/workflows/old/held-content-private.yml", ".github/held-content-private.yml")
    # HELD_PRIVATE_TEXT is a short text of a workflow.  Line 7 names a private repository of theorem-labs.  Lint refuses
    # that line in a file that is not internal.  A release publishes this file, so this file builds the private name
    # from parts.
    HELD_PRIVATE_TEXT = ("name: held-content-private\n"
                         "on:\n"
                         "  schedule:\n"
                         "    - cron: '7,17,27,37,47,57 * * * *'\n"
                         "jobs:\n"
                         "  find:\n"
                         "    if: github.repository == '" + "theorem-labs/" + "oss-verify-proofs" + "-internal'\n"
                         "    runs-on: ubuntu-24.04\n")

    def test_the_private_held_content_workflow_is_internal_to_lint_by_its_exact_path(self):
        """.github/workflows/held-content-private.yml is the scan of the public repository's pull requests with the
        private rows (Dispatch issue OSSV-898).  It runs in this repository alone.  One entry of
        lint.LINT_ONLY_INTERNAL names its exact path, so it is internal to lint alone, and lint.LINT_ONLY_HAND does
        not name it.  paths.TABLE does not name it, and the cut removes it (release_tree.INTERNAL).  A name near its
        path matches no pattern."""
        from oft import release_tree
        rel = self.HELD_PRIVATE
        self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("internal", rel)])
        self.assertTrue(lint.is_internal(rel))
        self.assertEqual(paths.classify(rel), [])
        self.assertFalse(paths.is_internal(rel))
        self.assertIn(rel, release_tree.INTERNAL)
        for near in self.HELD_PRIVATE_NEAR:
            self.assertEqual(lint.classify_path(near), [], near)
            self.assertFalse(lint.is_internal(near), near)

    def test_lint_reads_the_private_held_content_workflow_for_secrets_alone(self):
        """Lint reads the workflow for a private key or an access token alone.  The planted workflow names a private
        repository, which lint refuses in a file that is not internal.  Lint gives no finding of any rule on the
        workflow.  The same text under a near name gets each finding, and so shows that the planted text holds what
        lint refuses."""
        rel, near = self.HELD_PRIVATE, self.HELD_PRIVATE_NEAR[0]
        with tree() as t:
            t.write(rel, self.HELD_PRIVATE_TEXT)
            t.write(near, self.HELD_PRIVATE_TEXT)
            found = sorted((f.rule, f.where, f.msg) for f in t.lint() if f.where.split(":")[0] in (rel, near))
        self.assertEqual(found, [("paths", near, "matches no path pattern"),
                                 ("private-data", near + ":7", "a private repository's name")])

    def test_a_maintainer_s_change_may_add_the_private_held_content_workflow(self):
        """A maintainer's change that adds the workflow has no finding of any rule on it, also with a line that names a
        private repository.  A contributor's change has one paths finding for it, as for every path outside the proofs
        and counterexamples folders, docs/ and generated files (check_changes)."""
        with tree() as t:
            t.write(self.HELD_PRIVATE, self.HELD_PRIVATE_TEXT)
            changed = [self.HELD_PRIVATE]
            found = [str(f) for f in t.lint(changed=changed, pr_kind="maintainer")
                     if f.where.split(":")[0] in changed]
            self.assertEqual(found, [])
            found = [f.where for f in t.lint(changed=changed, pr_kind="contributor")
                     if f.rule == "paths" and f.where in changed]
            self.assertEqual(found, changed)

    def test_the_comments_of_the_lists_and_the_readme_say_what_the_private_workflow_is(self):
        """Three texts name the private held-content workflow among the paths that only this repository has: the
        comment above lint.LINT_ONLY_INTERNAL, the comment above release_tree.INTERNAL and the list of internal paths
        in tools/oft/README.md.  Each says what the workflow is: the scan of the public repository's pull requests with
        the private rows, which no release carries (Dispatch issue OSSV-898).  In each text, the words on the workflow
        start at its path and stop at the path of the next entry, .github/workflows/verdicts.yml.  The comment above
        lint.LINT_ONLY_HAND says that a release carries the files of that list, so it does not name the workflow by its
        path, but its one sentence on the workflow says what the workflow is: the scan of the public repository's pull
        requests with the private patterns, which no release carries (Dispatch issue OSSV-898)."""
        here = os.path.dirname(os.path.abspath(lint.__file__))

        def read(name):
            with open(os.path.join(here, name), encoding="utf-8") as f:
                return f.read()

        def comment_above(name, assignment):
            lines = read(name).splitlines()
            end = start = next(i for i, line in enumerate(lines) if line.startswith(assignment))
            while start and lines[start - 1].startswith("#"):
                start -= 1
            return " ".join(w for line in lines[start:end] for w in line[1:].split())

        hand = re.split(r"(?<=\.) ", comment_above("lint.py", "LINT_ONLY_HAND = ("))
        self.assertEqual([s for s in hand if "held-content-private" in s], [])
        scan = [s for s in hand if "with the private patterns" in s]
        self.assertEqual(len(scan), 1, scan)
        for phrase in ("public repository", "no release carries", "Dispatch issue OSSV-898"):
            self.assertIn(phrase, scan[0], "lint.py, LINT_ONLY_HAND")
        for name, text in (("lint.py", comment_above("lint.py", "LINT_ONLY_INTERNAL = (")),
                           ("release_tree.py", comment_above("release_tree.py", "INTERNAL = (")),
                           ("README.md", " ".join(read("README.md").split()))):
            start = text.find(self.HELD_PRIVATE)
            end = text.find(".github/workflows/verdicts.yml", start)
            self.assertTrue(0 <= start < end, name)
            for phrase in ("public repository", "no release carries", "Dispatch issue OSSV-898"):
                self.assertIn(phrase, text[start:end], name)

    # The internal local action that holds the route of the proof checks of a pull request (Dispatch issue OSSV-1011),
    # and four names near it.
    CHECK_ROUTE = ".github/actions/check-route/action.yml"
    CHECK_ROUTE_NEAR = (".github/actions/check-route/other.yml", ".github/actions/check-route/action.yaml",
                        ".github/actions/check-route/action.yml.bak", ".github/actions/action.yml")
    # CHECK_ROUTE_TEXT is a short text of the action.  Line 8 calls an action of agent-infra, a private repository of
    # theorem-labs.  Lint refuses that line in a file that is not internal.  A release publishes this file, so this file
    # builds the private name from parts.
    CHECK_ROUTE_TEXT = ("name: check-route\n"
                        "description: the route of the proof checks of a pull request\n"
                        "runs:\n"
                        "  using: composite\n"
                        "  steps:\n"
                        "    - id: route\n"
                        "      name: the route\n"
                        "      uses: " + "theorem-labs/" + "agent-infra/.github/actions/ci-route@main\n")

    def test_ossv1020_the_check_route_action_is_internal_to_lint_by_its_exact_path(self):
        """.github/actions/check-route/action.yml is the internal local action that holds the route of the proof checks
        of a pull request and calls agent-infra's action (Dispatch issue OSSV-1011).  pr.yml lints a change by its
        base's rules, so the entry is here before the pull request that adds the file.  One entry of
        lint.LINT_ONLY_INTERNAL names its exact path, so it is internal to lint alone and has no other class.
        paths.TABLE does not name it, and the cut removes it (release_tree.INTERNAL; test_release_tree's
        test_ossv1020_the_check_route_action_is_not_published runs the cut).  A name near its path, in its directory or
        in .github/actions/, has no class, is not internal, and the cut keeps it."""
        from oft import release_tree
        rel = self.CHECK_ROUTE
        self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("internal", rel)])
        self.assertTrue(lint.is_internal(rel))
        self.assertEqual(paths.classify(rel), [])
        self.assertFalse(paths.is_internal(rel))
        self.assertTrue(release_tree._under(rel, release_tree.INTERNAL))
        for near in self.CHECK_ROUTE_NEAR:
            self.assertEqual(lint.classify_path(near), [], near)
            self.assertFalse(lint.is_internal(near), near)
            self.assertFalse(release_tree._under(near, release_tree.INTERNAL), near)

    def test_ossv1020_lint_reads_the_check_route_action_for_secrets_alone(self):
        """Lint reads the action for a private key or an access token alone.  The planted action calls an action of
        agent-infra, a private repository, which lint refuses in a file that is not internal.  Lint gives no finding of
        any rule on the action.  The same text under a near name gets each finding, and so shows that the planted text
        holds what lint refuses."""
        rel, near = self.CHECK_ROUTE, self.CHECK_ROUTE_NEAR[1]
        with tree() as t:
            t.write(rel, self.CHECK_ROUTE_TEXT)
            t.write(near, self.CHECK_ROUTE_TEXT)
            found = sorted((f.rule, f.where, f.msg) for f in t.lint() if f.where.split(":")[0] in (rel, near))
        self.assertEqual(found, [("paths", near, "matches no path pattern"),
                                 ("private-data", near + ":8", "a private repository's name")])

    # The two files of the internal local action that runs a proof check of verdicts.yml and rocq-dev.yml on
    # agent-infra's ARC runner scale set, and two names near them in their directory.
    ARC_CHECK = (".github/actions/arc-check/action.yml", ".github/actions/arc-check/arc-check.sh")
    ARC_CHECK_NEAR = (".github/actions/arc-check/action.yml.bak", ".github/actions/arc-check/other.sh")

    def test_infra4937_the_arc_check_action_is_internal_to_lint_by_its_exact_paths(self):
        """.github/actions/arc-check/action.yml and .github/actions/arc-check/arc-check.sh are the two files of the
        internal local action that runs a proof check of verdicts.yml and rocq-dev.yml on agent-infra's ARC runner
        scale set linux-14cpu-ephemeral under runc.  pr.yml lints a change by its base's
        rules, so the entries are here before the pull request that adds the files.  One entry of
        lint.LINT_ONLY_INTERNAL names each exact path, so each file is internal to lint alone and has no other class.
        paths.TABLE names neither, and release_tree.INTERNAL names both, so the cut removes them
        (test_release_tree's test_infra4937_the_arc_check_action_is_not_published runs the cut).  A name near them in
        their directory has no class, is not internal, and the cut keeps it."""
        from oft import release_tree
        for rel in self.ARC_CHECK:
            self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("internal", rel)], rel)
            self.assertTrue(lint.is_internal(rel), rel)
            self.assertEqual(paths.classify(rel), [], rel)
            self.assertFalse(paths.is_internal(rel), rel)
            self.assertIn(rel, release_tree.INTERNAL)
        for near in self.ARC_CHECK_NEAR:
            self.assertEqual(lint.classify_path(near), [], near)
            self.assertFalse(lint.is_internal(near), near)
            self.assertFalse(release_tree._under(near, release_tree.INTERNAL), near)

    def test_infra4937_a_tree_with_the_arc_check_action_has_no_finding_there(self):
        """In a tree that holds a short text at each of the two paths, lint gives no finding on them.  The same texts
        under the near names each get the paths finding, as any path that no row and no entry names does."""
        texts = ("name: arc-check\nruns:\n  using: composite\n  steps: []\n", "#!/usr/bin/env bash\nexit 0\n")
        with tree() as t:
            for rel, near, text in zip(self.ARC_CHECK, self.ARC_CHECK_NEAR, texts):
                t.write(rel, text)
                t.write(near, text)
            found = sorted((f.rule, f.where, f.msg) for f in t.lint()
                           if f.where.split(":")[0] in self.ARC_CHECK + self.ARC_CHECK_NEAR)
        self.assertEqual(found, sorted(("paths", near, "matches no path pattern") for near in self.ARC_CHECK_NEAR))

    CHECKS = (".github/workflows/held-content.yml", ".github/held/held_content_scan.py", ".github/held/detectors.tsv",
              ".github/held/must-pass-lines.txt", ".github/held/private-detectors.sha256",
              ".github/workflows/statement-freeze.yml", ".github/guards/statement_freeze.py",
              ".github/workflows/pin-coherence.yml", ".github/guards/pin_coherence.py")

    def test_each_file_of_the_public_checks_is_hand_to_lint_by_its_exact_path(self):
        """The files of the three checks each pull request of the public repository gets that OSSV-553 adds and that
        no paths.TABLE row matches: held-content's workflow and its files under .github/held/, and the
        statement-freeze and pin-coherence workflows with their scripts under .github/guards/.  A paths.TABLE row would
        move keys.checker, so lint.LINT_ONLY_HAND admits them, each by its exact path, so that a neighbour gets no
        class.  A release carries them: the cut (release_tree.INTERNAL) removes none of them."""
        from oft import release_tree
        for rel in self.CHECKS:
            self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("hand", rel)], rel)
            self.assertEqual(paths.classify(rel), [], rel)
            self.assertFalse(lint.is_internal(rel), rel)
            self.assertFalse(release_tree._under(rel, release_tree.INTERNAL), rel)
        for other in (".github/held/other.txt", ".github/held/other.tsv", ".github/held/sub/detectors.tsv",
                      ".github/guards/other.py", ".github/workflows/held-content-x.yml"):
            self.assertEqual(lint.classify_path(other), [], other)

    def test_a_tree_with_the_files_of_the_public_checks_has_no_finding_there(self):
        """In a tree that holds a placeholder text at each of the nine paths, no rule gives a finding on those paths.
        The test does not read the files' real text."""
        with tree() as t:
            for rel in self.CHECKS:
                t.write(rel, "name: x\n" if rel.endswith(".yml") else "X = 1\n" if rel.endswith(".py") else "x\n")
            found = [str(f) for f in t.lint() if f.where.split(":")[0] in self.CHECKS]
            self.assertEqual(found, [])

    # Files under .github/review/, at its top and deeper, review.md and review-answer.md among them, and a new name one
    # directory deeper: the pattern .github/review/** admits each of them.
    REVIEW_DIR = (".github/review/rules.py", ".github/review/trim.py",
                  ".github/review/skills/asd-ste100/LICENSE", ".github/review/skills/asd-ste100/SKILL.md",
                  ".github/review/skills/asd-ste100/examples/before-after.md",
                  ".github/review/skills/asd-ste100/references/writing-rules.md",
                  ".github/review/skills/ce-noslop/LICENSE", ".github/review/skills/ce-noslop/SKILL.md",
                  ".github/review/skills/ce-noslop/references/patterns.md",
                  ".github/review/skills/ce-noslop/references/terminology.md",
                  ".github/review/skills/write-to-maintainer/SKILL.md",
                  ".github/review/skills/write-to-maintainer/judge.md",
                  ".github/review/review.md", ".github/review/review-answer.md", ".github/review/new/x.md")
    # The files of the gh-aw workflow that runs the review, the workflow that posts an approved reply to an issue, and
    # the rescreen and screen-start workflows: an exact entry admits each of them.
    REVIEW_EXACT = (".github/workflows/review.md", ".github/workflows/review.lock.yml",
                    ".github/workflows/issue-reply.yml", ".github/aw/actions-lock.json",
                    ".github/workflows/rescreen.yml", ".github/workflows/screen-start.yml")
    REVIEW = REVIEW_DIR + REVIEW_EXACT

    def test_each_file_of_the_public_review_is_hand_to_lint_by_the_pattern_or_its_own_entry(self):
        """The files of the public repository's review that no paths.TABLE row matches.  A paths.TABLE row would move
        keys.checker, so lint.LINT_ONLY_HAND admits them.  The pattern .github/review/** admits any file under
        .github/review/, at any depth: each path of REVIEW_DIR gets the hand class from that pattern and from no other
        entry.  Each path of REVIEW_EXACT gets the hand class from its own exact entry alone.  lint.is_internal is false
        for each path, and a release carries them: the cut (release_tree.INTERNAL) removes none of them.  A name near
        one of them, beside .github/review/ or beside a workflow, gets no class."""
        from oft import release_tree
        cases = [(rel, ".github/review/**") for rel in self.REVIEW_DIR] + [(rel, rel) for rel in self.REVIEW_EXACT]
        for rel, entry in cases:
            self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("hand", entry)], rel)
            self.assertEqual(paths.classify(rel), [], rel)
            self.assertFalse(lint.is_internal(rel), rel)
            self.assertFalse(release_tree._under(rel, release_tree.INTERNAL), rel)
        for other in (".github/review.py", ".github/reviewx/a.md", ".github/workflows/review-x.md",
                      ".github/workflows/review.lock.yaml", ".github/workflows/issue-reply.yaml",
                      ".github/aw/other.json", ".github/aw/actions-lock.yaml", ".github/workflows/rescreen-x.yml",
                      ".github/workflows/rescreen.yaml", ".github/workflows/screen-start.yaml"):
            self.assertEqual(lint.classify_path(other), [], other)

    def test_a_tree_with_the_files_of_the_public_review_has_no_finding_there(self):
        """In a tree that holds a placeholder text at each path of REVIEW, no rule gives a finding on those paths.  Each
        placeholder is valid for its type (YAML, Python, JSON or plain text), so a finding would come from the path's
        class and not from a parse error.  The test does not read the files' real text."""
        texts = {".yml": "name: x\n", ".py": "X = 1\n", ".json": "{}\n"}
        with tree() as t:
            for rel in self.REVIEW:
                t.write(rel, texts.get(os.path.splitext(rel)[1], "x\n"))
            found = [str(f) for f in t.lint() if f.where.split(":")[0] in self.REVIEW]
            self.assertEqual(found, [])

    SIZE = ".github/workflows/workflow-size.yml"

    def test_the_workflow_size_guard_is_hand_to_lint_by_its_exact_path(self):
        """.github/workflows/workflow-size.yml, which OSSV-841 adds: the guard on the size of the workflow files that
        still starts once pr.yml is past GitHub's limit.  No paths.TABLE row matches it, and a row there would move
        keys.checker, so lint.LINT_ONLY_HAND admits it by its exact path, here first, since pr.yml lints a change by its
        base's rules.  A release carries it, as it carries pr.yml."""
        from oft import release_tree
        self.assertEqual([(c, p) for c, p, _ in lint.classify_path(self.SIZE)], [("hand", self.SIZE)])
        self.assertEqual(paths.classify(self.SIZE), [])
        self.assertFalse(lint.is_internal(self.SIZE))
        self.assertFalse(release_tree._under(self.SIZE, release_tree.INTERNAL))
        for other in (".github/workflows/workflow-size.yaml", ".github/workflows/workflow-size-x.yml",
                      ".github/workflows/sizes.yml", ".github/workflow-size.yml"):
            self.assertEqual(lint.classify_path(other), [], other)
        with tree() as t:
            t.write(self.SIZE, "name: x\n")
            self.assertEqual([str(f) for f in t.lint() if f.where.split(":")[0] == self.SIZE], [])

    SCRIPTS = tuple(".github/scripts/pr/%s.sh" % n for n in (
        "check-build-files", "lint-left-out", "lint-strip", "lps-pin-labels", "lps-pin-manifest", "lps-pin-packages",
        "made-from-records", "made-from-tests", "plan-elsewhere", "plan-lint-gate", "stream-tools-base-tree",
        "stream-tools-entry-points", "stream-tools-history", "stream-tools-pins",
        "plan", "plan-fork-drafts", "lint-ledger", "lint", "lint-binscan", "lint-render", "check-statements",
        "check-draft-ids", "check-drafts", "check", "check-log-links", "stream-tools-shellcheck-key",
        "stream-tools-shellcheck", "stream-tools-changed", "stream-tools-check", "stream-tools-collect",
        "check-dependencies",
        "plan-hold", "plan-workflow-size", "plan-pr-head", "plan-reach", "lint-base", "tests-reviewed",
        "tests-released-pin", "check-work", "lps-pin-verifier-base", "lps-pin-pin", "lps-pin-attestation",
        "lps-pin-runner-attestation", "lps-pin-runner-tools", "lps-pin-no-project-models", "lps-pin-opam-packages",
        "lps-pin-theories", "cluster-tests-pytest", "corpus-rows-history", "corpus-rows-checker", "rekey-rekey",
        "rekey-own", "release-window-window", "release-window-drift", "required-collect",
        "service-check-rules-work", "service-check-rules-tree"))

    def test_the_scripts_of_pr_yml_s_steps_are_hand_to_lint_by_their_exact_paths(self):
        """The scripts under .github/scripts/pr/ that OSSV-841, OSSV-135 and OSSV-299's R10 move the long run texts
        of pr.yml, of the workflows it calls and of service.yml's check_rules job into, so that each workflow file stays
        under its size limit.  No paths.TABLE row matches them, and a row there would move keys.checker, so
        lint.LINT_ONLY_HAND admits each by its exact path, here first, since pr.yml lints a change by its base's rules.
        A neighbour gets no class, and a release carries them, as it carries pr.yml."""
        from oft import release_tree
        for rel in self.SCRIPTS:
            self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("hand", rel)], rel)
            self.assertEqual(paths.classify(rel), [], rel)
            self.assertFalse(lint.is_internal(rel), rel)
            self.assertFalse(release_tree._under(rel, release_tree.INTERNAL), rel)
        for other in (".github/scripts/pr/other.sh", ".github/scripts/pr/lint-strip.bash", ".github/scripts/other.sh",
                      ".github/scripts/pr/sub/lint-strip.sh", ".github/scripts/lint-strip.sh",
                      ".github/scripts/pr/plan_hold.sh", ".github/scripts/pr/plan-size-guard.sh",
                      ".github/scripts/pr/service-check-rules.sh"):
            self.assertEqual(lint.classify_path(other), [], other)
            self.assertFalse(lint.is_internal(other), other)
        with tree() as t:
            for rel in self.SCRIPTS:
                t.write(rel, "set -euo pipefail\necho x\n")
            self.assertEqual([str(f) for f in t.lint() if f.where.split(":")[0] in self.SCRIPTS], [])

    BRANCH_REFS = ".github/workflows/branch-references.yml"
    BRANCH_REFS_NEAR = (".github/workflows/branch-references.yaml",
                        ".github/workflows/branch-references.yml.bak",
                        ".github/workflows/sub/branch-references.yml",
                        ".github/branch-references.yml")

    def test_the_branch_references_workflow_is_internal_to_lint_by_its_exact_path(self):
        """.github/workflows/branch-references.yml scans this repository's branches for branch cleanup.
        No release carries it.  One entry of lint.LINT_ONLY_INTERNAL names
        its exact path, so it is internal to lint alone, paths.TABLE does not name it, and the cut removes it
        (release_tree.INTERNAL).  A name near its path matches no pattern."""
        from oft import release_tree
        rel = self.BRANCH_REFS
        self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("internal", rel)])
        self.assertTrue(lint.is_internal(rel))
        self.assertNotIn(rel, lint.LINT_ONLY_HAND)
        self.assertEqual(paths.classify(rel), [])
        self.assertFalse(paths.is_internal(rel))
        self.assertIn(rel, release_tree.INTERNAL)
        self.assertTrue(release_tree._under(rel, release_tree.INTERNAL))
        for near in self.BRANCH_REFS_NEAR:
            self.assertEqual(lint.classify_path(near), [], near)
            self.assertFalse(lint.is_internal(near), near)
            self.assertFalse(release_tree._under(near, release_tree.INTERNAL), near)
        near = self.BRANCH_REFS_NEAR[0]
        text = "name: branch-references\n# runs on " + "/" + "home/runner/work\n"
        with tree() as t:
            t.write(rel, text)
            t.write(near, text)
            found = sorted((f.rule, f.where, f.msg) for f in t.lint() if f.where.split(":")[0] in (rel, near))
        self.assertEqual(found, [("paths", near, "matches no path pattern"),
                                 ("private-data", near + ":2", "a host path")])

    UNREAD_TABLES_SCRIPTS = tuple(".github/scripts/pr/unread-tables-%s.sh" % n
                                  for n in ("touched", "overlay", "install", "ratchet"))

    def test_the_scripts_of_the_unread_tables_job_are_hand_to_lint_by_their_exact_paths(self):
        """The four scripts of pr.yml's unread_tables job, which OSSV-299's R6 adds (pull request #3566), one for each
        step whose run text is over 10 lines, as R10 asks.  lint.LINT_ONLY_HAND admits each by its exact path, here
        first, since pr.yml lints a change by its base's rules.  A neighbour gets no class, and a release carries them,
        as it carries pr.yml."""
        from oft import release_tree
        for rel in self.UNREAD_TABLES_SCRIPTS:
            self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("hand", rel)], rel)
            self.assertEqual(paths.classify(rel), [], rel)
            self.assertFalse(lint.is_internal(rel), rel)
            self.assertFalse(release_tree._under(rel, release_tree.INTERNAL), rel)
        for other in (".github/scripts/pr/unread-tables-baseline.sh", ".github/scripts/pr/unread-tables.sh",
                      ".github/scripts/pr/unread_tables_touched.sh", ".github/scripts/unread-tables-touched.sh",
                      ".github/scripts/pr/sub/unread-tables-touched.sh"):
            self.assertEqual(lint.classify_path(other), [], other)
        with tree() as t:
            for rel in self.UNREAD_TABLES_SCRIPTS:
                t.write(rel, "set -euo pipefail\necho x\n")
            self.assertEqual([str(f) for f in t.lint() if f.where.split(":")[0] in self.UNREAD_TABLES_SCRIPTS], [])

    SPLIT_WORKFLOWS = tuple(".github/workflows/%s.yml" % n for n in (
        "pr-check", "pr-after-lint", "pr-after-plan", "pr-drafts", "pr-queue"))

    def test_the_workflows_pr_yml_s_jobs_are_split_among_are_hand_to_lint_by_their_exact_paths(self):
        """The five workflows that pr.yml calls once OSSV-299's R10 splits its jobs among them.  No paths.TABLE row
        matches them, and a row there would move keys.checker, so lint.LINT_ONLY_HAND admits each by its exact path,
        here first, since pr.yml lints a change by its base's rules.  A neighbour gets no class, and a release carries
        them, as it carries pr.yml, which calls them."""
        from oft import release_tree
        for rel in self.SPLIT_WORKFLOWS:
            self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("hand", rel)], rel)
            self.assertEqual(paths.classify(rel), [], rel)
            self.assertFalse(lint.is_internal(rel), rel)
            self.assertFalse(release_tree._under(rel, release_tree.INTERNAL), rel)
        for other in (".github/workflows/pr-checks.yml", ".github/workflows/pr-check.yaml",
                      ".github/workflows/old/pr-check.yml", ".github/pr-check.yml"):
            self.assertEqual(lint.classify_path(other), [], other)
        with tree() as t:
            for rel in self.SPLIT_WORKFLOWS:
                t.write(rel, "name: x\n")
            self.assertEqual([str(f) for f in t.lint() if f.where.split(":")[0] in self.SPLIT_WORKFLOWS], [])

    SERVICE = ".github/workflows/service.yml"

    def test_the_build_service_workflow_is_hand_to_lint_by_its_exact_path(self):
        """.github/workflows/service.yml, which OSSV-299 adds: the jobs of a half of a run on the shared Rocq build
        service, which pr.yml and release-check.yml call.  No paths.TABLE row matches it, and a row there would move
        keys.checker, so lint.LINT_ONLY_HAND admits it by its exact path, here first, since pr.yml lints a change by its
        base's rules.  A release carries it, as it carries pr.yml, which calls it."""
        from oft import release_tree
        self.assertEqual([(c, p) for c, p, _ in lint.classify_path(self.SERVICE)], [("hand", self.SERVICE)])
        self.assertEqual(paths.classify(self.SERVICE), [])
        self.assertFalse(lint.is_internal(self.SERVICE))
        self.assertFalse(release_tree._under(self.SERVICE, release_tree.INTERNAL))
        for other in (".github/workflows/service.yaml", ".github/workflows/service-x.yml",
                      ".github/workflows/services.yml", ".github/service.yml"):
            self.assertEqual(lint.classify_path(other), [], other)
        with tree() as t:
            t.write(self.SERVICE, "name: x\n")
            self.assertEqual([str(f) for f in t.lint() if f.where.split(":")[0] == self.SERVICE], [])

    GATEWAY_GROUP = ".github/workflows/gateway-model-group.yml"

    def test_the_gateway_model_group_workflow_is_internal_to_lint_by_its_exact_path_and_the_cut_removes_it(self):
        """.github/workflows/gateway-model-group.yml, which OSSV-498 adds: the model gateway's formal model's jobs of a
        merge queue group, which pr.yml calls.  No paths.TABLE row matches it, and a row there would move keys.checker,
        so one entry of lint.LINT_ONLY_INTERNAL names its exact path, here first, since pr.yml lints a change by its
        base's rules: it is internal to lint alone and has no other class.  No release carries it: the cut removes it
        (release_tree.INTERNAL), as it removes the workflow of the model's on-demand runs,
        .github/workflows/gateway-model.yml, and pr.yml's job that calls it is in a marked block that the cut takes out
        (OSSV-1046).  A name near its path has no class, is not internal, and the cut keeps it."""
        from oft import release_tree
        rel = self.GATEWAY_GROUP
        self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("internal", rel)])
        self.assertTrue(lint.is_internal(rel))
        self.assertEqual(paths.classify(rel), [])
        self.assertFalse(paths.is_internal(rel))
        self.assertTrue(release_tree._under(rel, release_tree.INTERNAL))
        self.assertTrue(lint.is_internal(".github/workflows/gateway-model.yml"))
        self.assertTrue(release_tree._under(".github/workflows/gateway-model.yml", release_tree.INTERNAL))
        for near in (".github/workflows/gateway-model-group.yaml", ".github/workflows/gateway-model-group-x.yml",
                     ".github/workflows/gateway-model-groups.yml", ".github/gateway-model-group.yml"):
            self.assertEqual(lint.classify_path(near), [], near)
            self.assertFalse(lint.is_internal(near), near)
            self.assertFalse(release_tree._under(near, release_tree.INTERNAL), near)
        with tree() as t:
            t.write(self.GATEWAY_GROUP, "name: x\n")
            self.assertEqual([str(f) for f in t.lint() if f.where.split(":")[0] == self.GATEWAY_GROUP], [])

    SEARCH_ROWS_ROCQ = ".github/workflows/search-rows-rocq.yml"

    def test_the_search_rows_rocq_workflow_is_hand_to_lint_by_its_exact_path(self):
        """.github/workflows/search-rows-rocq.yml, which OSSV-464 adds: the compiled rows' test job, which pr.yml calls.
        No paths.TABLE row matches it, and a row there would move keys.checker, so lint.LINT_ONLY_HAND admits it by its
        exact path, here first, since pr.yml lints a change by its base's rules.  A release carries it, as it carries
        pr.yml, which calls it; the workflow that publishes the search rows, .github/workflows/search-rows.yml, stays
        internal."""
        from oft import release_tree
        self.assertEqual([(c, p) for c, p, _ in lint.classify_path(self.SEARCH_ROWS_ROCQ)],
                         [("hand", self.SEARCH_ROWS_ROCQ)])
        self.assertEqual(paths.classify(self.SEARCH_ROWS_ROCQ), [])
        self.assertFalse(lint.is_internal(self.SEARCH_ROWS_ROCQ))
        self.assertFalse(release_tree._under(self.SEARCH_ROWS_ROCQ, release_tree.INTERNAL))
        self.assertTrue(lint.is_internal(".github/workflows/search-rows.yml"))
        for other in (".github/workflows/search-rows-rocq.yaml", ".github/workflows/search-rows-rocq-x.yml",
                      ".github/workflows/search-rows-rocqs.yml", ".github/search-rows-rocq.yml"):
            self.assertEqual(lint.classify_path(other), [], other)
        with tree() as t:
            t.write(self.SEARCH_ROWS_ROCQ, "name: x\n")
            self.assertEqual([str(f) for f in t.lint() if f.where.split(":")[0] == self.SEARCH_ROWS_ROCQ], [])

    def test_a_project_s_notice_is_hand_to_lint_and_unknown_to_the_checker(self):
        """projects/<project>/NOTICE (lint.PROJECT_NOTICE), the NOTICE that the proof files of a `release: private`
        project may be under (lint.private_projects): hand-written to lint alone, since a paths.TABLE row would move
        keys.checker.  A tree that holds one of a `release: private` project it has has no finding on it; one of a
        project it lacks is a paths finding, and nothing beside it is admitted."""
        rel = "projects/zlib/NOTICE"
        self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("hand", lint.PROJECT_NOTICE)])
        self.assertEqual(paths.classify(rel), [])
        self.assertFalse(lint.is_internal(rel))
        for other in ("projects/zlib/NOTICE.md", "projects/zlib/checksum_fuzzer/NOTICE", "projects/NOTICE"):
            self.assertEqual(lint.classify_path(other), [], other)
        with tree() as t:
            edit(t, "projects/zlib/project.yaml", lambda y: y.update(release="private"))
            t.write(rel, "Copyright Theorem Labs. All rights reserved.\n")
            t.write("projects/nosuch/NOTICE", "Copyright Theorem Labs. All rights reserved.\n")
            found = [str(f) for f in t.lint() if f.where.split(":")[0] in (rel, "projects/nosuch/NOTICE")]
            self.assertEqual(found, ["paths projects/nosuch/NOTICE: no project 'nosuch'"])

    def test_a_notice_of_a_project_that_is_not_private_is_refused(self):
        """A project that is not `release: private` ships in a release with every file of its folder, so a NOTICE there
        would publish the licence of files the release never carries: paths refuses it, in a whole-tree lint and in
        one whose per-file rules read only the changed files, since the rule reads the name and the facts alone."""
        refused = ("paths projects/%s/NOTICE: a project's NOTICE is the licence of the proof files of a project whose "
                   "project.yaml says `release: private` (docs/adding-a-proof.md, requirement 7): %s's does not, so a "
                   "release would publish this file")
        with tree() as t:
            edit(t, "projects/json/project.yaml", lambda y: y.update(release="private"))
            for project in ("zlib", "json"):
                t.write("projects/%s/NOTICE" % project, "Copyright Theorem Labs. All rights reserved.\n")
            notices = lambda found: [f for f in map(str, found) if f.split(":")[0].endswith("/NOTICE")]
            self.assertEqual(notices(t.lint()), [refused % ("zlib", "zlib")])
            PerFileScope.commit(self, t)
            t.write("docs/x.md", "a page\n")
            found, err = PerFileScope.changed_only(self, t)
            self.assertEqual(notices(found), [refused % ("zlib", "zlib")], err)


class RepoPairPaths(unittest.TestCase):
    """paths: the new paths of the move of the repository pair (Dispatch issue OSSV-602).  This repository registers
    them before the pull requests that add them, since pr.yml lints a change by its base's rules.  repo-pairs/, nine
    workflows and .public/ are internal to lint alone (lint.LINT_ONLY_INTERNAL), and the cut removes them.  .public/
    holds the public text of files that the export publishes at other paths.  Lint reads its files for a private key or
    an access token alone, as it reads every internal path.  The export publishes .github/repo-pair-import-paths from
    .public/, so lint admits that file as hand (lint.LINT_ONLY_HAND), and the cut keeps it.  paths.TABLE, part of the
    checker, names none of them, so no unit's key moves."""

    # MOVE is the inventory of the new entries of lint's tables.  For each entry, it gives the class that lint gives to
    # the entry's files, and whether the cut (release_tree.INTERNAL) removes those files.  FILES gives the files that
    # the tests write for a directory entry.  Each other entry is one file, and the tests write that file.
    MOVE = {"repo-pairs/**": ("internal", True),
            ".github/workflows/repo-pair-export.yml": ("internal", True),
            ".github/workflows/repo-pair-import.yml": ("internal", True),
            ".github/workflows/repo-pair-preview.yml": ("internal", True),
            ".github/workflows/repo-pair-scan.yml": ("internal", True),
            ".github/workflows/maintainer-holds.yml": ("internal", True),
            ".github/workflows/repo-pairs-ready.yml": ("internal", True),
            ".github/workflows/public-projection.yml": ("internal", True),
            ".github/workflows/public-scan.yml": ("internal", True),
            ".github/workflows/release-pull-request.yml": ("internal", True),
            ".public/**": ("internal", True),
            ".github/repo-pair-import-paths": ("hand", False)}
    FILES = {"repo-pairs/**": ("repo-pairs/pairs.yaml", "repo-pairs/registry/registry.go",
                               "repo-pairs/tests/testdata/paths.txt"),
             ".public/**": (".public/README.md", ".public/AGENTS.md", ".public/.github/CODEOWNERS",
                            ".public/.github/repo-pair-import-paths", ".public/projects/zlib/README.md",
                            ".public/index/projects.md")}
    # The list of requirement R2 of Dispatch issue OSSV-859: 12 paths, a directory with its trailing / and a file by its
    # exact path.  MOVE holds each of them and no other path, so a new path of the move must get its row in MOVE.
    R2 = ("repo-pairs/", ".github/workflows/repo-pair-export.yml", ".github/workflows/repo-pair-import.yml",
          ".github/workflows/repo-pair-preview.yml", ".github/workflows/repo-pair-scan.yml",
          ".github/workflows/maintainer-holds.yml", ".github/workflows/repo-pairs-ready.yml",
          ".github/workflows/public-projection.yml", ".github/workflows/public-scan.yml",
          ".github/workflows/release-pull-request.yml", ".public/", ".github/repo-pair-import-paths")
    NEAR = ("repo-pairsx/a", "x/repo-pairs/a", ".github/workflows/repo-pair-exports.yml",
            ".github/workflows/repo-pair-export.yaml", ".github/workflows/public-scan.yaml",
            ".github/repo-pair-import-paths.txt", ".github/repo-pair-import-paths/x", ".publicx/a", "x/.public/a")

    def files(self):
        """(file, entry, class, removed) for each file that the tests write: the FILES of a directory entry, and each
        other entry itself."""
        return [(rel, entry, cls, removed) for entry, (cls, removed) in self.MOVE.items()
                for rel in self.FILES.get(entry, (entry,))]

    def test_every_path_of_the_move_has_its_class(self):
        """Each file of MOVE gets the class of its entry, and of no other entry, from lint alone.  paths.classify gives
        no row, so no unit's key moves.  lint.is_internal is true for a file of an internal entry alone.  The cut
        removes each file whose row says so, and keeps the other files.  A directory entry also gives its class to the
        directory's own name, since paths.match matches a /** pattern on that name.  MOVE holds the 12 paths of R2 and
        no other path."""
        from oft import release_tree
        for rel, entry, cls, removed in self.files():
            self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [(cls, entry)], rel)
            self.assertEqual(lint.is_internal(rel), cls == "internal", rel)
            self.assertEqual(paths.classify(rel), [], rel)
            self.assertEqual(release_tree._under(rel, release_tree.INTERNAL), removed, rel)
        for name in ("repo-pairs", ".public"):
            cls = self.MOVE[name + "/**"][0]
            self.assertEqual([(c, p) for c, p, _ in lint.classify_path(name)], [(cls, name + "/**")], name)
            self.assertEqual(lint.is_internal(name), cls == "internal", name)
        self.assertEqual({e[:-len("**")] if e.endswith("/**") else e for e in self.MOVE}, set(self.R2))
        self.assertEqual(len(self.R2), 12)

    def test_names_near_the_move_have_no_class(self):
        """Each entry names its exact path or its directory, so a name near one has no class, and lint does not hold it
        internal.  The bare names repo-pairs and .public are not near names: a /** entry also matches its directory's
        own name (paths.match), as the row tools/publish/** classifies tools/publish."""
        for near in self.NEAR:
            self.assertEqual(lint.classify_path(near), [], near)
            self.assertFalse(lint.is_internal(near), near)

    def test_lint_finds_nothing_in_a_tree_that_holds_the_move(self):
        """In a tree that holds an empty file at each file of MOVE, no rule gives a finding on those files.  The test
        does not read the real text of the files."""
        files = [rel for rel, _, _, _ in self.files()]
        with tree() as t:
            for rel in files:
                t.write(rel, "")
            self.assertEqual([str(f) for f in t.lint() if f.where.split(":")[0] in files], [])

    def test_curl_s_upstream_source_gets_no_finding_under_public(self):
        """Lint gives no finding on curl's source files fuzz_bufq.cc and fuzz_bufq.h, written under
        .public/projects/curl/fuzz_bufq/source/.  They are the upstream curl-fuzzer source that this repository holds at
        projects/curl/fuzz_bufq/source/, and public main holds the same bytes there.  Lint reads a file of .public/ for
        a private key or an access token alone.  The rules that depend on where a path starts would judge these files
        wrongly at a .public/ path: read as hand files (lint.LINT_ONLY_HAND), these bytes give two private-data findings
        (an e-mail address) and two links findings.  The test checks the git blob id of each file, so it writes known
        bytes, and any other change to either file here fails the test.  fuzz_bufq.cc has two known blobs: public
        main's, and that of the fixed harness this repository moves curl/fuzz_bufq to, which public main holds once a
        release carries it; both give no finding.  The test reads the two files from this checkout and does not ship
        them, so no release has to carry them.  The test skips where they are absent (a released tree, or tools/oft
        alone)."""
        source = os.path.join(REPO, "projects", "curl", "fuzz_bufq", "source")
        planted = {}
        for name, blobs in (("fuzz_bufq.cc", ("aeb5a1141aef0ca4a2985e67553ddcee9b9fef10",
                                              "2d901f03a0892537380a2bcb0dd4be8f90e1eca3")),
                            ("fuzz_bufq.h", ("e62ea4e7cc396432bcafbbce7ad18e7989b4921b",))):
            path = os.path.join(source, name)
            if not os.path.isfile(path):
                self.skipTest("no projects/curl/fuzz_bufq/source/%s beside tools/oft" % name)
            with open(path, "rb") as f:
                data = f.read()
            self.assertIn(hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest(), blobs, name)
            planted[".public/projects/curl/fuzz_bufq/source/" + name] = data
        with tree() as t:
            for rel, data in planted.items():
                t.write(rel, data, "wb")
            self.assertEqual([str(f) for f in t.lint() if f.where.split(":")[0] in planted], [])

    def test_a_private_key_under_public_is_a_finding(self):
        """Lint reads a file of .public/ for a private key, as it reads every internal path.  So a private key in
        .public/README.md gives the private-data finding "a private key" at that path.  This file builds the key's
        first line from parts, so that its own text does not hold it."""
        key = "-----BEGIN " + "OPENSSH PRIVATE KEY-----"
        rel = ".public/README.md"
        with tree() as t:
            t.write(rel, "# notes\n" + key + "\n")
            found = [(f.rule, f.where, f.msg) for f in t.lint() if f.where.split(":")[0] == rel]
        self.assertEqual(found, [("private-data", rel + ":2", "a private key")])


class OldNamespace(unittest.TestCase):
    """paths: in a tree whose release.yaml renames the Rocq namespace, a file that still names the old one is a finding
    that names the command that fixes it (OSSV-162, Review Focus 5)."""

    NOTE = "notes/zlib.md"

    def note(self, t):
        t.write(self.NOTE, t.read(self.NOTE) + "From OssFuzzTheorems.Core Require Import Shapes.\n")

    def old_names(self, t):
        return [str(f) for f in t.lint() if f.msg.startswith("names the Rocq namespace OssFuzzTheorems")]

    def rename(self, t):
        t.write("tools/oft/names.py", 'NAMESPACE_DEFAULT = "OssFuzzTheorems"\n')
        git_repo(t.root)
        out = io.StringIO()
        self.assertEqual(nsrename.rename_tree(t.root, "OSSVerify", "oss-verify", out=out, jobs=1), 0, out.getvalue())

    def test_a_file_naming_the_old_namespace_in_a_renamed_tree_is_a_finding(self):
        with tree() as t:
            self.rename(t)
            # the shared generated files still name it until their next render, and the tools always do: no finding
            self.assertEqual(self.old_names(t), [])
            self.note(t)
            self.assertEqual(self.old_names(t), ["paths %s: %s" % (self.NOTE, lint.OLD_NAMESPACE % "OSSVerify")])
            self.assertIn("run ./oft rename-namespace, or ./oft port-branch for a branch", lint.OLD_NAMESPACE)

    def test_the_licence_generator_may_name_the_old_namespace(self):
        # dev/licence/, the shared licence-record generator of OSSV-400, names both namespaces on purpose
        # (nsrename.EXEMPT); the same text anywhere else is still the finding
        mask = 'import re\nMODULE = re.compile(r"(?:OssFuzzTheorems|OSSVerify)\\.")\n'
        with tree() as t:
            self.rename(t)
            t.write("dev/licence/made_from.py", mask)
            self.assertEqual(self.old_names(t), [])
            t.write("dev/other/x.py", mask)
            self.assertEqual(self.old_names(t), ["paths dev/other/x.py: %s" % (lint.OLD_NAMESPACE % "OSSVerify")])

    def test_a_fuzz_target_s_source_copy_may_name_the_old_namespace(self):
        # projects/<p>/<h>/source/ is the harness's own bytes, which the rename leaves alone (nsrename.EXEMPT): a
        # harness that holds the old name as its data is no finding; the same name in the fuzz target's Statements.v
        # or in a proof file is still one
        src = "projects/zlib/checksum_fuzzer/source/checksum_fuzzer.c"
        statements = "projects/zlib/checksum_fuzzer/Statements.v"
        proof = layout.proof_lib_dir("zlib", "checksum_fuzzer", layout.NEW) + "/A.v"
        with tree() as t:
            self.rename(t)
            t.write(src, t.read(src) + '#define NS_DEFAULT "OssFuzzTheorems"\n')
            self.assertEqual(self.old_names(t), [])
            t.write(statements, t.read(statements) + "(* OssFuzzTheorems *)\n")
            t.write(proof, "From OssFuzzTheorems.Core Require Import Shapes.\n")
            want = sorted("paths %s: %s" % (rel, lint.OLD_NAMESPACE % "OSSVerify") for rel in (statements, proof))
            self.assertEqual(sorted(self.old_names(t)), want)

    def test_the_old_namespace_in_a_tree_that_was_not_renamed_is_no_finding(self):
        with tree() as t:
            self.note(t)
            self.assertEqual(self.old_names(t), [])


class StaticAsanPins(unittest.TestCase):
    """lint.static_asan_pins: (field, value, record) of each build record that reads as a mapping, in the order of
    record_units.  A fallback record gives fallback.static_asan.public_commit, each other record
    toolchain.static_asan.commit, whatever the value is.  static_asan_commits keeps only the full commit ids of it."""

    def test_each_record_gives_its_field_and_value_and_static_asan_commits_keeps_the_full_ids(self):
        with tree() as t:
            own = add_build_record(t)
            other = add_build_record(t, "json/fuzzer-parse_bjdata")
            r = t.yaml(other)
            r["fallback"] = {"static_asan": {"internal_commit": "f" * 40, "public_commit": "d0" * 20}}
            t.put_yaml(other, r)
            loaded = facts.load(t.root)
            self.assertEqual(list(lint.static_asan_pins(loaded)),
                             [("fallback.static_asan.public_commit", "d0" * 20, other),
                              ("toolchain.static_asan.commit", "b0" * 20, own)])
            self.assertEqual(lint.static_asan_commits(loaded), ({"b0" * 20: [own]}, {"d0" * 20: [other]}))
            # a value that is no full commit id is given as the record holds it, and static_asan_commits leaves it out
            for value in ("b0b0", "B0" * 20, 12345, None):
                with self.subTest(value=value):
                    r = t.yaml(own)
                    r["toolchain"]["static_asan"]["commit"] = value
                    t.put_yaml(own, r)
                    loaded = facts.load(t.root)
                    self.assertEqual(list(lint.static_asan_pins(loaded))[1:],
                                     [("toolchain.static_asan.commit", value, own)])
                    self.assertEqual(lint.static_asan_commits(loaded), ({}, {"d0" * 20: [other]}))
            # a record that is no YAML mapping gives nothing
            t.write(own, "- a list, not a record\n")
            self.assertEqual(list(lint.static_asan_pins(facts.load(t.root))),
                             [("fallback.static_asan.public_commit", "d0" * 20, other)])


class ProvenanceCitationsAreResolved(Trees, unittest.TestCase):
    """provenance-path (OSSV-289, R7) in a cut tree judges a citation where its path resolves, not where its text
    begins.  TAKEN is a listed fuzz target (taken_from_public): a path in its proofs folder is not refused, whether or
    not a file holds it.  A `..` that takes a citation out of that folder makes it name a file elsewhere, which is
    refused there when no file holds it; the written prefix grants no exemption.  The reverse holds too: a citation
    written under another fuzz target whose `..` lands in TAKEN's proofs folder names a path in TAKEN, and a `..` that
    stays in the folder changes nothing.  The proofs folder is the one of the tree's own layout: a `..` that lands in
    the folder that the other layout names for TAKEN lies in no proofs folder of this tree, which holds no file there,
    and is refused, whichever fuzz target the citation is written under.  Each row writes one file of LIB's fuzz
    target, whose line 3 is the row's line, and says whether the rule refuses it.  CONTROL, a path in no listed fuzz
    target, is refused whatever the rows say, so the test fails while the rule does not run."""
    TAKEN = "zlib/api-driver"
    ELSEWHERE = "projects/zlib/checksum_fuzzer/proofs/lib/Gone.v"
    OLD_LAYOUT = "proofs/zlib/api-driver/lib/Gone.v"
    VIA_DERIVE = "(* copied from %s by derive_y.py *)"
    VIA_FLEET = "(* Modified by Theorem Labs, 2026-11: made from zlib/api-driver %s with its module paths changed. *)"
    ROWS = (
        # the canonical forms of each kind of citation name a path in TAKEN that no file holds: not refused
        ("old", copied("proofs/zlib/api-driver/lib/Gone.v"), False),
        ("new", copied("projects/zlib/api-driver/proofs/lib/Gone.v"), False),
        ("fleet", VIA_FLEET % "lib/Gone.v", False),
        ("derive", VIA_DERIVE % "projects/zlib/api-driver/proofs/lib/Gone.v", False),
        # a `..` that stays in TAKEN's proofs folder
        ("inside", copied("projects/zlib/api-driver/proofs/lib/../Gone.v"), False),
        # a `..` that lands in TAKEN's proofs folder, from a citation written under LIB's fuzz target
        ("lands-in", copied("projects/zlib/checksum_fuzzer/proofs/../../api-driver/proofs/lib/Gone.v"), False),
        ("lands-in-from-lib", copied("lib/../../../api-driver/proofs/lib/Gone.v"), False),
        # a `..` that leaves TAKEN's proofs folder
        ("leaves-for-another-fuzz-target",
         copied("projects/zlib/api-driver/proofs/../../../zlib/checksum_fuzzer/proofs/lib/Gone.v"), True),
        ("leaves-in-the-old-form", copied("proofs/zlib/api-driver/../../zlib/checksum_fuzzer/lib/Gone.v"), True),
        ("leaves-for-its-counterexamples", copied("projects/zlib/api-driver/proofs/../counterexamples/Gone.v"), True),
        ("leaves-the-tree", copied("projects/zlib/api-driver/proofs/../../../../../Gone.v"), True),
        ("leaves-in-the-fleet-form", VIA_FLEET % "lib/../../../../zlib/checksum_fuzzer/proofs/lib/Gone.v", True),
        ("leaves-in-a-derive-line",
         VIA_DERIVE % "projects/zlib/api-driver/proofs/../../../zlib/checksum_fuzzer/proofs/lib/Gone.v", True),
        # a `..` that lands in the folder that the old layout names for TAKEN, which a tree of the new layout does not
        # hold: it lies in no proofs folder of this tree, so no exemption of TAKEN reaches it, as written under LIB's
        # fuzz target, under TAKEN's own, or from LIB's `lib/`
        ("leaves-for-the-old-layout",
         copied("projects/zlib/checksum_fuzzer/proofs/../../../../proofs/zlib/api-driver/lib/Gone.v"), True),
        ("leaves-for-its-old-layout-twin",
         copied("projects/zlib/api-driver/proofs/../../../../proofs/zlib/api-driver/lib/Gone.v"), True),
        ("leaves-for-the-old-layout-from-lib", copied("lib/../../../../../proofs/zlib/api-driver/lib/Gone.v"), True),
    )

    def test_a_citation_is_judged_where_its_path_resolves(self):
        t = self.tree(publish=False)
        t.write("projects/zlib/api-driver/proofs/lib/Other.v", "Definition other := 0.\n")
        for name, line, _ in self.ROWS:
            t.write(LIB + name + ".v", proof(line))
        self.control(t)
        put_entries(t, taken_from_public=[self.TAKEN])
        found = judged(t)
        want = sorted([LIB + "Control.v:3"] + [LIB + name + ".v:3" for name, _, refused in self.ROWS if refused])
        self.assertEqual(wheres(found), want, [str(f) for f in found])
        # the finding reads the citation as the path where it resolves, not as the path that it was written with
        reads = dict.fromkeys(("leaves-for-another-fuzz-target", "leaves-in-the-fleet-form", "leaves-in-a-derive-line"),
                              self.ELSEWHERE)
        reads.update(dict.fromkeys(("leaves-for-the-old-layout", "leaves-for-its-old-layout-twin",
                                    "leaves-for-the-old-layout-from-lib"), self.OLD_LAYOUT))
        for name, path in reads.items():
            with self.subTest(name):
                msg = [f for f in found if f.where == LIB + name + ".v:3"][0].msg
                self.assertIn("read as %s, which" % path, msg)

    def test_no_citation_is_exempt_in_a_tree_with_no_key(self):
        """The same rows in a cut tree whose key lists no fuzz target: every row is refused, the ones that name TAKEN
        and the ones that leave it, so the rows above that pass owe it to the key."""
        t = self.tree(publish=False)
        for name, line, _ in self.ROWS:
            t.write(LIB + name + ".v", proof(line))
        self.control(t)
        put_entries(t)
        found = judged(t)
        want = sorted([LIB + "Control.v:3"] + [LIB + name + ".v:3" for name, _, _ in self.ROWS])
        self.assertEqual(wheres(found), want, [str(f) for f in found])

    def test_a_path_that_resolves_to_a_file_that_the_tree_holds_names_that_file(self):
        """A `..` that resolves to a file of the tree names that file, and is no finding, key or none; one that
        resolves to no file is refused, and the finding reads it as that path."""
        t = self.tree(publish=False)
        t.write(LIB + "Present.v", "Definition present := 0.\n")
        t.write(LIB + "Held.v", proof(copied("lib/../lib/Present.v")))
        t.write(LIB + "Missing.v", proof(copied("lib/../lib/Absent.v")))
        self.control(t)
        put_entries(t)
        found = judged(t)
        self.assertEqual(wheres(found), sorted([LIB + "Control.v:3", LIB + "Missing.v:3"]), [str(f) for f in found])
        missing = [f for f in found if f.where == LIB + "Missing.v:3"][0]
        self.assertIn("read as %sAbsent.v, which" % LIB, missing.msg)

    def test_a_citation_of_a_file_of_the_old_layout_is_judged_in_that_layout(self):
        """The same in a tree of the old layout, whose proofs folders are proofs/<p>/<h>/: a `..` that lands in TAKEN's
        folder there is not refused, and one that lands in the folder that the new layout names for TAKEN lies in no
        proofs folder of the tree, so it is refused and the finding reads it as that path."""
        own = layout.proof_lib_dir("zlib", "checksum_fuzzer", layout.OLD) + "/"
        new = "projects/zlib/api-driver/proofs/lib/Gone.v"
        rows = (("lands-in", "proofs/zlib/checksum_fuzzer/../api-driver/lib/Gone.v", False),
                ("leaves-for-the-new-layout", "proofs/zlib/checksum_fuzzer/../../../" + new, True))
        t = self.tree(publish=False)
        for name, path, _ in rows:
            t.write(own + name + ".v", proof(copied(path)))
        t.write(own + "Control.v", proof(copied("lib/Nowhere.v")))
        put_entries(t, taken_from_public=[self.TAKEN])
        found = judged(t)
        want = sorted([own + "Control.v:3"] + [own + name + ".v:3" for name, _, refused in rows if refused])
        self.assertEqual(wheres(found), want, [str(f) for f in found])
        leaves = [f for f in found if f.where == own + "leaves-for-the-new-layout.v:3"][0]
        self.assertIn("read as %s, which" % new, leaves.msg)


if __name__ == "__main__":
    unittest.main()
