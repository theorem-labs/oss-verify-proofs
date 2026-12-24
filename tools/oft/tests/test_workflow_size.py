"""The guard on the size of the workflow files: the step `no workflow file is over 490,000 bytes, so GitHub still starts
its runs`, in pr.yml's plan job and in workflow-size.yml, run as GitHub runs it.  GitHub starts no run of a workflow file
over 500 KB and shows one failed run with no job, so no check of the change runs and no step can say why (Dispatch issue
OSSV-841: #2907's pr.yml of 515,273 bytes got no run).  The step fails a change while each file still has room, and it
reads only the sizes of the change's own .github/workflows/ files: no tool of the base or of the change runs before it.
workflow-size.yml runs the same text in a workflow of its own, which starts whatever pr.yml's size."""
import os
import subprocess
import tempfile
import unittest

from oft import yamlio
from oft.tests import test_git_guard_workflows as git_guard
from oft.tests.helpers import REPO

PR_YML = os.path.join(REPO, ".github", "workflows", "pr.yml")
SIZE_YML = os.path.join(REPO, ".github", "workflows", "workflow-size.yml")
WORKFLOWS = os.path.dirname(PR_YML)
GUARD = "no workflow file is over 490,000 bytes, so GitHub still starts its runs"
LIMIT = 490000
CHECKOUT = "actions/checkout"
# The guard's final form (OSSV-299 R10, decision 31), which no step calls yet: pr.yml's set is held to SET_LIMIT
SIZE_SCRIPT = os.path.join(REPO, ".github", "scripts", "pr", "plan-workflow-size.sh")
SET_LIMIT = 64000
# the workflow files that pr.yml calls at the layout of #4000 (decision 32), and fetch-drafts.yml, which it calls today
CALLED_AT_4000 = ("pr-check.yml", "pr-after-lint.yml", "pr-after-plan.yml", "pr-drafts.yml", "pr-queue.yml",
                  "fetch-drafts.yml")


def calling(size, *names, form="uses: ./.github/workflows/%s"):
    """The bytes of a workflow file of SIZE bytes whose jobs each call one of NAMES, in FORM."""
    text = ("jobs:\n" + "".join("  j%d:\n    %s\n" % (i, form % n) for i, n in enumerate(names))).encode()
    assert len(text) <= size, (size, text)
    return text + b"#" * (size - len(text))


def parsed_set(root):
    """pr.yml's set under ROOT, read as GitHub reads it: pr.yml and each file a job's `uses:
    ./.github/workflows/<file>` names, parsed, followed until no new file is found."""
    names = ["pr.yml"]
    for name in names:
        for job in (yamlio.load_file(os.path.join(root, name)).get("jobs") or {}).values():
            uses = str(job.get("uses", ""))
            if uses.startswith("./.github/workflows/") and uses.split("/")[-1] not in names:
                names.append(uses.split("/")[-1])
    return names


def workflow(test, path):
    """The workflow file at PATH, loaded.  Only a tree with no .github/workflows/ at all skips the test (the runner
    image, which runs these tests, holds only tools/oft); a tree that has the folder and not the file fails it, so a
    deleted workflow-size.yml is a failure and not a skip."""
    if not os.path.isdir(WORKFLOWS):
        test.skipTest("no .github/workflows/ beside tools/oft")
    test.assertTrue(os.path.isfile(path), "no %s" % os.path.relpath(path, REPO))
    return yamlio.load_file(path)


def run_guard(step, files, folder=True, links=()):
    """STEP's run text, run as `shell: bash` runs it, in a workspace whose head/.github/workflows/ holds FILES ({name:
    size in bytes, or the bytes themselves}) and LINKS ((name, target) symbolic links); with FOLDER false there is no
    head/ at all.  (exit status, output)."""
    with tempfile.TemporaryDirectory() as work:
        where = os.path.join(work, "head", ".github", "workflows")
        if folder:
            os.makedirs(where)
        for name, body in files.items():
            with open(os.path.join(where, name), "wb") as f:
                f.write(b"#" * body if isinstance(body, int) else body)
        for name, target in links:
            os.symlink(target, os.path.join(where, name))
        script = os.path.join(work, "guard.sh")
        with open(script, "w") as f:
            f.write(step["run"])
        done = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", script], cwd=work,
                              capture_output=True, text=True, env={"PATH": os.environ["PATH"]})
        return done.returncode, done.stdout + done.stderr


def guard_of(test, steps, where):
    found = [i for i, s in enumerate(steps) if s.get("name") == GUARD]
    test.assertEqual(len(found), 1, "%s has one step %r" % (where, GUARD))
    return found[0]


class EachForm:
    """The guard's verdicts that its limits do not decide, for the step self.step: pr.yml's step and workflow-size.yml's
    give them, and so does the script of its final form, which holds each file outside pr.yml's set to 490,000 too."""

    def test_every_file_over_the_limit_is_named_before_it_fails(self):
        rc, out = run_guard(self.step, {"pr.yml": 5, "a.yml": LIMIT + 1, "b.yml": LIMIT + 2})
        self.assertEqual(rc, 1, out)
        self.assertIn(".github/workflows/a.yml is 490001 bytes", out)
        self.assertIn(".github/workflows/b.yml is 490002 bytes", out)

    def test_an_upper_case_suffix_and_a_dotfile_are_measured_too(self):
        for name in ("UPPER.YML", "UPPER.YAML", "Mixed.Yml", ".hidden.yml"):
            with self.subTest(file=name):
                rc, out = run_guard(self.step, {"pr.yml": 5, name: LIMIT + 1})
                self.assertEqual(rc, 1, out)
                self.assertIn(".github/workflows/%s is 490001 bytes" % name, out)

    def test_a_file_that_is_no_workflow_is_not_measured(self):
        rc, out = run_guard(self.step, {"pr.yml": 5, "notes.md": LIMIT + 1, "x.yml.bak": LIMIT + 1})
        self.assertEqual(rc, 0, out)
        self.assertIn("each of the 1 workflow files", out)

    def test_a_workflow_that_is_a_symbolic_link_fails_rather_than_going_unmeasured(self):
        """A link (pr.yml itself, or any other workflow name) is neither measured as a file nor skipped: the step fails
        and names it."""
        for name in ("pr.yml", "other.YML"):
            with self.subTest(file=name):
                files = {"real.txt": 5} if name == "pr.yml" else {"pr.yml": 5, "real.txt": 5}
                rc, out = run_guard(self.step, files, links=[(name, "real.txt")])
                self.assertEqual(rc, 1, out)
                self.assertIn("::error file=.github/workflows/%s::.github/workflows/%s is a symbolic link" % (name, name),
                              out)

    def test_a_checkout_with_no_pr_yml_fails_rather_than_measuring_nothing(self):
        """No head/ at all, an empty workflows folder, or one without pr.yml: the checkout is not the tree it should be,
        and a pass would say nothing."""
        for case, files, folder in (("no head/", {}, False), ("an empty folder", {}, True),
                                    ("no pr.yml", {"other.yml": 5}, True)):
            with self.subTest(case=case):
                rc, out = run_guard(self.step, files, folder)
                self.assertEqual(rc, 1, out)
                self.assertIn("::error::head/.github/workflows/pr.yml is not there", out)


class Boundary(EachForm):
    """The guard's verdicts at its limit of 490,000, for the step self.step."""

    def test_a_file_of_exactly_the_limit_passes(self):
        rc, out = run_guard(self.step, {"pr.yml": LIMIT, "other.yml": 10, "third.yaml": LIMIT})
        self.assertEqual(rc, 0, out)
        self.assertIn("each of the 3 workflow files is 490000 bytes or less", out)

    def test_one_byte_over_the_limit_fails_and_names_the_file(self):
        for name in ("pr.yml", "big.yaml"):
            with self.subTest(file=name):
                rc, out = run_guard(self.step, {"pr.yml": 5, name: LIMIT + 1, "small.yml": 100})
                self.assertEqual(rc, 1, out)
                self.assertIn("::error file=.github/workflows/%s::.github/workflows/%s is 490001 bytes, over 490000"
                              % (name, name), out)
                self.assertNotIn("small.yml", out)

    def test_bytes_are_counted_not_characters(self):
        """245,000 'é' are 490,000 bytes in UTF-8: they pass, and one byte more fails."""
        rc, out = run_guard(self.step, {"pr.yml": "é".encode() * 245000})
        self.assertEqual(rc, 0, out)
        rc, out = run_guard(self.step, {"pr.yml": "é".encode() * 245000 + b"#"})
        self.assertEqual(rc, 1, out)
        self.assertIn(".github/workflows/pr.yml is 490001 bytes", out)

    def test_the_step_takes_no_input_but_the_files(self):
        """Nothing can skip it, and GitHub fills nothing into its text."""
        self.assertEqual(set(self.step), {"name", "run"})
        self.assertNotIn("${{", self.step["run"])


class PlanJobGuard(Boundary, unittest.TestCase):
    def setUp(self):
        self.steps = workflow(self, PR_YML)["jobs"]["plan"]["steps"]
        self.index = guard_of(self, self.steps, "pr.yml's plan job")
        self.step = self.steps[self.index]

    def test_this_tree_s_workflow_files_are_within_the_limit(self):
        for name in sorted(os.listdir(WORKFLOWS)):
            if name.lower().endswith((".yml", ".yaml")):
                with self.subTest(file=name):
                    self.assertLessEqual(os.path.getsize(os.path.join(WORKFLOWS, name)), LIMIT)


class OwnWorkflowGuard(Boundary, unittest.TestCase):
    """workflow-size.yml: the guard that still runs once pr.yml is past the limit, so main's required checks name it."""

    def setUp(self):
        self.doc = workflow(self, SIZE_YML)
        self.job = self.doc["jobs"]["workflow-size"]
        self.steps = self.job["steps"]
        self.index = guard_of(self, self.steps, "workflow-size.yml")
        self.step = self.steps[self.index]

    def test_it_runs_the_same_text_as_pr_yml_s_guard(self):
        plan = workflow(self, PR_YML)["jobs"]["plan"]["steps"]
        self.assertEqual(self.step["run"], plan[guard_of(self, plan, "pr.yml's plan job")]["run"])

    def test_it_starts_on_every_pull_request_and_merge_queue_group_and_runs_as_pr_yml_s_steps_run(self):
        on = self.doc.get("on", self.doc.get(True))
        self.assertEqual(set(on), {"pull_request", "merge_group"})
        self.assertEqual(on["pull_request"]["types"], ["opened", "synchronize", "reopened", "ready_for_review"])
        self.assertEqual(self.doc["permissions"], {"contents": "read"})
        self.assertEqual(self.doc["defaults"], {"run": {"shell": "bash"}})
        self.assertNotIn("if", self.job)

    def test_it_checks_out_only_the_candidate_tree_s_workflows_and_nothing_else_runs(self):
        """The stall guard first (test_git_guard_workflows holds its one form), then the commit GitHub checks out for
        the event (no ref), only .github/workflows/, with no credentials left in it; and the one other step is the
        guard on the size."""
        self.assertEqual(len(self.steps), 3)
        self.assertEqual(self.steps[0], git_guard.START)
        checkout = self.steps[1]
        self.assertEqual(checkout["uses"].split("@")[0], CHECKOUT)
        self.assertEqual(checkout["uses"].split("@")[1].split()[0], self.pinned_checkout())
        self.assertEqual(checkout["with"], {"path": "head", "persist-credentials": False, "filter": "blob:none",
                                            "sparse-checkout-cone-mode": False,
                                            "sparse-checkout": "/.github/workflows/\n"})
        self.assertEqual(self.index, 2)

    def pinned_checkout(self):
        """The commit pr.yml pins actions/checkout to."""
        pins = {s["uses"].split("@")[1] for j in workflow(self, PR_YML)["jobs"].values() for s in j.get("steps", [])
                if s.get("uses", "").startswith(CHECKOUT + "@")}
        self.assertEqual(len(pins), 1, pins)
        return pins.pop()


class SetGuardScript(EachForm, unittest.TestCase):
    """.github/scripts/pr/plan-workflow-size.sh, the guard in the form R10 of OSSV-299 gives it (decision 31), run as a
    step's call runs it: pr.yml's set (pr.yml and each workflow file that a `uses: ./.github/workflows/<file>` line of
    a file of the set names, followed until no new file is found) is held to 64,000 bytes a file, and every other
    workflow file to 490,000.  A line outside a comment that names ./.github/workflows/ in a form this reading does
    not read fails it, since it may be a call whose file would be left out of the set; so do a link, a called file
    that is not there and a checkout with no pr.yml.  No step calls it before #4000, whose pr.yml is under 64,000:
    this tree's pr.yml is over it."""

    def setUp(self):
        if not os.path.isdir(WORKFLOWS):
            self.skipTest("no .github/workflows/ beside tools/oft")
        with open(SIZE_SCRIPT, encoding="utf-8") as f:
            self.step = {"run": f.read()}

    def over_set(self, name, size):
        return ("::error file=.github/workflows/%s::.github/workflows/%s is %d bytes, over 64000, the limit for pr.yml "
                "and each workflow file it calls (GitHub's cap is 500 KB), so move text out of it" % (name, name, size))

    def over_other(self, name, size):
        return ("::error file=.github/workflows/%s::.github/workflows/%s is %d bytes, over 490000: GitHub starts no "
                "run of a workflow file over 500 KB, so move text out of it" % (name, name, size))

    def passed(self, n, called):
        return ("each of the %d workflow files is 490000 bytes or less, and each of pr.yml's set (%s) 64000 bytes or "
                "less" % (n, " ".join(called)))

    def test_a_tree_of_the_layout_of_4000_passes(self):
        """pr.yml and each file it calls at 64,000 bytes or under, and the other workflow files over 64,000 and
        under 490,000: release-check.yml calls fetch-drafts.yml too, and is in no set for it."""
        files = {"pr.yml": calling(60000, *CALLED_AT_4000), "review.lock.yml": 139804,
                 "release-check.yml": calling(109828, "fetch-drafts.yml")}
        files.update({name: SET_LIMIT for name in CALLED_AT_4000})
        rc, out = run_guard(self.step, files)
        self.assertEqual(rc, 0, out)
        self.assertIn(self.passed(len(files), ("pr.yml",) + CALLED_AT_4000), out)

    def test_a_file_of_the_set_one_byte_over_64000_fails_and_names_its_bytes_its_limit_and_github_s_cap(self):
        for name in ("pr.yml", "pr-after-lint.yml", "fetch-drafts.yml"):
            with self.subTest(file=name):
                files = {"pr.yml": calling(60000, *CALLED_AT_4000)}
                files.update({n: 100 for n in CALLED_AT_4000})
                files[name] = calling(SET_LIMIT + 1, *CALLED_AT_4000) if name == "pr.yml" else SET_LIMIT + 1
                rc, out = run_guard(self.step, files)
                self.assertEqual(rc, 1, out)
                self.assertIn(self.over_set(name, SET_LIMIT + 1), out)
                self.assertEqual(out.count("::error"), 1, out)

    def test_the_set_is_followed_through_each_file_it_calls_and_no_other(self):
        """pr.yml calls a.yml, which calls b.yml, which calls a.yml again and itself: all three are the set.  c.yml,
        which no file of the set calls, and d.yml, which only c.yml calls, keep 490,000."""
        files = {"pr.yml": calling(100, "a.yml"), "a.yml": calling(100, "b.yml"),
                 "b.yml": calling(SET_LIMIT + 1, "a.yml", "b.yml"), "c.yml": calling(400000, "d.yml"), "d.yml": 400000}
        rc, out = run_guard(self.step, files)
        self.assertEqual(rc, 1, out)
        self.assertIn(self.over_set("b.yml", SET_LIMIT + 1), out)
        self.assertEqual(out.count("::error"), 1, out)
        files["b.yml"] = calling(SET_LIMIT, "a.yml", "b.yml")
        rc, out = run_guard(self.step, files)
        self.assertEqual(rc, 0, out)
        self.assertIn(self.passed(5, ("pr.yml", "a.yml", "b.yml")), out)

    def test_every_other_workflow_file_keeps_490000(self):
        """A file outside the set passes at 490,000 and fails one byte over, by GitHub's cap; a file that both pr.yml
        and a file outside the set call is in the set (release-check.yml and V, decision 31)."""
        rc, out = run_guard(self.step, {"pr.yml": 100, "other.YAML": LIMIT})
        self.assertEqual(rc, 0, out)
        rc, out = run_guard(self.step, {"pr.yml": 100, "other.YAML": LIMIT + 1})
        self.assertEqual(rc, 1, out)
        self.assertIn(self.over_other("other.YAML", LIMIT + 1), out)
        rc, out = run_guard(self.step, {"pr.yml": calling(100, "v.yml"), "release-check.yml": calling(109828, "v.yml"),
                                        "v.yml": SET_LIMIT + 1})
        self.assertEqual(rc, 1, out)
        self.assertIn(self.over_set("v.yml", SET_LIMIT + 1), out)
        self.assertEqual(out.count("::error"), 1, out)

    def test_a_uses_of_the_workflows_folder_this_step_does_not_read_fails(self):
        """Quoted, with two spaces, with a space, a / or a # right after the name, any other character after it, the
        read form only at the end of the line (after a quoted call, or in a run text), a quoted key, a space before the
        colon, or the path on the line after its `uses:`: the file it names would be left out of the set, so the step
        fails and names the line (for the last, the path's), in pr.yml and in a file it calls.  The form it reads
        passes, with a comment or blank space after it, and its name is the one it reads (a call that its comment names
        is none); a comment is no call, even of a file that is not there; a reusable workflow of another repository is
        no call of this folder, and a file outside the set is not read."""
        for form in ('uses: "./.github/workflows/%s"', "uses: './.github/workflows/%s'",
                     "uses:  ./.github/workflows/%s", "uses: ./.github/workflows/%s x",
                     "uses: ./.github/workflows/sub/%s", "uses: ./.github/workflows/%s#x",
                     "uses: ./.github/workflows/%s}",
                     'uses: "./.github/workflows/%s"  # was uses: ./.github/workflows/a.yml',
                     "run: echo uses: ./.github/workflows/%s", '"uses": ./.github/workflows/%s',
                     "uses :  ./.github/workflows/%s", "uses:\n      ./.github/workflows/%s"):
            for where, text, line in (("pr.yml", "jobs:\n  a:\n    uses: ./.github/workflows/a.yml\n  b:\n    %s\n", 5),
                                      ("a.yml", "jobs:\n  b:\n    %s\n", 3)):
                with self.subTest(form=form, file=where):
                    files = {"pr.yml": calling(100, "a.yml"), "a.yml": 100, "b.yml": SET_LIMIT + 1}
                    files[where] = (text % (form % "b.yml")).encode()
                    at = line + form.count("\n")  # the line of the path
                    rc, out = run_guard(self.step, files)
                    self.assertEqual(rc, 1, out)
                    self.assertIn("::error file=.github/workflows/%s,line=%d::.github/workflows/%s line %d has a uses: "
                                  "of ./.github/workflows/ that this step does not read" % (where, at, where, at),
                                  out)
                    self.assertEqual(out.count("::error"), 1, out)
        for form in ("uses: ./.github/workflows/%s", "uses: ./.github/workflows/%s  # a comment",
                     "uses: ./.github/workflows/%s \t",
                     "uses: ./.github/workflows/%s  # was uses: ./.github/workflows/b.yml"):
            with self.subTest(read=form):
                rc, out = run_guard(self.step, {"pr.yml": calling(100, "a.yml", form=form), "a.yml": 100,
                                                "b.yml": SET_LIMIT + 1})
                self.assertEqual(rc, 0, out)
                self.assertIn(self.passed(3, ("pr.yml", "a.yml")), out)
        for comment in ("#    uses: ./.github/workflows/old.yml", "    # uses: ./.github/workflows/old.yml"):
            with self.subTest(comment=comment):
                text = "jobs:\n  a:\n    uses: ./.github/workflows/a.yml\n#  old:\n%s\n" % comment
                rc, out = run_guard(self.step, {"pr.yml": text.encode(), "a.yml": 100})
                self.assertEqual(rc, 0, out)
                self.assertIn(self.passed(2, ("pr.yml", "a.yml")), out)
        rc, out = run_guard(self.step, {"pr.yml": calling(200, "x.yml", form="uses: org/repo/.github/workflows/%s@v1"),
                                        "other.yml": calling(100, "a.yml", form='uses: "./.github/workflows/%s"')})
        self.assertEqual(rc, 0, out)
        self.assertIn(self.passed(2, ("pr.yml",)), out)

    def test_a_called_file_that_is_not_there_fails(self):
        rc, out = run_guard(self.step, {"pr.yml": calling(100, "gone.yml")})
        self.assertEqual(rc, 1, out)
        self.assertIn("::error file=.github/workflows/pr.yml::.github/workflows/pr.yml calls "
                      ".github/workflows/gone.yml, which is not there", out)

    def test_a_called_file_that_is_a_symbolic_link_fails_rather_than_going_unmeasured(self):
        """A file that pr.yml calls, as pr.yml itself and any other workflow file (EachForm): the step fails and names
        it."""
        rc, out = run_guard(self.step, {"pr.yml": calling(100, "a.yml"), "real.txt": 5}, links=[("a.yml", "real.txt")])
        self.assertEqual(rc, 1, out)
        self.assertIn("::error file=.github/workflows/a.yml::.github/workflows/a.yml is a symbolic link", out)

    def test_this_tree_s_set_is_the_one_github_reads_and_each_file_over_its_limit_is_refused(self):
        """This tree's workflow files: the set this step reads is pr.yml's set as the parsed jobs' `uses:` give it,
        and the step refuses exactly each file of it over 64,000 bytes
        (this tree's pr.yml before #4000) and each other file over 490,000.  With each file of the set cut to its
        lines that hold `uses:`, it passes and names that set."""
        files = {}
        for name in sorted(os.listdir(WORKFLOWS)):
            if name.lower().endswith((".yml", ".yaml")):
                with open(os.path.join(WORKFLOWS, name), "rb") as f:
                    files[name] = f.read()
        called = parsed_set(WORKFLOWS)
        want = sorted([self.over_set(n, len(files[n])) for n in called if len(files[n]) > SET_LIMIT]
                      + [self.over_other(n, len(b)) for n, b in files.items() if n not in called and len(b) > LIMIT])
        rc, out = run_guard(self.step, files)
        self.assertEqual((rc, sorted(line for line in out.splitlines() if line.startswith("::error"))),
                         (1 if want else 0, want), out)
        for name in called:
            files[name] = b"".join(line for line in files[name].splitlines(keepends=True) if b"uses:" in line)
        rc, out = run_guard(self.step, files)
        self.assertEqual(rc, 0, out)
        self.assertIn(self.passed(len(files), called), out)



class PlanJobGuardRunsFirst(unittest.TestCase):
    def test_the_guard_measures_the_head_checkout_before_the_base_or_any_tool_runs(self):
        """pr.yml's plan job, run step by step as far as the guard: the checkout of the head into head/ has run, and the
        base step, and every step that runs a tool of the base or of the change, has not, so the guard's verdict is the
        first and reads the change's own files alone (an oversized one fails it there)."""
        steps = workflow(self, PR_YML)["jobs"]["plan"]["steps"]
        guard = guard_of(self, steps, "pr.yml's plan job")
        ran, tree = [], None
        for s in steps[:guard]:
            w = s.get("with") or {}
            if s.get("uses", "").split("@")[0] == CHECKOUT:
                tree = w.get("path") if "ref" not in w else tree
            ran.append(s.get("id") or s.get("name") or s.get("uses"))
        self.assertEqual(tree, "head", "the guard runs before the head's checkout into head/")
        self.assertNotIn("base", ran)
        self.assertNotIn("plan", ran)
        status, out = run_guard(steps[guard], {"pr.yml": LIMIT + 1})
        self.assertNotEqual(status, 0, out)
        self.assertIn("pr.yml", out)


if __name__ == "__main__":
    unittest.main()
