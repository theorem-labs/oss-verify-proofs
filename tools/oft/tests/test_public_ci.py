"""What .github/workflows/public-ci.yml, which decides a merge in the public repository, does there and here: its steps
run on a real git repository, and on stand-ins of Docker, of the planner and of the checker."""
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest

from oft import dependencies, layout, release_tree, yamlio
from oft.tests.helpers import INTERNAL, PUBLIC, REPO, gh_evaluate, gh_render, gh_text, git, git_commit, git_repo
from oft.tests.stale_base import FEEDS_THE_CHECKS

TEST_DATA = (
    "/.github/workflows/public-ci.yml",
    "/tools/oft/ci/check-units.sh",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_EXISTS = ("/.github/workflows/fetch-drafts.yml",)
TEST_NAMED = (".", "/.gitattributes", "/.github", "/oft", "/projects", "/release.yaml", "/tests", "/tools",
              "/tools/oft/check.py", "/workflow_steps/main_gate.py")
NO_ACTION_SKIP_REASONS = ("no .github/workflows/public-ci.yml beside tools/oft", "jq is not installed")
WORKFLOW = os.path.join(REPO, ".github", "workflows", "public-ci.yml")
# a job that a `needs.<job>` expression names, and a job's call of a workflow of its own repository
NEEDS_JOB = re.compile(r"\bneeds\.([A-Za-z_][\w-]*)")
CALL = re.compile(r"\./(\.github/workflows/[^@\s]+)")
IDLE = [{"index": 0}]
# the runners that the public repository has
HOSTED = {"ubuntu-24.04", "ubuntu-24.04-16core"}
BASE = "b" * 40


def runs(item, scope, ok=True, cancelled=False):
    """Whether ITEM, a job or a step, runs over SCOPE, by its `if`, which may stand without its ${{ }}: OK says whether
    what it needs passed, CANCELLED whether the run was cancelled."""
    condition = str(item.get("if", "true"))
    if not re.search(r"\b(success|failure|always|cancelled)\(\)", condition) and (not ok or cancelled):
        return False   # GitHub puts success() in front of a condition that asks for no state
    return bool(gh_evaluate(condition if "${{" in condition else "${{ %s }}" % condition, scope, ok, cancelled))


def event(name, head=PUBLIC, ref="change", author="NONE"):
    """GitHub's context of a push, or of a pull request from HEAD's branch REF by an author of the association AUTHOR."""
    pull = {"number": 7, "head": {"repo": {"full_name": head}}, "author_association": author}
    return {"event_name": name, "repository": PUBLIC, "head_ref": ref if name == "pull_request" else "",
            "event": {"pull_request": pull} if name == "pull_request" else {}, "token": "the-token"}


PUSH, FORK, OWN = event("push"), event("pull_request", "someone/fork"), event("pull_request")
RELEASE, MEMBER = event("pull_request", ref="release/1.2"), event("pull_request", "someone/fork", author="MEMBER")


def refused_by_github(text, carried):
    """What makes TEXT, a workflow, one that GitHub refuses to run: each job that it names as a need and does not
    define, and each workflow of its own repository that it calls and for which carried(its path) is false."""
    jobs = yamlio.load(text)["jobs"]
    named, calls = set(NEEDS_JOB.findall(text)), set()
    for job in jobs.values():
        needs = job.get("needs") or []
        named.update([needs] if isinstance(needs, str) else needs)
        calls.update(CALL.findall(str(job.get("uses") or "")))
    return (["it names the job %s, which it does not define" % j for j in sorted(named - set(jobs))]
            + ["it calls %s, which the release does not carry" % p for p in sorted(calls) if not carried(p)])


class RefusedByGitHub(unittest.TestCase):
    def test_a_job_it_lacks_and_a_workflow_the_release_lacks_are_each_named(self):
        text = ("jobs:\n"
                "  plan:\n    runs-on: ubuntu-24.04\n"
                "  model:\n    needs: [plan, lint]\n    uses: ./.github/workflows/model.yml\n"
                "  drafts:\n    needs: plan\n    uses: ./.github/workflows/drafts.yml\n"
                "  gate:\n    needs: [plan]\n    if: ${{ needs.gone.result != 'x' }}\n    runs-on: ubuntu-24.04\n")
        self.assertEqual(refused_by_github(text, lambda rel: rel == ".github/workflows/drafts.yml"),
                         ["it names the job gone, which it does not define",
                          "it names the job lint, which it does not define",
                          "it calls .github/workflows/model.yml, which the release does not carry"])


class PublicCi(unittest.TestCase):
    def setUp(self):
        if not os.path.isfile(WORKFLOW):
            self.skipTest("no .github/workflows/public-ci.yml beside tools/oft")
        self.text = Path(WORKFLOW).read_text(encoding="utf-8")
        self.doc = yamlio.load(self.text)
        self.jobs = self.doc["jobs"]
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.bin, self.runner = self.tmp / "bin", self.tmp / "runner"
        self.bin.mkdir()
        self.runner.mkdir()

    def program(self, name, text):
        path = self.bin / name
        path.write_text("#!/bin/bash\n" + text)
        path.chmod(0o755)

    def step(self, job, name, **scope):
        """The run of JOB's step NAME over SCOPE: (its exit, its standard output, its errors)."""
        step = next(s for s in self.jobs[job]["steps"] if s.get("name") == name)
        scope = {"runner": {"temp": str(self.runner)}, **scope}
        github = scope["github"] = {**scope.get("github", FORK), "workspace": str(self.tmp)}
        env = {k: v for k, v in os.environ.items() if not k.startswith("GITHUB_")}   # those of a run that this test is in
        env |= {"PATH": "%s:%s" % (self.bin, os.environ["PATH"]), "RUNNER_TEMP": str(self.runner),
               "GITHUB_WORKSPACE": str(self.tmp), "GITHUB_OUTPUT": str(self.tmp / "output"),
               "GITHUB_STEP_SUMMARY": str(self.tmp / "summary"), "GITHUB_REPOSITORY": PUBLIC,
               "GITHUB_EVENT_NAME": github["event_name"], "KIND": gh_evaluate(self.doc["env"]["KIND"], scope)}
        for given in (self.jobs[job].get("env"), step.get("env")):
            env.update({k: gh_text(gh_render(v, scope)) for k, v in (given or {}).items()})
        r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", step["run"]], cwd=self.tmp,
                           env=env, capture_output=True, text=True)
        return r.returncode, r.stdout, r.stderr

    def calls(self):
        """What the stand-ins wrote down of their calls, which it forgets."""
        path = self.tmp / "calls"
        lines = path.read_text().splitlines() if path.exists() else []
        path.unlink(missing_ok=True)
        return lines

    def test_github_can_run_it_in_a_release(self):
        def carried(rel):
            return os.path.isfile(os.path.join(REPO, rel)) and rel not in release_tree.INTERNAL
        self.assertEqual(refused_by_github(self.text, carried), [])

    def test_no_job_of_it_runs_in_this_repository(self):
        for name, job in self.jobs.items():
            with self.subTest(job=name):
                self.assertEqual([runs(job, {"github": {"repository": r}}) for r in (PUBLIC, INTERNAL)], [True, False])
        names = [gh_render(self.jobs["gate"]["name"], {"github": {"repository": r}}) for r in (PUBLIC, INTERNAL)]
        self.assertEqual((names[0], names[1] == "main-gate"), ("main-gate", False))

    def test_the_gate_asks_for_every_other_job(self):
        others = sorted(set(self.jobs) - {"gate"})
        self.assertEqual(sorted(self.jobs["gate"]["needs"]), others)
        [asked] = re.findall(r"--needed (\S+)\)", self.jobs["gate"]["steps"][-1]["run"])
        self.assertEqual(sorted(asked.split(",")), others)

    def test_the_gate_judges_every_run_but_a_cancelled_one_of_a_pull_request(self):
        for github in (PUSH, FORK, OWN):
            for ok, cancelled in ((True, False), (False, False), (True, True), (False, True)):
                with self.subTest(event=github["event_name"], passed=ok, cancelled=cancelled):
                    self.assertEqual(runs(self.jobs["gate"], {"github": github}, ok, cancelled),
                                     github is PUSH or not cancelled)
        self.assertFalse(runs(self.jobs["gate"], {"github": {**PUSH, "repository": INTERNAL}}))

    def test_no_failure_of_it_passes(self):
        for name, job in self.jobs.items():
            for part in (job, *job["steps"]):
                with self.subTest(job=name, step=part.get("name")):
                    self.assertFalse(part.get("continue-on-error"))

    def test_each_job_has_a_runner_that_the_public_repository_has(self):
        for name, job in self.jobs.items():
            for leg in (IDLE[0], {"index": 0, "units": "p/a"}):
                with self.subTest(job=name, leg=leg):
                    self.assertIn(gh_render(job["runs-on"], {"github": PUSH, "matrix": {"job": leg}}), HOSTED)

    def test_the_base_s_tools_lint_the_change_and_plan_its_checks(self):
        """Each step gives its tool's exit, and the tool is the base's."""
        self.program("python", 'echo "$PYTHONPATH $*" >> %s\nexit 3\n' % (self.tmp / "calls"))
        tools, base = self.tmp / "base" / "tools", {"steps": {"base": {"outputs": {"base": BASE}}}}
        plan = "-m oft --root head plan --pr-kind contributor --base %s --max-jobs 20" % BASE
        lint = ("-m oft --root head lint --changed {0}/changed.txt --pr-kind contributor --changed-only {1} --base {2} "
                "--pending-base {2}").format(self.runner, BASE, self.tmp / "base")
        for name, asked in (("lint, by the base's rules", lint),
                            ("generated files equal their rendering",
                             "-m oft --root head generate --check --skip-shared"),
                            ("the fuzz targets that the job check checks", plan)):
            with self.subTest(step=name):
                code, said, error = self.step("lint", name, **base)
                self.assertEqual((code, self.calls()), (3, ["%s %s" % (tools, asked)]), error)

    def test_a_base_that_moved_reruns_it_wherever_it_runs_a_program_of_the_base(self):
        used = set(re.findall(r"\bbase/([\w./-]+)", self.text))
        self.assertIn("workflow_steps/main_gate.py", used)
        for path in sorted(used):
            with self.subTest(path):
                self.assertTrue(any(re.match(row, path + "/") for row, _ in FEEDS_THE_CHECKS))

    def test_who_may_change_what(self):
        for github, kind in ((PUSH, "release"), (RELEASE, "release"), (OWN, "maintainer"), (MEMBER, "maintainer"),
                             (event("pull_request", "someone/fork", "release/1.2"), "contributor"),
                             (event("pull_request", "someone/fork", "release/1.2", "MEMBER"), "maintainer"),
                             (event("pull_request", "someone/fork", author="CONTRIBUTOR"), "contributor")):
            with self.subTest(github=github):
                self.assertEqual(gh_evaluate(self.doc["env"]["KIND"], {"github": github}), kind)

    @unittest.skipUnless(shutil.which("jq"), "jq is not installed")
    def test_a_pull_request_s_fuzz_targets_are_checked_and_a_contributor_s_once_it_has_the_label_check(self):
        """A release's and a push's are not planned.  LABELS are the pull request's as the API gives them, None where it
        gives no answer, and WANT the legs, None where the step fails."""
        planned = [{"index": 0, "units": "p/a"}, {"index": 1, "units": "p/b"}]
        labels = self.tmp / "labels.json"
        self.program("sleep", "")
        self.program("gh", 'echo "gh $2" >> %s\n[ -e %s ] || exit 1\nexec jq -r "$4" < %s\n'
                     % (self.tmp / "calls", labels, labels))
        ask, waits, unread = "gh repos/%s/pulls/7" % PUBLIC, "adds the label check", "could not be read"
        for github, jobs, given, want, asked, why in (
                (FORK, planned, ["other", "Check"], planned, 1, ""), (FORK, planned, [], None, 1, waits),
                (FORK, planned, ["do-not-merge", "checked"], None, 1, waits), (FORK, planned, None, None, 3, unread),
                (FORK, [], None, IDLE, 0, ""), (MEMBER, planned, None, planned, 0, ""),
                (OWN, planned, None, planned, 0, ""), (OWN, [], None, IDLE, 0, ""),
                (RELEASE, planned, None, IDLE, 0, ""), (PUSH, planned, None, IDLE, 0, "")):
            with self.subTest(github=github, jobs=jobs, labels=given):
                plan = json.dumps({"units": [j["units"] for j in jobs], "jobs": jobs})
                self.program("python", "echo %s\n" % shlex.quote(plan))
                labels.unlink(missing_ok=True)
                if given is not None:
                    labels.write_text(json.dumps({"labels": [{"name": name} for name in given]}))
                (self.tmp / "output").unlink(missing_ok=True)
                code, said, error = self.step("lint", "the fuzz targets that the job check checks", github=github,
                                              steps={"base": {"outputs": {"base": BASE}}})
                self.assertEqual((code, self.calls()), (0 if want else 1, [ask] * asked), said + error)
                self.assertIn(why, said)
                if want:
                    name, legs = (self.tmp / "output").read_text().split("=", 1)
                    self.assertEqual((name, json.loads(legs)), ("legs", want))

    def test_an_idle_leg_does_nothing(self):
        for leg, wanted in ((IDLE[0], False), ({"index": 0, "units": "p/a"}, True)):
            for step in self.jobs["check"]["steps"]:
                with self.subTest(leg=leg, step=step.get("name") or step.get("uses")):
                    self.assertEqual(runs(step, {"matrix": {"job": leg}}), wanted)

    def lay(self, change):
        """The step that lays CHANGE, {path: text, None for a file that goes, or a Path for a link}, over a base."""
        unit, model = "projects/p/h/", dependencies.ROOTS[0] + "/"
        self.base = {path: "base\n" for path in (
            model + "Gone.v", model + "M.v", unit + "Statements.v", unit + "harness.yaml", unit + "proofs/s/Proof.v",
            unit + "proofs/gone/Proof.v", unit + "findings/f/finding.yaml", "tools/oft/check.py")}
        shutil.rmtree(self.tmp / "head", True)
        shutil.rmtree(self.tmp / "base", True)
        head = self.tmp / "head"
        for rel, text in self.base.items():
            (head / rel).parent.mkdir(parents=True, exist_ok=True)
            (head / rel).write_text(text)
        git_repo(str(head))
        git(str(head), "worktree", "add", "-q", "--detach", str(self.tmp / "base"), "HEAD")
        for rel, text in change.items():
            path = head / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            if text is None:
                path.unlink()
            elif isinstance(text, Path):
                path.unlink(missing_ok=True)
                path.symlink_to(text)
            else:
                if path.is_dir():
                    path.rmdir()
                path.write_text(text)
        git(str(head), "add", "-A")
        git(str(head), "commit", "-qm", "change")
        (self.runner / "tools").unlink(missing_ok=True)
        (self.runner / "tools").symlink_to(os.path.dirname(os.path.dirname(layout.__file__)))
        # the stand-in renders nothing, and says what it was asked
        self.program("python", 'case "$*" in "-m oft "*) echo "asked: $*" ;; *) exec %s "$@" ;; esac\n' % sys.executable)
        return self.step("check", "the change's own files in the base's tree, and its generated files again")

    def laid(self):
        root = self.tmp / "base"
        return {str(p.relative_to(root)): p.read_text() for p in root.rglob("*") if p.is_file() and p.name != ".git"}

    def test_a_change_brings_its_proofs_counterexamples_findings_and_model_and_nothing_else(self):
        unit, model = "projects/p/h/", dependencies.ROOTS[0] + "/"
        odd = unit + "counterexamples/s/a [name]* \u00fc.v"
        taken = {unit + "proofs/s/Proof.v": "change\n", unit + "proofs/new/Proof.v": "change\n", odd: "change\n",
                 unit + "proofs/gone/Proof.v": None, "projects/p/unpatched.yaml": "change\n",
                 model + "M.v": "change\n", model + "Gone.v": None}
        left = {unit + "Statements.v": "change\n", unit + "harness.yaml": None, "tools/oft/check.py": "change\n",
                "release.yaml": "change\n"}
        code, said, error = self.lay({**taken, **left})
        self.assertEqual((code, said), (0, "asked: -m oft --root base generate\n"), error)
        self.assertEqual(self.laid(), {rel: text for rel, text in {**self.base, **taken}.items() if text is not None})

    def test_a_change_without_a_proof_and_one_that_makes_a_folder_a_file_are_laid(self):
        gone = "projects/p/h/proofs/gone"
        for change, want in (({".gitattributes": "change\n"}, {}),
                             ({gone + "/Proof.v": None, gone: "change\n"}, {gone: "change\n"})):
            with self.subTest(change=change):
                code, said, error = self.lay(change)
                self.assertEqual(code, 0, error)
                left = {rel: text for rel, text in self.base.items() if rel not in change}
                self.assertEqual(self.laid(), {**left, **want})

    def test_a_link_among_a_change_s_proofs_stops_the_check(self):
        code, said, error = self.lay({"projects/p/h/proofs/s/Proof.v": Path("/etc/passwd")})
        self.assertEqual(code, 1, said)
        self.assertIn("projects/p/h/proofs/s/Proof.v' is no regular file", error)
        self.assertEqual(self.laid(), self.base)

    def clone(self, rel):
        """$GITHUB_WORKSPACE/head: a clone, one commit deep, of a change that replaces REL, whose text says whose it is,
        with the job's token in its configuration as actions/checkout leaves it.  The commit before the change."""
        origin = self.tmp / "origin"
        path = origin / rel
        path.parent.mkdir(parents=True)
        path.write_text("base\n")
        base = git_repo(str(origin))
        path.write_text("change\n")
        git_commit(str(origin))
        git(str(self.tmp), "clone", "-q", "--depth=1", "file://%s" % origin, "head")
        git(str(self.tmp / "head"), "config", "http.https://github.com/.extraheader", "AUTHORIZATION: the-token")
        return base

    def test_the_base_s_tools_check_and_no_token_stays_in_the_tree(self):
        base = self.clone("tools/oft/check.py")
        code, said, error = self.step("check", "the base, and a copy of its tools out of the tree that they check",
                                      needs={"lint": {"outputs": {"base": base}}})
        self.assertEqual(code, 0, error)
        self.assertEqual((self.runner / "tools" / "oft" / "check.py").read_text(), "base\n")
        self.assertNotIn("the-token", (self.tmp / "head" / ".git" / "config").read_text())
        [checkout] = [s for s in self.jobs["tests"]["steps"] if "/checkout@" in s.get("uses", "")]
        self.assertIs(checkout["with"]["persist-credentials"], False)

    def test_the_checker_gets_each_field_of_its_leg(self):
        """check-units.sh runs no counterexample where CX_UNITS is empty, and says nothing of it."""
        fields = {"UNITS": "check_units", "PROOF_UNITS": "proof_units", "LEMMA_UNITS": "lemma_units",
                  "PROJECTS": "projects", "CX_UNITS": "counterexamples", "FINDINGS": "findings", "CPUS": "cpus"}
        script = Path(REPO, "tools", "oft", "ci", "check-units.sh").read_text()
        self.assertLessEqual(set(fields), set(re.findall(r"\$\{?([A-Z_]+)", script)))
        checker = self.runner / "tools" / "oft" / "ci" / "check-units.sh"
        checker.parent.mkdir(parents=True)
        checker.write_text('for name in %s; do echo "$name=${!name}"; done\n' % " ".join(fields))
        self.program("docker", "")
        code, said, error = self.step("check", "check", matrix={"job": {
            "index": 0, "units": "p/h", **{field: "of " + field for field in fields.values()}}})
        self.assertEqual(code, 0, error)
        given = dict(line.split("=", 1) for line in said.splitlines() if "=" in line)
        self.assertEqual({name: value.strip('"') for name, value in given.items()},
                         {name: "of " + field for name, field in fields.items()})

    def test_the_gate_gives_the_answer_of_the_base_s_program(self):
        base = self.clone("workflow_steps/main_gate.py")
        needs = {"lint": {"result": "success", "outputs": {"base": base}}}
        self.program("python3", 'echo "$(cat "$2") $*" >> %s\nexit "$(cat %s)"\n'
                     % (self.tmp / "calls", self.tmp / "code"))
        asked = "base -I base/workflow_steps/main_gate.py --repo %s --event %%s --needed lint,tests,check" % PUBLIC
        for github, want in ((PUSH, asked % "push"), (FORK, asked % "pull_request" + " --pull 7 --head head --base base "
                                                      "--base-ref main")):
            for code in (0, 1):
                with self.subTest(event=github["event_name"], code=code):
                    (self.tmp / "code").write_text(str(code))
                    got, said, error = self.step("gate", "every job passed, and main has not moved under them",
                                                 github=github, needs=needs)
                    self.assertEqual((got, self.calls()), (code, [want]), error)
                    git(str(self.tmp / "head"), "worktree", "remove", "--force", str(self.tmp / "base"))
        code, said, error = self.step("gate", "every job passed, and main has not moved under them", needs={"lint": {}})
        self.assertEqual((code, self.calls()), (1, []), said)

    def test_what_a_proof_prints_is_no_command_to_the_runner(self):
        """The checker's stand-in prints a command of GitHub's and runs two containers.  Each writes a build's log, and a
        link to a file of the runner, into the folder that TMPDIR names there, which it finds empty.  The logs' errors
        print where the check fails, the runner's file never, and the step gives the check's exit."""
        checker = self.runner / "tools" / "oft" / "ci" / "check-units.sh"
        checker.parent.mkdir(parents=True)
        checker.write_text('echo "::error::forged"\ndocker pull image\nfor unit in a b; do\n'
                           '  docker run --rm -v "$WORK:/work" image $unit\ndone\nexit "$(cat "$RUNNER_TEMP/code")"\n')
        (self.runner / "kept.log").write_text("Error: a file of the runner\n")
        self.program("docker", 'echo "$*" >> %s\n[ "$1" = run ] || exit 0\nlogs=${3%%:/logs}\n'
                               '[ -z "$(ls "$logs")" ] || echo "left: $(ls "$logs")" >> %s\n'
                               'printf "File x\\nError: ::warning::planted\\n" > "$logs/build.log"\n'
                               'ln -s %s "$logs/link.log"\n'
                     % (self.tmp / "calls", self.tmp / "calls", self.runner / "kept.log"))
        for code in (0, 7):
            with self.subTest(code=code):
                shutil.rmtree(self.runner / "logs", True)
                shutil.rmtree(self.runner / "bin", True)
                (self.runner / "code").write_text(str(code))
                got, said, error = self.step("check", "check", matrix={"job": {"index": 0, "units": "p/h"}})
                self.assertEqual(got, code, error)
                lines = said.splitlines()
                token = lines[0].removeprefix("::stop-commands::")
                self.assertRegex(token, r"\A[0-9a-f]{32}\Z")
                self.assertEqual((lines.count("::%s::" % token), lines[-1]), (1, "::%s::" % token))
                self.assertIn("::error::forged", lines)
                self.assertEqual("Error: ::warning::planted" in said, code != 0, said)
                self.assertNotIn("a file of the runner", said)
                folders = sorted(str(p) for p in (self.runner / "logs").iterdir())
                self.assertEqual(len(folders), 2)
                calls = self.calls()
                self.assertEqual(sorted(call.split(":/logs")[0].removeprefix("run -v ") for call in calls[1:]), folders)
                self.assertEqual([re.sub(r"-v \S+:/logs", "-v LOGS:/logs", call) for call in calls], ["pull image"] + [
                    "run -v LOGS:/logs -e TMPDIR=/logs --rm -v %s:/work image %s" % (self.tmp / "base", unit)
                    for unit in "ab"])


if __name__ == "__main__":
    unittest.main()
