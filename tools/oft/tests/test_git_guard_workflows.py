"""Each job that the merge queue group runs starts the stall guard before it reaches github.com with git
(tools/oft/README.md, "The stall guard").  GitHub leaves some new TLS handshakes unanswered, and libcurl then waits
300 s, which no git setting shortens; the guard sends the handshake again after 30 s.  A job without the step waits the
300 s, and a group whose job fails on it leaves the queue.

The files held: pr.yml, each workflow file of .github/workflows/ that runs on merge_group, and each file that one of
them calls (a job's `uses: ./.github/workflows/<file>`), followed until no new file is found.  In each file, every job
that uses actions/checkout or runs a git command has the start step before the first step that does either.  The
start step is the mapping START, its three keys and values and nothing more, written in at most MOST_LINES lines of
the file, and every start step of a file is written in the same text.  A file with the step has env.STALL_GUARD, the
same text as pr.yml's, and no job's env replaces it.

In repo-pair-preview.yml alone the step has two keys more (PREVIEW_START), and two lines more, each while its reason
holds: `timeout-minutes: 2`, since repo-pairs' workflowshape rule `timeouts` gives each step there a limit and each
job's limit is the sum of its steps' limits (2 minutes, since the step's two API reads and a start that gives up can
pass 1); and `working-directory: ${{ github.workspace }}`, since a job's defaults.run.working-directory there (the
fixtures job's repo-pairs) is a folder that only the checkout makes.

A git command is a `git` command word of a run: text, at the start of a line, after a shell operator (; & | ( { ` !),
after a reserved word that starts a command, or after NAME=value assignments (GIT_COMMAND).  Whole-line comments and
` #` comments are left out.  A command counts whether or not it reaches github.com: in a blobless clone, a command
that reads a blob fetches it.  Text in quotes or in a here-document is read as commands too, so a quoted `; git`
counts.  A guard that starts too early costs nothing.

The jobs that need no start step, each with its reason; an exemption holds only while its reason does:
- pr.yml's check_route_restarts: `continue-on-error: true`, and every checkout step there has `timeout-minutes: 1`.
  A stall there fails no run, and test_workflow_verdicts holds each of its steps to a limit, with the sum of the
  limits under the job's 15 minutes;
- each job of held-content.yml, pin-coherence.yml and statement-freeze.yml, whose `if:` requires
  `github.repository == 'theorem-labs/oss-verify-proofs'`: no merge group runs it.  It never runs in this repository,
  and the public repository merges with no queue.  Any job with that `if:` is exempt;
- gateway-model-group.yml's build, mutants and gather: dev/gateway-model/tests/workflow.py holds each one to its twin
  in gateway-model.yml (build, mutants, model).  The rule allows no run: step and requires the same actions in order;
- fetch-drafts.yml's fetch, which needs no start step: it uses no actions/checkout and runs no git.

The checker is the functions below, over a workflow's text.  Controls plants each fault that the checker must name."""
import os
import re
import tempfile
import unittest

from oft import yamlio
from oft.tests.helpers import WORKFLOWS

PR = "pr.yml"
START = {"name": "the stall guard of github.com (the workflow's env says why)",
         "env": {"GUARD_TOKEN": "${{ github.token }}"},
         "run": 'eval "$STALL_GUARD"'}
PREVIEW = "repo-pair-preview.yml"
PREVIEW_START = dict(START, **{"timeout-minutes": 2, "working-directory": "${{ github.workspace }}"})
MOST_LINES = 4
CALL = "./.github/workflows/"
CHECKOUT = "actions/checkout@"
PUBLIC_ONLY = "github.repository == 'theorem-labs/oss-verify-proofs'"
ROUTE_RESTARTS = (PR, "check_route_restarts")
GATEWAY_GROUP, GATEWAY = "gateway-model-group.yml", "gateway-model.yml"
GATEWAY_TWINS = {"build": "build", "mutants": "mutants", "gather": "model"}
COMMENT = re.compile(r"^\s*#.*|\s+#(?:\s.*)?$")
GIT_COMMAND = re.compile(
    r"(?:^|[;&|({`!]|\b(?:then|do|else|elif|if|while|until|exec|command|time|env|xargs)\s)\s*"
    r"(?:[A-Za-z_]\w*=(?:'[^']*'|\"[^\"]*\"|[^\s;&|()]*)\s+)*git(?![\w.-])(?!\s*=)", re.M)


def jobs(workflow):
    return (workflow or {}).get("jobs") or {}


def triggers(workflow):
    on = workflow.get("on")
    return {on} if isinstance(on, str) else set(on or ())


def called(workflow):
    """The workflow files that the jobs of WORKFLOW call, by name."""
    return [str(job["uses"]).strip()[len(CALL):] for job in jobs(workflow).values()
            if isinstance(job, dict) and str(job.get("uses", "")).strip().startswith(CALL)]


def held_files(folder, load):
    """pr.yml, each workflow file of FOLDER that runs on merge_group, and each file that one of them calls, followed
    until no new file is found; LOAD(name) parses a file of FOLDER."""
    names = [PR] + sorted(n for n in os.listdir(folder) if n.endswith((".yml", ".yaml")) and n != PR
                          and "merge_group" in triggers(load(n)))
    for name in names:
        for callee in called(load(name)):
            if callee not in names:
                names.append(callee)
    return names


def without_comments(run):
    return "\n".join(COMMENT.sub("", line) for line in run.split("\n"))


def is_checkout(step):
    return str(step.get("uses", "")).strip().lower().startswith(CHECKOUT)


def runs_git(step):
    run = step.get("run")
    return isinstance(run, str) and GIT_COMMAND.search(without_comments(run)) is not None


def is_start_attempt(step):
    """Whether STEP is meant as the start step: it has START's name, or its run reads STALL_GUARD."""
    return step.get("name") == START["name"] or "STALL_GUARD" in str(step.get("run", ""))


def conjuncts(condition):
    """The terms of the top-level && of CONDITION (an if:, with or without ${{ }}), each with its white space
    folded, or None when a top-level || joins it: then no term is required."""
    text = condition.strip()
    if text.startswith("${{") and text.endswith("}}"):
        text = text[3:-2]
    terms, depth, quoted, start, i = [], 0, False, 0, 0
    while i < len(text):
        if text[i] == "'":
            quoted = not quoted
        elif not quoted:
            if text[i] == "(":
                depth += 1
            elif text[i] == ")":
                depth -= 1
            elif depth == 0 and text.startswith("||", i):
                return None
            elif depth == 0 and text.startswith("&&", i):
                terms.append(text[start:i])
                start, i = i + 2, i + 1
        i += 1
    return [" ".join(t.split()) for t in terms + [text[start:]]]


def public_only(job):
    condition = job.get("if")
    return isinstance(condition, str) and PUBLIC_ONLY in (conjuncts(condition) or ())


def route_restarts_holds(job):
    checkouts = [s for s in job.get("steps") or [] if is_checkout(s)]
    return job.get("continue-on-error") is True and all(s.get("timeout-minutes") == 1 for s in checkouts)


def twin_holds(job, twin):
    steps = job.get("steps") or []
    return (twin is not None and not any("run" in s for s in steps)
            and [s.get("uses") for s in steps] == [s.get("uses") for s in twin.get("steps") or []])


def limits_are_sums(workflow):
    """Whether each step of each job of WORKFLOW has a whole timeout-minutes of 1 or more, and each job's is their
    sum (repo-pairs' workflowshape rule `timeouts` for repo-pair-preview.yml)."""
    for job in jobs(workflow).values():
        steps = job.get("steps") or []
        limits = [s.get("timeout-minutes") for s in steps]
        if steps and (not all(type(m) is int and m >= 1 for m in limits) or job.get("timeout-minutes") != sum(limits)):
            return False
    return True


def moves_its_runs(workflow):
    """Whether a job of WORKFLOW runs its run: steps in a folder of its own (defaults.run.working-directory)."""
    return any(((job.get("defaults") or {}).get("run") or {}).get("working-directory")
               for job in jobs(workflow).values())


def start_form(name, workflow):
    """(the start step's one form in the workflow file NAME, the most lines it is written in, [problem] of a reason
    for its keys more that no longer holds)."""
    if name != PREVIEW:
        return START, MOST_LINES, []
    problems = []
    if not limits_are_sums(workflow):
        problems.append("%s: its stall guard step has timeout-minutes only while each step of each job has a "
                        "timeout-minutes and each job's is their sum" % name)
    if not moves_its_runs(workflow):
        problems.append("%s: its stall guard step has working-directory only while a job runs its run: steps in a "
                        "defaults.run.working-directory" % name)
    return PREVIEW_START, MOST_LINES + len(PREVIEW_START) - len(START), problems


def exemption(name, job_name, job, others):
    """(why the job JOB_NAME of the workflow file NAME may run no stall guard, or None; [problem] of a named exemption
    whose reason no longer holds).  OTHERS(name) parses another workflow file, or gives None when it is not there."""
    where = "%s/%s" % (name, job_name)
    if public_only(job):
        return ("its if: requires %s: it never runs in this repository, and the public repository merges with no queue"
                % PUBLIC_ONLY), []
    if (name, job_name) == ROUTE_RESTARTS:
        if route_restarts_holds(job):
            return "continue-on-error: true, and every checkout step has timeout-minutes: 1", []
        return None, ["%s: exempt only while it has continue-on-error: true and every checkout step timeout-minutes: 1"
                      % where]
    if name == GATEWAY_GROUP and job_name in GATEWAY_TWINS:
        twin = jobs(others(GATEWAY)).get(GATEWAY_TWINS[job_name])
        if twin_holds(job, twin):
            return "dev/gateway-model/tests/workflow.py: no run: step, and %s's %s's actions" % (
                GATEWAY, GATEWAY_TWINS[job_name]), []
        return None, ["%s: exempt only while it has no run: step and runs the actions of %s's %s, in order" % (
            where, GATEWAY, GATEWAY_TWINS[job_name])]
    return None, []


def step_span(tree, job_name, index):
    """(the first, the last + 1) index, in the text that composed as TREE, of the text of the step INDEX of the job
    JOB_NAME, from its first key to the end of its last value."""
    steps = yamlio.mapping_value(yamlio.mapping_value(yamlio.mapping_value(tree, "jobs"), job_name), "steps")
    node = steps.value[index]
    return node.start_mark.index, max(v.end_mark.index for _, v in node.value)


def step_text(text, tree, job_name, index):
    start, end = step_span(tree, job_name, index)
    return text[start:end].rstrip()


def without_step(text, job_name, index):
    """TEXT with the step INDEX of the job JOB_NAME taken out, from the start of its line through its last line."""
    start, end = step_span(yamlio.compose(text), job_name, index)
    end = text.index("\n", len(text[:end].rstrip()))
    return text[:text.rindex("\n", 0, start) + 1] + text[end + 1:]


def check(name, text, guard, others):
    """([problem], [(job, why it is exempt)]) of the workflow file NAME, whose text is TEXT: GUARD is pr.yml's
    env.STALL_GUARD, and OTHERS(name) parses another workflow file (None when it is not there)."""
    workflow, tree = yamlio.load(text, where=name), yamlio.compose(text)
    form, most, reasons = start_form(name, workflow)
    problems, exempt, guarded, written = [], [], False, None
    for job_name, job in jobs(workflow).items():
        where = "%s/%s" % (name, job_name)
        steps = job.get("steps") or []
        attempts = [i for i, s in enumerate(steps) if is_start_attempt(s)]
        guarded = guarded or bool(attempts)
        for i in attempts:
            if steps[i] != form:
                problems.append("%s: step %d is not the stall guard step %r but %r" % (where, i + 1, form, steps[i]))
            own = step_text(text, tree, job_name, i)
            lines = own.count("\n") + 1
            if lines > most:
                problems.append("%s: the stall guard step %d is %d lines, over %d" % (where, i + 1, lines, most))
            written = own if written is None else written
            if own != written:
                problems.append("%s: the stall guard step %d is not written as the file's first one:\n%s\n%s" % (
                    where, i + 1, own, written))
        first = next((i for i, s in enumerate(steps) if is_checkout(s) or runs_git(s)), None)
        if first is None:
            continue
        why, broken = exemption(name, job_name, job, others)
        if why:
            exempt.append((where, why))
            continue
        problems.extend(broken)
        if not any(steps[i] == form for i in attempts if i < first):
            problems.append("%s: step %d %s, and no stall guard step comes before it" % (
                where, first + 1, "uses actions/checkout" if is_checkout(steps[first]) else "runs git"))
    if guarded:
        problems += reasons
        own = (workflow.get("env") or {}).get("STALL_GUARD")
        if own is None:
            problems.append("%s: a job runs the stall guard step, and the workflow's env has no STALL_GUARD" % name)
        elif own != guard:
            problems.append("%s: env.STALL_GUARD is not pr.yml's:\n%s" % (name, own))
        problems += ["%s/%s: its env replaces the workflow's STALL_GUARD" % (name, job_name)
                     for job_name, job in jobs(workflow).items() if "STALL_GUARD" in (job.get("env") or {})]
    return problems, exempt


def audit(folder):
    """([problem], [(job, why it is exempt)], the files held) of the workflow files of FOLDER."""
    texts, parsed = {}, {}

    def read(name):
        if name not in texts:
            path = os.path.join(folder, name)
            texts[name] = None
            if os.path.isfile(path):
                with open(path, encoding="utf-8") as f:
                    texts[name] = f.read()
            parsed[name] = None if texts[name] is None else yamlio.load(texts[name], where=name)
        return parsed[name]

    names = held_files(folder, lambda name: read(name) or {})
    guard = (read(PR).get("env") or {}).get("STALL_GUARD")
    problems, exempt = ([] if guard else ["%s: its env has no STALL_GUARD" % PR]), []
    for name in names:
        if read(name) is None:
            problems.append("%s: a held workflow calls it, and it is not there" % name)
            continue
        found, why = check(name, texts[name], guard, read)
        problems += found
        exempt += why
    return problems, exempt, names


@unittest.skipUnless(os.path.isdir(WORKFLOWS), "no .github/workflows/ beside tools/oft")
class Coverage(unittest.TestCase):
    """This tree's workflows, read by the checker."""

    @classmethod
    def setUpClass(cls):
        cls.problems, cls.exempt, cls.names = audit(WORKFLOWS)

    def test_every_job_of_the_merge_queue_starts_the_guard_before_its_first_git_access(self):
        self.assertEqual(self.problems, [], "\n".join(self.problems))

    def test_the_files_held_are_pr_yml_its_calls_and_the_merge_group_workflows(self):
        """The set is read from the tree, and a file left out of it would pass unread: pr.yml, workflow-size.yml
        (which runs on merge_group in every tree) and fetch-drafts.yml (which pr.yml calls) are in it, and so are
        gateway-model-group.yml and repo-pair-preview.yml where the tree holds them (a release's cut removes both)."""
        self.assertEqual(self.names[0], PR)
        self.assertLessEqual({"workflow-size.yml", "fetch-drafts.yml"}, set(self.names))
        for name, there in ((GATEWAY_GROUP, os.path.isfile(os.path.join(WORKFLOWS, "gateway-model-group.yml"))),
                            (PREVIEW, os.path.isfile(os.path.join(WORKFLOWS, "repo-pair-preview.yml")))):
            self.assertEqual(name in self.names, there, name)

    def test_a_file_outside_the_queue_that_starts_the_guard_has_pr_yml_s_start_step_and_stall_guard(self):
        """release-check.yml's lps_pin is pr.yml's job, step for step (test_workflow_verdicts,
        LpsPinRunnerAttestationAndPushPathTest), start step included; release-check.yml runs on no merge group, so the
        coverage test does not read it.  Each such file's start steps are START, and its STALL_GUARD is pr.yml's."""
        guard = yamlio.load_file(os.path.join(WORKFLOWS, PR))["env"]["STALL_GUARD"]
        found = []
        for name in sorted(set(os.listdir(WORKFLOWS)) - set(self.names)):
            if not name.endswith((".yml", ".yaml")):
                continue
            workflow = yamlio.load_file(os.path.join(WORKFLOWS, name))
            starts = [s for job in jobs(workflow).values() for s in job.get("steps") or [] if is_start_attempt(s)]
            if starts:
                found.append(name)
                with self.subTest(workflow=name):
                    self.assertEqual([s for s in starts if s != START], [])
                    self.assertEqual((workflow.get("env") or {}).get("STALL_GUARD"), guard)
        if os.path.isfile(os.path.join(WORKFLOWS, "release-check.yml")):
            self.assertIn("release-check.yml", found)

    def test_each_exempt_job_holds_its_reason(self):
        """The module's docstring lists the jobs that run no start step, each with its reason.  Each one that the tree
        holds is named here and held to that reason.  A job whose reason is gone is no longer exempt, and the coverage
        test names it."""
        def load(name):
            path = os.path.join(WORKFLOWS, name)
            return yamlio.load_file(path) if os.path.isfile(path) else None

        exempt = {where for where, _ in self.exempt}
        restarts = jobs(load(PR)).get(ROUTE_RESTARTS[1])
        if restarts is not None:
            with self.subTest(job="pr.yml/check_route_restarts"):
                self.assertTrue(route_restarts_holds(restarts), "continue-on-error: true, and each checkout's limit 1")
                self.assertIn("pr.yml/check_route_restarts", exempt)
        # gateway-model.yml, the twins' file, goes with gateway-model-group.yml in a release's cut
        group = load(GATEWAY_GROUP) if os.path.isfile(os.path.join(WORKFLOWS, "gateway-model.yml")) else None
        for job_name, twin_name in GATEWAY_TWINS.items() if group is not None else ():
            with self.subTest(job="%s/%s" % (GATEWAY_GROUP, job_name)):
                self.assertTrue(twin_holds(jobs(group)[job_name], jobs(load(GATEWAY)).get(twin_name)),
                                "no run: step, and the actions of gateway-model.yml's %s" % twin_name)
                self.assertIn("%s/%s" % (GATEWAY_GROUP, job_name), exempt)
        for name in ("held-content.yml", "pin-coherence.yml", "statement-freeze.yml"):
            for job_name, job in jobs(load(name)).items():
                with self.subTest(job="%s/%s" % (name, job_name)):
                    self.assertTrue(public_only(job), "its if: %r requires no %s" % (job.get("if"), PUBLIC_ONLY))
        fetch = jobs(load("fetch-drafts.yml")).get("fetch")
        if fetch is not None:
            with self.subTest(job="fetch-drafts.yml/fetch"):
                self.assertEqual([s for s in fetch["steps"] if is_checkout(s) or runs_git(s)], [])

    def pr_yml_problems(self, change):
        """The checker's problems of pr.yml after CHANGE(text) gives a planted copy of it."""
        with open(os.path.join(WORKFLOWS, PR), encoding="utf-8") as f:
            planted = change(f.read())
        return check(PR, planted, (yamlio.load(planted).get("env") or {}).get("STALL_GUARD"), nothing)[0]

    def test_a_pr_yml_without_one_job_s_start_step_fails_naming_the_job(self):
        """pr.yml with the start step taken out of one job that checks out."""
        found = []
        for job_name, job in jobs(yamlio.load_file(os.path.join(WORKFLOWS, PR))).items():
            steps = job.get("steps") or []
            found = [i for i in range(len(steps) - 1) if steps[i] == START and is_checkout(steps[i + 1])]
            if found:
                break
        self.assertTrue(found, "pr.yml has no job whose start step comes right before a checkout")
        problems = self.pr_yml_problems(lambda text: without_step(text, job_name, found[0]))
        self.assertIn("pr.yml/%s: step %d uses actions/checkout, and no stall guard step comes before it"
                      % (job_name, found[0] + 1), problems)

    def test_a_pr_yml_with_a_new_job_that_checks_out_with_no_start_step_fails_naming_the_job(self):
        """pr.yml with a new job whose first step is a checkout."""
        def change(text):
            self.assertEqual(text.count("\njobs:\n"), 1)
            return text.replace("\njobs:\n", "\njobs:\n  planted_checkout:\n    runs-on: ubuntu-24.04\n    steps:\n"
                                "      - uses: actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683\n")

        self.assertIn("pr.yml/planted_checkout: step 1 uses actions/checkout, and no stall guard step comes before it",
                      self.pr_yml_problems(change))


GUARD = "guard-command"
OK_STEPS = """\
      - name: the stall guard of github.com (the workflow's env says why)
        env: {GUARD_TOKEN: '${{ github.token }}'}
        run: eval "$STALL_GUARD"
      - uses: actions/checkout@0000000000000000000000000000000000000000
      - run: git fetch origin main
"""
CHECKOUT_STEP = "      - uses: actions/checkout@0\n"


def planted(steps=OK_STEPS, env="  STALL_GUARD: guard-command\n", job="    runs-on: ubuntu-24.04\n"):
    return "name: planted\non:\n  merge_group:\nenv:\n%sjobs:\n  build:\n%s    steps:\n%s" % (env, job, steps)


def nothing(name):
    return None


class Controls(unittest.TestCase):
    """The checker on planted workflows: a clean one passes, and each fault fails it with the job named."""

    def problems(self, text, name="planted.yml", others=nothing):
        return check(name, text, GUARD, others)[0]

    def assertNamed(self, text, words, **kw):
        found = self.problems(text, **kw)
        self.assertTrue(any(words in p for p in found), "no problem says %r: %r" % (words, found))

    def test_the_clean_workflow_passes(self):
        self.assertEqual(self.problems(planted()), [])

    def test_a_job_with_no_start_step_fails(self):
        self.assertNamed(planted(CHECKOUT_STEP),
                         "planted.yml/build: step 1 uses actions/checkout, and no stall guard step comes before it")

    def test_a_start_after_the_first_checkout_fails(self):
        steps = CHECKOUT_STEP + OK_STEPS.split("      - uses:")[0]
        self.assertNamed(planted(steps), "planted.yml/build: step 1 uses actions/checkout, and no stall guard step")

    def test_a_start_with_another_run_or_env_fails(self):
        for old, new in (('run: eval "$STALL_GUARD"', 'run: eval "$STALL_GUARD" || true'),
                         ("env: {GUARD_TOKEN: '${{ github.token }}'}",
                          "env: {GUARD_TOKEN: '${{ github.token }}', NO_PROXY: '*'}"),
                         ("        env: {GUARD_TOKEN: '${{ github.token }}'}\n", ""),
                         ('run: eval "$STALL_GUARD"', 'run: eval "$STALL_GUARD"\n        timeout-minutes: 1')):
            with self.subTest(change=new or "no env"):
                text = planted(OK_STEPS.replace(old, new))
                self.assertNamed(text, "planted.yml/build: step 1 is not the stall guard step")
                self.assertNamed(text, "planted.yml/build: step 2 uses actions/checkout, and no stall guard step")

    def test_a_git_command_before_the_start_fails(self):
        self.assertNamed(planted("      - run: git ls-remote origin\n" + OK_STEPS),
                         "planted.yml/build: step 1 runs git, and no stall guard step comes before it")

    def test_a_job_with_no_checkout_and_no_git_needs_no_start(self):
        self.assertEqual(self.problems(planted("      - run: gh release download v1 --pattern x\n")), [])

    def test_a_start_over_four_lines_fails(self):
        four = ("      - name: the stall guard of github.com (the workflow's env says why)\n"
                "        env:\n          GUARD_TOKEN: '${{ github.token }}'\n        run: eval \"$STALL_GUARD\"\n")
        self.assertEqual(self.problems(planted(four + CHECKOUT_STEP)), [])
        five = four.replace("'${{ github.token }}'\n", ">-\n            ${{ github.token }}\n")
        self.assertEqual(self.problems(planted(five + CHECKOUT_STEP)),
                         ["planted.yml/build: the stall guard step 1 is 5 lines, over 4"])

    def test_start_steps_of_one_file_written_in_two_ways_fail(self):
        """Two start steps that parse alike, the second with its token in double quotes."""
        second = OK_STEPS.replace("'${{ github.token }}'", '"${{ github.token }}"')
        text = planted() + "  test:\n    runs-on: ubuntu-24.04\n    steps:\n" + second
        self.assertEqual(len(self.problems(text)), 1, self.problems(text))
        self.assertNamed(text, "planted.yml/test: the stall guard step 1 is not written as the file's first one")

    def test_a_stall_guard_that_differs_or_is_missing_fails(self):
        self.assertNamed(planted(env="  STALL_GUARD: another-command\n"),
                         "planted.yml: env.STALL_GUARD is not pr.yml's")
        self.assertNamed(planted(env="  OTHER: x\n"), "the workflow's env has no STALL_GUARD")
        self.assertNamed(planted(job="    runs-on: ubuntu-24.04\n    env: {STALL_GUARD: x}\n"),
                         "planted.yml/build: its env replaces the workflow's STALL_GUARD")

    def test_git_command_words(self):
        """What counts as a git command, and what does not."""
        for run in ("git fetch", "  git -C head fetch origin", 'x="$(git -C head rev-parse HEAD)"',
                    "GIT_TERMINAL_PROMPT=0 git fetch", 'GIT_CONFIG_VALUE_0="$auth" \\\n  GIT_X=0 git clone u d',
                    "if git diff --quiet; then :; fi", "make && git push", "{ git status; }", "a | git apply",
                    "exec git fetch", "! git diff --quiet"):
            with self.subTest(run=run):
                self.assertTrue(runs_git({"run": run}))
        for run in ("gitleaks detect", "# git fetch, later", "echo done  # then git fetch", "echo the git log",
                    "gh api repos/o/r", "git_dir=x", "git = 1", "go build ./guard", "./git-guard start"):
            with self.subTest(run=run):
                self.assertFalse(runs_git({"run": run}))

    def test_a_job_that_runs_in_the_public_repository_alone_is_exempt(self):
        for condition, exempt in ((PUBLIC_ONLY, True),
                                  ("always() && " + PUBLIC_ONLY, True),
                                  ("${{ %s && !(github.event_name == 'push') }}" % PUBLIC_ONLY, True),
                                  (PUBLIC_ONLY + " || github.event_name == 'merge_group'", False),
                                  ("(%s || always())" % PUBLIC_ONLY, False),
                                  ("github.repository != 'theorem-labs/oss-verify-proofs'", False)):
            with self.subTest(condition=condition):
                job = '    if: "%s"\n    runs-on: ubuntu-24.04\n' % condition
                found = self.problems(planted(CHECKOUT_STEP, job=job))
                self.assertEqual(found == [], exempt, found)

    def test_check_route_restarts_is_exempt_while_its_reasons_hold(self):
        def text(continue_on_error, limit):
            return planted(CHECKOUT_STEP + "        timeout-minutes: %d\n" % limit,
                           job="    continue-on-error: %s\n    runs-on: ubuntu-slim\n" % continue_on_error
                           ).replace("  build:", "  check_route_restarts:")

        self.assertEqual(self.problems(text("true", 1), name=PR), [])
        for continue_on_error, limit in (("false", 1), ("true", 2)):
            with self.subTest(continue_on_error=continue_on_error, limit=limit):
                found = self.problems(text(continue_on_error, limit), name=PR)
                self.assertIn("pr.yml/check_route_restarts: exempt only while it has continue-on-error: true and every "
                              "checkout step timeout-minutes: 1", found)
                self.assertIn("pr.yml/check_route_restarts: step 1 uses actions/checkout, and no stall guard step "
                              "comes before it", found)

    def test_the_gateway_group_s_twins_are_exempt_while_the_twin_rule_holds(self):
        steps = CHECKOUT_STEP + "      - uses: ./dev/gateway-model/ci/build\n"
        twin = yamlio.load(planted(steps))

        def others(name):
            return twin if name == GATEWAY else None

        self.assertEqual(self.problems(planted(steps), name=GATEWAY_GROUP, others=others), [])
        for case, group, got in (("a run: step", steps + "      - run: echo x\n", others),
                                 ("other actions", steps.replace("ci/build", "ci/other"), others),
                                 ("no gateway-model.yml", steps, nothing)):
            with self.subTest(case=case):
                self.assertNamed(planted(group), "gateway-model-group.yml/build: exempt only while it has no run: step",
                                 name=GATEWAY_GROUP, others=got)

    def test_repo_pair_preview_s_start_step_has_a_limit_and_a_folder_while_their_reasons_hold(self):
        start = ("      - name: the stall guard of github.com (the workflow's env says why)\n"
                 "        timeout-minutes: 2\n"
                 "        working-directory: ${{ github.workspace }}\n"
                 "        env: {GUARD_TOKEN: '${{ github.token }}'}\n"
                 "        run: eval \"$STALL_GUARD\"\n")
        steps = start + CHECKOUT_STEP + "        timeout-minutes: 1\n      - run: make\n        timeout-minutes: 2\n"
        job = "    runs-on: ubuntu-24.04\n    timeout-minutes: %d\n    defaults: {run: {working-directory: sub}}\n"
        self.assertEqual(self.problems(planted(steps, job=job % 5), name=PREVIEW), [])
        self.assertNamed(planted(steps, job=job % 5), "planted.yml/build: step 1 is not the stall guard step")
        plain = OK_STEPS.replace('"$STALL_GUARD"\n', '"$STALL_GUARD"\n        timeout-minutes: 2\n', 1)
        self.assertNamed(planted(plain, job=job % 1), "repo-pair-preview.yml/build: step 1 is not the stall guard step",
                         name=PREVIEW)
        for case, text, words in (
                ("a job's limit that is no sum", planted(steps, job=job % 6), "has timeout-minutes only while"),
                ("no folder of its own", planted(steps, job=(job % 5).split("    defaults:")[0]),
                 "has working-directory only while")):
            with self.subTest(case=case):
                self.assertNamed(text, "repo-pair-preview.yml: its stall guard step " + words, name=PREVIEW)

    def test_the_files_held_follow_calls_from_pr_yml_and_the_merge_group_workflows(self):
        files = {PR: "on: [pull_request, merge_group]\njobs:\n  a:\n    uses: ./.github/workflows/called.yml\n",
                 "called.yml": "on: {workflow_call: {}}\njobs: {}\n",
                 "group.yml": "on:\n  merge_group:\njobs:\n  b:\n    uses: ./.github/workflows/deeper.yml\n",
                 "deeper.yml": "on: workflow_call\njobs: {}\n",
                 "pulls.yml": "on: pull_request\njobs: {}\n",
                 "notes.md": "merge_group\n"}
        with tempfile.TemporaryDirectory() as d:
            for name, text in files.items():
                with open(os.path.join(d, name), "w") as f:
                    f.write(text)
            self.assertEqual(held_files(d, lambda n: yamlio.load_file(os.path.join(d, n))),
                             [PR, "group.yml", "called.yml", "deeper.yml"])


if __name__ == "__main__":
    unittest.main()
