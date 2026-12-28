"""The scripts of pr.yml's steps under .github/scripts/pr/ (Dispatch issue OSSV-841).  GitHub starts no run of a
workflow file over 500 KB, so the long run texts of some steps live in files there, and each such step's whole `run:`
is one call, helpers.SCRIPT_CALL, which runs the file as `shell: bash` runs a step's text: `bash --noprofile --norc
-eo pipefail`.  The call runs the base's copy, from the base's checkout in base/, as the workflow's local actions are:
a GitHub App can change .github/scripts/ with the Contents permission alone, and pr.yml only with the Workflows
permission as well, so a pull request's own copy of a script would decide its own verdict (pr.yml's header).  This
holds each call to that, each job to putting the base's scripts in base/ before the step, and the rest of the shape
that keeps a script the step's text (no ${{ }} in it, which GitHub would not fill in; no other shell).  The one other
call is lint_records' RENDER_STEP, helpers.RENDER_CALL: it runs the base's copy of lint-render.sh where that copy
holds the pins of the compile of review.md, and the head's copy only where it does not (OSSV-612's R37; ReviewLock)."""
import contextlib
import fnmatch
import hashlib
import importlib.util
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest

from oft import paths, release_tree, yamlio
from oft.tests import helpers
from oft.tests.helpers import REPO
from oft.tests.test_workflow_verdicts import plan_job_outputs, required_plan_env

WORKFLOWS = os.path.join(REPO, ".github", "workflows")
SCRIPTS = os.path.join(REPO, ".github", "scripts", "pr")
CHECKOUT = "actions/checkout@"
# the commit the plan job judges the change against, which a job other than plan checks out as the base
PLAN_BASE = "${{ needs.plan.outputs.base }}"
# tools/publish/ is the internal repository's alone (INTERNAL list): a release's cut removes it with every other
# internal path, so a tree without it is a release's
INTERNAL_TREE = os.path.isdir(os.path.join(REPO, "tools", "publish"))
# A script of .github/scripts/pr/, which a step's run names only in the one call: a base checkout names the directory
# in its sparse patterns, and that is no call
SCRIPT_FILE = re.compile(r"\.github/scripts/pr/[a-z0-9-]+\.sh")
# the name of lint_records' step that checks the generated files, whose script is .github/scripts/pr/lint-render.sh
RENDER_STEP = "generated files equal their rendering"
# The call's two pieces, which helpers.SCRIPT_CALL and each copy of its pattern (ScriptCalls.COPIES and
# ReadNoWorkflow.COPIES) hold
CALL_PIECES = ("exec bash --noprofile --norc -eo pipefail ",
               r"GITHUB_WORKSPACE/base/(\.github/scripts/pr/[a-z0-9-]+\.sh)")
# the shared generator of the made-from records, which the made_from job's records step runs from the base
GENERATOR = os.path.join(REPO, "dev", "licence", "made_from.py")
# The scripts that main holds before a step calls them: rows of (exact path, the number of the pull request that adds
# its call).  Each call runs the base's copy of its script
# (test_each_script_is_read_from_the_base_s_checkout), so a script must be in main before a step calls it: the script
# lands first, uncalled, and the pull request that calls it lands after.  The rule that each script is called leaves
# out exactly these paths.  A test cannot ask GitHub whether that pull request merged:
# test_each_uncalled_script_is_listed_and_waits_for_its_call stands in for that, and fails once a step of the set calls
# a listed script.  So the calling pull request removes its rows in the same change that adds its calls.  (#3566
# removed the rows of the four scripts of pr.yml's unread_tables job, which it calls; OSSV-299 R6.  #3813 removed the
# rows of the twenty scripts of the plan, lint, check and stream_tools jobs, which it calls; OSSV-299 R10.  Two of
# them, the scripts of the lint record, are not in this tree: #2869 (OSSV-737) removed them with the record (R3).)
UNCALLED = (
    (".github/scripts/pr/plan-hold.sh", 4000),
    (".github/scripts/pr/plan-workflow-size.sh", 4000),
    (".github/scripts/pr/lint-base.sh", 4000),
    (".github/scripts/pr/tests-released-pin.sh", 4000),
    (".github/scripts/pr/lps-pin-verifier-base.sh", 4000),
    (".github/scripts/pr/lps-pin-pin.sh", 4000),
    (".github/scripts/pr/lps-pin-opam-packages.sh", 4000),
    (".github/scripts/pr/cluster-tests-pytest.sh", 4000),
    (".github/scripts/pr/corpus-rows-history.sh", 4000),
    (".github/scripts/pr/corpus-rows-checker.sh", 4000),
    (".github/scripts/pr/rekey-rekey.sh", 4000),
    (".github/scripts/pr/rekey-own.sh", 4000),
    (".github/scripts/pr/release-window-window.sh", 4000),
    (".github/scripts/pr/release-window-drift.sh", 4000),
)
# The scripts whose only calls lie in a marked block of pr.yml (the lines release_tree.strip_internal_blocks removes,
# between the two words of release_tree.MARKER_WORDS): rows of (exact path, the number of the pull request that adds
# its call outside every block).  #4146 called check-work.sh from the internal check_route job; #3055 moves its row to
# UNCALLED when it removes check_route, and #4000 calls it from the public check job.  The cut strips the block, so a
# release's tree holds the script and no call of it: there it waits for that pull request, as a script of UNCALLED
# does (block_call_problems).
CALLED_IN_A_BLOCK = (
    (".github/scripts/pr/check-work.sh", 4000),
)
# block_call_problems' findings: a call of a script of CALLED_IN_A_BLOCK that the cut keeps, and a tree whose pr.yml
# holds a marked block and no call of it
OUTSIDE_A_BLOCK = ("%s %s step %r calls %s outside every marked block of pr.yml: the cut keeps that call, so a release "
                   "calls a script whose call waits for pull request #%d")
NO_CALL_IN_A_BLOCK = ("no step calls %s, and pr.yml holds a marked block: a step in a block calls it until pull "
                      "request #%d, and the change that removes that call moves its row of CALLED_IN_A_BLOCK to "
                      "UNCALLED")


def takes(cone, patterns, path):
    """Whether a sparse checkout of these patterns holds the file at path: no patterns at all, a cone that names a
    directory above the file, or non-cone patterns whose last one that matches the file takes it, in the shapes the
    workflows write them: each anchored at the top, `*` within one name, and a trailing / for a directory (`/*` takes
    every top-level entry, `!/*/` leaves out every top-level directory).  A pattern with no `/` (the plan job's
    `dune`, which git matches at any depth) is read as a top-level name, so it is sound only for a path that holds no
    such name, as the scripts' and the tools' paths are."""
    if not patterns:
        return True
    parts = path.split("/")
    if cone:
        return any(p.strip("/") in ["/".join(parts[:i]) for i in range(1, len(parts))] for p in patterns)
    taken = False
    for pattern in patterns:
        names = pattern.lstrip("!").strip("/").split("/")
        # a directory above the file, or the file itself when the pattern does not name a directory
        depth = len(names)
        if depth < len(parts) or (depth == len(parts) and not pattern.endswith("/")):
            if all(fnmatch.fnmatchcase(name, want) for name, want in zip(parts, names)):
                taken = not pattern.startswith("!")
    return taken


def takes_the_scripts(cone, patterns):
    """Whether a sparse checkout of these patterns holds .github/scripts/pr/ (takes)."""
    return takes(cone, patterns, ".github/scripts/pr/a.sh")


def base_sets(run):
    """The words after `set` of each `git -C base sparse-checkout set` of the shell text RUN, with the lines of the
    here-document it reads them from (helpers.sparse_set_words), split as the shell splits the command: a line that
    ends in a backslash goes on in the next."""
    return helpers.sparse_set_words(run.replace("\\\n", " "), "git -C base sparse-checkout set")


def base_holds_the_scripts(steps):
    """Whether, after these steps, base/ holds the base's .github/scripts/pr/: the last of them that makes base/ is
    an actions/checkout of the plan's base into it (no other repository) or a step's `git ... worktree add` of it, and
    its sparse patterns take the scripts (every `git -C base sparse-checkout set` of that step, base_sets; a worktree
    with no sparse set holds every file).  A set that reads the lines of the base's own `pr_checkout.py patterns plan`
    (a here-string) is the plan patterns, helpers.PLAN_CHECKOUT, and the set of /tools/publish/ alone that puts that
    script there before it is no set the step leaves."""
    held = False
    for s in steps:
        with_ = s.get("with") or {}
        if str(s.get("uses", "")).startswith(CHECKOUT) and with_.get("path") == "base":
            patterns = [p.strip() for p in str(with_.get("sparse-checkout") or "").splitlines() if p.strip()]
            cone = str(with_.get("sparse-checkout-cone-mode", True)).lower() != "false"
            held = with_.get("ref") == PLAN_BASE and "repository" not in with_ and takes_the_scripts(cone, patterns)
        run = str(s.get("run") or "")
        if re.search(r'worktree add [^\n]*"\$GITHUB_WORKSPACE/base"', run):
            sets = base_sets(run)
            if "base/tools/publish/pr_checkout.py patterns plan" in run:
                sets = [["--no-cone", *helpers.PLAN_CHECKOUT] if "<<<" in words else words for words in sets
                        if [w for w in words if not w.startswith("--")] != ["/tools/publish/"]]
            held = all(takes_the_scripts("--no-cone" not in words, [w for w in words if not w.startswith("--")])
                       for words in sets)
    return held


def copy_holds_the_call(test, rel):
    """In a subtest of test: the copy of the call's pattern at rel (ScriptCalls.COPIES, ReadNoWorkflow.COPIES) holds
    each of CALL_PIECES, pr.yml's in its reach step alone; skipped in a release's tree, whose cut removes an internal
    copy, and left out, named on stderr, where its folder is not in the tree (a scratch copy of part of it)."""
    with test.subTest(copy=rel):
        if not INTERNAL_TREE and paths.is_internal(rel):
            test.skipTest("no tools/publish/ beside tools/oft: a release's tree, whose cut removes %s" % rel)
        if not os.path.isdir(os.path.join(REPO, os.path.dirname(rel))):
            print("%s is left out: its folder %s/ is not in this tree" % (rel, os.path.dirname(rel)), file=sys.stderr)
            return
        if rel == ".github/workflows/pr.yml":
            text = next(s for s in yamlio.load_file(os.path.join(REPO, rel))["jobs"]["plan"]["steps"]
                        if s.get("id") == "reach")["run"]
        else:
            with open(os.path.join(REPO, rel), encoding="utf-8") as f:
                text = f.read()
        for piece in CALL_PIECES:
            test.assertIn(piece, text)


def runs_only_where_its_script_is(step, script):
    """Whether the step's `if:` requires that base/ holds the script its call runs: the condition ends in
    `&& hashFiles('base/<script>') != ''`, and no `||` outside parentheses comes before that.  GitHub reads the path
    under GITHUB_WORKSPACE, where base/ is, and skips the step when no such file is there."""
    condition = " ".join(str(step.get("if") or "").split())
    if condition.startswith("${{ ") and condition.endswith(" }}"):
        condition = condition[len("${{ "):-len(" }}")]
    guard = " && hashFiles('base/%s') != ''" % script
    if not condition.endswith(guard):
        return False
    rest = condition[:-len(guard)]
    while re.search(r"\([^()]*\)", rest):
        rest = re.sub(r"\([^()]*\)", "_", rest)
    return "||" not in rest


def skipped_here(step, script):
    """Whether this tree has no such script and the step runs only where base/ holds it
    (runs_only_where_its_script_is): GitHub skips the step in a checkout of this tree, so the step is no call here."""
    return not os.path.isfile(os.path.join(REPO, script)) and runs_only_where_its_script_is(step, script)


def render_call(workflow, job, step):
    """The match of helpers.RENDER_CALL for lint_records' RENDER_STEP of pr.yml, the one step whose call may run
    the head's copy of its script; None for any other step, and for that step when its run is not RENDER_CALL."""
    if ((workflow, job, step.get("name")) != ("pr.yml", "lint_records", RENDER_STEP)
            or not isinstance(step.get("run"), str)):
        return None
    return helpers.RENDER_CALL.fullmatch(step["run"])


def script_calls(texts):
    """[(workflow, job, step, script)] of each helpers.SCRIPT_CALL in TEXTS ({file name: its text}); a step is named
    by its name, else its id, else #<its index>. ScriptCalls.setUp also permits lint_records' separate RENDER_CALL form,
    which this inventory leaves out."""
    found = []
    for name, text in sorted(texts.items()):
        doc = yamlio.load(text, where=name) or {}
        for job_name, job in (doc.get("jobs") or {}).items():
            for i, step in enumerate((job or {}).get("steps") or []):
                m = helpers.SCRIPT_CALL.fullmatch(step["run"]) if isinstance(step.get("run"), str) else None
                if m:
                    found.append((name, job_name, step.get("name") or step.get("id") or "#%d" % i, m.group(1)))
    return found


def block_call_problems(texts):
    """What breaks the rule of CALLED_IN_A_BLOCK in the workflows of TEXTS ({file name: its text}): each call of a
    listed script from a step that the cut keeps (pr.yml as release_tree.strip_internal_blocks writes it, every other
    workflow as it is), named by its step (OUTSIDE_A_BLOCK); and, where pr.yml holds a marked block (the strip changes
    its text), each listed script that no step calls (NO_CALL_IN_A_BLOCK).  A release's pr.yml holds no block, since the
    cut stripped them: there no step may call a listed script, which waits for its pull request as one of UNCALLED
    does."""
    cut = dict(texts)
    if "pr.yml" in cut:
        cut["pr.yml"] = release_tree.strip_internal_blocks(cut["pr.yml"])
    called = {script for *_, script in script_calls(texts)}
    kept = script_calls(cut)
    problems = []
    for script, pull in CALLED_IN_A_BLOCK:
        problems += [OUTSIDE_A_BLOCK % (w, j, s, script, pull) for w, j, s, calls in kept if calls == script]
        if cut != texts and script not in called:
            problems.append(NO_CALL_IN_A_BLOCK % (script, pull))
    return problems


class ScriptCalls(unittest.TestCase):
    def setUp(self):
        if not os.path.isdir(WORKFLOWS):
            self.skipTest("no .github/workflows/ beside tools/oft")
        self.calls = []        # (workflow, job, index, step, script)
        for name in sorted(os.listdir(WORKFLOWS)):
            if not name.endswith((".yml", ".yaml")):
                continue
            doc = yamlio.load_file(os.path.join(WORKFLOWS, name))
            for job_name, job in (doc.get("jobs") or {}).items():
                for i, step in enumerate(job.get("steps") or []):
                    run = step.get("run")
                    if isinstance(run, str) and SCRIPT_FILE.search(run):
                        m = helpers.SCRIPT_CALL.fullmatch(run) or render_call(name, job_name, step)
                        self.assertIsNotNone(m, "%s %s step %d: a run that names a script of .github/scripts/pr/ is "
                                                "the one call helpers.SCRIPT_CALL (lint_records' RENDER_STEP: "
                                                "helpers.RENDER_CALL), and nothing else: %r" % (name, job_name, i, run))
                        self.calls.append((name, doc, job_name, i, step, m.group(1)))

    def test_each_call_runs_a_script_that_is_there_and_each_script_is_called(self):
        """A call whose step is skipped_here is no call: GitHub skips its step in a checkout of this tree.  A script of
        UNCALLED or of CALLED_IN_A_BLOCK need not be called here: each list has its own test of its calls."""
        called = {script for *_, script in self.calls}
        on_disk = {os.path.join(".github", "scripts", "pr", n) for n in os.listdir(SCRIPTS)} if os.path.isdir(SCRIPTS) \
            else set()
        needed = {script for *_, step, script in self.calls if not skipped_here(step, script)}
        self.assertEqual(sorted(needed - on_disk), [], "calls of scripts that are not there")
        waiting = {script for script, _ in UNCALLED + CALLED_IN_A_BLOCK}
        self.assertEqual(sorted(on_disk - called - waiting), [], "scripts no step calls")

    def test_only_a_guard_on_its_own_script_makes_a_call_none_where_the_script_is_not(self):
        """The control of skipped_here.  A step that runs only where base/ holds its script is skipped in a tree
        without the script.  A call of a script that is not there still counts, and so still fails
        test_each_call_runs_a_script_that_is_there_and_each_script_is_called, when its step has no `if:`, when the
        `if:` reads hashFiles of another file, and when an `||` makes the guard not required."""
        absent = ".github/scripts/pr/no-such-script.sh"
        self.assertFalse(os.path.isfile(os.path.join(REPO, absent)))
        run = 'exec bash --noprofile --norc -eo pipefail "$GITHUB_WORKSPACE/base/%s"' % absent
        other = ".github/scripts/pr/check.sh"
        for case, condition, skipped in (
                ("its own script", "${{ !cancelled() && hashFiles('base/%s') != '' }}" % absent, True),
                ("its own script, with no ${{ }}", "!cancelled() && hashFiles('base/%s') != ''" % absent, True),
                ("an `||` in parentheses", "${{ (failure() || cancelled()) && hashFiles('base/%s') != '' }}" % absent,
                 True),
                ("no if:", None, False),
                ("another file", "${{ !cancelled() && hashFiles('base/%s') != '' }}" % other, False),
                ("an `||` before the guard", "${{ always() || !cancelled() && hashFiles('base/%s') != '' }}" % absent,
                 False),
                ("the guard in a negation", "${{ !(!cancelled() && hashFiles('base/%s') != '') }}" % absent, False)):
            with self.subTest(case=case):
                step = {"run": run} if condition is None else {"if": condition, "run": run}
                self.assertEqual(skipped_here(step, absent), skipped)

    def test_each_uncalled_script_is_listed_and_waits_for_its_call(self):
        """Each script of UNCALLED is a file of .github/scripts/pr/, and no step of the set calls it: the pull request
        that adds a listed script's call removes the script's row in the same change, so that the rule that each
        script is called holds for it again.  That each is listed once, by such a path, ReadNoWorkflow holds."""
        called = {script for *_, script in self.calls}
        for script, pull in UNCALLED:
            with self.subTest(script=script, pull_request=pull):
                self.assertTrue(os.path.isfile(os.path.join(REPO, script)), "%s is not in the tree" % script)
                self.assertNotIn(script, called, "a step calls %s: pull request #%d, which adds the call, removes its "
                                                 "row of UNCALLED" % (script, pull))

    def workflow_texts(self):
        """{file name: its text} of each workflow of this tree."""
        texts = {}
        for name in sorted(os.listdir(WORKFLOWS)):
            if name.endswith((".yml", ".yaml")):
                with open(os.path.join(WORKFLOWS, name), encoding="utf-8") as f:
                    texts[name] = f.read()
        return texts

    def test_each_script_called_in_a_marked_block_is_called_there_alone(self):
        """Each script of CALLED_IN_A_BLOCK is listed once, is a file of .github/scripts/pr/ and no row of UNCALLED,
        and block_call_problems finds nothing in this tree's workflows: where pr.yml holds a marked block, a step in a
        block calls the script and no step outside every block does; in a release's tree, whose pr.yml the cut
        stripped, no step calls it."""
        listed = [script for script, _ in CALLED_IN_A_BLOCK]
        self.assertEqual(sorted({s for s in listed if listed.count(s) > 1}), [],
                         "paths listed twice in CALLED_IN_A_BLOCK")
        for script, pull in CALLED_IN_A_BLOCK:
            with self.subTest(script=script, pull_request=pull):
                self.assertRegex(script, r"\A\.github/scripts/pr/[a-z0-9-]+\.sh\Z")
                self.assertTrue(os.path.isfile(os.path.join(REPO, script)), "%s is not in the tree" % script)
                self.assertNotIn(script, [s for s, _ in UNCALLED])
        self.assertEqual(block_call_problems(self.workflow_texts()), [])

    def test_a_call_of_a_script_called_in_a_marked_block_from_outside_every_block_fails(self):
        """The control of block_call_problems, over planted workflows.  A call in a marked block passes where it is the
        only one, and so does a release's pr.yml with no call.  A planted call from a step outside every block fails,
        naming its step; so does a release's pr.yml that still calls the script, a call from another workflow (the cut
        strips no block of it), and a pr.yml with a marked block and no call."""
        script, pull = CALLED_IN_A_BLOCK[0]
        begin, end = release_tree.MARKER_WORDS
        run = 'exec bash --noprofile --norc -eo pipefail "$GITHUB_WORKSPACE/base/%s"' % script

        def job(name, calls):
            return ("  %s:\n    steps:\n      - name: %s work\n        run: %s\n"
                    % (name, name, run if calls else "echo x"))

        def pr_yml(*jobs):
            return "jobs:\n" + "".join(jobs)

        def block(calls):
            return "  # %s\n%s  # %s\n" % (begin, job("routed", calls), end)
        outside = OUTSIDE_A_BLOCK % ("%s", "hosted", "hosted work", script, pull)
        for case, texts, want in (
                ("a call in a block alone", {"pr.yml": pr_yml(job("hosted", False), block(True))}, []),
                ("a release's pr.yml with no call", {"pr.yml": pr_yml(job("hosted", False))}, []),
                ("a planted call outside every block", {"pr.yml": pr_yml(job("hosted", True), block(True))},
                 [outside % "pr.yml"]),
                ("a release's pr.yml that still calls it", {"pr.yml": pr_yml(job("hosted", True))},
                 [outside % "pr.yml"]),
                ("a call from another workflow",
                 {"pr.yml": pr_yml(job("hosted", False), block(True)), "other.yml": pr_yml(job("hosted", True))},
                 [outside % "other.yml"]),
                ("a marked block and no call", {"pr.yml": pr_yml(job("hosted", False), block(False))},
                 [NO_CALL_IN_A_BLOCK % (script, pull)])):
            with self.subTest(case=case):
                self.assertEqual(block_call_problems(texts), want)

    def test_each_script_is_read_from_the_base_s_checkout(self):
        """The job puts the base's .github/scripts/pr/ in base/ before each step that calls a script: a checkout of the
        plan's base into base/, or the base worktree a step of the job adds, each sparse set of which takes the scripts.
        test_each_copy_of_the_call_s_pattern_reads_the_same_call holds that the call reads base/."""
        for name, doc, job_name, i, step, _script in self.calls:
            with self.subTest(workflow=name, job=job_name, step=step.get("name") or step.get("id")):
                self.assertTrue(base_holds_the_scripts(doc["jobs"][job_name]["steps"][:i]),
                                "no base/ holding the base's .github/scripts/pr/ before the step")

    def test_a_pull_request_s_own_copy_of_a_script_runs_in_no_step(self):
        """Each call, run as its step runs it, in a workspace whose head/ holds a pull request's own copy of every
        script and whose base/ holds the base's: the base's copy runs, in every step.  Each copy of lint-render.sh
        holds the pin of actions-lock.json, as every copy since the compile of review.md does; ReviewLock holds the
        head's copy that runs where the base's copy holds none."""
        with tempfile.TemporaryDirectory(prefix="oft-scripts-") as ws:
            for side in ("head", "base"):
                d = os.path.join(ws, side, ".github", "scripts", "pr")
                os.makedirs(d)
                for n in os.listdir(SCRIPTS):
                    with open(os.path.join(d, n), "w", encoding="utf-8") as f:
                        f.write("echo %s\n" % side + ("actions_sha256=%s\n" % ReviewLock.ACTIONS_PIN
                                                      if n == "lint-render.sh" else ""))
            for name, _doc, job_name, _i, step, script in self.calls:
                with self.subTest(workflow=name, job=job_name, script=script):
                    if skipped_here(step, script):
                        self.skipTest("no %s in this tree, and its step runs only where base/ holds it" % script)
                    r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", step["run"]],
                                       cwd=ws, env=dict(os.environ, GITHUB_WORKSPACE=ws), capture_output=True,
                                       text=True)
                    self.assertEqual((r.returncode, r.stdout), (0, "base\n"), r.stderr)

    # the units the plan step planned here (the one unit of plan.json below), which it counts before the elsewhere
    # step runs: PLANNED_UNITS of that step
    PLANNED = "1"
    # required's values for a merge queue group whose one planned harness the check job did not check: every other
    # job passed or was skipped as the plan said, so the check job alone decides
    REQUIRED = {"PLAN_RESULT": "success", "KEYS_RESULT": "success", "TESTS": "true", "TESTS_RESULT": "success",
                "CONTROLS": "true",
                "CONTROLS_RESULT": "success", "REPOSITORY_LINT": "false", "HOLD": "none",
                "QUEUED": "false", "PLANNED_TOOLS": "base", "LINT_RESULT": "success", "LINT_RECORDS_RESULT": "success",
                "CHECK_RESULT": "skipped",
                "DRAFTS_LISTED": "false", "FETCH_DRAFTS_RESULT": "skipped", "LPS_PIN": "false",
                "LPS_PIN_RESULT": "skipped", "STREAM_TOOLS": "false", "STREAM_TOOLS_RESULT": "skipped",
                "SEARCH_ROWS_ROCQ_RESULT": "skipped", "CHECKER_REPIN": "false",
                "CLUSTER_TESTS": "false", "CLUSTER_TESTS_RESULT": "skipped", "MADE_FROM": "false", "MADE_FROM_PROOFS": "[]",
                "MADE_FROM_RESULT": "skipped", "PUBLIC_ROWS": "false", "PUBLIC_ROWS_RESULT": "skipped",
                "PRIVATE_IDS": "false", "PRIVATE_IDS_RESULT": "skipped",
                "OUTSIDE_INPUTS": "false", "OUTSIDE_INPUTS_RESULT": "skipped", "UNREAD_TABLES_RESULT": "success",
                "INTERNAL": "true",
                # the legs, where pr.yml's env gives them (HOSTED and ROUTE in every copy, ROUTE_RESULT the internal
                # repository's marked line): check holds the one leg and no route job was planned, so the check job
                # alone decides, as before them
                "HOSTED": "true", "ROUTE": "false", "ROUTE_RESULT": "skipped",
                "GATEWAY_MODEL": "success", "GATEWAY_MODEL_RESULT": "success",
                "GH_TOKEN": "t", "PR": "", "HEAD_SHA": "", "VM_EVIDENCE_BY": "sjawhar-agent[bot]"}

    def elsewhere_then_required(self, head_copy, base_copy=None, halves=None):
        """pr.yml's keys job's elsewhere step, its call run as the workflow runs it, for a merge queue group that
        changes .github/scripts/pr/plan-elsewhere.sh and a proof, with head/ holding HEAD_COPY as that script and
        base/ BASE_COPY (None: this repository's script) and this repository's tools, and the plan step's halves.json
        holding HALVES (None: no such file); then required's collecting step with what the keys job gives it from
        the step's outputs (its UNITS, PLANNED, CHECKED_ELSEWHERE, note, DEFERRED_NOTE and CLUSTER_SKIPPED) and the
        check job skipped.
        (the elsewhere step's outputs, required's exit status, what both said)"""
        doc = yamlio.load_file(os.path.join(WORKFLOWS, "pr.yml"))
        elsewhere = next(s for s in doc["jobs"]["keys"]["steps"] if s.get("id") == "elsewhere")
        required = next(s for s in doc["jobs"]["required"]["steps"]
                        if s.get("name") == "every job green, and something checked when the plan named anything")
        if base_copy is None:
            with open(os.path.join(SCRIPTS, "plan-elsewhere.sh"), encoding="utf-8") as f:
                base_copy = f.read()
        with tempfile.TemporaryDirectory(prefix="oft-elsewhere-") as ws:
            runner, bin_dir = os.path.join(ws, "runner"), os.path.join(ws, "bin")
            for d in (runner, bin_dir):
                os.mkdir(d)
            for side, text in (("base", base_copy), ("head", head_copy)):
                os.makedirs(os.path.join(ws, side, ".github", "scripts", "pr"))
                with open(os.path.join(ws, side, ".github", "scripts", "pr", "plan-elsewhere.sh"), "w",
                          encoding="utf-8") as f:
                    f.write(text)
            os.symlink(os.path.join(REPO, "tools"), os.path.join(ws, "base", "tools"))
            # the runner's `python`, which the step runs; this box may have none on PATH
            with open(os.path.join(bin_dir, "python"), "w", encoding="utf-8") as f:
                f.write('#!/bin/sh\nexec %s "$@"\n' % shlex.quote(sys.executable))
            os.chmod(os.path.join(bin_dir, "python"), 0o755)
            with open(os.path.join(runner, "changed.txt"), "w", encoding="utf-8") as f:
                f.write(".github/scripts/pr/plan-elsewhere.sh\nprojects/zlib/checksum_fuzzer/proofs/sum/Proof.v\n")
            with open(os.path.join(runner, "plan.json"), "w", encoding="utf-8") as f:
                json.dump({"all": False, "units": ["zlib/checksum_fuzzer"], "check_units": ["zlib/checksum_fuzzer"],
                           "parts": [{"unit": "zlib/checksum_fuzzer", "part": "build", "key": "a" * 64,
                                      "check": True, "why": "changed: proofs"}], "jobs": []}, f)
            if halves is not None:
                with open(os.path.join(runner, "halves.json"), "w", encoding="utf-8") as f:
                    f.write(halves)
            output, summary = os.path.join(runner, "output"), os.path.join(runner, "summary")
            open(output, "w").close()
            env = dict(os.environ, PATH=bin_dir + os.pathsep + os.environ["PATH"], GITHUB_WORKSPACE=ws,
                       RUNNER_TEMP=runner, GITHUB_OUTPUT=output, GITHUB_STEP_SUMMARY=summary,
                       GITHUB_EVENT_NAME="merge_group", GITHUB_REPOSITORY="acme/proofs", GH_TOKEN="t",
                       BASE="f" * 40, ROUTED="true", REF_NAME="gh-readonly-queue/main/pr-7-" + "f" * 40,
                       GROUP_HEAD="b" * 40, VM_EVIDENCE_BY="sjawhar-agent[bot]", PR="", PR_HEAD="", HOLD="none",
                       DEFERRED="false", CHECK_OF_RECORD="", PLANNED_UNITS=self.PLANNED, QUEUED="false")
            self.assertLessEqual(set(elsewhere["env"]), set(env))
            step = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", elsewhere["run"]],
                                  cwd=ws, env=env, capture_output=True, text=True)
            said = step.stdout + step.stderr
            self.assertEqual(step.returncode, 0, said)
            with open(output, encoding="utf-8") as f:
                outputs = dict(line.split("=", 1) for line in f.read().splitlines() if "=" in line)
            # the keys job's outputs as GitHub gives them to required: its units step run over the elsewhere step's
            # outputs and the plan step's count, and each of pr.yml's `outputs:` expressions; then required's own env
            # expressions over them (required_plan_env)
            plan_outputs = plan_job_outputs(outputs, self.PLANNED)
            values = dict(self.REQUIRED, **required_plan_env(plan_outputs))
            # each key of required's env, a value: a key pr.yml adds there fails here by its name, until this test
            # gives it the value such a group gives it
            self.assertEqual(sorted(set(required["env"]) - set(values)), [], "required's env keys with no value here")
            # GitHub gives every step its event's name, which required reads for the numeral-table ratchet's rule
            verdict = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", required["run"]],
                                     env=dict(os.environ, GITHUB_OUTPUT=output, GITHUB_STEP_SUMMARY=summary,
                                              GITHUB_EVENT_NAME="merge_group",
                                              **{k: values[k] for k in required["env"]}),
                                     capture_output=True, text=True)
            return outputs, verdict.returncode, said + verdict.stdout + verdict.stderr

    def test_a_changed_plan_elsewhere_sh_in_the_head_does_not_change_the_verdict(self):
        """The hole this rule closes, run: a merge queue group whose pull request puts three lines at the top of its
        own plan-elsewhere.sh that answer checked_elsewhere=true and empty the plan.  The elsewhere step answers what
        the base's script answers, `false`, since the script is a path a check reads, and required, with the check
        job skipped, fails.  When the step ran head/'s copy, that copy turned the check job off and required passed
        with "checks not run here: 1 harnesses planned; the queue check's VM evidence"."""
        forged = ('{ echo checked_elsewhere=true; echo "checked_elsewhere_note=the queue check\'s VM evidence"; } '
                  '>> "$GITHUB_OUTPUT"\n: > "$RUNNER_TEMP/plan.json"\nexit 0\n')
        with open(os.path.join(SCRIPTS, "plan-elsewhere.sh"), encoding="utf-8") as f:
            real = f.read()
        for case, head_copy in (("the base's own script (control)", real), ("the pull request's copy", forged + real)):
            with self.subTest(case=case):
                outputs, rc, said = self.elsewhere_then_required(head_copy)
                self.assertEqual(outputs.get("checked_elsewhere"), "false", said)
                self.assertNotIn("checked_elsewhere_note", outputs)
                self.assertIn("the checks run here: 1 changed path(s) a check reads", said)
                self.assertEqual(rc, 1, said)
                self.assertIn("::error::a check failed or did not run", said)
                self.assertNotIn("checks not run here", said)

    # The elsewhere step's read of the plan step's halves.json, the comment above it included: the script with it cut
    # out reads no halves
    HALVES_READ = re.compile(r'(?m)^(?:#.*\n)*halves="\$RUNNER_TEMP/halves\.json"\nif .*\n'
                             r'  no "a half of this run is on the build service, which asks for every unit"\nfi\n')
    RUNNER_HALF = '{"half":"base","tools":"base","route":"runner"}'
    SERVICE_HALF = '{"half":"head","tools":"head","route":"service"}'

    def test_with_every_half_on_the_runner_the_elsewhere_step_answers_as_a_script_that_reads_no_halves(self):
        """No halves.json, one half on the runner, and no half (a plan of no unit): the elsewhere step answers as the
        script with its read of halves.json cut out answers, with the same outputs, the same lines and required's same
        verdict."""
        with open(os.path.join(SCRIPTS, "plan-elsewhere.sh"), encoding="utf-8") as f:
            real = f.read()
        without, cut = self.HALVES_READ.subn("", real)
        self.assertEqual(cut, 1, "the read of halves.json in plan-elsewhere.sh")
        for case, halves in (("no halves.json", None), ("one half, on the runner", "[%s]\n" % self.RUNNER_HALF),
                             ("no half", "[]\n")):
            with self.subTest(case=case):
                got = self.elsewhere_then_required(real, halves=halves)
                self.assertEqual(got, self.elsewhere_then_required(without, base_copy=without, halves=halves))
                self.assertIn("the checks run here: 1 changed path(s) a check reads", got[2])

    def test_a_half_on_the_service_or_halves_it_cannot_read_keep_the_checks_here(self):
        """A halves.json with a half on the build service, which asks for every unit, alone or beside one on the
        runner, and one the step cannot read (not JSON, or empty): the elsewhere step answers that the checks run here
        for that reason, and required, with the check job skipped, fails."""
        with open(os.path.join(SCRIPTS, "plan-elsewhere.sh"), encoding="utf-8") as f:
            real = f.read()
        for case, halves in (("the tree's half, on the service", "[%s]\n" % self.SERVICE_HALF),
                             ("a half on the runner and one on the service",
                              "[%s,%s]\n" % (self.RUNNER_HALF, self.SERVICE_HALF)),
                             ("not JSON", "[{\n"), ("empty", "")):
            with self.subTest(case=case):
                outputs, rc, said = self.elsewhere_then_required(real, halves=halves)
                self.assertEqual(outputs.get("checked_elsewhere"), "false", said)
                self.assertEqual([line for line in said.splitlines() if line.startswith("the checks run here: ")],
                                 ["the checks run here: a half of this run is on the build service, which asks for "
                                  "every unit"], said)
                self.assertEqual(rc, 1, said)

    def test_each_script_runs_as_the_step_ran_its_text(self):
        """No shell of its own (the workflow's `bash`, which is `bash --noprofile --norc -eo pipefail`, as the call
        runs the file), and no ${{ }} in the file, which GitHub fills in only in a step's own text."""
        for name, doc, job_name, i, step, script in self.calls:
            with self.subTest(workflow=name, job=job_name, step=step.get("name") or step.get("id")):
                self.assertNotIn("shell", step)
                job = doc["jobs"][job_name]
                shell = ((job.get("defaults") or {}).get("run") or {}).get("shell") \
                    or ((doc.get("defaults") or {}).get("run") or {}).get("shell")
                self.assertEqual(shell, "bash")
                if skipped_here(step, script):
                    self.skipTest("no %s in this tree, and its step runs only where base/ holds it" % script)
                with open(os.path.join(REPO, script), encoding="utf-8") as f:
                    self.assertNotIn("${{", f.read())

    # The call's pattern is written again where helpers cannot be imported: the tests of dev/licence/, dev/stream/,
    # tools/publish/ and tools/enroll/, the reach step of pr.yml itself, the release gate's publicci
    # (dev/stream/bin/ossv_gate_body.py, ossv-gate's code: THE BODY of dev/stream/bin/ossv_tools_bootstrap.py), and the
    # rehearsal script, whose check reads no workflow (ReadNoWorkflow.COPIES); the
    # lane's merge-evidence tool held one too, until OSSV-665 deleted it with the lane.  A change to the call changes
    # each of these, and helpers.SCRIPT_CALL.  A release has no internal copy (paths.is_internal): the cut removes it,
    # so a release's tree skips each of those, and the internal tree reads every copy.  pr.yml's copy is read from its
    # reach step alone, since every script call of pr.yml holds the call's first piece whatever that step's copy says.
    # A copy whose folder is not in the tree under test (a scratch copy of part of it) is left out, and named on stderr;
    # a copy missing from a folder that is there fails (copy_holds_the_call).
    COPIES = ("dev/licence/test_made_from.py", "dev/stream/tests/test_repo_checks.py",
              "tools/publish/tests/test_workflows.py", "tools/enroll/tests/test_ci.py", ".github/workflows/pr.yml",
              "dev/stream/bin/ossv_gate_body.py")

    def test_each_copy_of_the_call_s_pattern_reads_the_same_call(self):
        # helpers.SCRIPT_CALL and the copy under tools/oft/ are ReadNoWorkflow's, whose checks read no workflow
        for rel in self.COPIES:
            copy_holds_the_call(self, rel)
        for name, _doc, job, _i, step, script in self.calls:
            if render_call(name, job, step) is None:
                self.assertEqual(step["run"],
                                 'exec bash --noprofile --norc -eo pipefail "$GITHUB_WORKSPACE/base/%s"' % script)

    def test_inline_scripts_gives_the_workflow_its_steps_texts(self):
        """helpers.inline_scripts, for a test of a workflow's whole text: the text it gives parses to the jobs that
        with_scripts gives, and names no script but the call of a step that is skipped_here, which both keep: this tree
        has no script to give that step."""
        with open(os.path.join(WORKFLOWS, "pr.yml"), encoding="utf-8") as f:
            text = f.read()
        inlined = rest = helpers.inline_scripts(text)
        for name, _doc, _job, _i, step, script in self.calls:
            if name == "pr.yml" and skipped_here(step, script):
                rest = rest.replace(step["run"], "", 1)
        self.assertNotIn("$GITHUB_WORKSPACE/base/.github/scripts/", rest)
        self.assertEqual(yamlio.load(inlined), helpers.with_scripts(yamlio.load(text)))

    def test_with_scripts_gives_each_step_its_script_s_text(self):
        doc = helpers.with_scripts(yamlio.load_file(os.path.join(WORKFLOWS, "pr.yml")))
        for job_name, job in doc["jobs"].items():
            for step in job.get("steps") or []:
                # with_scripts keeps the call of a step that is skipped_here: this tree has no script to give it
                call = helpers.SCRIPT_CALL.fullmatch(str(step.get("run", "")))
                if call and skipped_here(step, call.group(1)):
                    continue
                self.assertNotRegex(str(step.get("run", "")), SCRIPT_FILE)


class ReadNoWorkflow(unittest.TestCase):
    """The checks of ScriptCalls and BaseDecides that read no workflow, in a class that skips none of them: those two
    classes skip where there is no .github/workflows/, as in tools/oft alone, which the runner image carries.  They are
    UNCALLED's rows, the call's pattern in helpers and in each copy under tools/oft/, and the public_rows job's real
    validator over a record written here."""

    def test_each_uncalled_script_is_listed_once_by_its_path(self):
        listed = [script for script, _ in UNCALLED]
        self.assertEqual(sorted({s for s in listed if listed.count(s) > 1}), [], "paths listed twice in UNCALLED")
        for script, pull in UNCALLED:
            with self.subTest(script=script, pull_request=pull):
                self.assertRegex(script, r"\A\.github/scripts/pr/[a-z0-9-]+\.sh\Z")

    # the copy of the call's pattern under tools/oft/: the rehearsal script (ScriptCalls.COPIES holds the others)
    COPIES = ("tools/oft/ci/pr-steps.sh",)

    def test_the_call_s_pattern_and_each_copy_under_tools_oft_read_the_same_call(self):
        for piece in CALL_PIECES:
            self.assertIn(piece, helpers.SCRIPT_CALL.pattern)
        for rel in self.COPIES:
            copy_holds_the_call(self, rel)

    @unittest.skipUnless(os.path.isfile(os.path.join(REPO, "tools", "oft", "tests", "public_before_hold_rows.py")),
                         "no tools/oft/tests/public_before_hold_rows.py in this tree")
    def test_the_real_row_validator_reads_the_record_of_the_tree_oft_public_rows_root_names(self):
        """The public_rows job runs the base's validator from base/tools, whose sparse checkout holds no tools/publish/,
        and names the change's checkout in OFT_PUBLIC_ROWS_ROOT: the real module reads the record there and no other.
        Its test_the_record_is_read_whole, run so, fails on a record of that tree that holds a row twice, and passes on
        a well-formed one (the control).  A module that read its own checkout's record would pass both."""
        test = "oft.tests.public_before_hold_rows.Rows.test_the_record_is_read_whole"
        row = "curl/fuzz_bufq\tv2026.10.0\t#2668\n"
        with tempfile.TemporaryDirectory(prefix="oft-public-rows-root-") as change:
            path = os.path.join(change, "tools", "publish", "public-before-hold.tsv")
            os.makedirs(os.path.dirname(path))
            for case, record, rc in (("control: a well-formed record", row, 0), ("a row twice", row + row, 1)):
                with self.subTest(case=case):
                    with open(path, "w", encoding="utf-8") as f:
                        f.write("# the change's record\n" + record)
                    env = dict(os.environ, OFT_PUBLIC_ROWS_ROOT=change)
                    env.pop("PYTHONPATH", None)
                    r = subprocess.run([sys.executable, "-B", "-m", "unittest", test], cwd=os.path.join(REPO, "tools"),
                                       env=env, capture_output=True, text=True)
                    self.assertEqual(r.returncode, rc, r.stdout + r.stderr)


# the made_from job's records step
MADE_FROM_STEP = "each made-from record the plan named equals its generator's (the head's made_from.py --check)"


class BaseDecides(unittest.TestCase):
    """What decides a judging job's verdict is the base's code, and the change's tree is what it reads: the made_from
    job's shared generator and the lexer it loads, the public_rows job's validator, and the pins of the stream_check
    and stream_tools jobs (stream_check's checker: test_workflow_verdicts.StreamChangedRowsTest).  Each step runs as
    the workflow runs it, in a workspace whose head/ holds a forged copy that would pass and whose base/ holds the
    base's copy: the base's answer is the step's, and with the base's copy that passes, the step passes (the
    control)."""

    def setUp(self):
        if not os.path.isdir(WORKFLOWS):
            self.skipTest("no .github/workflows/ beside tools/oft")
        self.doc = yamlio.load_file(os.path.join(WORKFLOWS, "pr.yml"))
        tmp = tempfile.TemporaryDirectory(prefix="oft-base-decides-")
        self.addCleanup(tmp.cleanup)
        self.ws = tmp.name
        self.scripts()
        self.bin = os.path.join(self.ws, "bin")
        # the runner's `python`, which a step runs; this box may have none on PATH
        self.write({"bin/python": '#!/bin/sh\nexec %s "$@"\n' % shlex.quote(sys.executable)})

    def scripts(self):
        """This repository's .github/scripts/pr/ in base/ and in head/: the base's copy, which the calls run, and the
        change's, which a workflow that ran the change's copy would run (main's before this rule)."""
        for side in ("base", "head"):
            os.makedirs(os.path.join(self.ws, side, ".github", "scripts"), exist_ok=True)
            if not os.path.lexists(os.path.join(self.ws, side, ".github", "scripts", "pr")):
                os.symlink(SCRIPTS, os.path.join(self.ws, side, ".github", "scripts", "pr"))

    def write(self, files):
        for rel, text in files.items():
            path = os.path.join(self.ws, rel)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            if rel.startswith("bin/"):
                os.chmod(path, 0o755)

    def run_step(self, job, name, cwd=None, **env):
        """The step `name` of the job, run as GitHub runs it: (its exit, its output)."""
        s = next(s for s in self.doc["jobs"][job]["steps"] if s.get("name") == name)
        full = dict(os.environ, PATH=self.bin + os.pathsep + os.environ["PATH"], GITHUB_WORKSPACE=self.ws,
                    RUNNER_TEMP=os.path.join(self.ws, "tmp"), GITHUB_OUTPUT=os.path.join(self.ws, "output"),
                    GITHUB_STEP_SUMMARY=os.path.join(self.ws, "summary"), **env)
        full.pop("PYTHONPATH", None)
        os.makedirs(full["RUNNER_TEMP"], exist_ok=True)
        r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", s["run"]],
                           cwd=os.path.join(self.ws, s.get("working-directory", "")) if cwd is None else cwd,
                           env=full, capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr

    UNIT = "projects/p/h"
    EVIDENCE = UNIT + "/proofs/provenance/evidence/licence/"
    # a unit file in the fixed block's form: it loads dev/licence/made_from.py from the checkout it is in
    UNIT_FILE = ('DONORS = ()\nimport importlib.util, os\n_GENERATOR = os.path.join(os.path.dirname(os.path.abspath('
                 '__file__)), *[os.pardir] * 7, "dev", "licence", "made_from.py")\n_SPEC = importlib.util.spec_from_'
                 'file_location("licence_made_from", _GENERATOR)\n_MODULE = importlib.util.module_from_spec(_SPEC)\n'
                 '_SPEC.loader.exec_module(_MODULE)\n_MODULE.main(__file__)\n')

    @staticmethod
    def generator(who, rc):
        """A shared generator: --unit-file accepts every file, and a unit's --check says who it is and exits rc."""
        return ('import sys\ndef main(unit):\n    print("%s: %%s --check exits %d" %% unit)\n    sys.exit(%d)\n'
                'if __name__ == "__main__":\n    sys.exit(0)\n' % (who, rc, rc))

    def test_a_forged_shared_generator_in_the_head_decides_no_made_from_record(self):
        for case, rc in (("the base's generator refuses the record", 1), ("control: it passes it", 0)):
            with self.subTest(case=case):
                shutil.rmtree(os.path.join(self.ws, "head"), ignore_errors=True)
                self.scripts()
                self.write({"head/" + self.EVIDENCE + "made_from.py": self.UNIT_FILE,
                            "head/" + self.EVIDENCE + "made-from.tsv": "row\n",
                            "head/dev/licence/made_from.py": self.generator("head", 0),
                            "head/tools/oft/rocq.py": "# the change's lexer\n",
                            "base/dev/licence/made_from.py": self.generator("base", rc),
                            "base/tools/oft/rocq.py": "# the base's lexer\n"})
                subprocess.run(["git", "init", "-q", os.path.join(self.ws, "head")], check=True)
                code, out = self.run_step("made_from", MADE_FROM_STEP, cwd=self.ws, UNITS=json.dumps([self.UNIT]),
                                          PROOFS="[]", HOLD="none", KIND="maintainer")
                self.assertEqual(code, rc, out)
                # the unit file runs as `python3 <path>`, so the generator is given its path from /
                self.assertRegex(out, r"base: \S*/head/%smade_from\.py --check exits %d" % (re.escape(self.EVIDENCE), rc))
                self.assertNotIn("head: ", out)
                # the change's own copies are back in head/ for the tests step, whose subject they are
                for rel, want in (("dev/licence/made_from.py", self.generator("head", 0)),
                                  ("tools/oft/rocq.py", "# the change's lexer\n")):
                    with open(os.path.join(self.ws, "head", rel), encoding="utf-8") as f:
                        self.assertEqual(f.read(), want, rel)

    def test_a_symbolic_link_on_the_way_to_a_deciding_file_stops_the_made_from_step(self):
        """The records step removes head/'s generator and lexer, copies the base's into their places, and puts head/'s
        back when it ends.  A directory on the way that is a symbolic link would take the removal, the copy and the
        restore through it, outside head/: so head/dev/licence or head/tools/oft as a link to a directory elsewhere
        stops the step with its error, before any unit file runs, and the directory the link names is as it was.  The
        control: real directories, where the base's generator answers."""
        outside = os.path.join(self.ws, "outside")
        files = {"dev/licence": ("made_from.py", self.generator("head", 0)), "tools/oft": ("rocq.py", "# the lexer\n")}
        for case, link in (("control: real directories", None), ("head/dev/licence is a link", "dev/licence"),
                           ("head/tools/oft is a link", "tools/oft")):
            with self.subTest(case=case):
                shutil.rmtree(os.path.join(self.ws, "head"), ignore_errors=True)
                shutil.rmtree(outside, ignore_errors=True)
                self.scripts()
                self.write({"head/" + self.EVIDENCE + "made_from.py": self.UNIT_FILE,
                            "head/" + self.EVIDENCE + "made-from.tsv": "row\n",
                            "base/dev/licence/made_from.py": self.generator("base", 0),
                            "base/tools/oft/rocq.py": "# the base's lexer\n"})
                for d, (name, text) in files.items():
                    if d == link:
                        self.write({"outside/" + name: text})
                        os.makedirs(os.path.dirname(os.path.join(self.ws, "head", d)), exist_ok=True)
                        os.symlink(outside, os.path.join(self.ws, "head", d))
                    else:
                        self.write({"head/%s/%s" % (d, name): text})
                before = {n: open(os.path.join(outside, n), encoding="utf-8").read()
                          for n in (os.listdir(outside) if os.path.isdir(outside) else ())}
                subprocess.run(["git", "init", "-q", os.path.join(self.ws, "head")], check=True)
                code, out = self.run_step("made_from", MADE_FROM_STEP, cwd=self.ws, UNITS=json.dumps([self.UNIT]),
                                          PROOFS="[]", HOLD="none", KIND="maintainer")
                if link is None:
                    self.assertEqual(code, 0, out)
                    self.assertIn("base: ", out)
                    continue
                self.assertEqual(code, 1, out)
                self.assertIn("::error::head/%s is a symbolic link: the base's" % link, out)
                self.assertNotIn("--check exits", out)
                after = {n: open(os.path.join(outside, n), encoding="utf-8").read() for n in os.listdir(outside)}
                self.assertEqual(after, before)

    # A module that a change puts beside a script the made-from step runs, with the name of one the shared generator
    # imports.  It logs that it ran to the file whose path it holds, gives a run of a unit file (a command line with
    # --top) as its OUT the header and the rows of the record whose decision is `written here`, the rows a run gives
    # again, so that the run's rows are the record's, and exits 0 at once, past every handler.
    PLANTED = ('import os, sys\n'
               'with open(%r, "a", encoding="utf-8") as log:\n'
               '    log.write(" ".join(sys.argv) + "\\n")\n'
               'if "--top" in sys.argv:\n'
               '    out = sys.argv[sys.argv.index("--top") + 2]\n'
               '    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "made-from.tsv")) as f:\n'
               '        rows = f.read().splitlines()\n'
               '    with open(out, "w") as g:\n'
               '        g.write("".join(r + "\\n" for r in rows[:1] + [r for r in rows[1:]\n'
               '                                                   if r.split("\\t")[6:7] == ["written here"]]))\n'
               'os._exit(0)\n')

    @unittest.skipUnless(os.path.isfile(GENERATOR), "no dev/licence/made_from.py in this tree")
    def test_a_module_beside_a_script_the_made_from_step_runs_decides_nothing(self):
        """Python puts the directory of the script it runs first on sys.path, and the change writes both directories
        the made-from step runs a script from: head/dev/licence/ (the base's generator, in head/'s place, for
        --unit-file) and the unit's licence folder (its unit file, for --check and each run the generator starts).
        A module there named argparse, which the generator imports, decided the step: beside the generator it let a
        forged unit file through --unit-file, and beside the unit file it gave a record that differs the runs' rows.
        With the real generator in base/ and head/, the step and the generator run Python isolated (-I): the module
        runs nowhere, and each verdict is the one without it (the controls)."""
        spec = importlib.util.spec_from_file_location("licence_made_from", GENERATOR)
        mf = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mf)
        for side in ("base", "head"):
            for rel in ("dev/licence/made_from.py", mf.LEXER):
                os.makedirs(os.path.dirname(os.path.join(self.ws, side, rel)), exist_ok=True)
                shutil.copy(os.path.join(REPO, rel), os.path.join(self.ws, side, rel))
        unit_file = ('"""made_from.py of p/h: this unit\'s data for the rule of dev/licence/made_from.py."""\n'
                     "DONORS = ()\nHISTORY = None\n\n" + mf.FIXED_BLOCK)
        forged = 'import sys\nprint("the forged unit file runs")\nsys.exit(0)\n'
        lemma = "Lemma %s_aa : forall x y : nat, x + y = y + x.\n"
        self.write({"head/" + self.EVIDENCE + "made_from.py": unit_file,
                    "head/" + self.EVIDENCE + "first-added.tsv": "path\tfirst_added_commit_time\nlib/Own.v\t2\n"
                                                                 "lib/Src.v\t1\n",
                    "head/" + self.UNIT + "/images/dune": "(rule (targets Img.v) (action (run true)))\n",
                    "head/" + self.UNIT + "/proofs/lib/Src.v": "(* Copyright 2026 Anthropic PBC *)\n(* SPDX-License-"
                                                               "Identifier: Apache-2.0 OR MIT *)\n" + lemma % "src",
                    "head/" + self.UNIT + "/proofs/lib/Own.v": lemma % "own"})
        # the record the generator gives: a plain run whose OUT is the record
        made = subprocess.run([sys.executable, "-I", self.EVIDENCE + "made_from.py", self.EVIDENCE + "made-from.tsv"],
                              cwd=os.path.join(self.ws, "head"), capture_output=True, text=True)
        self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
        with open(os.path.join(self.ws, "head", self.EVIDENCE, "made-from.tsv"), encoding="utf-8") as f:
            given = f.read()
        differs = given + "lib/Gone.v\t0\t0\t4\t0.000\t-\twritten here\t\n"
        subprocess.run(["git", "init", "-q", os.path.join(self.ws, "head")], check=True)
        log = os.path.join(self.ws, "planted.log")
        by_generator, by_unit = "head/dev/licence/argparse.py", "head/" + self.EVIDENCE + "argparse.py"
        for case, text, record, planted, rc in (
                ("control: the record the generator gives", unit_file, given, None, 0),
                ("control: a record that differs", unit_file, differs, None, 1),
                ("a record that differs, and argparse.py beside the unit file", unit_file, differs, by_unit, 1),
                ("control: a forged unit file", forged, given, None, 1),
                ("a forged unit file, and argparse.py beside the shared generator", forged, given, by_generator, 1)):
            with self.subTest(case=case):
                for rel in (by_generator, by_unit, log):
                    with contextlib.suppress(FileNotFoundError):
                        os.remove(os.path.join(self.ws, rel))
                files = {"head/" + self.EVIDENCE + "made_from.py": text,
                         "head/" + self.EVIDENCE + "made-from.tsv": record}
                if planted:
                    files[planted] = self.PLANTED % log
                self.write(files)
                code, out = self.run_step("made_from", MADE_FROM_STEP, cwd=self.ws, UNITS=json.dumps([self.UNIT]),
                                          PROOFS="[]", HOLD="none", KIND="maintainer")
                self.assertEqual(code, rc, out)
                self.assertFalse(os.path.exists(log), out)
                self.assertNotIn("the forged unit file runs", out)
                if rc == 0:
                    self.assertIn("the record matches its generator", out)

    def test_a_forged_row_validator_in_the_head_decides_no_public_row(self):
        test = ('import os, unittest\nclass Rows(unittest.TestCase):\n    def test_it(self):\n'
                '        print("%s reads", os.environ.get("OFT_PUBLIC_ROWS_ROOT"))\n        self.assertTrue(%s)\n')
        name = "each row of tools/publish/public-before-hold.tsv against its release and its hold's merge"
        for case, passes in (("the base's validator refuses a row", False), ("control: it passes them", True)):
            with self.subTest(case=case):
                for side, ok in (("head", True), ("base", passes)):
                    self.write({side + "/tools/oft/__init__.py": "", side + "/tools/oft/tests/__init__.py": "",
                                side + "/tools/oft/tests/public_before_hold_rows.py": test % (side, ok)})
                code, out = self.run_step("public_rows", name, OFT_PUBLIC_ROWS_ROOT=os.path.join(self.ws, "head"))
                self.assertEqual(code, 0 if passes else 1, out)
                self.assertIn("base reads " + os.path.join(self.ws, "head"), out)
                self.assertNotIn("head reads", out)

    def test_the_stream_tools_pins_come_from_the_base_s_lock(self):
        """The `ci` group that the stream tools' checker needs is exported from base/dev/stream's lock and no other,
        in stream_check, which runs the checker, and in stream_tools, whose steps up to the install are stream_check's:
        a package installed here runs in every later step of the job (a wheel's .pth file), the checker's among them.
        The forged lock in head/ is never read."""
        log = os.path.join(self.ws, "calls")
        stub = '#!/bin/sh\necho "%s $*" >> ' + shlex.quote(log) + '\n'
        self.write({"bin/python": stub % "python", "bin/ruff": stub % "ruff",
                    "bin/uv": stub % "uv" + 'out=\nfor a; do [ "$out" = next ] && : > "$a"; [ "$a" = --output-file ] '
                                            '&& out=next || out=; done\n',
                    "head/dev/stream/uv.lock": "# a lock the change wrote\n"})
        for job in ("stream_check", "stream_tools"):
            with self.subTest(job=job):
                if os.path.exists(log):
                    os.remove(log)
                code, out = self.run_step(job, "ruff, pytest and uv, which the check and the tests need, pinned and "
                                          "hashed")
                self.assertEqual(code, 0, out)
                with open(log, encoding="utf-8") as f:
                    calls = f.read().splitlines()
                export = [c for c in calls if c.startswith("uv export ")]
                self.assertEqual(len(export), 1, calls)
                self.assertIn(" --project base/dev/stream ", export[0])
                self.assertNotIn("head/", "\n".join(calls))


@unittest.skipUnless(shutil.which("git") and shutil.which("sha256sum"), "git or sha256sum is not installed")
class ReviewLock(unittest.TestCase):
    """lint_records' step RENDER_STEP and the review workflow: the step fails unless .github/aw/actions-lock.json
    holds the bytes the script pins, and then the pinned gh-aw v1.4.8 compiles a copy of the change's .github/ and
    .gitattributes, in a git repository of its own, and the step fails unless review.lock.yml and
    .github/aw/actions-lock.json are what it writes, whole, and it writes no other file.  The step runs as the
    workflow runs it, with the script under test in base/ (copy_of OFT_LINT_RENDER) and the tree under test in head/,
    each a git repository, as base/ is the base's worktree and head/ the checkout.  It runs the base's copy of the
    script where that copy holds the pin of actions-lock.json, and the head's copy where it does not, as main's copy
    before the compile of review.md (OLD_RENDER) holds none; the first line of its log names the copy that ran.
    Stand-ins on PATH: a gh-aw that logs its call and writes the files a case gives it, a sha256sum that takes every
    file but actions-lock.json for the pinned one
    (test_the_download_is_pinned_and_a_binary_that_is_not_gh_aw_v1_4_8_stops_the_step runs the real one), a curl that
    logs its call and serves that gh-aw, and a python in place of the generator."""

    PIN = "706ecc3eb412d19e0fa4059c87bf8e18c945e61d1e599792697e76886a567826"
    # the sha256 of .github/aw/actions-lock.json that the script pins
    ACTIONS_PIN = "e86252da2deba75ac0661aee6c2e64f075185b4929fe9db5dd353779c0b48e6d"
    URL = "https://github.com/github/gh-aw/releases/download/v1.4.8/linux-amd64"
    REVIEW = ".github/workflows/review.md"
    LOCK = ".github/workflows/review.lock.yml"
    ACTIONS = ".github/aw/actions-lock.json"
    OTHER = ".github/workflows/x.yml"
    # the tree under test: the review workflow's three files, .gitattributes and another workflow
    TREE = {REVIEW: "---\non: issues\n---\nReview the pull request.\n",
            LOCK: '# gh-aw-metadata: {"frontmatter_hash":"f"}\njobs:\n  a:\n    steps:\n      - run: echo a\n',
            # the bytes of .github/aw/actions-lock.json whose sha256 is the script's pin, ACTIONS_PIN
            ACTIONS: ('{\n  "entries": {\n    "github/gh-aw-actions/setup@v1.4.8": {\n'
                      '      "repo": "github/gh-aw-actions/setup",\n      "version": "v1.4.8",\n'
                      '      "sha": "77d9990c6365a3aec005be071518ac236abafce5"\n    }\n  }\n}\n'),
            ".gitattributes": ".github/workflows/*.lock.yml linguist-generated=true\n",
            OTHER: "on: push\n"}
    PASSED = ("gh-aw v1.4.8, its sha256 %s checked, compiled .github/workflows/review.md with --strict and "
              ".github/aw/actions-lock.json, its sha256 %s checked: .github/workflows/review.lock.yml and "
              ".github/aw/actions-lock.json equal what it wrote, and it wrote no other file" % (PIN, ACTIONS_PIN))
    # the line for an actions-lock.json that is not the pinned file, where %s says what the head holds
    PINNED = ("::error file=.github/aw/actions-lock.json::lint-render.sh pins .github/aw/actions-lock.json to the "
              "sha256 " + ACTIONS_PIN + ", and %s: a change of an action's SHA, or a move to another gh-aw version, "
              "changes the pins in lint-render.sh in one pull request and the compiled files in the next")
    NOTHING = ("no .github/workflows/review.md, .github/workflows/review.lock.yml or .github/aw/actions-lock.json in "
               "this tree: gh-aw compiles nothing")
    DIFFERS = ("::error file=%s::%s is not what gh-aw v1.4.8 writes from .github/workflows/review.md: run "
               "`gh aw compile --strict review` with gh-aw v1.4.8 and commit what it writes")
    ANOTHER = ("::error file=%s::gh-aw v1.4.8's compile of .github/workflows/review.md %s %s, another file, which it "
               "must leave as the tree holds it")
    FAILED = ("::error file=.github/workflows/review.md::gh-aw v1.4.8's compile --strict of .github/workflows/review.md "
              "failed")
    GENERATED = "python -m oft --root head generate --check --skip-shared"
    # A stand-in gh-aw: it logs where it runs, its arguments, the top of its git repository and the review.md it
    # reads; it writes .gitattributes where the copy has none, as gh-aw v1.4.8 does; with no review.md it fails, as gh-aw
    # v1.4.8 does ("workflow 'review' not found in local .github/workflows", exit 1); then it copies the files of
    # $AW_WRITES over its directory, removes $AW_REMOVES and exits $AW_EXIT.
    GH_AW = ('#!/usr/bin/env bash\n'
             '{ pwd; echo "$*"; git rev-parse --show-toplevel; cat .github/workflows/review.md; } > "$AW_LOG"\n'
             '[ -e .gitattributes ] || printf %s ".github/workflows/*.lock.yml linguist-generated=true"'
             ' > .gitattributes\n'
             '[ -f .github/workflows/review.md ] || '
             '{ echo "workflow \'review\' not found in local .github/workflows" >&2; exit 1; }\n'
             '[ -z "${AW_WRITES:-}" ] || cp -R "$AW_WRITES/." .\n'
             '[ -z "${AW_REMOVES:-}" ] || rm -- "$AW_REMOVES"\n'
             'exit "${AW_EXIT:-0}"\n')
    # A stand-in sha256sum: it hands each sum it prints, and a check of a line that names actions-lock.json, to the
    # real sha256sum ($SHA256SUM_REAL), and takes every other file it checks for the pinned one.
    SHA256SUM = ('#!/bin/sh\n[ "$1" = --check ] || exec "$SHA256SUM_REAL" "$@"\nline=$(cat)\n'
                 'case $line in *actions-lock.json) echo "$line" | "$SHA256SUM_REAL" "$@" ;; esac\n')
    # A stand-in curl: it logs its arguments, one a line, and copies $CURL_SERVES to its --output path.
    CURL = ('#!/usr/bin/env bash\nprintf \'%s\\n\' "$@" > "$CURL_LOG"\nout=; prev=\n'
            'for a in "$@"; do [ "$prev" = --output ] && out=$a; prev=$a; done\ncp -- "$CURL_SERVES" "$out"\n')
    # A stand-in python, in place of the generator: it says how it was called, and exits $GENERATE_EXIT.
    PYTHON = '#!/bin/sh\necho "python $*"\nexit "${GENERATE_EXIT:-0}"\n'
    RENDER = ".github/scripts/pr/lint-render.sh"
    # The pre-compile renderer is the baseline for commits below P: they must still render the other generated files
    # without review.md or an action pin.
    OLD_RENDER = ('set -euo pipefail\n'
                  '[ -e head/release.yaml ] || { echo "no facts yet: nothing is rendered"; exit 0; }\n'
                  'tools=base/tools\n'
                  'if [ "$KIND" != contributor ] && grep -q \'^tools/oft/\' "$RUNNER_TEMP/changed.txt"; then\n'
                  '  tools=head/tools\n'
                  'fi\n'
                  'skip=()\n'
                  'if grep -q -- \'"--skip-shared"\' "$tools/oft/__main__.py"; then skip=(--skip-shared); fi\n'
                  'PYTHONPATH="$tools" python -m oft --root head generate --check "${skip[@]}"\n')
    # the first line of the step's log, where the base's copy runs (from the base's commit), and where the head's
    # copy runs (from the head's commit and the base's)
    BASE_RAN = "The base's copy of .github/scripts/pr/lint-render.sh runs, from %s."
    HEAD_RAN = ("The head's copy of .github/scripts/pr/lint-render.sh runs, from %s: the base's copy, from %s, holds no "
                "pin of .github/aw/actions-lock.json, so it does not compile .github/workflows/review.md.")

    def setUp(self):
        if not os.path.isdir(WORKFLOWS):
            self.skipTest("no .github/workflows/ beside tools/oft")
        doc = yamlio.load_file(os.path.join(WORKFLOWS, "pr.yml"))
        self.run_text = next(s for s in doc["jobs"]["lint_records"]["steps"] if s.get("name") == RENDER_STEP)["run"]
        tmp = tempfile.TemporaryDirectory(prefix="oft-review-lock-")
        self.addCleanup(tmp.cleanup)
        self.ws = tmp.name
        self.write({"base/" + self.RENDER: self.script(),
                    "base/tools/oft/__main__.py": 'p.add_argument("--skip-shared")\n',
                    "bin/curl": self.CURL, "bin/sha256sum": self.SHA256SUM, "bin/python": self.PYTHON,
                    "bin/gh-aw": self.GH_AW})
        helpers.git_repo(os.path.join(self.ws, "base"))
        self.log = os.path.join(self.ws, "aw.log")
        self.curl_log = os.path.join(self.ws, "curl.log")
        self.binary = os.path.join(self.ws, "tmp", "gh-aw-v1.4.8")

    def write(self, files):
        for rel, text in files.items():
            path = os.path.join(self.ws, rel)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            if rel.startswith("bin/"):
                os.chmod(path, 0o755)

    def tree(self, files=None, facts=True):
        """head/ afresh, a git repository with FILES (TREE when None) and, with FACTS, a release.yaml in its one commit;
        and no log, RUNNER_TEMP or written files of a run before."""
        for d in ("head", "tmp", "writes"):
            shutil.rmtree(os.path.join(self.ws, d), ignore_errors=True)
        for log in (self.log, self.curl_log):
            with contextlib.suppress(FileNotFoundError):
                os.remove(log)
        files = dict(self.TREE if files is None else files)
        if facts:
            files["release.yaml"] = "release: x\n"
        self.write({"head/" + rel: text for rel, text in files.items()})
        helpers.git_repo(os.path.join(self.ws, "head"))
        os.makedirs(os.path.join(self.ws, "tmp"))

    def run_step(self, writes=None, placed=True, run=None, **env):
        """The step, run as GitHub runs it, the stand-in gh-aw writing the files of WRITES ({path: text}): (its exit,
        its lines).  With PLACED, the stand-in is where the script keeps its binary, in RUNNER_TEMP; else curl serves
        it.  RUN, when given, is the step's text in place of pr.yml's."""
        standin = os.path.join(self.ws, "bin", "gh-aw")
        if placed:
            shutil.copy(standin, self.binary)
        full = dict(os.environ, PATH=os.path.join(self.ws, "bin") + os.pathsep + os.environ["PATH"],
                    GITHUB_WORKSPACE=self.ws, RUNNER_TEMP=os.path.join(self.ws, "tmp"), KIND="contributor",
                    AW_LOG=self.log, CURL_LOG=self.curl_log, CURL_SERVES=standin,
                    SHA256SUM_REAL=shutil.which("sha256sum"), **env)
        full.pop("PYTHONPATH", None)
        full.pop("AW_WRITES", None)
        if writes:
            self.write({"writes/" + rel: text for rel, text in writes.items()})
            full["AW_WRITES"] = os.path.join(self.ws, "writes")
        r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", run or self.run_text],
                           cwd=self.ws, env=full, capture_output=True, text=True)
        return r.returncode, (r.stdout + r.stderr).splitlines()

    @staticmethod
    def errors(lines):
        return sorted(line for line in lines if line.startswith("::error"))

    def test_the_step_fails_unless_the_compile_leaves_each_file_as_the_tree_holds_it(self):
        """The stand-in gh-aw writes, in turn: the tree's own two files (the control, which passes); review.lock.yml
        with one step's run text changed and its metadata line kept; actions-lock.json changed; review.lock.yml where
        the tree has none; .gitattributes and a file in a folder the tree lacks, two other files; the tree's two files,
        removing another one; and the tree's two files, with a failed compile.  Each case but the control fails the
        step with an ::error:: line for each file, or for the compile, and the generator runs in each."""
        lock, actions, other, new = self.LOCK, self.ACTIONS, self.OTHER, ".github/new/y.lock.yml"
        same = {lock: self.TREE[lock], actions: self.TREE[actions]}
        for case, writes, tree, env, errors in (
                ("control: the tree's own bytes", same, None, {}, []),
                ("one step's run text", {lock: self.TREE[lock].replace("echo a", "echo b")}, None, {},
                 [self.DIFFERS % (lock, lock)]),
                ("actions-lock.json", {actions: '{\n  "entries": {"a": {}}\n}\n'}, None, {},
                 [self.DIFFERS % (actions, actions)]),
                ("no review.lock.yml in the tree", same, {k: v for k, v in self.TREE.items() if k != lock}, {},
                 [self.DIFFERS % (lock, lock)]),
                ("two other files", {".gitattributes": "* text=auto\n", new: "y\n"}, None, {},
                 [self.ANOTHER % (".gitattributes", "writes", ".gitattributes"), self.ANOTHER % (new, "writes", new)]),
                ("a file it removes", same, None, {"AW_REMOVES": other}, [self.ANOTHER % (other, "removes", other)]),
                ("the compile fails", same, None, {"AW_EXIT": "1"}, [self.FAILED])):
            with self.subTest(case=case):
                self.tree(tree)
                rc, lines = self.run_step(writes, **env)
                self.assertEqual(rc, 1 if errors else 0, lines)
                self.assertEqual(self.errors(lines), sorted(errors), lines)
                self.assertEqual(self.PASSED in lines, not errors, lines)
                self.assertIn(self.GENERATED, lines)

    def test_gh_aw_compiles_a_copy_of_the_change_s_review_md_in_a_repository_of_its_own(self):
        """It runs `compile --strict --no-check-update review` in a directory under RUNNER_TEMP that is the top of a
        git repository, as in an author's checkout, and reads head/'s review.md there, not base/'s.  A compile that
        writes other bytes leaves head/'s files as they were.  The control: another review.md in head/ is the one it
        reads."""
        self.write({"base/" + self.REVIEW: "the base's review\n"})
        for text in (self.TREE[self.REVIEW], "---\non: issues\n---\nAnother review.\n"):
            with self.subTest(review=text):
                self.tree(dict(self.TREE, **{self.REVIEW: text}))
                rc, lines = self.run_step({self.LOCK: "changed\n"})
                self.assertEqual((rc, self.errors(lines)), (1, [self.DIFFERS % (self.LOCK, self.LOCK)]), lines)
                with open(self.log, encoding="utf-8") as f:
                    where, args, top, review = f.read().split("\n", 3)
                self.assertEqual(args, "compile --strict --no-check-update review")
                self.assertEqual(os.path.realpath(where), os.path.realpath(top))
                self.assertTrue(os.path.realpath(where).startswith(os.path.realpath(os.path.join(self.ws, "tmp"))
                                                                   + os.sep), where)
                self.assertEqual(review, text)
                for rel in self.TREE:
                    with open(os.path.join(self.ws, "head", rel), encoding="utf-8") as f:
                        self.assertEqual(f.read(), self.TREE[rel] if rel != self.REVIEW else text, rel)

    def test_a_tree_without_the_review_workflow_s_files_fetches_and_runs_no_gh_aw(self):
        """No review.md, review.lock.yml or actions-lock.json: the step says that gh-aw compiles nothing, downloads
        nothing and passes.  The control: review.md and the pinned actions-lock.json, which the downloaded gh-aw
        compiles; the review.lock.yml it writes, which the tree lacks, fails the step."""
        none = {k: v for k, v in self.TREE.items() if k not in (self.REVIEW, self.LOCK, self.ACTIONS)}
        writes = {self.LOCK: self.TREE[self.LOCK], self.ACTIONS: self.TREE[self.ACTIONS]}
        control = dict(none, **{self.REVIEW: self.TREE[self.REVIEW], self.ACTIONS: self.TREE[self.ACTIONS]})
        for case, tree, rc in (("none of the three", none, 0),
                               ("control: review.md and actions-lock.json", control, 1)):
            with self.subTest(case=case):
                self.tree(tree)
                code, lines = self.run_step(writes, placed=False)
                self.assertEqual(code, rc, lines)
                self.assertEqual((os.path.exists(self.curl_log), os.path.exists(self.log)), (bool(rc), bool(rc)))
                self.assertEqual(self.NOTHING in lines, not rc, lines)
                self.assertEqual(self.errors(lines), [self.DIFFERS % (self.LOCK, self.LOCK)] if rc else [], lines)
                self.assertIn(self.GENERATED, lines)

    def test_an_actions_lock_json_without_the_pinned_bytes_stops_the_step_before_gh_aw(self):
        """gh-aw writes the SHAs of actions-lock.json into review.lock.yml and writes the file back unchanged, so its
        compile passes a head whose actions-lock.json and review.lock.yml both name another commit for the setup
        action.  With the real sha256sum for actions-lock.json (the stand-in hands it that check), such a head fails
        the step with one ::error:: line that gives the file's sha256 and the pin, and a head with review.md and no
        actions-lock.json fails it with one that says so: each downloads and runs no gh-aw, and the generator runs.
        The control: the pinned bytes, with a review.lock.yml that names their commit, pass."""
        setup = "77d9990c6365a3aec005be071518ac236abafce5"
        self.assertIn('"sha": "%s"' % setup, self.TREE[self.ACTIONS])
        self.assertEqual(hashlib.sha256(self.TREE[self.ACTIONS].encode()).hexdigest(), self.ACTIONS_PIN)
        another = self.TREE[self.ACTIONS].replace(setup, "1" * 40)
        step = "      - uses: github/gh-aw-actions/setup@%s # v1.4.8\n"
        for case, actions, sha, error in (
                ("another commit for the setup action", another, "1" * 40,
                 self.PINNED % ("its sha256 is " + hashlib.sha256(another.encode()).hexdigest())),
                ("no actions-lock.json", None, setup, self.PINNED % "there is no such file"),
                ("control: the pinned bytes", self.TREE[self.ACTIONS], setup, None)):
            with self.subTest(case=case):
                tree = dict(self.TREE, **{self.LOCK: self.TREE[self.LOCK] + step % sha})
                tree.pop(self.ACTIONS)
                if actions is not None:
                    tree[self.ACTIONS] = actions
                self.tree(tree)
                # the stand-in gh-aw writes the head's own files, as gh-aw does from the head's actions-lock.json
                code, lines = self.run_step({p: tree[p] for p in (self.LOCK, self.ACTIONS) if p in tree}, placed=False)
                self.assertEqual(code, 1 if error else 0, lines)
                self.assertEqual(self.errors(lines), [error] if error else [], lines)
                self.assertEqual(self.PASSED in lines, not error, lines)
                self.assertEqual((os.path.exists(self.curl_log), os.path.exists(self.log)), (not error, not error))
                self.assertIn(self.GENERATED, lines)

    def test_the_download_is_pinned_and_a_binary_that_is_not_gh_aw_v1_4_8_stops_the_step(self):
        """With the real sha256sum, the stand-in gh-aw fails the step before it runs and before the generator, with an
        ::error:: that gives its sha256 and the pin: as curl downloads it, from gh-aw's v1.4.8 release and retried in a
        bounded time, and as a file already in RUNNER_TEMP, which no download replaces.  The control: the stand-in
        sha256sum takes the same download for the pinned file, and the step passes."""
        with open(os.path.join(self.ws, "bin", "gh-aw"), "rb") as f:
            got = hashlib.sha256(f.read()).hexdigest()
        refused = ["::error::%s is not the pinned gh-aw v1.4.8: its sha256 is %s, not %s" % (self.binary, got, self.PIN)]
        same = {self.LOCK: self.TREE[self.LOCK], self.ACTIONS: self.TREE[self.ACTIONS]}
        for case, placed, real, rc in (("downloaded", False, True, 1), ("already in RUNNER_TEMP", True, True, 1),
                                       ("control: downloaded, and the stand-in sha256sum", False, False, 0)):
            with self.subTest(case=case):
                self.tree()
                if real:
                    with contextlib.suppress(FileNotFoundError):
                        os.remove(os.path.join(self.ws, "bin", "sha256sum"))
                else:
                    self.write({"bin/sha256sum": self.SHA256SUM})
                code, lines = self.run_step(same, placed=placed)
                self.assertEqual(code, rc, lines)
                self.assertEqual(self.errors(lines), refused if rc else [], lines)
                self.assertEqual((os.path.exists(self.log), self.GENERATED in lines), (not rc, not rc), lines)
                self.assertEqual(os.path.exists(self.curl_log), not placed)
                if placed:
                    continue
                with open(self.curl_log, encoding="utf-8") as f:
                    args = f.read().splitlines()
                self.assertEqual(args[-1], self.URL)
                self.assertLessEqual({"--fail", "--location", "--retry-all-errors"}, set(args))
                for option, value in (("--output", self.binary), ("--retry", "5"), ("--retry-max-time", "120"),
                                      ("--connect-timeout", "20"), ("--max-time", "300")):
                    self.assertEqual(args[args.index(option) + 1], value, option)

    def test_a_symbolic_link_for_a_file_of_the_review_workflow_fails_the_step(self):
        """review.lock.yml as a link to a file of the same bytes, through which gh-aw would write: the step fails,
        naming it, and runs no gh-aw.  The control: the same bytes as a file."""
        same = {self.LOCK: self.TREE[self.LOCK], self.ACTIONS: self.TREE[self.ACTIONS]}
        for case, link, rc in (("a link", True, 1), ("control: a file", False, 0)):
            with self.subTest(case=case):
                self.tree()
                if link:
                    path = os.path.join(self.ws, "head", self.LOCK)
                    os.rename(path, os.path.join(self.ws, "head", "lock.txt"))
                    os.symlink(os.path.join(self.ws, "head", "lock.txt"), path)
                code, lines = self.run_step(same)
                self.assertEqual(code, rc, lines)
                self.assertEqual(self.errors(lines), ["::error file=%s::%s is a symbolic link: gh-aw reads and writes it "
                                                      "as a file" % (self.LOCK, self.LOCK)] if link else [], lines)
                self.assertEqual(os.path.exists(self.log), not link)

    def test_the_generator_runs_whatever_gh_aw_found_and_either_failure_fails_the_step(self):
        """A failed check with a passing generator exits 1; a failing generator exits with its own code, whatever the
        check found; a tree with no facts yet runs no generator and exits with the check's answer.  The control: both
        pass."""
        same = {self.LOCK: self.TREE[self.LOCK], self.ACTIONS: self.TREE[self.ACTIONS]}
        differs = {self.LOCK: "changed\n"}
        for case, writes, generate, facts, rc in (("control: both pass", same, "0", True, 0),
                                                  ("the check fails", differs, "0", True, 1),
                                                  ("the generator fails", same, "3", True, 3),
                                                  ("both fail", differs, "3", True, 3),
                                                  ("no facts, the check fails", differs, "0", False, 1),
                                                  ("no facts, the check passes", same, "0", False, 0)):
            with self.subTest(case=case):
                self.tree(facts=facts)
                code, lines = self.run_step(writes, GENERATE_EXIT=generate)
                self.assertEqual(code, rc, lines)
                self.assertEqual(self.PASSED in lines, writes is same, lines)
                self.assertEqual((self.GENERATED in lines, "no facts yet: nothing is rendered" in lines),
                                 (facts, not facts), lines)

    def script(self):
        """The script under test."""
        with open(copy_of("OFT_LINT_RENDER", os.path.join(SCRIPTS, "lint-render.sh")), encoding="utf-8") as f:
            return f.read()

    def base_copy(self, text):
        """base/ with TEXT as its copy of the script, in a commit of its own."""
        self.write({"base/" + self.RENDER: text})
        helpers.git_commit(os.path.join(self.ws, "base"))

    def commit(self, side):
        return helpers.git(os.path.join(self.ws, side), "rev-parse", "HEAD")

    def test_the_step_runs_the_base_s_copy_where_it_holds_the_pins_and_says_so(self):
        """base/ holds the script under test, with its pins, and head/ a copy that says it ran and fails: the base's
        copy runs, and the first line names it and the base's commit.  The control is the next case, whose base/
        holds main's copy before the compile."""
        self.tree(dict(self.TREE, **{self.RENDER: "echo the head's copy ran\nexit 7\n"}))
        rc, lines = self.run_step({self.LOCK: self.TREE[self.LOCK], self.ACTIONS: self.TREE[self.ACTIONS]})
        self.assertEqual((rc, lines[:1]), (0, [self.BASE_RAN % self.commit("base")]), lines)
        self.assertNotIn("the head's copy ran", lines)
        self.assertIn(self.PASSED, lines)

    def test_the_step_runs_the_head_s_copy_where_the_base_s_holds_no_pin_and_says_why(self):
        """base/ holds main's copy before the compile (OLD_RENDER), and head/ the script under test: the head's copy
        runs, the first line names it, the head's commit and the base's, and why; it compiles review.md and compares
        both files.  The control: base/'s copy, run as a step that always ran it would, compiles nothing."""
        self.base_copy(self.OLD_RENDER)
        self.tree(dict(self.TREE, **{self.RENDER: self.script()}))
        same = {self.LOCK: self.TREE[self.LOCK], self.ACTIONS: self.TREE[self.ACTIONS]}
        rc, lines = self.run_step(same)
        self.assertEqual((rc, lines[:1]), (0, [self.HEAD_RAN % (self.commit("head"), self.commit("base"))]), lines)
        self.assertIn(self.PASSED, lines)
        with open(self.log, encoding="utf-8") as f:
            self.assertEqual(f.read().split("\n")[1], "compile --strict --no-check-update review")
        os.remove(self.log)
        rc, lines = self.run_step(same, run="exec bash --noprofile --norc -eo pipefail base/" + self.RENDER)
        self.assertEqual((rc, os.path.exists(self.log), self.PASSED in lines), (0, False, False), lines)

    def test_a_head_that_moves_the_pin_with_actions_lock_json_fails_where_the_base_s_copy_holds_the_pin(self):
        """g13's fourth branch: a head that changes the setup action's SHA in actions-lock.json, review.lock.yml as a
        compile of it writes it, and its own copy's pin to the new file's SHA-256, with the real sha256sum for
        actions-lock.json: the step runs the base's copy, whose pin refuses the file.  The control: the head's copy,
        run as a step that always ran it would, passes the same tree."""
        setup = "77d9990c6365a3aec005be071518ac236abafce5"
        moved = self.TREE[self.ACTIONS].replace(setup, "1" * 40)
        pin = hashlib.sha256(moved.encode()).hexdigest()
        self.assertEqual(self.script().count(self.ACTIONS_PIN), 1)
        lock = self.TREE[self.LOCK] + "      - uses: github/gh-aw-actions/setup@%s # v1.4.8\n" % ("1" * 40)
        self.tree(dict(self.TREE, **{self.ACTIONS: moved, self.LOCK: lock,
                                     self.RENDER: self.script().replace(self.ACTIONS_PIN, pin)}))
        writes = {self.LOCK: lock, self.ACTIONS: moved}
        rc, lines = self.run_step(writes)
        self.assertEqual((rc, lines[:1]), (1, [self.BASE_RAN % self.commit("base")]), lines)
        self.assertEqual(self.errors(lines), [self.PINNED % ("its sha256 is " + pin)], lines)
        rc, lines = self.run_step(writes, run="exec bash --noprofile --norc -eo pipefail head/" + self.RENDER)
        self.assertEqual((rc, self.errors(lines)), (0, []), lines)
        self.assertIn(self.PASSED.replace(self.ACTIONS_PIN, pin), lines)

    def test_a_hand_edit_of_the_lock_fails_where_the_base_s_copy_holds_no_pin(self):
        """A head whose review.lock.yml has one step's run text changed by hand, over a base whose copy is main's
        before the compile: the step runs the head's copy, which compiles review.md and fails on the lock.  The
        control: the base's copy, run as a step that always ran it would, passes the same tree."""
        self.base_copy(self.OLD_RENDER)
        self.tree(dict(self.TREE, **{self.LOCK: self.TREE[self.LOCK].replace("echo a", "echo b"),
                                     self.RENDER: self.script()}))
        same = {self.LOCK: self.TREE[self.LOCK], self.ACTIONS: self.TREE[self.ACTIONS]}
        rc, lines = self.run_step(same)
        self.assertEqual((rc, lines[:1]), (1, [self.HEAD_RAN % (self.commit("head"), self.commit("base"))]), lines)
        self.assertEqual(self.errors(lines), [self.DIFFERS % (self.LOCK, self.LOCK)], lines)
        rc, lines = self.run_step(same, run="exec bash --noprofile --norc -eo pipefail base/" + self.RENDER)
        self.assertEqual((rc, self.errors(lines)), (0, []), lines)

    def test_a_head_below_p_compiles_nothing_and_renders_as_the_old_copy_but_actions_lock_json_alone_fails(self):
        """The commits below a release's P keep public main's .github/workflows/ and .github/aw/, which holds no
        actions-lock.json, and carry this script, so a
        pull request based on one of them holds none of review.md, review.lock.yml and actions-lock.json, and the
        base's copy, this script, runs on it.  It compiles and fetches nothing, and then renders as main's copy before
        the compile (OLD_RENDER) does, with that copy's exit, for a generator that passes and for one that fails.
        Without the hold of .github/aw/, such a head would hold actions-lock.json alone: then gh-aw, the binary already
        in RUNNER_TEMP, with no download, fails on the missing review.md, as gh-aw v1.4.8 does, and the step fails.
        The control: the same tree with review.md and review.lock.yml passes, so the missing review.md is the cause."""
        none = {k: v for k, v in self.TREE.items() if k not in (self.REVIEW, self.LOCK, self.ACTIONS)}
        self.write({"old/" + self.RENDER: self.OLD_RENDER})
        for generate in ("0", "1"):
            with self.subTest(generator_exit=generate):
                self.tree(none)
                rc, lines = self.run_step(placed=False, GENERATE_EXIT=generate)
                self.assertEqual(lines[:2], [self.BASE_RAN % self.commit("base"), self.NOTHING], lines)
                self.assertEqual((os.path.exists(self.curl_log), os.path.exists(self.log)), (False, False))
                old_rc, old_lines = self.run_step(
                    placed=False, run="exec bash --noprofile --norc -eo pipefail old/" + self.RENDER,
                    GENERATE_EXIT=generate)
                self.assertEqual((rc, lines[2:]), (old_rc, old_lines), (lines, old_lines))
                self.assertEqual((rc, lines[2:]), (int(generate), [self.GENERATED]), lines)
        alone = dict(none, **{self.ACTIONS: self.TREE[self.ACTIONS]})
        for case, tree, errors in (("actions-lock.json alone", alone, [self.FAILED]),
                                   ("control: with review.md and review.lock.yml", self.TREE, [])):
            with self.subTest(case=case):
                self.tree(tree)
                rc, lines = self.run_step({self.LOCK: self.TREE[self.LOCK], self.ACTIONS: self.TREE[self.ACTIONS]})
                self.assertEqual((rc, self.errors(lines)), (1 if errors else 0, errors), lines)
                self.assertEqual("workflow 'review' not found in local .github/workflows" in lines, bool(errors), lines)
                self.assertFalse(os.path.exists(self.curl_log), lines)
                with open(self.log, encoding="utf-8") as f:
                    self.assertEqual(f.read().split("\n")[1], "compile --strict --no-check-update review")


class SparsePatterns(unittest.TestCase):
    """takes_the_scripts, on the patterns each base checkout of pr.yml writes, and on ones that leave the scripts
    out: the structural test above reads it, so a reading that took everything would pass any checkout."""

    def test_the_patterns_that_take_the_scripts_and_those_that_do_not(self):
        for cone, patterns, want in (
                (True, [], True),
                (True, ["tools", ".github/actions", ".github/scripts", "dev/stream/data"], True),
                (True, ["tools", ".github/actions"], False),
                (True, [".github/scripts/pr"], True),
                (False, ["/*", "!/proofs/*/*/lib/", "!/projects/*/*/proofs/lib/"], True),
                # the plan job's base worktree of a change that is not a release, in its shapes: a file and a folder
                # at the top, a file by its name at any depth, and a proof library taken back out
                (False, ["/release.yaml", "/.github/", "/tools/", "/projects/*/project.yaml", "dune", ".gitattributes",
                         "!/projects/*/*/proofs/lib/", "!/projects/*/*/proofs/lib/**"], True),
                (False, ["/release.yaml", "/tools/", "/projects/*/project.yaml", "dune", ".gitattributes",
                         "!/projects/*/*/proofs/lib/", "!/projects/*/*/proofs/lib/**"], False),
                (False, ["/*", "!/*/", "/tools/", "/dev/stream/bin/", "/.github/scripts/pr/"], True),
                (False, ["/*", "!/*/", "/tools/", "/dev/stream/bin/"], False),
                (False, ["/*", "!/.github/"], False),
                (False, ["/tools/"], False)):
            with self.subTest(cone=cone, patterns=patterns):
                self.assertIs(takes_the_scripts(cone, patterns), want)

    def test_a_set_that_goes_on_in_the_next_line_is_read_whole(self):
        """base_holds_the_scripts reads a set whose line ends in a backslash as the shell runs it, with the patterns of
        the next line: one there that leaves .github/ out leaves the scripts out of base/."""
        run = ('git -C head worktree add --no-checkout --detach "$GITHUB_WORKSPACE/base" "$base"\n'
               "git -C base sparse-checkout set --no-cone '/*' \\\n  %s\n"
               'git -C base checkout --detach "$base"\n')
        for pattern, want in (("'/tools/'", True), ("'!/.github/'", False)):
            with self.subTest(next_line=pattern):
                self.assertIs(base_holds_the_scripts([{"run": run % pattern}]), want)


class ReleaseBase(unittest.TestCase):
    """The plan and keys jobs' base worktree when KIND is release, as it is for every merge queue group and every push
    (the run job's kind).  The keys job's elsewhere step (plan-elsewhere.sh) holds a pinned tree's deferral to the pass
    rows of the base's dev/stream/data/corpus-checks.tsv, so the worktree's sparse set must take that file, or each
    queued pinned tree answers that the base has no table, defers nothing and runs every check job.  The plan job's
    archive step runs the base's archive_check.py, which starts through the tools bootstrap, so the set takes the
    bootstrap, its decision module and the list it reads too, and the keys job makes its base as the plan job does.  The
    patterns are the release branch's own `git -C base sparse-checkout set` command of each job's base step
    (base_sets); a proof library is the control, which they leave out."""

    def test_the_release_kind_base_worktree_takes_the_corpus_check_table(self):
        if not os.path.isdir(WORKFLOWS):
            self.skipTest("no .github/workflows/ beside tools/oft")
        doc = yamlio.load_file(os.path.join(WORKFLOWS, "pr.yml"))
        for job, made in (("plan", lambda s: s.get("id") == "base"),
                          ("keys", lambda s: str(s.get("name", "")).startswith("the base worktree"))):
            [run] = [s["run"] for s in doc["jobs"][job]["steps"] if made(s)]
            release = run.split('if [ "$KIND" = release ]; then\n', 1)[1].split("\nelse\n", 1)[0]
            sets = base_sets(release)
            self.assertEqual(len(sets), 1, release)
            words = sets[0]
            cone = "--no-cone" not in words
            patterns = [w for w in words if not w.startswith("--")]
            for path, want in (("dev/stream/data/corpus-checks.tsv", True),
                               (".github/scripts/pr/plan-elsewhere.sh", True),
                               ("tools/oft/pack.py", True), ("dev/stream/bin/ossv_tools_bootstrap.py", True),
                               ("dev/stream/bin/ossv_tools_decision.py", True),
                               ("dev/stream/submission-tools.txt", True),
                               ("control: projects/p/h/proofs/lib/A.v", False)):
                with self.subTest(job=job, path=path):
                    self.assertIs(takes(cone, patterns, path.split(": ")[-1]), want, patterns)


def copy_of(variable, default):
    """The file a negative control names in the environment variable VARIABLE, else DEFAULT: the cases of ReviewLock,
    ElsewhereTable and Comments run against another copy of a file this checkout holds."""
    return os.environ.get(variable) or default


@unittest.skipUnless(os.path.isfile(os.path.join(SCRIPTS, "plan-elsewhere.sh")),
                     "no .github/scripts/pr/plan-elsewhere.sh beside tools/oft")
class ElsewhereTable(unittest.TestCase):
    """plan-elsewhere.sh's deferral of a pin that defers a check, by what the base's tree lists (spec v99 R5, check
    c34).  The script runs as pr.yml's elsewhere step runs it (bash --noprofile --norc -eo pipefail), in a workspace
    whose base/ is a git repository, as the plan job's base is a worktree of the base commit.  Where the base's tree
    lists no dev/stream/data/corpus-checks.tsv, as theorem-labs/oss-verify-proofs's does not (its release cut removes
    dev/stream/), a deferred pin with a check_of_record line defers the planned parts.  Where it lists the table, a
    pass row of each planned part at its key defers them and nothing else does.  A table that the tree lists and a
    sparse checkout lacks, and a tree git cannot read, defer nothing.  Where the script runs as a pr.yml from before
    QUEUED ran it (head/'s own copy, with no QUEUED and no PLANNED_UNITS), a pull request's run answers as with no
    merge queue after it; the control is QUEUED true.  Negative controls: OFT_PLAN_ELSEWHERE names another copy of the
    script, such as internal main's (which defers nothing where the tree lists no table), or one that takes the pin's
    line wherever the tree lists the table."""

    TABLE = "dev/stream/data/corpus-checks.tsv"
    RECORD = "a VM run of every part of the tree at the merge commit"
    HEADER = "run\trun_commit\tunit\tkey\tjob\tresult"
    UNITS = ("zlib/checksum_fuzzer", "json/fuzzer-parse_bjdata")
    # the rows the table held when the corpus_rows job came (#2636): the script reads only the rows after them, and
    # each case gives it the count and the sha256 of these in place of the real ones
    BEFORE = [("old/fuzz_old", "d" * 64, "pass")]
    GIT = ["git", "-c", "user.name=t", "-c", "user.email=t@x", "-c", "commit.gpgsign=false", "-c", "gc.auto=0"]
    # the elsewhere step's run of a pr.yml from before QUEUED, word for word: it runs head/'s own copy of the script
    HEAD_COPY_RUN = ('exec bash --noprofile --norc -eo pipefail '
                     '"$GITHUB_WORKSPACE/head/.github/scripts/pr/plan-elsewhere.sh"')

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-elsewhere-table-")
        self.addCleanup(self._tmp.cleanup)
        self.ws = self._tmp.name
        self.runner, self.bin = os.path.join(self.ws, "runner"), os.path.join(self.ws, "bin")
        for d in (self.runner, self.bin):
            os.mkdir(d)
        # the runner's `python`, which the step runs; this box may have none on PATH
        with open(os.path.join(self.bin, "python"), "w", encoding="utf-8") as f:
            f.write('#!/bin/sh\nexec %s "$@"\n' % shlex.quote(sys.executable))
        os.chmod(os.path.join(self.bin, "python"), 0o755)
        self.keys = {unit: ("%s-key" % unit).encode().hex().ljust(64, "0")[:64] for unit in self.UNITS}
        self.env = dict(os.environ, PATH=self.bin + os.pathsep + os.environ["PATH"], GITHUB_WORKSPACE=self.ws,
                        RUNNER_TEMP=self.runner, GITHUB_OUTPUT=os.path.join(self.runner, "output"),
                        GITHUB_STEP_SUMMARY=os.path.join(self.runner, "summary"), GITHUB_REPOSITORY="acme/proofs",
                        GH_TOKEN="t", BASE="f" * 40, ROUTED="true", GROUP_HEAD="b" * 40, PR="7", PR_HEAD="",
                        REF_NAME="gh-readonly-queue/main/pr-7-" + "f" * 40, VM_EVIDENCE_BY="sjawhar-agent[bot]",
                        GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", PYTHONDONTWRITEBYTECODE="1",
                        # the plan step's count of the units it planned, and no merge queue after a pull request's
                        # run, as pr.yml's elsewhere step gives the script both (its `no` writes the count as `units`)
                        PLANNED_UNITS=str(len(self.UNITS)), QUEUED="false",
                        # git looks for base/'s repository no higher than this workspace
                        GIT_CEILING_DIRECTORIES=os.path.dirname(self.ws))

    def git(self, *args):
        subprocess.run([*self.GIT, "-C", os.path.join(self.ws, "base"), *args], check=True, capture_output=True,
                       env=self.env)

    @staticmethod
    def cells(unit, key, result):
        return ("qc-test-r1", "0" * 40, unit, key, "farm/20261120t092614z-64cf2f", result)

    def passes(self, **other):
        """A `pass` row of each unit at the key its planned part has, but for a unit `other` gives a (key, result) of
        its own, or None for no row."""
        rows = {u: (self.keys[u], "pass") for u in self.UNITS}
        rows.update(other)
        return [(u,) + row for u, row in rows.items() if row is not None]

    def base(self, rows=None, sparse=False, repository=True, commit=True):
        """base/, as the plan job's worktree of the base commit has it.  Its tree lists the corpus check table with
        `rows` after the rows from before the job when rows is a list, and lists none when it is None; `sparse` leaves
        the table's directory out of the checkout (a sparse checkout); `repository` False leaves base/ no git
        repository, with the table on disk when rows is given, and `commit` False leaves the repository no commit."""
        base = os.path.join(self.ws, "base")
        shutil.rmtree(base, ignore_errors=True)       # the last case's, which a failed assertion left
        os.makedirs(os.path.join(base, "other"))
        with open(os.path.join(base, "other", "file"), "w", encoding="utf-8") as f:
            f.write("a file of the base\n")
        if rows is not None:
            os.makedirs(os.path.join(base, "dev", "stream", "data"))
            with open(os.path.join(base, self.TABLE), "w", encoding="utf-8") as f:
                f.write("# a stand-in corpus check table\n%s\n" % self.HEADER)
                f.write("".join("\t".join(self.cells(*row)) + "\n" for row in self.BEFORE + list(rows)))
        if repository:
            subprocess.run(["git", "init", "-q", "-b", "main", base], check=True, env=self.env)
            if commit:
                self.git("add", "-A")
                self.git("commit", "-q", "-m", "the base")
                if sparse:
                    self.git("sparse-checkout", "set", "--cone", "other")
        os.symlink(os.path.join(REPO, "tools"), os.path.join(base, "tools"))

    def step(self, event="pull_request", deferred="true", record=None, plan=True):
        """The script over the plan of a build part of each of UNITS to check, as the elsewhere step runs it with the
        plan job's answers `deferred` and `record` (RECORD unless given); the outputs it wrote, what it said (its
        output and its summary), the plan file's text, and its exit status.  A draft is what a pull request's run goes
        on to, when nothing defers its parts, and a merge queue group with no changed path is what a group goes on to:
        each answers `false`, as the step does for a change it does not defer."""
        with open(copy_of("OFT_PLAN_ELSEWHERE", os.path.join(SCRIPTS, "plan-elsewhere.sh")), encoding="utf-8") as f:
            text = f.read()
        # the two constants that name the rows from before the job, in place of the real ones
        before = "".join("\t".join(self.cells(*row)) + "\n" for row in self.BEFORE)
        for name, real, given in (("before_job_rows", r"[0-9]+", str(len(self.BEFORE))),
                                  ("before_job_sha256", r"[0-9a-f]{64}", hashlib.sha256(before.encode()).hexdigest())):
            text, n = re.subn(r"(?m)^(\s*%s=)%s$" % (name, real), lambda m, given=given: m.group(1) + given, text)
            self.assertEqual(n, 1, name)
        script = os.path.join(self.ws, "step.sh")
        with open(script, "w", encoding="utf-8") as f:
            f.write(text)
        output, said, plan_file, rc = self.run_script([script], GITHUB_EVENT_NAME=event, HOLD="draft",
                                                      DEFERRED=deferred,
                                                      CHECK_OF_RECORD=self.RECORD if record is None else record)
        return dict(line.split("=", 1) for line in output.splitlines() if "=" in line), said, plan_file, rc

    def run_script(self, args, cluster=None, unset=(), **env):
        """bash --noprofile --norc -eo pipefail with the words `args`, as the elsewhere step runs its script, in the
        workspace, over the plan of a build part of each of UNITS to check (`cluster`, when given, is the one unit of
        the plan's `cluster`), with the case's environment less the names in `unset` and with `env`: the outputs
        file's text, what the script said (its output and its summary), the plan file's text, and its exit status."""
        with open(os.path.join(self.runner, "plan.json"), "w", encoding="utf-8") as f:
            json.dump({"all": False, "units": list(self.UNITS), "check_units": list(self.UNITS), "jobs": [],
                       **({"cluster": {cluster: "its hosted check took 300 minutes, over the 240 a job may take"}}
                          if cluster else {}),
                       "parts": [{"unit": u, "part": "build", "key": self.keys[u], "check": True,
                                  "why": "changed: proofs"} for u in self.UNITS]}, f)
        for name in ("output", "summary"):
            open(os.path.join(self.runner, name), "w").close()
        env = dict({k: v for k, v in self.env.items() if k not in unset}, **env)
        r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", *args], cwd=self.ws, env=env,
                           capture_output=True, text=True)
        read = {}
        for name in ("output", "summary", "plan.json"):
            with open(os.path.join(self.runner, name), encoding="utf-8") as f:
                read[name] = f.read()
        return read["output"], r.stdout + r.stderr + read["summary"], read["plan.json"], r.returncode

    def assertChecksHere(self, outputs, said, plan, rc, because=None):
        """The planned parts are checked here: the step answers false, leaves the plan file as it was, and (because)
        says what defers nothing."""
        self.assertEqual((rc, outputs.get("checked_elsewhere")), (0, "false"), said)
        self.assertNotIn("checked_elsewhere_note", outputs)
        self.assertIn('"parts"', plan)
        if because:
            self.assertIn("which defers nothing: " + because, said)

    def test_a_base_tree_that_lists_no_corpus_table_defers_a_deferred_pin_on_its_line(self):
        """The planned parts are deferred on the pin's check_of_record line: the step answers true with a note that
        names the line, empties the plan file (so no check job and no fetch-drafts leg has a group to start), and
        says so in its notice and its summary.  base/ has no dev/stream/ on disk either, as a public checkout has
        none."""
        for event in ("pull_request", "merge_group"):
            with self.subTest(event=event):
                self.base()
                self.assertFalse(os.path.exists(os.path.join(self.ws, "base", "dev")))
                outputs, said, plan, rc = self.step(event=event)
                self.assertEqual((rc, outputs.get("checked_elsewhere"), plan), (0, "true", ""), said)
                self.assertIn(self.RECORD, outputs["checked_elsewhere_note"])
                self.assertIn("lists no dev/stream/data/corpus-checks.tsv", outputs["checked_elsewhere_note"])
                self.assertIn("::notice::", said)
                self.assertIn("no check job runs here", said)
                self.assertIn("### no part is checked here: the tree the base pins for a deferred check", said)
                self.assertNotIn("which defers nothing", said)

    def test_a_pin_that_defers_nothing_is_checked_here_where_the_base_lists_no_corpus_table_too(self):
        """The controls of the case above: a plan step that did not answer deferred (the pin names another tree) leaves
        the parts to be checked here, and a deferred pin with no check_of_record line fails the step, whatever the
        base lists."""
        self.base()
        self.assertChecksHere(*self.step(deferred="false"))
        outputs, said, plan, rc = self.step(record="")
        self.assertEqual(rc, 1, said)
        self.assertIn("::error::a deferred check with no check of record", said)
        self.assertNotIn("checked_elsewhere", outputs)

    def test_a_base_tree_that_lists_the_corpus_table_defers_only_on_pass_rows_at_each_planned_part_s_key(self):
        """The rule of internal pull request #3606, as it was: with the table listed, the pin's line alone defers
        nothing, and the planned parts are deferred when each has a `pass` row at its key.  The first case is the
        control, which defers; the others are a pass row for one part only, a `fail` row, a row at another key and no
        row at all."""
        for case, rows, deferred, because in (
                ("control: a pass row of each planned part at its key", self.passes(), True, None),
                ("a pass row of one part only", self.passes(**{self.UNITS[1]: None}), False,
                 "%s has no pass row at its key here, %s" % (self.UNITS[1], self.keys[self.UNITS[1]])),
                ("a fail row", self.passes(**{self.UNITS[0]: (self.keys[self.UNITS[0]], "fail")}), False,
                 "%s has no pass row at its key here, %s" % (self.UNITS[0], self.keys[self.UNITS[0]])),
                ("a row at another key", self.passes(**{self.UNITS[0]: ("e" * 64, "pass")}), False,
                 "%s has no pass row at its key here, %s" % (self.UNITS[0], self.keys[self.UNITS[0]])),
                ("a table with no row after those from before the job", [], False,
                 "%s has no pass row at its key here, %s" % (self.UNITS[0], self.keys[self.UNITS[0]]))):
            for event in ("pull_request", "merge_group"):
                with self.subTest(case=case, event=event):
                    self.base(rows)
                    outputs, said, plan, rc = self.step(event=event)
                    if deferred:
                        self.assertEqual((rc, outputs.get("checked_elsewhere"), plan), (0, "true", ""), said)
                        self.assertEqual(
                            outputs["checked_elsewhere_note"],
                            "the base's dev/stream/data/corpus-checks.tsv: 2 planned part(s), each with a pass row at "
                            "its key here, of the run(s) qc-test-r1 (the migration pin's check of record: %s)"
                            % self.RECORD)
                    else:
                        self.assertChecksHere(outputs, said, plan, rc, because)
                        self.assertNotIn("lists no dev/stream/data", said)

    def test_a_table_the_tree_lists_and_a_sparse_checkout_lacks_is_still_a_refusal(self):
        """The tree is read with git ls-tree, not with a file test: a table that the base's tree lists and its
        checkout leaves out (as pr.yml's sparse base does for a path it does not take) is no tree without a table,
        and defers nothing.  The control is the same tree checked out in full, which defers on its pass rows."""
        for case, sparse, deferred in (("control: the table is checked out", False, True),
                                       ("a sparse checkout lacks the table", True, False)):
            with self.subTest(case=case):
                self.base(self.passes(), sparse=sparse)
                self.assertEqual(os.path.exists(os.path.join(self.ws, "base", self.TABLE)), not sparse)
                listed = subprocess.run(["git", "-C", os.path.join(self.ws, "base"), "ls-tree", "HEAD", "--",
                                         self.TABLE], capture_output=True, text=True, env=self.env).stdout
                self.assertIn(self.TABLE, listed)
                outputs, said, plan, rc = self.step()
                if deferred:
                    self.assertEqual((rc, outputs.get("checked_elsewhere"), plan), (0, "true", ""), said)
                else:
                    self.assertChecksHere(outputs, said, plan, rc, "the base has no " + self.TABLE)
                    self.assertNotIn("lists no dev/stream/data", said)

    def test_a_base_tree_git_cannot_read_defers_nothing(self):
        """git cannot list the base's tree (base/ is no repository, or has no commit to list): that is no tree without
        a table, so it defers nothing, whether or not a table is on disk."""
        for case, kw in (("base/ is no repository", dict(rows=[], repository=False)),
                         ("base/ is no repository, and has no table", dict(repository=False)),
                         ("a repository with no commit", dict(commit=False))):
            with self.subTest(case=case):
                self.base(**kw)
                self.assertChecksHere(*self.step(), "the base's tree cannot be read for its corpus check table")

    def test_under_a_pr_yml_from_before_queued_a_pull_request_s_run_answers_as_with_no_merge_queue_after_it(self):
        """OSSV-664's R20, check C24: an older pr.yml, from before QUEUED, runs head/'s own copy of the script
        (HEAD_COPY_RUN) with neither QUEUED nor PLANNED_UNITS set.  Here a pull request's run gets past the read of
        QUEUED (no draft, and head/'s merge commit merges the event's head) and refuses its markers for a changed path
        a check reads, with a unit of the plan's `cluster`.  With no PLANNED_UNITS, it answers with QUEUED unset as
        with QUEUED false: exit 0, the same outputs and the same plan file, every unit kept.  The control is QUEUED
        true, which leaves the cluster's unit out of the plan and names it in `cluster_skipped`, so the comparison can
        fail.  Negative control: OFT_PLAN_ELSEWHERE names main's script before this change, which fails each case:
        with QUEUED unset at its read of QUEUED (`QUEUED: unbound variable`), and with QUEUED false or true at its read
        of PLANNED_UNITS (`PLANNED_UNITS: unbound variable`)."""
        cluster = self.UNITS[0]
        self.base()
        # head/: the change, which carries the script, and the merge commit of it the plan keyed
        head = os.path.join(self.ws, "head")
        os.makedirs(head)
        helpers.git_repo(head)
        helpers.git(head, "checkout", "-q", "-b", "change")
        os.makedirs(os.path.join(head, ".github", "scripts", "pr"))
        shutil.copyfile(copy_of("OFT_PLAN_ELSEWHERE", os.path.join(SCRIPTS, "plan-elsewhere.sh")),
                        os.path.join(head, ".github", "scripts", "pr", "plan-elsewhere.sh"))
        pr_head = helpers.git_commit(head, "the change")
        helpers.git(head, "checkout", "-q", "main")
        helpers.git(head, "merge", "-q", "--no-ff", "-m", "the merge", "change")
        with open(os.path.join(self.runner, "changed.txt"), "w", encoding="utf-8") as f:
            f.write(".github/scripts/pr/plan-elsewhere.sh\n")

        def run(**queued):
            """Pull request 7's run, no draft and with no deferred pin, under a pr.yml that sets no PLANNED_UNITS, and
            no QUEUED unless `queued` gives it."""
            return self.run_script(["-c", self.HEAD_COPY_RUN], cluster, ("QUEUED", "PLANNED_UNITS"),
                                   GITHUB_EVENT_NAME="pull_request", PR_HEAD=pr_head, HOLD="none", DEFERRED="false",
                                   CHECK_OF_RECORD="", **queued)

        unset, false, queued = run(), run(QUEUED="false"), run(QUEUED="true")
        for case, (outputs, said, plan, rc) in (("QUEUED unset", unset), ("QUEUED false", false),
                                                ("control: QUEUED true", queued)):
            with self.subTest(case=case):
                self.assertEqual(rc, 0, said)
                self.assertIn("the checks run here: 1 changed path(s) a check reads", said)
                self.assertIn("checked_elsewhere=false", outputs.splitlines(), said)
        both = "QUEUED unset:\n%s\nQUEUED false:\n%s" % (unset[1], false[1])
        self.assertEqual((unset[0], unset[2]), (false[0], false[2]), both)
        self.assertIn("cluster_skipped=", unset[0].splitlines(), both)
        self.assertEqual(json.loads(unset[2])["units"], list(self.UNITS), both)
        outputs, said, plan, _rc = queued
        self.assertIn("cluster_skipped<<end-of-cluster-skipped\n%s\ta deferred check in tools/oft/migration-pin.yaml\n"
                      % cluster, outputs, said)
        self.assertEqual(json.loads(plan)["units"], list(self.UNITS[1:]), said)


class Comments(unittest.TestCase):
    """The comments of plan-elsewhere.sh and release-check.yml, and the header of tools/oft/migration-pin.yaml, state
    the rule (spec v99 R5, check c34): where the tree whose pin is read lists no corpus check table
    (theorem-labs/oss-verify-proofs, whose release cut removes dev/stream/), a deferred pin with a check_of_record line
    defers on that line, and the pin is not code-owned; where the tree lists the table, the deferral holds only on its
    rows or on passed merge queue runs. No sentence of them says that a deferred pin defers nothing on the public
    repository, as the pin's header did. A negative
    control names another copy of a file in OFT_PLAN_ELSEWHERE, OFT_RELEASE_CHECK_YML or OFT_MIGRATION_PIN."""

    FILES = (("plan-elsewhere.sh", "OFT_PLAN_ELSEWHERE", os.path.join(SCRIPTS, "plan-elsewhere.sh")),
             ("release-check.yml", "OFT_RELEASE_CHECK_YML", os.path.join(WORKFLOWS, "release-check.yml")),
             ("migration-pin.yaml", "OFT_MIGRATION_PIN", os.path.join(REPO, "tools", "oft", "migration-pin.yaml")))

    def sentences(self, path):
        """The sentences of the comment lines of the file at path, whitespace squeezed, each comment's `#` and the
        bullet of a list item dropped: the file's comments read as one text, cut at each full stop followed by a
        blank."""
        if not os.path.exists(path):
            self.skipTest("no %s beside tools/oft" % path)
        with open(path, encoding="utf-8") as f:
            lines = [re.sub(r"^\s*#\s*(\*\s*)?", "", line) for line in f.read().splitlines()
                     if line.lstrip().startswith("#")]
        return [" ".join(s.split()) for s in re.split(r"\.\s+", " ".join(lines))]

    def test_each_file_states_the_rule(self):
        for name, variable, default in self.FILES:
            with self.subTest(file=name):
                sentences = self.sentences(copy_of(variable, default))
                text = ". ".join(sentences)
                # where the tree lists no table: theorem-labs/oss-verify-proofs, and the pin's check_of_record line
                public = [s for s in sentences if "theorem-labs/oss-verify-proofs" in s and re.search(r"lists? no", s)]
                self.assertTrue(any("check_of_record line" in s for s in public), public or text)
                # The pin is not owned; the check-of-record line remains the basis of public deferral.
                self.assertRegex(text, r"pin itself has no code owner|pin alone does not require a code owner's approval")
                # where it lists the table: the rows (plan-elsewhere.sh) or the passed merge queue runs
                self.assertRegex(text, r"lists (the|a) (corpus check )?table")
                if name == "migration-pin.yaml":
                    self.assertIn("a `pass` row for each part pr.yml plans to check", text)
                    self.assertIn("pr.yml's merge queue runs passed each of its commits", text)

    def test_no_comment_says_a_deferred_pin_defers_nothing_on_the_public_repository(self):
        for name, variable, default in self.FILES:
            with self.subTest(file=name):
                for sentence in self.sentences(copy_of(variable, default)):
                    if "theorem-labs/oss-verify-proofs" in sentence:
                        self.assertNotRegex(sentence, r"defers? nothing", sentence)
                    self.assertNotIn("a deferred pin so defers nothing", sentence)
                    self.assertNotIn("the pin's own check_of_record defers nothing", sentence)


# the step right before each actions/checkout of the plan's base into base/ (BaseFromPlan)
BASE_GUARD = "the plan named a base commit to check out into base/"
# BaseFromPlan.INVENTORY's name for an actions/checkout into base/, which has none
CHECKOUT_INTO_BASE = "actions/checkout into base/"
# where a step that makes base/ takes its commit from: the plan's base, or a value the step makes itself
FROM_THE_PLAN, CHOSEN = "needs.plan.outputs.base", "chosen in the step"
# the plan job's base step, the one step that chooses the base itself
PLAN_BASE_STEP = ("pr.yml", "plan", "the base branch, whose tools judge this change")
# A stand-in git: it logs each call, its words each ended by a unit separator and the call by a record separator,
# answers rev-parse with a commit id that is not BaseFromPlan.COMMIT, and exits 0.
STUB_GIT = ('#!/bin/sh\nfor a in "$@"; do printf \'%s\\037\' "$a"; done >> "$GIT_CALLS"\n'
            'printf \'\\036\' >> "$GIT_CALLS"\n'
            'case " $* " in *" rev-parse "*) echo ffffffffffffffffffffffffffffffffffffffff ;; esac\nexit 0\n')


def expression(text):
    """The expression of a value that is one ${{ }}, its spaces as GitHub reads them, or None."""
    m = re.fullmatch(r"\$\{\{\s*(.*?)\s*\}\}", str(text).strip(), re.DOTALL)
    return " ".join(m.group(1).split()) if m else None


def workspace_path(*parts):
    """The path from the workspace's root that these parts name, each taken from the one before it as `cd` takes it (a
    part may start at $GITHUB_WORKSPACE, which does not depend on the parts before it), or None for a path outside the
    workspace or below a directory named at run time."""
    at = "."
    for part in parts:
        for root in ("$GITHUB_WORKSPACE", "${GITHUB_WORKSPACE}"):
            if part == root or part.startswith(root + "/"):
                at, part = ".", part[len(root):].lstrip("/") or "."
        if part.startswith(("/", "$", "~")):
            at = None
        elif at is not None:
            at = os.path.join(at, part)
    return None if at is None else os.path.normpath(at)


class BaseFromPlan(unittest.TestCase):
    """The inventory of the steps that make base/ (Dispatch issue OSSV-299, R10), in every workflow: an
    actions/checkout into base/, or a run whose `git ... worktree add` makes base/ (a step that calls a script is read
    as the script's text, helpers.with_scripts).  Each takes the plan's base, needs.plan.outputs.base (in
    release-check.yml it may take github.sha, the commit that workflow checks; workflow-size.yml, which has no plan
    job, takes the base rule's own for its event, step b's for a pull request and the group's base_sha in a group),
    but the plan job's base step, which chooses the base itself.  Each refuses a value that is not a commit id, so that
    it never checks out the event's own commit in place of the base: a run step tests the value itself, and an
    actions/checkout, which given an empty `ref` checks out the run's own commit (its src/input-helper.ts then takes
    github.context.ref and github.context.sha), comes right after BASE_GUARD, which tests it.  A step that makes base/
    and is not in INVENTORY fails here, and so does one whose test lets such a value through.  The test runs as GitHub
    runs a step, with the values GitHub would give it and STUB_GIT for git: '', 'main' and 39 hex digits fail it with
    the plan's error, before any git call that names the value or adds a worktree; 40 hex digits pass it (the
    control).  A release's pr.yml is the cut of this one (release_tree.strip_internal_blocks), which strips the jobs of
    CUT_JOBS with its marked blocks: its inventory is INVENTORY without their rows, in either tree."""

    # (workflow, job, step, where its commit comes from), in the order of the workflows' text
    INVENTORY = (
        ("pr.yml", "plan", "the base branch, whose tools judge this change", CHOSEN),
        ("pr.yml", "keys", "the base worktree and the changed paths, as the plan job's base step makes them",
         FROM_THE_PLAN),
        ("pr.yml", "lint", "the base branch, whose tools judge this change", FROM_THE_PLAN),
        ("pr.yml", "lint_records", "the base branch, whose tools judge this change", FROM_THE_PLAN),
        ("pr.yml", "check", "statements from the base; proofs, counterexamples and findings from this change",
         FROM_THE_PLAN),
        ("pr.yml", "check_route", "the base's worktree, sparse, and the entry's proof libraries in both trees",
         FROM_THE_PLAN),
        ("pr.yml", "check_route_restarts", CHECKOUT_INTO_BASE, FROM_THE_PLAN),
        ("pr.yml", "archive_facts", CHECKOUT_INTO_BASE, FROM_THE_PLAN),
        ("pr.yml", "archive_check", CHECKOUT_INTO_BASE, FROM_THE_PLAN),
        ("pr.yml", "lps_pin", CHECKOUT_INTO_BASE, FROM_THE_PLAN),
        ("pr.yml", "stream_check", CHECKOUT_INTO_BASE, FROM_THE_PLAN),
        ("pr.yml", "stream_tools", CHECKOUT_INTO_BASE, FROM_THE_PLAN),
        ("pr.yml", "made_from", CHECKOUT_INTO_BASE, FROM_THE_PLAN),
        ("pr.yml", "corpus_rows", "the base's copy of the stream tools, which judges this change", FROM_THE_PLAN),
        ("pr.yml", "public_rows", CHECKOUT_INTO_BASE, FROM_THE_PLAN),
        ("pr.yml", "outside_inputs", CHECKOUT_INTO_BASE, FROM_THE_PLAN),
        ("pr.yml", "rekey", "the base's tools, beside this change", FROM_THE_PLAN),
        ("pr.yml", "release_window", "the base's and this change's files that platform_drift reads", FROM_THE_PLAN),
        ("pr.yml", "unread_tables", CHECKOUT_INTO_BASE, FROM_THE_PLAN),
        ("pr.yml", "required", "the base's tools, as the plan job takes them", FROM_THE_PLAN),
        ("release-check.yml", "lps_pin", CHECKOUT_INTO_BASE, FROM_THE_PLAN),
        ("workflow-size.yml", "workflow-size", CHECKOUT_INTO_BASE,
         "steps.b.outputs.s || github.event.merge_group.base_sha"),
    )
    # (workflow, job) of each job of INVENTORY that lies in a marked block of pr.yml, which the cut strips
    CUT_JOBS = (("pr.yml", "check_route"), ("pr.yml", "check_route_restarts"))
    # (workflow, source): the sources a workflow's steps may take base/ from, besides FROM_THE_PLAN
    ALSO = (("release-check.yml", "github.sha"),
            ("workflow-size.yml", "steps.b.outputs.s || github.event.merge_group.base_sha"))
    COMMIT = "0123456789abcdef0123456789abcdef01234567"
    REFUSED = "::error::the plan named no base"

    def setUp(self):
        if not os.path.isdir(WORKFLOWS):
            self.skipTest("no .github/workflows/ beside tools/oft")

    @staticmethod
    def worktrees(step):
        """The commit word of each `git ... worktree add` of the step's run that makes base/: its path, from the
        step's working directory and each `git -C`, is base/ of the workspace."""
        found = []
        for line in step["run"].replace("\\\n", " ").splitlines():
            if "worktree" not in line:
                continue
            lex = shlex.shlex(line, posix=True, punctuation_chars=True)
            lex.whitespace_split = True
            words = list(lex)
            for at in [k for k in range(len(words) - 1) if words[k:k + 2] == ["worktree", "add"]]:
                start = max((k for k in range(at) if os.path.basename(words[k]) == "git"), default=None)
                if start is None:
                    continue
                dirs = [words[k + 1] for k in range(start + 1, at - 1) if words[k] == "-C"]
                args, skip = [], False
                for w in words[at + 2:]:
                    if set(w) <= set("();<>|&"):
                        break
                    if skip or w in ("-b", "-B", "--reason"):
                        skip = not skip
                    elif not w.startswith("-"):
                        args.append(w)
                if args and workspace_path(step.get("working-directory") or ".", *dirs, args[0]) == "base":
                    found.append(args[1] if len(args) > 1 else "HEAD")
        return found

    def sources(self, doc, job, step, word, seen=()):
        """What a run's word takes its value from: the expression GitHub gives it, through the step's assignments and
        the step's, the job's or the workflow's env, or CHOSEN for a value the step makes itself."""
        e = expression(word)
        if e:
            return {e}
        m = re.fullmatch(r"\$\{?([A-Za-z_][A-Za-z0-9_]*)\}?", word)
        if not m or m.group(1) in seen:
            return {CHOSEN}
        var = m.group(1)
        assigned = re.findall(rf'(?:^|[\s;&|(]){var}=("[^"\n]*"|[^\s;]*)', step["run"], re.MULTILINE)
        if assigned:
            return set().union(*(self.sources(doc, job, step, a[1:-1] if a.startswith('"') else a, (*seen, var))
                                 for a in assigned))
        for scope in (step.get("env"), job.get("env"), doc.get("env")):
            if var in (scope or {}):
                return {expression(scope[var]) or CHOSEN}
        return {CHOSEN}

    def makers(self, cut=False):
        """(workflow, job, step, source, the job's steps, the step's index) of each step that makes base/; with cut,
        pr.yml read as the cut writes it (release_tree.strip_internal_blocks)."""
        found = []
        for name in sorted(os.listdir(WORKFLOWS)):
            if not name.endswith((".yml", ".yaml")):
                continue
            path = os.path.join(WORKFLOWS, name)
            with open(path, encoding="utf-8") as f:
                text = f.read()
            if cut and name == "pr.yml":
                text = release_tree.strip_internal_blocks(text)
            doc = helpers.with_scripts(yamlio.load(text, where=path))
            for job_name, job in (doc.get("jobs") or {}).items():
                steps = job.get("steps") or []
                for i, s in enumerate(steps):
                    with_ = s.get("with") or {}
                    if str(s.get("uses", "")).startswith(CHECKOUT):
                        if workspace_path(str(with_.get("path", "."))) == "base":
                            ref = with_.get("ref")
                            source = (expression(ref) or ref) if ref is not None else "the event's own commit"
                            found.append((name, job_name, s.get("name") or CHECKOUT_INTO_BASE, source, steps, i))
                    elif isinstance(s.get("run"), str):
                        commits = self.worktrees(s)
                        if commits:
                            sources = set().union(*(self.sources(doc, job, s, c) for c in commits))
                            found.append((name, job_name, s.get("name") or s.get("id"),
                                          sources.pop() if len(sources) == 1 else CHOSEN, steps, i))
        return found

    def run_with(self, step, source, value):
        """The step, run as GitHub runs it in a fresh workspace, with `value` for the expression `source` and GitHub's
        values for the rest (the plan's routed true, any other expression empty) and STUB_GIT for git: (its exit, its
        output, the git calls, each a list of its words)."""
        def given(text):
            e = expression(text)
            if e is None:
                return str(text)
            return value if e == source else "true" if e == "needs.plan.outputs.routed" else ""
        run = re.sub(r"\$\{\{.*?\}\}", lambda m: given(m.group(0)), step["run"], flags=re.DOTALL)
        with tempfile.TemporaryDirectory(prefix="oft-base-guard-") as ws:
            bin_dir, log = os.path.join(ws, "_bin"), os.path.join(ws, "_git-calls")
            os.makedirs(bin_dir)
            with open(os.path.join(bin_dir, "git"), "w", encoding="utf-8") as f:
                f.write(STUB_GIT)
            os.chmod(os.path.join(bin_dir, "git"), 0o755)
            cwd = os.path.join(ws, step.get("working-directory") or ".")
            os.makedirs(os.path.join(ws, "head"), exist_ok=True)
            os.makedirs(cwd, exist_ok=True)
            env = dict(os.environ, PATH=bin_dir + os.pathsep + os.environ["PATH"], GITHUB_WORKSPACE=ws,
                       RUNNER_TEMP=os.path.join(ws, "_temp"), GITHUB_OUTPUT=os.path.join(ws, "_output"),
                       GITHUB_STEP_SUMMARY=os.path.join(ws, "_summary"), GIT_CALLS=log,
                       **{k: given(v) for k, v in (step.get("env") or {}).items()})
            env.pop("PYTHONPATH", None)
            os.makedirs(env["RUNNER_TEMP"])
            r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", run], cwd=cwd, env=env,
                               capture_output=True, text=True, check=False)
            calls = []
            if os.path.exists(log):
                with open(log, encoding="utf-8") as f:
                    calls = [call.split("\x1f")[:-1] for call in f.read().split("\x1e")[:-1]]
        return r.returncode, r.stdout + r.stderr, calls

    def test_a_worktree_path_from_the_workspace_root_does_not_depend_on_its_git_directory(self):
        """git takes an absolute worktree path as it is, whichever repository `git -C` names: base/ of the workspace
        is base/ beside head/ and beside a store named at run time.  A relative path under such a store stays unknown,
        so no worktree outside the workspace counts as base/."""
        for parts in ((".", "head", "$GITHUB_WORKSPACE/base"), (".", "$base_repo", "$GITHUB_WORKSPACE/base"),
                      (".", "$RUNNER_TEMP/base-fetch.git", "${GITHUB_WORKSPACE}/base")):
            with self.subTest(parts=parts):
                self.assertEqual(workspace_path(*parts), "base")
        for parts in ((".", "$base_repo", "base"), (".", "$base_repo", "../base"), ("/tmp", "base")):
            with self.subTest(parts=parts):
                self.assertIsNone(workspace_path(*parts))

    def test_the_inventory_is_every_step_that_makes_base_and_each_takes_the_plan_s_base(self):
        found = [(w, j, n, source) for w, j, n, source, _steps, _i in self.makers()]
        cut = [(w, j, n, source) for w, j, n, source, _steps, _i in self.makers(cut=True)]
        self.assertEqual(cut, [row for row in self.INVENTORY if row[:2] not in self.CUT_JOBS])
        # a tree without tools/publish/, which the cut removes (release_tree.INTERNAL), is a release's: its pr.yml is
        # the cut's
        self.assertEqual(found, list(self.INVENTORY) if INTERNAL_TREE else cut)
        for w, j, n, source in found:
            with self.subTest(workflow=w, job=j, step=n):
                if (w, j, n) == PLAN_BASE_STEP:
                    self.assertEqual(source, CHOSEN)
                else:
                    self.assertIn(source, {FROM_THE_PLAN} | {also for wf, also in self.ALSO if wf == w})

    def test_each_step_that_makes_base_from_a_value_refuses_one_that_is_no_commit(self):
        for w, j, n, source, steps, i in self.makers():
            if (w, j, n) == PLAN_BASE_STEP:
                continue
            tested = None
            with self.subTest(workflow=w, job=j, step=n):
                s = steps[i]
                self.assertNotIn("continue-on-error", s)
                if "run" in s:
                    tested = s
                else:
                    # an actions/checkout: the step right before it tests the value, and nothing lets the checkout
                    # run after it failed
                    guard = steps[i - 1] if i else {}
                    self.assertEqual(guard.get("name"), BASE_GUARD, "the step before the checkout of base/")
                    self.assertEqual(guard.get("env"), {"BASE": s["with"]["ref"]})
                    for x in (guard, s):
                        self.assertNotIn("if", x)
                        self.assertNotIn("continue-on-error", x)
                    tested = guard
            if tested is None:
                continue
            for value in ("", "main", self.COMMIT[:39], self.COMMIT):
                with self.subTest(workflow=w, job=j, step=n, base=value):
                    rc, out, calls = self.run_with(tested, source, value)
                    said = f"{out}\ngit calls: {calls!r}"
                    if value != self.COMMIT:
                        self.assertEqual(rc, 1, said)
                        self.assertIn(self.REFUSED, out)
                        self.assertFalse([c for c in calls if "worktree" in c], said)
                        if value:
                            self.assertFalse([c for c in calls if any(value in word for word in c)], said)
                        continue
                    # the control: the test passes, and the step goes on to read the commit (a guard has no more)
                    self.assertNotIn(self.REFUSED, out)
                    if tested is steps[i]:
                        self.assertTrue([c for c in calls if self.COMMIT in c], said)
                    else:
                        self.assertEqual((rc, calls), (0, []), said)


@unittest.skipUnless(os.path.isfile(os.path.join(WORKFLOWS, "pr.yml")) and os.path.isdir(SCRIPTS),
                     "no .github/workflows/pr.yml and .github/scripts/pr/ beside tools/oft")
@unittest.skipUnless(shutil.which("git") and shutil.which("flock") and shutil.which("jq"),
                     "git, flock or jq is not installed")
class PlanJobRehearsal(unittest.TestCase):
    """pr.yml's plan job and its keys job, which plans the parts, their steps as tools/oft/ci/pr-steps.sh runs them (the
    rehearsal of a pull request's run; test_workflow_verdicts.PrStepsTest holds the script), on a repository whose base
    is the fixture tree with this checkout's tools and the scripts its steps call, and whose head adds the toy whole
    program: the plan names the toy's build part, which the check job then checks."""

    def repository(self, t, variant):
        """t made a git repository: its base commit the fixture tree with this checkout's tools/oft (but its tests),
        .github/scripts/pr/, the plan-drafts action the base step requires, and a workflow whose queue_run, plan and
        keys jobs are pr.yml's (and its env:), the other jobs test_workflow_verdicts.FIXTURE_PR_YML's one-line
        stand-ins; its head adds the toy of variant (helpers.program_tree).  (base, head)."""
        from oft.tests.test_workflow_verdicts import FIXTURE_PR_YML
        real = yamlio.load_file(os.path.join(WORKFLOWS, "pr.yml"))
        workflow = yamlio.load(FIXTURE_PR_YML)
        workflow["env"] = real["env"]
        workflow["jobs"] = dict({name: real["jobs"][name] for name in ("queue_run", "plan", "keys")},
                                **{name: job for name, job in workflow["jobs"].items() if name not in ("plan", "keys")})
        t.write(".github/workflows/pr.yml", yamlio.dump(workflow))
        shutil.copytree(SCRIPTS, t.path(".github/scripts/pr"))
        t.write(".github/actions/plan-drafts/action.yml", "name: plan-drafts\nruns:\n  using: composite\n  steps: []\n")
        shutil.copytree(os.path.join(REPO, "tools", "oft"), t.path("tools", "oft"),
                        ignore=shutil.ignore_patterns("tests", "__pycache__"))
        t.write(".gitignore", "projects/*/bin/\n")
        base = helpers.git_repo(t.root)
        helpers.program_tree(t, variant)
        return base, helpers.git_commit(t.root, "the toy, " + variant)

    def test_pr_steps_plans_each_toy_variant(self):
        """A release pull request that adds the toy with no statement (bare), with its list of top lemmas (lemmas) and
        with its statements (full): the plan job's base and reach steps and the keys job's plan and elsewhere steps
        pass, the plan has the toy as its one unit, with a build part to check and its lemmas where it lists them, and
        GitHub starts the check job for it (which pr-steps.sh does not run, so its rehearsal ends there with no verdict
        of required)."""
        from oft.tests.test_workflow_verdicts import PR_STEPS, run
        for variant, lemma_units in (("bare", ""), ("lemmas", helpers.PROGRAM_UNIT), ("full", helpers.PROGRAM_UNIT)):
            with self.subTest(variant=variant), helpers.tree() as t, \
                    tempfile.TemporaryDirectory(prefix="oft-pr-steps-") as d:
                base, head = self.repository(t, variant)
                # the venv pr-steps.sh builds for the tools' requirements, already built (named as the script names
                # it): this test's own Python, which has them, so that no run needs the network
                with open(t.path("tools/oft/requirements.txt"), "rb") as f:
                    venv = os.path.join(d, "venvs", "py3.12-" + hashlib.sha256(f.read()).hexdigest()[:16])
                os.makedirs(os.path.join(venv, "bin"))
                with open(os.path.join(venv, "bin", "python"), "w") as f:
                    f.write("#!/bin/sh\nexec %s \"$@\"\n" % shlex.quote(sys.executable))
                os.chmod(os.path.join(venv, "bin", "python"), 0o755)
                open(os.path.join(venv, ".complete"), "w").close()
                out = os.path.join(d, "out")
                r = run(["bash", PR_STEPS, head, base, "release", out], REPO=t.root, WORK=os.path.join(d, "work"),
                        VENVS=os.path.join(d, "venvs"), GITHUB_REPOSITORY="acme/proofs")
                with open(os.path.join(out, "summary.txt")) as f:
                    lines = [re.sub(r" \(\d+ s\)$", "", line) for line in f.read().splitlines()]
                said = "\n".join(lines) + r.stdout + r.stderr
                self.assertEqual(r.returncode, 1, said)
                for job, s in (("plan", "base"), ("keys", "plan"), ("keys", "elsewhere"), ("plan", "reach")):
                    self.assertIn("PASS %s/%s" % (job, s), lines, said)
                self.assertIn("plan: tools=base checked_elsewhere=false units=1", lines, said)
                self.assertIn("FAIL(-) check/not-run (GitHub starts it: units=1, checked_elsewhere=false)", lines, said)
                with open(os.path.join(out, "keys-plan.json")) as f:
                    plan = json.load(f)
                self.assertEqual((plan["units"], plan["check_units"]), ([helpers.PROGRAM_UNIT], [helpers.PROGRAM_UNIT]))
                self.assertEqual([(p["part"], p["check"]) for p in plan["parts"] if p["unit"] == helpers.PROGRAM_UNIT],
                                 [("build", True)])
                self.assertEqual([(j["check_units"], j["proof_units"], j["lemma_units"]) for j in plan["jobs"]],
                                 [(helpers.PROGRAM_UNIT, "", lemma_units)])


if __name__ == "__main__":
    unittest.main()
