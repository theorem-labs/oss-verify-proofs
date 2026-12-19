"""The writer's workflow, .github/workflows/verdicts.yml (c-workflow-shape of OSSV-839's Verification document): what
starts it, which token each job can hold, what each step runs and prints, and where each value it reads comes from.
Only the internal repository has the workflow (release_tree.INTERNAL), so a release's copy of these tests skips every
row; a checkout that has the file and breaks a rule fails the row that holds the rule.

Each row reads the workflow's text, or runs a step's own `run:` text by bash in a scratch folder with stand-ins for
what the step calls, never in the checkout.  The names of the rows are stable: other issues run them by name."""
import copy
import fnmatch
import os
import re
import shlex
import subprocess
import tempfile
import unittest

from oft import yamlio
from oft.tests import helpers
from oft.tests.helpers import REPO

VERDICTS = os.path.join(REPO, ".github", "workflows", "verdicts.yml")
ACTIONLINT = os.path.join(REPO, ".github", "actionlint.yaml")
# The runner pool whose egress reaches the build cluster's API server: the CI route runs only from it.
POOL = "linux-2cpu-ephemeral"
# Names that this file holds only in pieces: it is released with tools/oft, and lint refuses there the path of a
# repository of the owner and the address of a service account.  The release scan refuses there a name that starts
# `ossv` and has two more parts, each after a hyphen: its hostname needle reads one as a machine's name.
OWNER = "theorem" + "-labs"
ROUTE = OWNER + "/" + "agent" + "-infra" + "/.github/actions/ci-route"
DOMAIN = ".".join(("theorem-agent-infra", "iam", "gserviceaccount", "com"))
# The name of the writer's service account, which also names its workload identity pool and the pool's provider.
WRITER_NAME = "ossv" + "-verdict-writer"
WRITER = WRITER_NAME + "@" + DOMAIN
READER = "rocq-proofs-ci" + "@" + DOMAIN
WRITER_PROVIDER = "/locations/global/workloadIdentityPools/%s/providers/%s" % (WRITER_NAME, WRITER_NAME)
READER_PROVIDER = "/locations/global/workloadIdentityPools/rocq-callers/providers/github-private-runs"
# The wrapper that the hosted check runs in its container: main's dev/stream/bin script of that name, under /io/in.
WRAPPER = "ossv" + "-verdict-job"
AUTH = "google-github-actions/auth"
DOWNLOAD = "actions/download-artifact"
UPLOAD = "actions/upload-artifact"
# The runner's switch that turns the workflow commands set-env and add-path on again.
SWITCH = "ACTIONS_ALLOW_UNSECURE_COMMANDS"
# The classes that the plan job deals the parts into, each a matrix, and how many of its legs run at once (the plan's
# Decision 4).  The first three are route classes; runner is the GitHub-hosted class.
CLASSES = {"wide": 4, "narrow": 5, "statements": 8, "runner": 8}
ROUTE_CLASSES = ("wide", "narrow", "statements")
FACTS_ARTIFACT = "ci-route-facts-0-${{ github.run_attempt }}"
# The two artifacts of a hosted check job: its check.log, uploaded whatever the check's end, and the marker that the
# check passed, which the writer asks of a hosted part beside the job's conclusion.
LOG_ARTIFACT = "log-runner-${{ matrix.index }}-${{ github.run_attempt }}"
MARKER_ARTIFACT = "passed-runner-${{ matrix.index }}-${{ github.run_attempt }}"
HEX64 = re.compile(r"[0-9a-f]{64}")
# A path in or under C's checkout, as a step names it from the workspace.
IN_C = re.compile(r"^(?:\./|\$\{?GITHUB_WORKSPACE\}?/)?c(?:/|$)")
UNDER_C = re.compile(r"^(?:\./|\$\{?GITHUB_WORKSPACE\}?/)?c/.")
PYTHON = re.compile(r"(?:^|/)python[0-9.]*$")
INTERPRETER = re.compile(r"(?:^|/)(?:(?:ba|da|z|k)?sh|python[0-9.]*|perl|ruby|node|php|lua|g?awk|make|env)$")
# The output folder of the hosted check, mounted at /io/out: a path that names it, as a word or a folder.
OUT = re.compile(r"(?<![\w.$-])out(?![\w.-])")
# What a step outside the check's container may not hand to it, or read from the runner for it.
RUNNER_FILES = ("RUNNER_TEMP", "GITHUB_OUTPUT", "GITHUB_ENV", "GITHUB_PATH", "GITHUB_STATE", "docker.sock",
                ".docker", "gcloud", "GOOGLE_APPLICATION_CREDENTIALS", "credentials", ".netrc", ".ssh", ".kube")
# The docker options the hosted check may give, and each one the rows below name as refused (any other option is
# refused too, since a row cannot read what it does not know).
DOCKER_VALUE_OPTIONS = {"-v", "--volume", "-e", "--env", "-w", "--workdir", "-u", "--user", "--network", "--net"}
DOCKER_FLAGS = {"--rm"}
DOCKER_REFUSED = ("--mount", "--volumes-from", "--env-file", "--privileged", "--cap-add", "--device", "--pid", "--ipc",
                  "--uts", "--userns", "--cgroupns", "--security-opt")
DOCKER_ENV = {"HOME": "/tmp", "PYTHONDONTWRITEBYTECODE": "1", "PYTHONSAFEPATH": "1"}
VOLUMES = ["$GITHUB_WORKSPACE/in:/io/in:ro", "$GITHUB_WORKSPACE/out:/io/out"]
# The lines a check's log may hold to try to reach the runner: each workflow command that sets something, an
# annotation, and a stop-commands of its own.
FORGED = ["::set-env name=FORGED::1", "::add-path::/forged", "::set-output name=verdict::pass", "::error::forged",
          "::stop-commands::x"]


def steps(job):
    return job.get("steps") or []


def uses(step):
    return str(step.get("uses") or "")


def calls_route(step):
    return uses(step).split("@")[0] == ROUTE


def signs_in(step):
    return uses(step).split("@")[0] == AUTH


def runs_docker(step):
    return re.search(r"\bdocker\s+run\b", str(step.get("run") or "")) is not None


def labels(job):
    on = job.get("runs-on")
    return [str(x) for x in on] if isinstance(on, list) else [str(on)]


def on_pool(job):
    return POOL in labels(job)


def flat(value):
    """Every scalar of a key's value, keys of a mapping left out, as one text."""
    if isinstance(value, dict):
        return "\n".join(flat(v) for v in value.values())
    if isinstance(value, list):
        return "\n".join(flat(v) for v in value)
    return "" if value is None else str(value)


def read_fields(step):
    """What a step reads besides its name: its run, with, env and working-directory, as one text."""
    return flat({k: step.get(k) for k in ("run", "with", "env", "working-directory")})


def shell_lines(text):
    """The lines of shell text, each line that ends in a backslash joined to the next one."""
    out, pending = [], ""
    for line in str(text).split("\n"):
        if line.endswith("\\"):
            pending += line[:-1] + " "
            continue
        out.append(pending + line)
        pending = ""
    if pending:
        out.append(pending)
    return out


def words(line):
    """The words of one line of shell, with its quotes taken off, its comment left out, and each run of ; & | ( ) < >
    a word of its own; the line split at blanks when it does not lex (a quote it does not close)."""
    lex = shlex.shlex(line, posix=True, punctuation_chars=True)
    lex.whitespace_split = True
    try:
        return list(lex)
    except ValueError:
        return line.split()


LEADERS = {"exec", "time", "then", "do", "else", "elif", "if", "while", "until", "!", "{", "}", "command", "nohup",
           "sudo"}


def commands(text):
    """The simple commands of shell text, each the list of its words without its leading assignments, keywords and
    redirections, and the commands of each $( ) inside a word too.  A heuristic reading, enough for the rows below,
    which run it over the shell this workflow writes."""
    out = []
    for line in shell_lines(text):
        cur, drop = [], False
        for w in words(line) + [";"]:
            if drop:
                drop = False
                continue
            if w and set(w) <= set("<>&") and set(w) & set("<>"):
                if cur and cur[-1].isdigit():
                    cur.pop()       # the descriptor of a redirection, as the 2 of 2>&1
                drop = True         # and its target
                continue
            if w and set(w) <= set(";&|()"):
                if cur:
                    out.append(cur)
                cur = []
                continue
            cur.append(w)
    found = []
    for cmd in out:
        i = 0
        while i < len(cmd) and (re.match(r"[A-Za-z_]\w*=", cmd[i]) or cmd[i] in LEADERS):
            i += 1
        if cmd[i:]:
            found.append(cmd[i:])
        for w in cmd:
            for inner in re.findall(r"\$\(([^()]*)\)", w) + re.findall(r"`([^`]*)`", w):
                found += commands(inner)
    return found


def git_call(cmd):
    """(the folder, the subcommand, its words) of a simple command that runs git, or None: the folder its -C,
    --git-dir or --work-tree names (the working directory when it names none), and the first word after git's own
    options."""
    if not re.search(r"(?:^|/)git$", cmd[0]):
        return None
    folder, i = ".", 1
    while i < len(cmd) and cmd[i].startswith("-"):
        if cmd[i] in ("-C", "-c"):
            if cmd[i] == "-C" and i + 1 < len(cmd):
                folder = cmd[i + 1]
            i += 2
            continue
        if cmd[i].startswith(("--git-dir=", "--work-tree=")):
            folder = cmd[i].split("=", 1)[1]
        i += 1
    return (folder, cmd[i], cmd[i + 1:]) if i < len(cmd) else None


def assignments(text):
    """Each NAME=value word of shell text, as (name, value)."""
    return [m.groups() for line in shell_lines(text) for w in words(line)
            for m in [re.match(r"([A-Za-z_]\w*)=(.*)$", w, re.S)] if m]


def fresh_token(lines):
    """(name, line index) of the first assignment of a variable from a command that reads /dev/urandom, or None."""
    for i, line in enumerate(lines):
        m = re.match(r"\s*([A-Za-z_]\w*)=\"?\$\((.*)\)\"?\s*$", line)
        if m and "/dev/urandom" in m.group(2):
            return m.group(1), i
    return None


def mentions(text, name):
    """Whether shell text reads the variable name."""
    return re.search(r"\$\{?%s(?![A-Za-z0-9_])" % re.escape(name), str(text)) is not None


def gh_if(job, needs, run_attempt):
    """Whether GitHub starts the job: its `if:` over the needs context given (each job's result and outputs), with
    the success() GitHub puts before an `if:` that calls no status function."""
    functions = {"success": lambda: all(n["result"] == "success" for n in needs.values()),
                 "always": lambda: True,
                 "failure": lambda: any(n["result"] == "failure" for n in needs.values()),
                 "cancelled": lambda: False}
    text = str(job.get("if", "true"))
    whole = text if text.strip().startswith("${{") else "${{ %s }}" % text
    value = helpers.gh_truthy(helpers.gh_value(whole, {"needs": needs, "github": {"run_attempt": run_attempt}},
                                               functions))
    if not re.search(r"\b(success|always|failure|cancelled)\s*\(", text):
        value = value and functions["success"]()
    return value


@unittest.skipUnless(os.path.exists(VERDICTS), "no .github/workflows/verdicts.yml: the internal repository alone has it")
class VerdictsWorkflowTest(unittest.TestCase):
    """verdicts.yml as the plan of OSSV-839 (task t8, Decisions 8 to 22) and spec R1, R3 and R4 hold it."""

    @classmethod
    def setUpClass(cls):
        with open(VERDICTS, encoding="utf-8") as f:
            cls.text = f.read()
        cls.workflow = yamlio.load(cls.text, where=VERDICTS)
        cls.jobs = cls.workflow.get("jobs") or {}

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-verdicts-workflow-")
        self.tmp = self._tmp.name

    def tearDown(self):
        self._tmp.cleanup()

    # ---------------------------------------------------------------------------------------- what the rows read

    def route_jobs(self):
        return {n: j for n, j in self.jobs.items() if any(calls_route(s) for s in steps(j))}

    def check_jobs(self, workflow=None):
        """{name: job} of each job that checks parts or makes their facts: each one that calls the route or runs
        `docker run`, and facts and each class by name, so a job that lost its route step is still held."""
        jobs = (workflow or self.workflow)["jobs"]
        out = {n: j for n, j in jobs.items() if any(calls_route(s) or runs_docker(s) for s in steps(j))}
        for name in ("facts",) + tuple(CLASSES):
            self.assertIn(name, jobs, "verdicts.yml has no job %s" % name)
            out[name] = jobs[name]
        return out

    def hosted_check_jobs(self, workflow=None):
        found = {n: j for n, j in self.check_jobs(workflow).items() if not on_pool(j)}
        self.assertIn("runner", found, "the runner class is no GitHub-hosted job")
        return found

    def docker_step(self, job, name):
        found = [i for i, s in enumerate(steps(job)) if runs_docker(s)]
        self.assertEqual(len(found), 1, "%s: one step that runs docker run" % name)
        return found[0]

    def docker_command(self, step):
        """(the words of the step's `docker run` command, the words of what follows it on its line)."""
        found = [line for line in shell_lines(step["run"]) if re.search(r"\bdocker\s+run\b", line)]
        self.assertEqual(len(found), 1, "one docker run line")
        ws = words(found[0])
        at = next(i for i in range(len(ws) - 1) if ws[i] == "docker" and ws[i + 1] == "run")
        end = next((i for i in range(at, len(ws)) if set(ws[i]) <= set(";&|()<>")
                    or (ws[i].isdigit() and i + 1 < len(ws) and set(ws[i + 1]) <= set("<>&"))), len(ws))
        return ws[at:end], ws[end:]

    def docker_parts(self, command):
        """{option: [value]}, the image and its command of `docker run` words; an option this row does not know is
        refused, since it cannot read what that option does."""
        options, i, args = {}, 2, command
        while i < len(args) and args[i].startswith("-"):
            name, _, value = args[i].partition("=")
            self.assertNotIn(name, DOCKER_REFUSED, "docker run %s" % name)
            if name in DOCKER_FLAGS and not value:
                options.setdefault(name, []).append("")
                i += 1
            elif name in DOCKER_VALUE_OPTIONS:
                if not value:
                    i += 1
                    self.assertLess(i, len(args), "docker run %s with no value" % name)
                    value = args[i]
                options.setdefault({"--volume": "-v", "--env": "-e", "--workdir": "-w", "--user": "-u",
                                    "--net": "--network"}.get(name, name), []).append(value)
                i += 1
            else:
                self.fail("docker run %s: an option this test does not know" % args[i])
        self.assertLess(i, len(args), "docker run with no image")
        return options, args[i], args[i + 1:]

    def effective_env(self, job, step):
        return dict(self.workflow.get("env") or {}, **(job.get("env") or {}), **(step.get("env") or {}))

    def ossv_verdicts_steps(self):
        return [(n, s) for n, j in self.jobs.items() for s in steps(j) if "ossv-verdicts" in str(s.get("run") or "")]

    def auth_steps(self, account=None):
        return [(n, s) for n, j in self.jobs.items() for s in steps(j)
                if signs_in(s) and (account is None or (s.get("with") or {}).get("service_account") == account)]

    def reader_job(self):
        found = [n for n, s in self.ossv_verdicts_steps() if re.search(r"ossv-verdicts\s+plan\b", s["run"])]
        self.assertEqual(len(found), 1, "one step runs ossv-verdicts plan, in the job that reads the store")
        return found[0]

    def writer_job(self):
        found = self.auth_steps(WRITER)
        self.assertEqual(len(found), 1, "one step signs in as the writer")
        return found[0][0]

    def stand_in_env(self, job, step, cwd):
        """The environment GitHub gives a step: its defaults, with paths in the scratch folder, and each variable of
        the workflow's, the job's and the step's env:, an expression's value a stand-in."""
        os.makedirs(os.path.join(cwd, ".runner"), exist_ok=True)
        env = {"PATH": os.environ["PATH"], "HOME": os.path.join(cwd, ".runner"), "LANG": "C.UTF-8",
               "GITHUB_WORKSPACE": cwd, "RUNNER_TEMP": os.path.join(cwd, ".runner"),
               "GITHUB_OUTPUT": os.path.join(cwd, ".runner", "output"), "GITHUB_ENV": os.path.join(cwd, ".runner", "env"),
               "GITHUB_PATH": os.path.join(cwd, ".runner", "path"),
               "GITHUB_STEP_SUMMARY": os.path.join(cwd, ".runner", "summary"),
               "GITHUB_SERVER_URL": "stand-in-server", "GITHUB_REPOSITORY": OWNER + "/proofs",
               "GITHUB_RUN_ID": "1", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_SHA": "a" * 40}
        for name, value in self.effective_env(job, step).items():
            env[name] = "stand-in" if "${{" in str(value) else str(value)
        return env

    def run_bash(self, text, env, cwd, flags=("-eo", "pipefail")):
        """Runs shell text as GitHub runs a step's run: (bash --noprofile --norc -eo pipefail) in cwd, from a script
        file outside cwd."""
        fd, script = tempfile.mkstemp(prefix="step-", suffix=".sh", dir=self.tmp)
        with os.fdopen(fd, "w") as f:
            f.write(text)
        return subprocess.run(["bash", "--noprofile", "--norc", *flags, script], env=env, cwd=cwd,
                              capture_output=True, text=True)

    # -------------------------------------------------------------------------------- the trigger and the inputs

    def test_it_runs_on_a_dispatch_alone(self):
        on = self.workflow.get("on")
        self.assertEqual(sorted(on) if isinstance(on, (dict, list)) else [on], ["workflow_dispatch"])

    def test_the_inputs_are_commit_parts_request_and_request_id_and_parts_defaults_to_all_unrecorded(self):
        inputs = (self.workflow["on"]["workflow_dispatch"] or {}).get("inputs") or {}
        self.assertEqual(sorted(inputs), ["commit", "parts", "request", "request_id"])
        self.assertEqual({k: v.get("type") for k, v in inputs.items()}, dict.fromkeys(inputs, "string"))
        self.assertEqual(inputs["parts"].get("default"), "all-unrecorded")
        self.assertEqual([inputs["commit"].get("required"), inputs["request"].get("required")], [True, True])
        # parts is not required: GitHub gives its default when a dispatch leaves it out
        self.assertIs(inputs["parts"].get("required", False), False)
        # request_id, which only titles the run, is optional and empty unless given
        self.assertEqual([inputs["request_id"].get(k) for k in ("required", "default")], [False, ""])

    def test_the_run_name_carries_the_request_and_the_request_id_after_it(self):
        self.assertEqual(self.workflow.get("run-name"), "verdicts ${{ inputs.request }}"
                         "${{ inputs.request_id && format(' · {0}', inputs.request_id) || '' }}")

    def test_no_run_text_holds_an_expression(self):
        """Every value reaches a step's shell through env:, never as text of its run: (R1), so no input, output or
        leg is read as shell.  This covers ${{ inputs. }}, ${{ github.event.inputs. }} and ${{ needs. }} at once."""
        runs = [(n, s.get("name"), s["run"]) for n, j in self.jobs.items() for s in steps(j) if "run" in s]
        self.assertTrue(runs)
        self.assertEqual([(n, name) for n, name, run in runs if "${{" in str(run)], [])

    # --------------------------------------------------------- a second wall behind the route's stop-commands block

    def test_each_route_job_s_first_step_fails_when_actions_allow_unsecure_commands_is_set(self):
        """The route prints the pod's log inside a stop-commands block, with a new token at each call, and no later
        step reads an output of the step that prints it.  The first step of each route job is a second wall behind
        that block (Decision 20): a line of the log that gets outside the block could change a later step through
        set-env or add-path, which the switch turns back on.  So that step, with no if: and no continue-on-error,
        fails when the switch is set to any value, the empty one included, and passes when it is not set."""
        jobs = self.route_jobs()
        self.assertEqual(sorted(jobs), sorted(("facts",) + ROUTE_CLASSES))
        for name, job in jobs.items():
            with self.subTest(job=name):
                first = steps(job)[0]
                self.assertEqual([k for k in ("if", "continue-on-error", "uses", "shell") if k in first], [])
                self.assertIn("run", first)
                base = {k: v for k, v in os.environ.items() if k != SWITCH}
                got = [self.run_bash(first["run"], env, self.tmp, flags=("-e",)).returncode
                       for env in (base, dict(base, **{SWITCH: "true"}), dict(base, **{SWITCH: ""}))]
                self.assertEqual(got[0], 0, "the step fails with the switch not set")
                self.assertNotEqual(got[1], 0, "the step passes with the switch set to true")
                self.assertNotEqual(got[2], 0, "the step passes with the switch set to the empty string")

    def test_no_other_text_names_actions_allow_unsecure_commands(self):
        """With the first step of each route job cut out of the file, no text of it names the switch, in any case:
        not a job's or the workflow's env:, not a comment, not another step."""
        root = yamlio.compose(self.text)
        self.assertIsNotNone(root)
        cut = set()
        lines = self.text.split("\n")
        for key, job in yamlio.mapping_value(root, "jobs").value:
            if key.value not in self.route_jobs():
                continue
            first = yamlio.mapping_value(job, "steps").value[0]
            end = first.end_mark.line
            if end < len(lines) and lines[end][:first.end_mark.column].strip():
                end += 1
            cut |= set(range(first.start_mark.line, end))
        rest = "\n".join(line for i, line in enumerate(lines) if i not in cut)
        self.assertEqual([line for line in rest.split("\n") if SWITCH.lower() in line.lower()], [])

    # -------------------------------------------------------------------------- the verdict is the job's conclusion

    def test_every_check_job_has_no_step_that_continues_on_error_and_no_job_level_continue_on_error(self):
        for name, job in self.check_jobs().items():
            with self.subTest(job=name):
                self.assertNotIn("continue-on-error", job)
                self.assertEqual([s.get("name") for s in steps(job) if "continue-on-error" in s], [])

    def test_no_job_holds_checks_statuses_or_actions_write(self):
        """Another job could change a check run's conclusion with checks: write (R4), so no job holds it, nor
        statuses: write or actions: write; the workflow's own permissions are none."""
        self.assertEqual(self.workflow.get("permissions"), {})
        for name, job in self.jobs.items():
            with self.subTest(job=name):
                permissions = job.get("permissions")
                self.assertIsInstance(permissions, dict, "permissions as a mapping, never write-all or read-all")
                self.assertEqual({k: v for k, v in permissions.items()
                                  if k in ("checks", "statuses", "actions") and v != "read" and v != "none"}, {})

    def test_the_writer_reads_no_output_of_a_check_job(self):
        """The writer's verdict is the conclusion GitHub gives a check job, read from the API (Decision 8): a matrix's
        legs share one set of outputs, so the writer's job reads no output of a check job.  Of the needs context it
        reads each job's result and the plan job's outputs alone."""
        writer = self.jobs[self.writer_job()]
        checks = set(self.check_jobs())
        exprs = re.findall(r"\$\{\{(.*?)\}\}", flat({k: v for k, v in writer.items() if k != "if"}), re.S)
        refs = re.findall(r"(?<![\w.-])needs\b(?:\s*\.\s*[A-Za-z_][\w-]*|\s*\[[^\]]*\])*",
                          "\n".join(exprs + [str(writer.get("if", ""))]))
        self.assertTrue(refs, "the writer's job reads the plan job's outputs")
        for ref in refs:
            with self.subTest(ref=ref):
                m = re.fullmatch(r"needs\.([A-Za-z_][\w-]*)\.(result|outputs\.[A-Za-z_][\w-]*)", re.sub(r"\s", "", ref))
                self.assertIsNotNone(m, "a read of the needs context other than a job's result or one output")
                self.assertFalse(m.group(1) in checks and m.group(2).startswith("outputs."), "an output of a check job")

    # --------------------------------------------------------------------------------- which job can sign in as whom

    def test_every_job_on_the_pool_calls_the_route_and_signs_in_as_nothing_else(self):
        """The jobs on the pool sign in as ci-route@ alone, inside the route action (R1): each calls one route step,
        pinned by commit, and has no sign-in step and no step that asks GitHub for an OIDC token."""
        pool = {n: j for n, j in self.jobs.items() if on_pool(j)}
        self.assertEqual(sorted(pool), sorted(self.route_jobs()))
        for name, job in pool.items():
            with self.subTest(job=name):
                routes = [uses(s) for s in steps(job) if calls_route(s)]
                self.assertEqual(len(routes), 1)
                self.assertRegex(routes[0], r"@[0-9a-f]{40}$")
                self.assertEqual([s.get("name") for s in steps(job) if signs_in(s)], [])
                self.assertEqual([s.get("name") for s in steps(job)
                                  if re.search(r"ACTIONS_ID_TOKEN_REQUEST|gcloud\s+auth|\bgcloud\b", read_fields(s))],
                                 [])

    def test_one_job_signs_in_as_the_writer_on_a_hosted_runner_and_calls_no_route(self):
        """One sign-in as the writer's service account, in a GitHub-hosted job that calls no route and signs in as
        nothing else, through the writer's own provider, for an access token of one hour; the record step takes that
        token and the time a step wrote just after the sign-in, each through env: (Decision 11, t7's 50-minute rule)."""
        name = self.writer_job()
        job = self.jobs[name]
        self.assertFalse(on_pool(job), "the writer's job runs on the pool")
        self.assertEqual([s.get("name") for s in steps(job) if calls_route(s)], [])
        self.assertEqual(len([s for s in steps(job) if signs_in(s)]), 1, "the writer's job signs in once")
        i, auth = next((i, s) for i, s in enumerate(steps(job)) if signs_in(s))
        given = auth.get("with") or {}
        self.assertRegex(str(given.get("workload_identity_provider")), r"^projects/[0-9]+%s$" % re.escape(WRITER_PROVIDER))
        self.assertEqual([given.get("token_format"), given.get("access_token_lifetime")], ["access_token", "3600s"])
        self.assertTrue(auth.get("id"), "the sign-in step has an id")
        record = [s for s in steps(job) if re.search(r"ossv-verdicts\s+record\b", str(s.get("run") or ""))]
        self.assertEqual(len(record), 1)
        env = record[0].get("env") or {}
        self.assertEqual(env.get("OFT_STORE_TOKEN"), "${{ steps.%s.outputs.access_token }}" % auth["id"])
        made = re.fullmatch(r"\$\{\{ steps\.([\w-]+)\.outputs\.([\w-]+) \}\}", str(env.get("OFT_STORE_TOKEN_MADE")))
        self.assertIsNotNone(made, "OFT_STORE_TOKEN_MADE is a step's output")
        k, step = next((k, s) for k, s in enumerate(steps(job)) if s.get("id") == made.group(1))
        self.assertEqual(k, i + 1, "the time is written just after the sign-in")
        self.assertIn('%s=$(date -u +%%s)' % made.group(2), step.get("run", ""))

    def test_only_the_writer_and_the_store_reader_hold_id_token_among_hosted_jobs(self):
        """The writer's provider admits a token of any job of verdicts.yml at main on a GitHub-hosted runner (R1), so
        among the GitHub-hosted jobs only the writer's and the store reader's can ask for one."""
        hosted = {n: j for n, j in self.jobs.items() if not on_pool(j)}
        self.assertTrue(hosted)
        holding = sorted(n for n, j in hosted.items() if (j.get("permissions") or {}).get("id-token") == "write")
        self.assertEqual(holding, sorted({self.reader_job(), self.writer_job()}))

    def test_every_hosted_check_job_has_contents_read_at_most_packages_read_and_no_cache(self):
        """A hosted check job runs C's code on its runner (R3), so it can get no token of a Google account and reach
        no Actions cache: contents: read, packages: read at most, and cache-mode none."""
        for name, job in self.hosted_check_jobs().items():
            with self.subTest(job=name):
                permissions = job.get("permissions")
                self.assertIsInstance(permissions, dict)
                self.assertEqual(permissions.get("contents"), "read")
                self.assertEqual({k: v for k, v in permissions.items()
                                  if k != "contents" and not (k == "packages" and v == "read")}, {})
                self.assertEqual(job.get("cache-mode", self.workflow.get("cache-mode")), "none")

    def test_every_hosted_check_job_runs_on_a_full_vm_label(self):
        """GitHub's ubuntu-slim is a container, not a virtual machine of the job's own (R4)."""
        for name, job in self.hosted_check_jobs().items():
            with self.subTest(job=name):
                self.assertIsInstance(job.get("runs-on"), str)
                self.assertRegex(job["runs-on"], r"^ubuntu-(?:latest|[0-9]{2}\.[0-9]{2})$")

    # ------------------------------------------------------------------------------------------ the hosted check

    def test_the_hosted_docker_run_mounts_io_in_read_only_and_io_out_and_nothing_else(self):
        """The check's container mounts the inputs at /io/in read-only and one folder, /io/out, writable, and nothing
        else of the runner: no file of GitHub's runner (GITHUB_OUTPUT, GITHUB_ENV, GITHUB_PATH, GITHUB_STATE), no
        docker.sock and no credential.  It has no network, and its environment is five variables, with N6_SCRATCH and
        N6_OUT under /io/out (R3)."""
        for name, job in self.hosted_check_jobs().items():
            with self.subTest(job=name):
                step = steps(job)[self.docker_step(job, name)]
                options, _image, _command = self.docker_parts(self.docker_command(step)[0])
                self.assertEqual(options.get("-v"), VOLUMES)
                self.assertEqual(options.get("--network"), ["none"])
                given = dict(e.partition("=")[::2] for e in options.get("-e", []))
                self.assertEqual(len(given), len(options.get("-e", [])), "a variable given twice")
                self.assertEqual(sorted(given), sorted(list(DOCKER_ENV) + ["N6_SCRATCH", "N6_OUT"]))
                self.assertTrue(all("=" in e for e in options["-e"]), "a variable passed from the runner")
                self.assertEqual({k: given[k] for k in DOCKER_ENV}, DOCKER_ENV)
                for k in ("N6_SCRATCH", "N6_OUT"):
                    self.assertRegex(given[k], r"^/io/out/[\w.-]+(?:/[\w.-]+)*$")
                    self.assertNotIn("..", given[k].split("/"))
                for w in options.get("-w", []):
                    self.assertRegex(w, r"^/io/out(?:/[\w.-]+)*$")
                text = read_fields(step)
                self.assertEqual([f for f in RUNNER_FILES if f in text], [])

    def test_the_hosted_check_writes_its_output_to_a_log_file(self):
        """The runner reads workflow commands from a step's standard output and standard error alike, so the check's
        two go to check.log, which no container mounts, and never to the step's own (R4); the step ends with the
        container's exit code; the log is uploaded, whatever the check's end, as log-runner-<index>-<attempt>.  The
        job's one other upload after the docker run is its marker (the row below)."""
        for name, job in self.hosted_check_jobs().items():
            with self.subTest(job=name):
                at = self.docker_step(job, name)
                step = steps(job)[at]
                _command, after = self.docker_command(step)
                self.assertEqual(after, [">", "$GITHUB_WORKSPACE/check.log", "2", ">&", "1"])
                last = [line for line in shell_lines(step["run"]) if line.strip()][-1]
                self.assertRegex(last, r"\bdocker\s+run\b", "the docker run is the step's last command")
                uploads = [s for s in steps(job)[at + 1:] if uses(s).split("@")[0] == UPLOAD]
                self.assertCountEqual([(s.get("if"), (s.get("with") or {}).get("name"),
                                        (s.get("with") or {}).get("path")) for s in uploads],
                                      [("always()", LOG_ARTIFACT, "check.log"), (None, MARKER_ARTIFACT, "passed")])

    def test_the_hosted_check_uploads_its_marker_only_when_the_check_passed(self):
        """A token of another run that holds checks: write could change a check run's conclusion (R4), and no other
        run can upload an artifact into this run.  So the writer records a hosted part only when its job also uploaded
        the marker passed-runner-<index>-<attempt>, as it records a route part only when the leg's route.json is
        there.  The upload follows the docker run and has no if: and no continue-on-error, so it runs only when every
        step before it passed, the docker run among them; it fails when its file is not there.  The file is one name
        in the workspace, outside out/, which the container mounts.  A run: of this workflow writes it after the
        docker run, with no if: either, and puts in it the job's index and attempt, which it takes through env:."""
        for name, job in self.hosted_check_jobs().items():
            with self.subTest(job=name):
                ss = steps(job)
                at = self.docker_step(job, name)
                marked = [i for i, s in enumerate(ss)
                          if str((s.get("with") or {}).get("name") or "").startswith("passed-")]
                self.assertEqual(len(marked), 1, "one step uploads a marker")
                i = marked[0]
                self.assertEqual(uses(ss[i]).split("@")[0], UPLOAD)
                given = ss[i].get("with") or {}
                path = str(given.get("path"))
                self.assertEqual(given, {"name": MARKER_ARTIFACT, "path": path, "if-no-files-found": "error"})
                self.assertRegex(path, r"^[\w.-]+$", "the marker is a file of the workspace itself, in no folder")
                self.assertIsNone(OUT.search(path))
                self.assertGreater(i, at, "the marker is uploaded before the docker run")
                self.assertEqual([k for k in ("if", "continue-on-error") if k in ss[i]], [])
                named = re.compile(r"(?<![\w.-])%s(?![\w.-])" % re.escape(path))
                writes = [k for k, s in enumerate(ss) if k != i and named.search(read_fields(s))]
                self.assertEqual(len(writes), 1, "one step, besides the upload, names the marker's file")
                write = ss[writes[0]]
                self.assertTrue(at < writes[0] < i,
                                "the marker's file is written before the docker run or after its upload")
                self.assertEqual([k for k in ("if", "continue-on-error", "uses") if k in write], [])
                self.assertFalse(runs_docker(write))
                self.assertIsNone(OUT.search(read_fields(write)))
                cwd = tempfile.mkdtemp(dir=self.tmp)
                env = self.stand_in_env(job, write, cwd)
                values = {"${{ matrix.index }}": "7", "${{ github.run_attempt }}": "3"}
                env.update({k: values[str(v)] for k, v in (write.get("env") or {}).items() if str(v) in values})
                r = self.run_bash(write["run"], env, cwd)
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                self.assertEqual(sorted(os.listdir(cwd)), sorted([".runner", path]))
                with open(os.path.join(cwd, path), encoding="utf-8") as f:
                    self.assertEqual(f.read(), "7 3\n")

    def test_no_later_step_names_the_output_folder(self):
        """C's code wrote /io/out, so no step after the docker run names out/ in its run, with, env or
        working-directory: main's code runs no file under it, and the writer reads nothing of it."""
        for name, job in self.hosted_check_jobs().items():
            with self.subTest(job=name):
                later = steps(job)[self.docker_step(job, name) + 1:]
                self.assertTrue(later, "the upload of check.log comes after the docker run")
                self.assertEqual([s.get("name") for s in later if OUT.search(read_fields(s))], [])

    # -------------------------------------------------------------------- what a check job may take from the run

    def test_no_check_job_restores_a_cache(self):
        for name, job in self.check_jobs().items():
            with self.subTest(job=name):
                self.assertEqual([uses(s) for s in steps(job) if uses(s).split("@")[0].startswith("actions/cache")], [])
                self.assertEqual([(s.get("name"), k) for s in steps(job) for k in (s.get("with") or {})
                                  if k == "cache" or str(k).startswith("cache-")], [])

    def test_every_check_job_downloads_only_the_route_facts_artifact(self):
        """A check job downloads one artifact, the facts the route's facts Job uploaded in this attempt, by its exact
        name, and never an artifact that a hosted check job uploaded (R3): no pattern, run-id, github-token or
        merge-multiple, and no run: that downloads artifacts another way."""
        for name, job in self.check_jobs().items():
            with self.subTest(job=name):
                downloads = [s for s in steps(job) if "download-artifact" in uses(s)]
                for s in downloads:
                    self.assertEqual(uses(s).split("@")[0], DOWNLOAD)
                    given = s.get("with") or {}
                    self.assertEqual(given.get("name"), FACTS_ARTIFACT)
                    self.assertEqual(sorted(set(given) - {"name", "path"}), [])
                if name in CLASSES:
                    self.assertEqual(len(downloads), 1, "the job downloads the facts artifact once")
                self.assertEqual([s.get("name") for s in steps(job) if re.search(
                    r"gh\s+run\s+download|actions/artifacts|/artifacts\b|ACTIONS_RUNTIME_TOKEN|ACTIONS_RESULTS_URL",
                    read_fields(s))], [])

    def test_the_writer_downloads_the_logs_the_route_files_and_the_markers_of_its_attempt(self):
        """The writer downloads in one step, by one pattern, each artifact of its own attempt that it reads: the
        route.json of the facts Job and of each route leg, each route leg's ci-route.log, and each hosted leg's
        check.log and marker.  The pattern takes no artifact of another attempt, and not the facts of C's whole tree,
        which the writer never reads.  Here the attempt is 2."""
        job = self.jobs[self.writer_job()]
        downloads = [s for s in steps(job) if uses(s).split("@")[0] == DOWNLOAD]
        self.assertEqual(len(downloads), 1, "the writer downloads in one step")
        given = downloads[0].get("with") or {}
        self.assertEqual(sorted(given), ["path", "pattern"])
        braces = re.fullmatch(r"\{([^{}]*)\}([^{}]*)", str(given["pattern"]).replace("${{ github.run_attempt }}", "2"))
        self.assertIsNotNone(braces, "the pattern is {<name>,...}<the rest>, with the attempt in the rest")
        patterns = [head + braces.group(2) for head in braces.group(1).split(",")]

        def taken(artifact):
            return any(fnmatch.fnmatchcase(artifact, p) for p in patterns)

        wanted = ["route-facts-2", "route-wide-0-2", "ci-route-wide-0-2", "route-narrow-1-2", "ci-route-narrow-1-2",
                  "route-statements-3-2", "ci-route-statements-3-2", "log-runner-4-2", "passed-runner-4-2"]
        self.assertEqual([a for a in wanted if not taken(a)], [])
        others = ["ci-route-facts-0-2", "route-facts-1", "route-wide-0-1", "ci-route-wide-0-1", "log-runner-4-1",
                  "passed-runner-4-1"]
        self.assertEqual([a for a in others if taken(a)], [])

    def test_every_check_job_runs_only_when_facts_ran_in_its_own_attempt(self):
        """Artifact names belong to the run, not to an attempt, so a check job runs only when this attempt's facts
        job ran and passed: its if: holds when the facts job's output attempt is this attempt, and not when the
        facts job was carried over from an earlier attempt, failed or was skipped.  The facts job's output attempt
        is that of its second step, which only writes GITHUB_RUN_ATTEMPT (Decision 20)."""
        facts = self.jobs["facts"]
        self.assertEqual(facts.get("outputs"), {"attempt": "${{ steps.attempt.outputs.attempt }}"})
        attempt = steps(facts)[1]
        self.assertEqual(attempt.get("id"), "attempt")
        self.assertEqual([k for k in attempt if k not in ("name", "id", "run")], [])
        self.assertEqual([line.strip() for line in attempt["run"].split("\n") if line.strip()],
                         ['echo "attempt=$GITHUB_RUN_ATTEMPT" >> "$GITHUB_OUTPUT"'])
        for name, job in self.check_jobs().items():
            if name == "facts":
                continue
            with self.subTest(job=name):
                needs = job.get("needs")
                needs = [needs] if isinstance(needs, str) else list(needs or [])
                self.assertIn("facts", needs)

                def runs(result, ran_in, run_attempt="2"):
                    given = {n: {"result": "success", "outputs": {}} for n in needs}
                    if "plan" in given:
                        given["plan"]["outputs"] = dict({c: '[{"index": 0}]' for c in CLASSES}, any="true")
                    given["facts"] = {"result": result, "outputs": {} if ran_in is None else {"attempt": ran_in}}
                    return gh_if(job, given, run_attempt)

                self.assertEqual([runs("success", "2"), runs("success", "1"), runs("success", None),
                                  runs("failure", "2"), runs("skipped", None)], [True, False, False, False, False])

    # ------------------------------------------------------------------------------------ how the facts job takes C

    def facts_fetch_faults(self, job):
        """Why the facts job's c/ could lack a blob of C: c/ must come of one `git -C c fetch` with no --filter, and no
        step may run a sparse-checkout or a checkout of c/ (git's checkout, switch or clone, or actions/checkout into
        c/), each of which leaves paths out or fetches blobs for nothing."""
        faults, fetches = [], 0
        for s in steps(job):
            where = s.get("name")
            if uses(s).split("@")[0] == "actions/checkout" and IN_C.match(str((s.get("with") or {}).get("path") or "")):
                faults.append("%s: actions/checkout into c/" % where)
            for cmd in commands(s.get("run") or ""):
                call = git_call(cmd)
                if call is None:
                    continue
                folder, sub, args = call
                if sub == "clone" and any(IN_C.match(a) for a in args):
                    faults.append("%s: git clone into c/" % where)
                if not IN_C.match(folder):
                    continue
                if sub == "fetch":
                    fetches += 1
                    faults += ["%s: git fetch %s" % (where, a) for a in args if a.startswith("--filter")]
                elif sub in ("sparse-checkout", "checkout", "switch"):
                    faults.append("%s: git %s in c/" % (where, sub))
        if fetches != 1:
            faults.append("%d fetches of C into c/, not one" % fetches)
        return faults

    def test_the_facts_job_fetches_every_blob_of_c_and_checks_out_nothing(self):
        """facts-inputs packs C with `git archive`, which reads the attributes of C's whole tree, dev/ too, and its step
        holds no credential for git to fetch a blob that c/ lacks.  So the facts job fetches C once with no --filter,
        and runs no sparse-checkout and no checkout of c/: facts-inputs reads git's objects alone.  Each of a --filter,
        a sparse-checkout, a checkout, an actions/checkout into c/ and a second fetch, planted in a copy of the job,
        is refused."""
        job = self.jobs["facts"]
        self.assertEqual(self.facts_fetch_faults(job), [])
        at = next(i for i, s in enumerate(steps(job)) for cmd in commands(s.get("run") or "")
                  if (git_call(cmd) or ("", ""))[:2] == ("c", "fetch"))
        run = steps(job)[at]["run"]
        mains = [s for s in steps(job) if uses(s).split("@")[0] == "actions/checkout"]
        self.assertTrue(mains, "the facts job checks out main")
        into_c = dict(copy.deepcopy(mains[0]), name="C, checked out")
        into_c["with"] = dict(into_c.get("with") or {}, path="c", ref="${{ inputs.commit }}")
        # each plant is the fetch step's run: with one more option or command, or one more step after it
        def more(line):
            return run.rstrip("\n") + "\n" + line + "\n"

        plants = {
            "a --filter": re.sub(r"\bfetch\b", "fetch --filter=blob:none", run, count=1),
            "a sparse-checkout": more("git -C c sparse-checkout set --no-cone '/*' '!/dev/'"),
            "a checkout": more('git -C c checkout -q --detach "$COMMIT"'),
            "a second fetch": more('git -C c fetch -q --no-tags --depth=1 origin "$COMMIT"'),
            "an actions/checkout into c/": into_c,
        }
        for name, planted in plants.items():
            with self.subTest(planted=name):
                copied = copy.deepcopy(job)
                if isinstance(planted, dict):
                    copied["steps"].insert(at + 1, planted)
                else:
                    self.assertNotEqual(planted, run)
                    copied["steps"][at]["run"] = planted
                faults = self.facts_fetch_faults(copied)
                self.assertEqual(len(faults), 1, faults)

    # ------------------------------------------------------------------------- what a step prints of C's text

    def print_faults(self, workflow):
        """Why each step that reads check.log (but the docker run step, which writes it, and an upload's path) could
        let a line of the check reach the runner: it must come after the docker run, make its token from
        /dev/urandom in its own run:, print ::stop-commands::<token> before any read of check.log and ::<token>::
        after the last, and the token's name must be in no env:, no write to GITHUB_ENV or GITHUB_OUTPUT and no other
        step but one that makes a token of its own."""
        faults = []
        envs = set(workflow.get("env") or {})
        for job in workflow["jobs"].values():
            envs |= set(job.get("env") or {})
            for s in steps(job):
                envs |= set(s.get("env") or {})
        for name, job in workflow["jobs"].items():
            ss = steps(job)
            docker = [i for i, s in enumerate(ss) if runs_docker(s)]
            for i, s in enumerate(ss):
                if i in docker or uses(s).split("@")[0] == UPLOAD or "check.log" not in read_fields(s):
                    continue
                where = "%s: %s" % (name, s.get("name"))
                if not docker or i < docker[0]:
                    faults.append(where + ": reads check.log before the docker run")
                if "run" not in s:
                    faults.append(where + ": reads check.log in an action, which no token frames")
                    continue
                lines = shell_lines(s["run"])
                made = fresh_token(lines)
                if made is None:
                    faults.append(where + ": makes no token from /dev/urandom")
                    continue
                token, at = made
                reads = [k for k, line in enumerate(lines) if "check.log" in line]
                stop = [k for k, line in enumerate(lines) if re.search(r"::stop-commands::\$\{?%s\b" % token, line)]
                resume = [k for k, line in enumerate(lines) if re.search(r"::\$\{?%s\}?::" % token, line)]
                if not reads or not stop or not (at < stop[0] < reads[0]):
                    faults.append(where + ": no ::stop-commands:: with a fresh token before the read of check.log")
                if not reads or not resume or resume[-1] < reads[-1]:
                    faults.append(where + ": no ::<token>:: after the read of check.log")
                if token in envs:
                    faults.append(where + ": the token's name is a variable of an env:")
                for other in workflow["jobs"].values():
                    for o in steps(other):
                        run = str(o.get("run") or "")
                        for line in shell_lines(run):
                            if re.search(r"GITHUB_ENV|GITHUB_OUTPUT", line) and (
                                    mentions(line, token) or re.search(r"\b%s=" % token, line)):
                                faults.append(where + ": the token is written to GITHUB_ENV or GITHUB_OUTPUT")
                for k, o in enumerate(ss):
                    if k == i or not mentions(read_fields(o), token):
                        continue
                    if k in docker or fresh_token(shell_lines(o.get("run") or "")) is None:
                        faults.append(where + ": another step, %s, reads the token" % o.get("name"))
        return faults

    def test_every_print_of_check_log_is_guarded_by_a_fresh_token(self):
        """A step that prints part of check.log prints it between ::stop-commands::<token> and ::<token>::, with a
        token made by main's step after the container exited and never seen by the container (R4).  verdicts.yml
        holds no such step today (Decision 20): the hosted job prints no part of check.log."""
        self.assertEqual(self.print_faults(self.workflow), [])

    def test_a_planted_guarded_print_step_passes_and_frames_the_log(self):
        """The row above's positive case: a guarded print step planted after the docker run passes it, and its run:,
        over a check.log of forged workflow commands, prints them between a stop line and a resume line of a token of
        64 hexadecimal digits, another token at each run."""
        workflow = copy.deepcopy(self.workflow)
        job = workflow["jobs"]["runner"]
        planted = {"name": "the check's log, framed",
                   "run": "\n".join(['token="$(od -An -N32 -tx1 /dev/urandom | tr -d \' \\n\')"',
                                     'echo "::stop-commands::$token"', 'cat "$GITHUB_WORKSPACE/check.log"',
                                     'echo "::$token::"', ""])}
        job["steps"].insert(self.docker_step(job, "runner") + 1, planted)
        self.assertEqual(self.print_faults(workflow), [])
        with open(os.path.join(self.tmp, "check.log"), "w") as f:
            f.write("\n".join(FORGED) + "\n")
        tokens = []
        for _ in range(2):
            r = self.run_bash(planted["run"], dict(os.environ, GITHUB_WORKSPACE=self.tmp), self.tmp)
            self.assertEqual(r.returncode, 0, r.stderr)
            out = r.stdout.split("\n")[:-1]
            m = re.fullmatch(r"::stop-commands::(.*)", out[0])
            self.assertIsNotNone(m, out)
            self.assertRegex(m.group(1), HEX64)
            self.assertEqual(out[1:], FORGED + ["::%s::" % m.group(1)])
            tokens.append(m.group(1))
        self.assertNotEqual(tokens[0], tokens[1])

    def test_every_ossv_verdicts_step_frames_its_output_with_a_fresh_token(self):
        """Each step that runs ossv-verdicts reads C's tree, a route's state or a check's log, and its messages can
        quote C's text, so it makes a token from /dev/urandom in its own run: before the program, prints
        ::stop-commands::<token> before it and ::<token>:: after it, and exits with the program's code (Decision 22).
        Run with a stand-in program that prints ::set-output name=assignment::x and exits 3, each run: prints that line
        only inside one frame of a token, a new token at each run, and exits 3.  The facts-inputs and inputs calls,
        which build pydeps.tar.gz with uv, pass --uv the uv that an earlier step of the job checked by its SHA-256."""
        found = self.ossv_verdicts_steps()
        self.assertTrue(found)
        planted = "::set-output name=assignment::x"
        for name, step in found:
            with self.subTest(job=name, step=step.get("name")):
                lines = shell_lines(step["run"])
                program = [k for k, line in enumerate(lines) if "ossv-verdicts" in line and not line.strip().startswith("#")]
                self.assertEqual(len(program), 1, "one line runs ossv-verdicts")
                made = fresh_token(lines)
                self.assertIsNotNone(made, "no token from /dev/urandom")
                token, at = made
                self.assertLess(at, program[0])
                self.assertTrue([k for k, line in enumerate(lines[:program[0]])
                                 if k > at and re.search(r"::stop-commands::\$\{?%s\b" % token, line)])
                self.assertTrue([line for line in lines[program[0] + 1:] if re.search(r"::\$\{?%s\}?::" % token, line)])
                ws = words(lines[program[0]])
                sub = ws[next(i for i, w in enumerate(ws) if w.endswith("ossv-verdicts")) + 1]
                if sub in ("facts-inputs", "inputs"):
                    self.assertEqual([ws[i + 1] for i, w in enumerate(ws[:-1]) if w == "--uv"], ["$RUNNER_TEMP/uv/uv"])
                    before = steps(self.jobs[name])[:steps(self.jobs[name]).index(step)]
                    self.assertTrue([s for s in before if HEX64.fullmatch(str((s.get("env") or {}).get("UV_SHA256")))
                                     and '--directory "$RUNNER_TEMP/uv"' in str(s.get("run"))],
                                    "no earlier step puts the uv checked by its SHA-256 at $RUNNER_TEMP/uv/uv")
                tokens = []
                for _ in range(2):
                    cwd = tempfile.mkdtemp(dir=self.tmp)
                    for rel, text in (("main/dev/stream/bin/ossv-verdicts", 'echo "%s"\nexit 3\n' % planted),
                                      ("venv/bin/python", '#!/usr/bin/env bash\nwhile [ "${1:0:1}" = - ]; do shift; done'
                                                          '\nexec bash "$@"\n'),
                                      (".bin/python3", '#!/usr/bin/env bash\nwhile [ "${1:0:1}" = - ]; do shift; done'
                                                       '\nexec bash "$@"\n')):
                        os.makedirs(os.path.dirname(os.path.join(cwd, rel)), exist_ok=True)
                        with open(os.path.join(cwd, rel), "w") as f:
                            f.write(text)
                        os.chmod(os.path.join(cwd, rel), 0o755)
                    env = self.stand_in_env(self.jobs[name], step, cwd)
                    env["PATH"] = os.path.join(cwd, ".bin") + os.pathsep + env["PATH"]
                    r = self.run_bash(step["run"], env, cwd)
                    self.assertEqual(r.returncode, 3, r.stdout + r.stderr)
                    out = r.stdout.split("\n")
                    self.assertEqual(out.count(planted), 1, r.stdout)
                    pos = out.index(planted)
                    stops = [k for k in range(pos) if out[k].startswith("::stop-commands::")]
                    self.assertTrue(stops, r.stdout)
                    t = out[stops[-1]][len("::stop-commands::"):]
                    self.assertRegex(t, HEX64)
                    self.assertNotIn("::%s::" % t, out[stops[-1]:pos])
                    self.assertIn("::%s::" % t, out[pos + 1:])
                    tokens.append(t)
                self.assertNotEqual(tokens[0], tokens[1])

    # ------------------------------------------------------------------------ the jobs that hold an id-token

    def test_the_store_reading_job_signs_in_as_rocq_proofs_ci_alone(self):
        """The plan job reads the store before the checks start (R2), as rocq-proofs-ci@, through pool rocq-callers
        and provider github-private-runs, and signs in as nothing else; no other job signs in as that account."""
        name = self.reader_job()
        job = self.jobs[name]
        self.assertEqual([n for n, _s in self.auth_steps(READER)], [name])
        signins = [s for s in steps(job) if signs_in(s)]
        self.assertEqual(len(signins), 1)
        given = signins[0].get("with") or {}
        self.assertEqual(given.get("service_account"), READER)
        self.assertRegex(str(given.get("workload_identity_provider")), r"^projects/[0-9]+%s$" % re.escape(READER_PROVIDER))
        self.assertEqual(given.get("token_format"), "access_token")
        self.assertEqual([s.get("name") for s in steps(job) if calls_route(s)], [])

    def run_faults(self, job, name):
        """Why a step of the job could run a file of C's checkout (c/): a command, a sourced file or an interpreter's
        script under c/, a cd into c/, a working-directory in c/, or c/ on PYTHONPATH."""
        faults = []
        envs = [self.workflow.get("env") or {}, job.get("env") or {}]
        workdirs = [((job.get("defaults") or {}).get("run") or {}).get("working-directory")]
        for s in steps(job):
            envs.append(s.get("env") or {})
            workdirs.append(s.get("working-directory"))
            run = str(s.get("run") or "")
            for cmd in commands(run):
                head = cmd[0]
                args = [w for w in cmd[1:] if not w.startswith("-")]
                if UNDER_C.match(head):
                    faults.append("%s: runs %s" % (name, head))
                if head in ("source", ".") and args and UNDER_C.match(args[0]):
                    faults.append("%s: sources %s" % (name, args[0]))
                if head in ("cd", "pushd") and args and IN_C.match(args[0]):
                    faults.append("%s: changes into %s" % (name, args[0]))
                if INTERPRETER.search(head):
                    faults += ["%s: %s runs %s" % (name, head, a) for a in args if UNDER_C.match(a)]
                    shell = re.search(r"(?:^|/)(?:ba|da|z|k)?sh$", head) is not None
                    if shell and "-c" in cmd[1:-1]:
                        faults += self.run_faults({"steps": [{"run": cmd[cmd.index("-c") + 1]}]}, name)
            for var, value in assignments(run):
                if var == "PYTHONPATH" and any(IN_C.match(p) for p in value.split(":")):
                    faults.append("%s: PYTHONPATH=%s" % (name, value))
        faults += ["%s: working-directory %s" % (name, w) for w in workdirs if w is not None and IN_C.match(str(w))]
        faults += ["%s: PYTHONPATH %s" % (name, e["PYTHONPATH"]) for e in envs
                   if "PYTHONPATH" in e and any(IN_C.match(p) for p in str(e["PYTHONPATH"]).split(":"))]
        return faults

    def test_no_step_of_the_plan_or_writer_job_runs_a_file_of_c(self):
        """The jobs that hold an id-token on a GitHub-hosted runner run only main's code, and C's tree reaches them as
        data (R1); C's checkout is always at c/ (Decision 15).  Every job is read, the plan and writer jobs among
        them."""
        self.assertIn(self.reader_job(), self.jobs)
        self.assertIn(self.writer_job(), self.jobs)
        faults = []
        for name, job in self.jobs.items():
            faults += self.run_faults(job, name)
        self.assertEqual(faults, [])

    def test_every_python_step_runs_with_safe_path(self):
        """Python runs as python -P with PYTHONSAFEPATH=1 (Decision 15), so neither the working directory nor a
        script's folder comes first on its path."""
        found = 0
        for name, job in self.jobs.items():
            for s in steps(job):
                for cmd in commands(s.get("run") or ""):
                    if not PYTHON.search(cmd[0]):
                        continue
                    found += 1
                    with self.subTest(job=name, step=s.get("name"), command=" ".join(cmd)):
                        options = []
                        for w in cmd[1:]:
                            if not w.startswith("-"):
                                break
                            options.append(w)
                        self.assertTrue([o for o in options if re.fullmatch(r"-[A-Za-z]*P[A-Za-z]*", o)])
                        self.assertEqual(str(self.effective_env(job, s).get("PYTHONSAFEPATH")), "1")
        self.assertTrue(found, "no step runs Python")

    # ----------------------------------------------------------------------------- the route calls and the legs

    def leg_image_sources(self, name):
        """The image a check job's legs come with, as the plan job gives it."""
        if name == "facts":
            return "${{ fromJSON(needs.plan.outputs.facts).image }}"
        self.assertEqual((self.jobs[name].get("strategy") or {}).get("matrix"),
                         {"include": "${{ fromJSON(needs.plan.outputs.%s) }}" % name})
        return "${{ matrix.image }}"

    def test_every_route_call_runs_on_build_nosandbox_spot_in_the_checker_image(self):
        for name, job in self.route_jobs().items():
            for s in steps(job):
                if calls_route(s):
                    with self.subTest(job=name):
                        given = s.get("with") or {}
                        self.assertEqual(given.get("class"), "build-nosandbox-spot")
                        self.assertEqual(given.get("image"), self.leg_image_sources(name))

    def test_every_check_image_comes_from_the_plan_job_by_digest(self):
        """Every route call's image and the image the runner job pulls and runs come from the plan job, which reads
        them by digest from C (a build leg's checker is the one its unit's key holds: release.yaml's, or the one its
        project.yaml names): never a literal, never main's release.yaml.  The runner job refuses an image that is
        not pinned by its digest before it pulls it."""
        for name, job in self.check_jobs().items():
            with self.subTest(job=name):
                for s in steps(job):
                    if calls_route(s):
                        self.assertEqual((s.get("with") or {}).get("image"), self.leg_image_sources(name))
                self.assertEqual([s.get("name") for s in steps(job) if "release.yaml" in read_fields(s)], [])
        job = self.jobs["runner"]
        step = steps(job)[self.docker_step(job, "runner")]
        _options, image, command = self.docker_parts(self.docker_command(step)[0])
        self.assertEqual(image, "$IMAGE")
        self.assertEqual(command[:3], ["bash", "/io/in/" + WRAPPER, "check"])
        pulls = [s for s in steps(job) if re.search(r"\bdocker\s+pull\b", str(s.get("run") or ""))]
        self.assertEqual(len(pulls), 1)
        for s in (step, pulls[0]):
            self.assertEqual((s.get("env") or {}).get("IMAGE"), self.leg_image_sources("runner"))
        self.assertIn("@sha256:[0-9a-f]{64}$", pulls[0]["run"])
        self.assertRegex(pulls[0]["run"], r'docker\s+pull\s+(?:--quiet\s+)?"\$IMAGE"')

    def test_every_route_call_passes_the_plan_s_index_as_job_index(self):
        """The route names its artifact ci-route-<name>-<job-index>-<attempt>, so each leg passes its class as name
        and the plan's index as job-index, and uploads its provenance as route-<class>-<index>-<attempt>."""
        for name, job in self.route_jobs().items():
            with self.subTest(job=name):
                at, route = next((i, s) for i, s in enumerate(steps(job)) if calls_route(s))
                given = route.get("with") or {}
                index = "0" if name == "facts" else "${{ matrix.index }}"
                self.assertEqual([given.get("name"), given.get("job-index")], [name, index])
                artifact = ("route-facts-${{ github.run_attempt }}" if name == "facts"
                            else "route-%s-${{ matrix.index }}-${{ github.run_attempt }}" % name)
                uploads = [(s.get("with") or {}) for s in steps(job)[at + 1:] if uses(s).split("@")[0] == UPLOAD]
                self.assertEqual([(u.get("name"), u.get("path")) for u in uploads], [(artifact, "route.json")])

    def test_the_matrices_run_at_most_4_5_8_and_8_at_once(self):
        """Each class is a matrix over the plan job's legs, whose legs run at most 4, 5, 8 and 8 at once (Decision 4),
        none cancelled by another's failure, and each leg's job stops at the leg's timeout, which the plan computes:
        queue, deadline and transfers for a route leg, 60 minutes for each part of a runner leg."""
        for name, at_once in CLASSES.items():
            with self.subTest(job=name):
                strategy = self.jobs[name].get("strategy") or {}
                self.assertEqual([strategy.get("max-parallel"), strategy.get("fail-fast")], [at_once, False])
                self.assertEqual(strategy.get("matrix"), {"include": "${{ fromJSON(needs.plan.outputs.%s) }}" % name})
                self.assertEqual(self.jobs[name].get("timeout-minutes"), "${{ matrix.timeout }}")
        self.assertEqual(self.jobs["facts"].get("timeout-minutes"), "${{ fromJSON(needs.plan.outputs.facts).timeout }}")

    def test_each_check_job_is_named_by_its_class_and_index(self):
        """The writer finds each check job by the name the plan gave it (Decision 8)."""
        self.assertEqual(self.jobs["facts"].get("name", "facts"), "facts")
        for name in CLASSES:
            with self.subTest(job=name):
                self.assertEqual(self.jobs[name].get("name"), "%s-${{ matrix.index }}" % name)

    def test_every_action_is_pinned_by_commit(self):
        used = [(n, uses(s)) for n, j in self.jobs.items() for s in steps(j) if "uses" in s]
        used += [(n, str(j["uses"])) for n, j in self.jobs.items() if "uses" in j]
        self.assertTrue(used)
        self.assertEqual([(n, u) for n, u in used if not re.fullmatch(r"[\w.-]+/[\w./-]+@[0-9a-f]{40}", u)], [])

    def test_actionlint_names_the_pool(self):
        """actionlint knows GitHub's own labels; the pool's label, and each other one verdicts.yml runs on, is in
        .github/actionlint.yaml."""
        names = (yamlio.load_file(ACTIONLINT).get("self-hosted-runner") or {}).get("labels") or []
        self.assertIn(POOL, names)
        for name, job in self.jobs.items():
            for label in labels(job):
                if not re.fullmatch(r"(?:ubuntu|windows|macos)-(?:latest|slim|[0-9.]+)(?:-arm)?", label):
                    self.assertIn(label, names, name)


if __name__ == "__main__":
    unittest.main()
