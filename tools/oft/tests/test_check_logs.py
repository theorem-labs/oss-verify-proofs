"""The check step of pr.yml's and release-check.yml's check jobs, run as GitHub runs it, with a stand-in check-units.sh
and a stand-in docker: each container with a writable /work keeps its temporary folder, oft check's logs in it, in
CHECK_LOGS/tmp, which outlives it; and when the check fails, the job's own output holds the first `File ..., line N`
and `Error` lines of each log a failure names, at most 8,000 bytes of them, as bin/ossv-n6-pod prints them.

The step prints all that check-units.sh wrote, its standard output and standard error, only after it has exited and
only inside a stop-commands block whose token it draws then, with the step's own errors from then on inside it too."""
import os
import subprocess
import tempfile
import textwrap
import unittest

from oft import yamlio
from oft.tests.helpers import NO_PR_YML, WORKFLOWS, with_scripts
from oft.tests.test_workflow_verdicts import stop_command_blocks

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/.github/workflows/release-check.yml",
    "/tools/oft/ci/project-models/tests-image.py",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_FOLDERS = (
    "/.github/scripts/pr",
    "/workflow_steps/lps-pin",
)
TEST_NAMED = (
    "/oft",
    "/tools",
    ".",
)
NO_ACTION_SKIP_REASONS = ("chmod 000 does not keep root out of a folder",)
CUT_SKIP_REASONS = ("no .github/workflows/pr.yml beside tools/oft",)

ERROR = 'File "proofs/zlib/checksum_fuzzer/lib/Lib.v", line 42, characters 0-10:\nError: The reference foo was not found.\n'
# 200 warnings ahead of the error, 3 lines each, in the form a proof library's dune log on the check runner holds them:
# 40 of their `File` lines with context would fill the 8,000 bytes before the error
WARNINGS = ('File "proofs/zlib/checksum_fuzzer/lib/ExN.v", line 4, characters 0-16:\n'
            'Warning: There is no flag or option with this name: "Lia Cache".\n[unknown-option,default]\n') * 200
LOG = "oft-check-abc123/zlib.checksum_fuzzer.lib.dune.log"

# Stands in for docker.  It logs each call to $FAKE_DOCKER_LOG.  A `run` given `-v <dir>:/oft-check-logs` and
# `-e TMPDIR=/oft-check-logs` does what a failed proof library build in the checker image does: oft check writes its
# dune log, with $FAKE_ERROR after 1000 lines and before 50000 more, and a compiled file beside it, into that
# temporary folder, prints the message check.py prints, and exits 1.  With $FAKE_DOCKER_LINK set it also plants, as a
# hostile build can, the symbolic links a later step must take out: one at the top, one deeper, one not named `*.log`,
# one to a *directory* and named `*.log`, and one inside a directory it chmods 500 against the runner, which the
# wrapper's own `find` cannot unlink.  With $FAKE_DOCKER_OUTSIDE set, an absolute path of the runner's, it moves its
# dune log, as a hostile build can, under a folder whose name is `x`, a line break and that path's folder, so that the
# log the failure names is not there.  Any other `run` prints a line and exits 0.
FAKE_DOCKER = textwrap.dedent(r"""    #!/bin/bash
    echo "docker $*" >> "$FAKE_DOCKER_LOG"
    [ "$1" = run ] || exit 0
    tmp= tmpdir=
    while [ $# -gt 0 ]; do
      case $1 in
        -v) [[ "$2" == *:/oft-check-logs ]] && tmp="${2%:/oft-check-logs}"; shift 2 ;;
        -e) [ "$2" = TMPDIR=/oft-check-logs ] && tmpdir=1; shift 2 ;;
        *) shift ;;
      esac
    done
    if [ -z "$tmp" ] || [ -z "$tmpdir" ]; then echo "a container with no logs folder"; exit 0; fi
    mkdir -p "$tmp/oft-check-abc123/proof-1"
    { yes noise | head -n 1000; cat "$FAKE_ERROR"; yes "more noise" | head -n 50000; } > "$tmp/@LOG@"
    : > "$tmp/oft-check-abc123/proof-1/Proof.vo"
    if [ -n "${FAKE_DOCKER_LINK:-}" ]; then
      ln -s "$FAKE_DOCKER_LINK" "$tmp/evil.log"
      ln -s "$FAKE_DOCKER_LINK" "$tmp/oft-check-abc123/deeper.log"
      ln -s "$FAKE_DOCKER_LINK" "$tmp/not-a-log"
      ln -s "$(dirname "$FAKE_DOCKER_LINK")" "$tmp/dirlink.log"
      mkdir -p "$tmp/oft-check-abc123/locked"
      ln -s "$FAKE_DOCKER_LINK" "$tmp/oft-check-abc123/locked/trap.log"
      chmod 500 "$tmp/oft-check-abc123/locked"
    fi
    if [ -n "${FAKE_DOCKER_OUTSIDE:-}" ]; then
      folder="$tmp/x"$'\n'"$(dirname "$FAKE_DOCKER_OUTSIDE")"
      mkdir -p "$folder"
      mv "$tmp/@LOG@" "$folder/$(basename "$FAKE_DOCKER_OUTSIDE")"
    fi
    echo "FAIL proofs/zlib/checksum_fuzzer/lib: does not compile (see /oft-check-logs/@LOG@)"
    exit "${FAKE_DOCKER_RC:-1}"
""").replace("@LOG@", LOG)

# Stands in for check-units.sh: the facts container (/work read-only), then one unit's build in its view (a writable
# /work), as check-units.sh runs them, and the exit status of the build.
CHECK_UNITS = textwrap.dedent(r"""    #!/bin/bash
    set -euo pipefail
    docker run --rm --network none -v "$WORK:/work:ro" -v "$WORK/facts:/facts" -w /work checker python3 -m oft.check
    status=0
    docker run --rm --network none -v "$WORK/view:/work" -v "$WORK/x:/work/x:ro" -w /work checker \
      python3 -m oft.check --root /work --facts-from /facts zlib/checksum_fuzzer --parts statements,proofs || status=$?
    exit "$status"
""")

# Stands in for docker in the step that sweeps before the upload, so that no test reaches the real daemon.  `ps -q`
# names the container $FAKE_CONTAINER, as a build that outlived the runner's cancellation leaves running, and `kill`
# writes down the links that were still there when it was called: the step must kill before it sweeps, or that line
# would be empty and a container could plant again before the upload globs.
SWEEP_DOCKER = textwrap.dedent(r"""    #!/bin/bash
    echo "docker $*" >> "$FAKE_DOCKER_LOG"
    case "$1" in
      ps) [ -z "${FAKE_CONTAINER:-}" ] || echo "$FAKE_CONTAINER" ;;
      kill) find "$RUNNER_TEMP/check-logs" -type l | sort | sed 's|^|still there: |' >> "$FAKE_DOCKER_LOG" ;;
    esac
""")

# Stands in for check-units.sh in CheckOutputGuard: the bytes of $FAKE_STDOUT on its standard output, then those of
# $FAKE_STDERR on its standard error, then, as its last act, the marker $FAKE_MARKER; and it exits $FAKE_RC.
GUARD_CHECK_UNITS = textwrap.dedent(r"""    #!/bin/bash
    cat -- "$FAKE_STDOUT"
    cat -- "$FAKE_STDERR" >&2
    : > "$FAKE_MARKER"
    exit "$FAKE_RC"
""")

# Stands in for openssl in CheckOutputGuard.  `openssl rand -hex 16` writes to $FAKE_OPENSSL_LOG whether the stand-in
# check-units.sh had written its marker, its last act, when the step drew its token, and prints 32 fresh hex digits.
FAKE_OPENSSL = textwrap.dedent(r"""    #!/bin/bash
    [ "$*" = "rand -hex 16" ] || { echo "the stand-in openssl knows only rand -hex 16, not: $*" >&2; exit 2; }
    if [ -e "$FAKE_MARKER" ]; then after=yes; else after=no; fi
    echo "called after exit: $after" >> "$FAKE_OPENSSL_LOG"
    od -An -tx1 -N16 /dev/urandom | tr -d ' \n'
    echo
""")

# Stands in for check-units.sh in CheckOutputGuard's row on the step's own errors: a build that fails with no FAIL line,
# so that the step greps its log folder (CHECK_LOGS/tmp, the build's TMPDIR) for a log with an `Error` line, and that
# leaves there a folder the runner cannot read, whose name holds a line break, a `::stop-commands::` line of the
# build's own token and another line break.  Its own output resumes the runner's commands under that token and forges an
# annotation.
UNREADABLE_CHECK_UNITS = textwrap.dedent(r"""    #!/bin/bash
    set -euo pipefail
    folder="$CHECK_LOGS/tmp/x"$'\n'"::stop-commands::evil"$'\n'"y"
    mkdir -p -- "$folder"
    echo "Error: in a folder the runner cannot read" > "$folder/build.log"
    chmod 000 -- "$folder"
    echo "::evil::"
    echo "::error title=forged::x"
    exit 1
""")

# Workflow commands as a proof's build can print them: each would set an output, write an annotation, or turn the
# runner's commands off under a token of the build's own choosing
FORGED = ["::set-output name=verdict::pass", "::error::forged", "::stop-commands::guess"]
# a failure that names a file outside the log folder, and the note in which the step refuses to read it
REFUSED = ("FAIL proofs/zlib/checksum_fuzzer: does not compile (see /etc/passwd)",
           "== refused the log path a failure names, it is not a file of this run's log folder: /etc/passwd")
FAILED = "FAIL projects/zlib/checksum_fuzzer/proofs/s3: does not compile (see /oft-check-logs/oft-check-abc123/s3.log)"

# Stands in for check-units.sh in CheckOutputGuard's row on a block written to a file: a failing part's FAIL line and
# oft check's count line, as check-units.sh prints them, and then it takes away the build's log folder (CHECK_LOGS/tmp),
# so that the step's `realpath -e` of that folder fails inside the block whose output goes to notes.txt.
NO_FOLDER_CHECK_UNITS = textwrap.dedent(r"""    #!/bin/bash
    set -euo pipefail
    echo '@FAILED@'
    echo 'oft check: 0 step(s) passed, 1 failed; work files in /tmp/oft-check-abc123'
    rm -rf -- "$CHECK_LOGS/tmp"
    exit 1
""").replace("@FAILED@", FAILED)

# the step that takes the build's symbolic links out of the logs before the upload
SWEEP = "the build's symbolic links, out of the logs this job uploads"
# The sweep's condition in each workflow: the upload's, and in pr.yml, whose sweep runs the base's copy of its script
# from base/, also that base/ holds that script.
SWEEP_IF = {"pr.yml": "(failure() || cancelled()) && hashFiles('base/.github/scripts/pr/check-log-links.sh') != ''",
            "release-check.yml": "failure() || cancelled()"}


def check_job(workflow):
    """The check job of WORKFLOW; the case, or its row, skips where WORKFLOW is a pr.yml that this tree lacks."""
    path = os.path.join(WORKFLOWS, workflow)
    if workflow == "pr.yml" and not os.path.exists(path):
        raise unittest.SkipTest(NO_PR_YML)
    return with_scripts(yamlio.load_file(path))["jobs"]["check"]


def step(job, name):
    found = [s for s in job["steps"] if s.get("name") == name]
    assert len(found) == 1, name
    return found[0]


def run_step(script, folder, env, **streams):
    """SCRIPT, the run text of a step, run as GitHub runs a step of a job whose shell is bash (each workflow's
    defaults.run.shell): from a file, FOLDER/step.sh, with `bash --noprofile --norc -eo pipefail <file>`, and not
    with `bash -c`.  The two differ: when bash exits inside a block whose output goes to a file, it runs the EXIT trap
    of a script read from a file with that redirection still in force, and under `-c` it does not.  ENV is the step's
    environment, STREAMS go to subprocess.run; gives back its result."""
    path = os.path.join(folder, "step.sh")
    with open(path, "w") as f:
        f.write(script)
    return subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", path], env=env, text=True, **streams)


def what_upload_would_read(folder):
    """The bytes actions/upload-artifact would put in the artifact for `<folder>/**/*.log`.

    At the pinned ea165f8d65b6 its search globs with `followSymbolicLinks: true` and filters the hits with `fs.stat`,
    not `lstat`, so a link named `*.log` contributes the bytes of what it points at, and a link to a directory is
    walked into."""
    found = []
    for d, _dirs, names in os.walk(folder, followlinks=True):
        for n in sorted(names):
            if n.endswith(".log"):
                with open(os.path.join(d, n), "rb") as f:
                    found.append(f.read())
    return b"".join(found)


def links_under(folder):
    """Every symbolic link left in the folder, by its path from it."""
    out = []
    for d, dirs, names in os.walk(folder):
        for n in dirs + names:
            p = os.path.join(d, n)
            if os.path.islink(p):
                out.append(os.path.relpath(p, folder))
    return sorted(out)


class CheckStep(unittest.TestCase):
    """Runs the check step; the classes under it hold the tests."""

    def run_check(self, workflow="pr.yml", error=WARNINGS + ERROR, rc=1, link="", outside="", check_units=CHECK_UNITS,
                  stand_ins=None, more_env=None):
        """The check step of the workflow's check job, run as GitHub runs it (run_step): (exit status, its output,
        CHECK_LOGS, the docker calls).  LINK, where given, is the file the build leaves symbolic links to in its log
        folder; OUTSIDE, where given, is the runner's file the build names in a folder name that holds a line break.
        CHECK_UNITS is the stand-in check-units.sh; STAND_INS, {name: script}, more stand-ins on PATH beside docker;
        MORE_ENV, more of the step's environment.  The output is what the runner reads: the step's standard output and
        standard error, in the order it wrote them."""
        d = tempfile.mkdtemp()
        self.addCleanup(self.remove, d)
        os.makedirs(os.path.join(d, "tools", "oft", "ci"))
        os.makedirs(os.path.join(d, "bin"))
        os.makedirs(os.path.join(d, "runner"))
        with open(os.path.join(d, "tools", "oft", "ci", "check-units.sh"), "w") as f:
            f.write(check_units)
        for name, text in dict(stand_ins or {}, docker=FAKE_DOCKER).items():
            with open(os.path.join(d, "bin", name), "w") as f:
                f.write(text)
            os.chmod(os.path.join(d, "bin", name), 0o755)
        with open(os.path.join(d, "error.txt"), "w") as f:
            f.write(error)
        logs = os.path.join(d, "runner", "check-logs")
        calls = os.path.join(d, "docker.log")
        open(calls, "w").close()
        env = dict(os.environ, PATH=os.path.join(d, "bin") + os.pathsep + os.environ["PATH"], WORK=d,
                   TOOLS=os.path.join(d, "tools"), RUNNER_TEMP=os.path.join(d, "runner"), CHECK_LOGS=logs,
                   FAKE_DOCKER_LOG=calls, FAKE_ERROR=os.path.join(d, "error.txt"), FAKE_DOCKER_RC=str(rc),
                   FAKE_DOCKER_LINK=link, FAKE_DOCKER_OUTSIDE=outside, **(more_env or {}))
        script = step(check_job(workflow), "check")["run"]
        r = run_step(script, d, env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        with open(calls) as f:
            return r.returncode, r.stdout, logs, f.read().splitlines()

    def remove(self, d):
        """The stand-in build chmods a directory of its own against the runner, as a hostile one can."""
        subprocess.run(["chmod", "-R", "u+rwX", "--", d])
        subprocess.run(["rm", "-rf", "--", d])


class CheckLogs(CheckStep):
    def run_sweep(self, workflow, runner_temp, container=""):
        """The step that takes the build's links out of the logs, run alone, as GitHub runs it (run_step), as it runs
        before the upload.

        Docker is a stand-in of this suite's, never the box's daemon; CONTAINER is the one it reports still running.
        Gives back (exit status, its output, the docker calls)."""
        d = tempfile.mkdtemp()
        self.addCleanup(self.remove, d)
        with open(os.path.join(d, "docker"), "w") as f:
            f.write(SWEEP_DOCKER)
        os.chmod(os.path.join(d, "docker"), 0o755)
        calls = os.path.join(d, "docker.log")
        open(calls, "w").close()
        script = step(check_job(workflow), SWEEP)["run"]
        r = run_step(script, d, dict(os.environ, PATH=d + os.pathsep + os.environ["PATH"], RUNNER_TEMP=runner_temp,
                                     FAKE_DOCKER_LOG=calls, FAKE_CONTAINER=container), capture_output=True)
        with open(calls) as f:
            return r.returncode, r.stdout + r.stderr, f.read().splitlines()

    def planted_secret(self):
        """A stand-in ~/.docker/config.json, which the ghcr.io login step writes with this job's token before the
        check runs, and which is the richest thing on the runner for a build's link to point at."""
        secret = tempfile.mkdtemp()
        self.addCleanup(self.remove, secret)
        config = os.path.join(secret, "config.json")
        with open(config, "w") as f:
            f.write('{"auths":{"ghcr.io":{"auth":"ghs_THE_JOB_TOKEN"}}}\n')
        return config

    def test_the_links_a_build_leaves_are_gone_before_the_logs_are_uploaded(self):
        """/oft-check-logs is the build's own writable TMPDIR, and the step uploads check-logs/**/*.log with
        actions/upload-artifact, which follows a symbolic link, so a `*.log` link the build leaves would carry the
        bytes of what it points at into an artifact anyone who can read the pull request may download.

        The docker wrapper's `find` drops every link as each container exits, but not from a directory the build
        chmods against the runner: it owns what it writes, `find` cannot unlink there, and the wrapper's status is the
        container's.  The step before the upload makes the folder the runner's again and sweeps what is left."""
        config = self.planted_secret()
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                rc, out, logs, _ = self.run_check(workflow, link=config)
                self.assertEqual(rc, 1, out)
                tmp = os.path.join(logs, "tmp")
                # the wrapper took what it could reach; the build's locked directory kept its link
                self.assertEqual(links_under(tmp), [os.path.join("oft-check-abc123", "locked", "trap.log")])
                self.assertEqual(self.run_sweep(workflow, os.path.dirname(logs))[:2], (0, ""))
                self.assertEqual(links_under(logs), [])
                left = sorted(os.path.relpath(os.path.join(d, n), tmp)
                              for d, _dirs, names in os.walk(tmp) for n in names)
                self.assertEqual(left, [LOG])  # the build's real log, and nothing it linked to
                self.assertNotIn(b"ghs_THE_JOB_TOKEN", what_upload_would_read(logs))
                self.assertTrue(os.path.isfile(config))  # the links went, not the file they pointed at
                self.assertNotIn("ghs_THE_JOB_TOKEN", out)

    def test_the_sweep_takes_the_links_a_cancelled_check_left_behind(self):
        """GitHub cancels a job that reaches timeout-minutes, so a build that plants a link and then hangs has the
        check step killed inside its container: the wrapper never returns and its cleanup never runs.  The upload
        still runs, on `cancelled()`.  The sweep carries the upload's own condition, so it runs on that path too;
        this plants the tree such a build leaves and runs the sweep alone over it."""
        config = self.planted_secret()
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                runner = tempfile.mkdtemp()
                self.addCleanup(self.remove, runner)
                tmp = os.path.join(runner, "check-logs", "tmp")
                os.makedirs(os.path.join(tmp, "oft-check-abc123", "locked"))
                with open(os.path.join(tmp, LOG.split("/")[0], "real.log"), "w") as f:
                    f.write("Error: the build's own log\n")
                os.symlink(config, os.path.join(tmp, "evil.log"))
                os.symlink(os.path.dirname(config), os.path.join(tmp, "dirlink.log"))
                os.symlink(config, os.path.join(tmp, "oft-check-abc123", "locked", "trap.log"))
                os.chmod(os.path.join(tmp, "oft-check-abc123", "locked"), 0o500)
                # what the upload would carry out of the runner without the sweep
                self.assertIn(b"ghs_THE_JOB_TOKEN", what_upload_would_read(os.path.join(runner, "check-logs")))
                self.assertEqual(self.run_sweep(workflow, runner)[:2], (0, ""))
                self.assertEqual(links_under(os.path.join(runner, "check-logs")), [])
                self.assertNotIn(b"ghs_THE_JOB_TOKEN", what_upload_would_read(os.path.join(runner, "check-logs")))
                with open(os.path.join(tmp, "oft-check-abc123", "real.log")) as f:
                    self.assertEqual(f.read(), "Error: the build's own log\n")  # a real log is untouched
                self.assertTrue(os.path.isfile(config))

    def test_the_sweep_kills_a_container_still_writing_before_it_takes_the_links(self):
        """`docker run` is a client: the runner's cancellation kills the step's process tree, and a build that
        ignores the signals the client forwards keeps running under the daemon with /oft-check-logs still mounted,
        so it plants its link again after a sweep and before the upload globs.  The step kills what is running
        first — `docker kill` is SIGKILL from the daemon, which no build can trap — and only then sweeps."""
        config = self.planted_secret()
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                runner = tempfile.mkdtemp()
                self.addCleanup(self.remove, runner)
                tmp = os.path.join(runner, "check-logs", "tmp")
                os.makedirs(tmp)
                os.symlink(config, os.path.join(tmp, "evil.log"))
                rc, out, calls = self.run_sweep(workflow, runner, container="deadbeefcafe")
                self.assertEqual((rc, out), (0, ""))
                self.assertEqual(calls, ["docker ps -q",
                                         "docker kill deadbeefcafe",
                                         "still there: %s" % os.path.join(tmp, "evil.log")])
                self.assertEqual(links_under(os.path.join(runner, "check-logs")), [])

    def test_both_workflows_run_the_same_step_and_upload_the_logs_when_it_fails(self):
        texts = []
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                job = check_job(workflow)
                check = step(job, "check")
                self.assertEqual(check["env"]["CHECK_LOGS"], "${{ runner.temp }}/check-logs")
                # the sweep is between the two, and carries the upload's own condition so that it runs when the job was
                # cancelled and the wrapper's own cleanup never did (in pr.yml, where base/ holds its script: SWEEP_IF)
                sweep = step(job, SWEEP)
                texts.append((check["run"], sweep["run"]))
                upload = step(job, "oft check's logs, when the check failed or was stopped")
                self.assertEqual(job["steps"].index(sweep), job["steps"].index(check) + 1)
                self.assertEqual(job["steps"].index(upload), job["steps"].index(sweep) + 1)
                self.assertEqual(sweep["if"], SWEEP_IF[workflow])
                self.assertEqual(upload["if"], "failure() || cancelled()")
                self.assertTrue(upload["uses"].startswith("actions/upload-artifact@"))
                self.assertEqual(upload["with"]["path"].splitlines(), ["${{ runner.temp }}/check-logs/**/*.log",
                                                                       "${{ runner.temp }}/check-logs/errors.txt"])
                self.assertEqual(upload["with"]["name"],
                                 "check-logs-${{ matrix.job.index }}-${{ github.run_attempt }}")
        self.assertLessEqual(len(set(texts)), 1)


class CheckOutputGuard(CheckStep):
    """The check step prints what check-units.sh wrote only after it has exited, between ::stop-commands:: and a token
    drawn then.

    A proof's build decides part of what check-units.sh prints, and the runner reads a line of a step's output that
    starts with :: as a workflow command: a forged line could set an output, write an annotation, or, with
    `::stop-commands::` and a token of its own, take the runner's commands from a guard the step opens later.  The
    step sends check-units.sh's standard output and standard error to CHECK_LOGS/check-units.log and prints that file
    whole inside its block, and once check-units.sh has exited it sends its own standard error to a file it prints
    inside the block too; the stand-in openssl writes down whether check-units.sh had exited when the token was
    drawn."""

    def run_guarded(self, workflow, stdout, stderr="", rc=0):
        """The check step of WORKFLOW, its check-units.sh printing STDOUT on standard output and then STDERR on
        standard error and exiting RC: (exit status, the step's output, check-units.log's text, the stand-in openssl's
        lines)."""
        d = tempfile.mkdtemp()
        self.addCleanup(self.remove, d)
        env = {"FAKE_STDOUT": os.path.join(d, "stdout"), "FAKE_STDERR": os.path.join(d, "stderr"),
               "FAKE_MARKER": os.path.join(d, "exited"), "FAKE_OPENSSL_LOG": os.path.join(d, "openssl.log"),
               "FAKE_RC": str(rc)}
        for name, text in (("FAKE_STDOUT", stdout), ("FAKE_STDERR", stderr), ("FAKE_OPENSSL_LOG", "")):
            with open(env[name], "w") as f:
                f.write(text)
        status, out, logs, _ = self.run_check(workflow, check_units=GUARD_CHECK_UNITS,
                                               stand_ins={"openssl": FAKE_OPENSSL}, more_env=env)
        with open(os.path.join(logs, "check-units.log")) as f:
            log = f.read()
        with open(env["FAKE_OPENSSL_LOG"]) as f:
            return status, out, log, f.read().splitlines()

    def guarded(self, out):
        """(token, text) of the one stop-commands block of OUT, a step's output, once no line outside a block is one
        the runner reads as a workflow command: a line that starts with ::, after white space."""
        blocks, outside = stop_command_blocks(self, out)
        commands = [line for line in outside.split("\n") if line.lstrip().startswith("::")]
        if commands:
            self.fail("workflow commands outside any stop-commands block: %r, in:\n%s" % (commands, out))
        self.assertEqual(len(blocks), 1, out)
        return blocks[0]

    def forged_lines_inside(self, out, log):
        """guarded(OUT), once each forged line is in the block and in LOG, check-units.log, twice: from standard
        output and from standard error."""
        token, block = self.guarded(out)
        for line in FORGED:
            self.assertEqual(block.split("\n").count(line), 2, out)
            self.assertEqual(log.split("\n").count(line), 2, log)
        return token, block

    def test_forged_lines_stay_inside_the_guard_when_the_check_fails(self):
        stdout = "".join(line + "\n" for line in FORGED + [REFUSED[0]])
        stderr = "".join(line + "\n" for line in FORGED)
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                rc, out, log, _ = self.run_guarded(workflow, stdout, stderr, rc=1)
                self.assertEqual(rc, 1, out)
                _, block = self.forged_lines_inside(out, log)
                # the note that names a path the build wrote, and the excerpt's own line, print inside the block too
                self.assertIn(REFUSED[1], block.split("\n"))
                self.assertIn("== the first errors of the logs the failures name; the whole logs are this job's "
                              "artifact check-logs-*", block.split("\n"))

    def test_forged_lines_stay_inside_the_guard_when_the_check_passes(self):
        stdout = stderr = "".join(line + "\n" for line in FORGED)
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                rc, out, log, _ = self.run_guarded(workflow, stdout, stderr, rc=0)
                self.assertEqual(rc, 0, out)
                self.forged_lines_inside(out, log)
                self.assertNotIn("the first errors", out)

    def test_output_with_no_final_newline_still_closes_the_guard(self):
        last = "::error::forged, with no line break after it"
        stdout = "".join(line + "\n" for line in FORGED)
        for workflow in ("pr.yml", "release-check.yml"):
            for rc in (0, 1):
                with self.subTest(workflow=workflow, rc=rc):
                    status, out, log, _ = self.run_guarded(workflow, stdout, stdout + last, rc=rc)
                    self.assertEqual(status, rc, out)
                    self.assertTrue(log.endswith(last), log)
                    token, block = self.forged_lines_inside(out, log)
                    # the closing line is a line of its own, and the stand-in's last line is whole
                    self.assertTrue(block.endswith("\n"), "the closing line ::%s:: is not a line of its own: the block "
                                    "ends %r, in:\n%s" % (token, block[-60:], out))
                    self.assertIn(last, block.split("\n"))

    def test_each_run_draws_a_new_token_after_check_units_exits(self):
        stdout = "".join(line + "\n" for line in FORGED)
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                runs = []
                for _ in range(2):
                    rc, out, log, calls = self.run_guarded(workflow, stdout, rc=1)
                    self.assertEqual(rc, 1, out)
                    runs.append((self.guarded(out)[0], log, calls, out))
                self.assertNotEqual(runs[0][0], runs[1][0], "two runs, one token")
                for token, log, calls, out in runs:
                    self.assertNotIn(token, log)
                    self.assertNotEqual(token, "guess")
                    self.assertEqual(calls, ["called after exit: yes"], out)

    @unittest.skipIf(os.geteuid() == 0, "chmod 000 does not keep root out of a folder")
    def test_a_build_s_folder_name_cannot_put_commands_in_the_log_before_the_guard(self):
        """The step's own commands after check-units.sh read folders the build names and can chmod: when no failure
        names a log, its grep over CHECK_LOGS/tmp; and its wc and grep of each log.  An error of theirs names the
        path, and a name can hold a line break and then `::stop-commands::<the build's token>`.  Printed to the log
        before the guard opened, that line turned the runner's commands off under the build's token, so the step's own
        `::stop-commands::` line was ignored, the build's `::evil::` turned them on again inside the block, and the
        build's `::error` acted (Dispatch issue OSSV-909, the review).  The step's own errors print inside the block."""
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                rc, out, _, _ = self.run_check(workflow, check_units=UNREADABLE_CHECK_UNITS)
                self.assertEqual(rc, 1, out)
                _, block = self.guarded(out)
                lines = block.split("\n")
                for line in ("::evil::", "::error title=forged::x", "::stop-commands::evil"):
                    self.assertIn(line, lines, out)
                # grep's own error about the folder it could not read
                self.assertTrue(any(line.endswith("y: Permission denied") for line in lines), out)

    def test_the_guard_prints_to_the_log_when_bash_exits_inside_a_block_written_to_a_file(self):
        """The step makes its notes in a block whose output goes to notes.txt, and its excerpt in a loop whose output
        goes to errors.txt.  When a command fails inside one of them under `set -e`, bash runs the EXIT trap with that
        redirection still in force.  The guard then wrote its whole block into that file, and the step's log was empty
        (the review of #3575, Dispatch issue OSSV-909).  Here the stand-in check-units.sh takes away the build's log
        folder, so the step's `realpath -e` of it fails inside the notes block.  The guard writes to the descriptor of
        the log that the step saved before it moved its standard error: the block is in the log, with the FAIL line
        and realpath's error, and notes.txt holds no line of the guard.  run_check runs the step from a file, as GitHub
        does: under `bash -c`, bash runs the trap with the block's redirection undone, and this test could not fail."""
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                rc, out, logs, _ = self.run_check(workflow, check_units=NO_FOLDER_CHECK_UNITS)
                self.assertNotEqual(rc, 0, out)
                _, block = self.guarded(out)
                lines = block.split("\n")
                self.assertIn(FAILED, lines, out)
                # realpath's own error about the folder the stand-in took away
                self.assertTrue(any(line.startswith("realpath:") and line.endswith("No such file or directory")
                                    for line in lines), out)
                # the block that failed made notes.txt before its first command ran, and none of the guard went there
                with open(os.path.join(logs, "notes.txt")) as f:
                    self.assertNotIn("::stop-commands::", f.read())


if __name__ == "__main__":
    unittest.main()
