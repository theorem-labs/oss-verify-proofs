"""The check step of pr.yml's and release-check.yml's check jobs, run as GitHub runs it, with a stand-in check-units.sh
and a stand-in docker: each container with a writable /work keeps its temporary folder, oft check's logs in it, in
CHECK_LOGS/tmp, which outlives it; and when the check fails, the job's own output holds the first `File ..., line N`
and `Error` lines of each log a failure names, at most 8,000 bytes of them, as bin/ossv-n6-pod prints them.

The step prints all that check-units.sh wrote, its standard output and standard error, only after it has exited and
only inside a stop-commands block whose token it draws then, with the step's own errors from then on inside it too, and
what it prints still holds each line the job log's readers read.

The workflows are in a checkout only, so these tests skip in tools/oft alone (the runner image's copy)."""
import hashlib
import importlib.machinery
import importlib.util
import os
import re
import shutil
import subprocess
import sys
import tempfile
import textwrap
import unittest

from oft import yamlio
from oft.tests.helpers import REPO, SCRIPT_CALL, gh_truthy, gh_value, with_scripts
from oft.tests.test_workflow_verdicts import stop_command_blocks

WORKFLOWS = os.path.join(REPO, ".github", "workflows")
HAVE_WORKFLOWS = os.path.isdir(WORKFLOWS)
NO_WORKFLOWS = "no .github/workflows: tools/oft without the checkout around it"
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

# Stands in for CHECK_LOGS.after-run, the hook another step of the job writes.  It writes to $FAKE_AFTER_RUN_LOG a line
# with its arguments, then a line for each file in its second argument, the container's temporary folder, as that folder
# is when the hook runs.  Then it fails.
AFTER_RUN = textwrap.dedent(r"""    #!/bin/bash
    echo "after-run $*" >> "$FAKE_AFTER_RUN_LOG"
    (cd -- "$2" && find . -type f | LC_ALL=C sort | sed 's|^\./|holds: |') >> "$FAKE_AFTER_RUN_LOG"
    exit 1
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
# the proves lines of a passing part, in check.py's form (check_proof), and oft check's last line under them
PROVES = ["projects/zlib/checksum_fuzzer/proofs/%s: proves zlib/checksum_fuzzer/%s; assumptions: 3 axioms, all allowed"
          % (s, s) for s in ("s1", "s2")]
PASSED = "oft check: 2 step(s) passed, 0 failed; work files in /tmp/oft-check-abc123"
FAILED = "FAIL projects/zlib/checksum_fuzzer/proofs/s3: does not compile (see /oft-check-logs/oft-check-abc123/s3.log)"
# what check-units.sh prints of a part whose two proofs pass, among other lines; and of one whose third proof fails
PASSING = "".join(line + "\n" for line in ["zlib/checksum_fuzzer: statements, in the facts container", PROVES[0],
                                           'Warning: There is no flag or option with this name: "Lia Cache".',
                                           PROVES[1], PASSED])
FAILING = "".join(line + "\n" for line in [PROVES[0], PROVES[1], FAILED, "oft check: 2 step(s) passed, 1 failed; "
                                           "work files in /tmp/oft-check-abc123"])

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

# Readers of the job log outside tools/: the check-of-record tool under dev/stream/bin/, its name in two parts (the
# release scan flags it written whole); and a guarded block as GitHub's job log holds it, as captured (the README.md
# beside it gives the command and the date).  The internal repository alone has them.
STREAM_BIN = os.path.join(REPO, "dev", "stream", "bin")
CHECK_OF_RECORD = os.path.join(STREAM_BIN, "ossv" + "-check-of-record")
GUARDED_BLOCK = os.path.join(REPO, "dev", "stream", "tests", "data", "ossv909", "guarded-block.log")
NO_STREAM = ("no dev/stream/bin beside tools/: the internal repository alone has the check-of-record tool and its "
             "fixture")
# a line's time stamp in a job log as GitHub serves it, as guarded-block.log has it
STAMP = re.compile(r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d{7}Z ")
# the sed with which dev/stream/lane/tools/merge-pr.sh (:1015) and watch-fail.sh (:21) take the colours and the time
# stamps off a job log
LANE_SED = r"s/\x1b\[[0-9;]*m//g; s/^[^ ]* //"
# the step that takes the build's symbolic links out of the logs before the upload
SWEEP = "the build's symbolic links, out of the logs this job uploads"
# The sweep's condition in each workflow: the upload's, and in pr.yml, whose sweep runs the base's copy of its script
# from base/, also that base/ holds that script (CheckLogs.test_pr_yml_s_sweep_runs_only_where_base_holds_its_script).
SWEEP_IF = {"pr.yml": "(failure() || cancelled()) && hashFiles('base/.github/scripts/pr/check-log-links.sh') != ''",
            "release-check.yml": "failure() || cancelled()"}


def hash_files(workspace):
    """GitHub's hashFiles() over WORKSPACE, the job's GITHUB_WORKSPACE, for the literal paths the conditions here name:
    the hex sha256 over each matched file's sha256, as the runner's expression function gives it, or '' when no file
    matches.  The runner reads each path from GITHUB_WORKSPACE and takes a file under it alone; a directory matches
    nothing.  https://docs.github.com/en/actions/reference/workflows-and-actions/expressions (hashFiles)"""
    root = os.path.normpath(workspace)

    def given(*patterns):
        digest, matched = hashlib.sha256(), False
        for pattern in patterns:
            if re.search(r"[*?\[]", pattern):
                raise ValueError(f"the stand-in hashFiles reads a literal path, not the pattern {pattern!r}")
            path = os.path.normpath(os.path.join(root, pattern))
            if path.startswith(root + os.sep) and os.path.isfile(path):
                with open(path, "rb") as f:
                    digest.update(hashlib.sha256(f.read()).digest())
                matched = True
        return digest.hexdigest() if matched else ""
    return given




def check_job(workflow):
    return with_scripts(yamlio.load_file(os.path.join(WORKFLOWS, workflow)))["jobs"]["check"]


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


def files_under(folder):
    """Every file name left in the folder, by its path from it."""
    return sorted(os.path.relpath(os.path.join(d, n), folder) for d, _dirs, names in os.walk(folder) for n in names)


def check_of_record():
    """The check-of-record tool as a module.  The folder it puts first on sys.path, to import its neighbours, is taken
    off again."""
    path = list(sys.path)
    loader = importlib.machinery.SourceFileLoader("check_of_record", CHECK_OF_RECORD)
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader("check_of_record", loader))
    try:
        loader.exec_module(module)
    finally:
        sys.path[:] = path
    return module


def as_the_job_log_holds_it(out, token):
    """OUT, a step's output, as GitHub serves it in the job's log, the shape of guarded-block.log: each line after a
    time stamp, and the stop token masked as `***`, since the runner masks it as it masks a secret."""
    lines = out.split("\n")
    if lines[-1] == "":
        lines.pop()
    return "".join("2026-11-22T20:01:19.%07dZ %s\n" % (5457760 + i, line.replace(token, "***"))
                   for i, line in enumerate(lines))


def as_the_lane_reads_it(log):
    """LOG, a job log as GitHub serves it, after the sed of the lane's merge-pr.sh and watch-fail.sh."""
    return subprocess.run(["sed", LANE_SED], input=log, capture_output=True, text=True, check=True).stdout


def grep(text, *args):
    """The lines of TEXT that `grep ARGS` prints."""
    return subprocess.run(["grep", *args], input=text, capture_output=True, text=True).stdout.splitlines()


class CheckStep(unittest.TestCase):
    """Runs the check step; the classes under it hold the tests."""

    def run_check(self, workflow="pr.yml", error=WARNINGS + ERROR, rc=1, link="", outside="", check_units=CHECK_UNITS,
                  stand_ins=None, more_env=None, hook=None):
        """The check step of the workflow's check job, run as GitHub runs it (run_step): (exit status, its output,
        CHECK_LOGS, the docker calls).  LINK, where given, is the file the build leaves symbolic links to in its log
        folder; OUTSIDE, where given, is the runner's file the build names in a folder name that holds a line break.
        CHECK_UNITS is the stand-in check-units.sh; STAND_INS, {name: script}, more stand-ins on PATH beside docker;
        MORE_ENV, more of the step's environment; HOOK, where given, the text of the file that an earlier step of the
        job writes at CHECK_LOGS.after-run, executable, before this step runs.  The output is what the runner reads:
        the step's standard output and standard error, in the order it wrote them."""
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
        if hook is not None:
            with open(logs + ".after-run", "w") as f:
                f.write(hook)
            os.chmod(logs + ".after-run", 0o755)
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


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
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

    def test_a_failed_build_s_rocq_error_is_in_the_job_output(self):
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                rc, out, logs, calls = self.run_check(workflow)
                self.assertEqual(rc, 1, out)
                self.assertIn("does not compile (see /oft-check-logs/%s)" % LOG, out)
                self.assertIn("== the first errors of %s (51602 lines):" % LOG, out)
                # the error's block: its File line, 5 lines of context above it and 5 below; no other warning
                self.assertIn('1601-File "proofs/zlib/checksum_fuzzer/lib/Lib.v", line 42', out)
                self.assertIn("1602:Error: The reference foo was not found.", out)
                self.assertIn("1596-", out)
                self.assertNotIn("1595-", out)
                self.assertIn("1607-more noise", out)
                self.assertNotIn("1608-more noise", out)
                self.assertEqual(out.count("Warning: There is no flag"), 2, out)
                self.assertNotIn("cut at", out)
                # the log outlives its container; nothing else it left in its temporary folder does
                self.assertTrue(os.path.isfile(os.path.join(logs, "tmp", LOG)))
                self.assertFalse(os.path.exists(os.path.join(logs, "tmp", "oft-check-abc123", "proof-1")))
                self.assertTrue(os.path.isfile(os.path.join(logs, "check-units.log")))
                # only the container with a writable /work gets the folder; the facts container is run as it was
                self.assertEqual(len(calls), 2, calls)
                self.assertNotIn("/oft-check-logs", calls[0])
                self.assertIn("-v %s/tmp:/oft-check-logs -e TMPDIR=/oft-check-logs " % logs, calls[1])

    def test_what_it_prints_is_cut_at_8000_bytes(self):
        # 40 Error lines of 300 bytes each: grep's -m 40 alone leaves 12,000 bytes
        rc, out, _, _ = self.run_check(error=("Error: " + "x" * 293 + "\n") * 100)
        self.assertEqual(rc, 1, out)
        printed = out.split("== the first errors of the logs the failures name", 1)[1]
        self.assertIn("== cut at 8000 of ", printed)
        self.assertLess(len(printed.encode()), 8000 + 300)

    def test_a_log_with_no_error_line_gets_its_file_lines(self):
        rc, out, _, _ = self.run_check(error='File "proofs/zlib/checksum_fuzzer/lib/Lib.v", line 7, characters 0-3:\n'
                                             "Syntax error: '.' expected.\n")
        self.assertEqual(rc, 1, out)
        self.assertIn('1001:File "proofs/zlib/checksum_fuzzer/lib/Lib.v", line 7', out)
        self.assertIn("1002-Syntax error: '.' expected.", out)

    def test_a_folder_name_holding_a_line_break_names_no_file_outside_the_log_folder(self):
        """When no log a failure names is here, the step reads each log of the folder that holds an `Error` line, and
        the build names its own folders.  A line-split list of them read `<folder>/x\\n<an absolute path>.log` as two
        paths, the second a file of this runner outside the folder, and printed that file's `Error` lines."""
        secret = tempfile.mkdtemp()
        self.addCleanup(self.remove, secret)
        outside = os.path.join(secret, "runner.log")
        with open(outside, "w") as f:
            f.write("Error: ghs_THE_JOB_TOKEN\n")
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                rc, out, logs, _ = self.run_check(workflow, outside=outside)
                self.assertEqual(rc, 1, out)
                self.assertTrue(os.path.isfile(os.path.join(logs, "tmp", "x\n" + outside)))
                # the build's own log, under the folder whose name holds the line break, is the one log read
                self.assertIn("== the first errors of x\n%s (51602 lines):" % outside, out)
                self.assertIn("1602:Error: The reference foo was not found.", out)
                self.assertEqual(out.count("== the first errors of "), 2, out)  # that log's, and the closing line
                self.assertNotIn("ghs_THE_JOB_TOKEN", out)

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

    def test_the_sweep_ends_at_once_when_the_check_never_made_the_folder(self):
        """A job that fails or is cancelled before the check step (pip, the drafts, the ghcr login; in
        release-check.yml, whose sweep is its own text, its checkout too) has no log folder; `find` on a missing path
        exits 1 and the step is `bash -e`, so without the guard every such run would show a second red step saying
        nothing about the real failure.  In pr.yml a job with no base/ skips the step
        (test_pr_yml_s_sweep_runs_only_where_base_holds_its_script)."""
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                runner = tempfile.mkdtemp()
                self.addCleanup(self.remove, runner)
                self.assertEqual(self.run_sweep(workflow, runner, container="deadbeefcafe"), (0, "", []))

    def test_pr_yml_s_sweep_runs_only_where_base_holds_its_script(self):
        """pr.yml's sweep is the call of the base's check-log-links.sh, in base/, which the check job's work step makes.
        A job that failed or was cancelled before base/ was there (its checkout, or the work step at its test of the
        base or at its fetch) has no script to run: bash exits 127, and a second step fails beside the job's real
        failure.  So the step's condition is the upload's and hashFiles of the very script the step calls, which
        GitHub reads under GITHUB_WORKSPACE, where base/ is: with no base/ the step is skipped; with base/ holding the
        script it runs when the job failed or was cancelled, and not when it passed; and run there with no log folder
        (the check step never ran), it ends at once."""
        sweep = step(yamlio.load_file(os.path.join(WORKFLOWS, "pr.yml"))["jobs"]["check"], SWEEP)
        call = SCRIPT_CALL.fullmatch(sweep["run"])
        self.assertIsNotNone(call, sweep["run"])
        with self.subTest(part="the condition names the script the step calls"):
            self.assertEqual(sweep["if"], f"(failure() || cancelled()) && hashFiles('base/{call.group(1)}') != ''")
        d = tempfile.mkdtemp()
        self.addCleanup(self.remove, d)
        ws, runner = os.path.join(d, "workspace"), os.path.join(d, "runner")
        os.makedirs(ws)
        os.makedirs(runner)   # and no check-logs in it: the check step never ran
        with open(os.path.join(d, "docker"), "w") as f:
            f.write(SWEEP_DOCKER)
        os.chmod(os.path.join(d, "docker"), 0o755)
        calls = os.path.join(d, "docker.log")
        open(calls, "w").close()
        env = dict(os.environ, PATH=d + os.pathsep + os.environ["PATH"], GITHUB_WORKSPACE=ws, RUNNER_TEMP=runner,
                   FAKE_DOCKER_LOG=calls)

        def runs(failed, cancelled):
            """The step's condition, as GitHub evaluates it in this workspace."""
            return gh_truthy(gh_value("${{ " + sweep["if"] + " }}", {},
                                      {"failure": lambda: failed, "cancelled": lambda: cancelled,
                                       "hashFiles": hash_files(ws)}))
        for job, failed, cancelled in (("failed", True, False), ("cancelled", False, True)):
            with self.subTest(base="none", job=job):
                self.assertFalse(runs(failed, cancelled))
        # what the condition spares such a job (the control): its call cannot open the script, and the step fails
        # (bash 5.2.37 exits 127 for a script it cannot open, and 1 under -e, as here)
        script = os.path.join(ws, "base", call.group(1))
        r = run_step(sweep["run"], d, env, capture_output=True)
        self.assertNotEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn(f"{script}: No such file or directory", r.stderr)
        os.makedirs(os.path.dirname(script))
        shutil.copy(os.path.join(REPO, call.group(1)), script)
        for job, failed, cancelled, want in (("failed", True, False, True), ("cancelled", False, True, True),
                                             ("passed", False, False, False)):
            with self.subTest(base="holds the script", job=job):
                self.assertEqual(runs(failed, cancelled), want)
        r = run_step(sweep["run"], d, env, capture_output=True)
        self.assertEqual((r.returncode, r.stdout + r.stderr), (0, ""))
        with open(calls) as f:
            self.assertEqual(f.read(), "")   # it ended before it called docker

    def test_a_passing_check_prints_no_errors(self):
        rc, out, _, _ = self.run_check(rc=0)
        self.assertEqual(rc, 0, out)
        self.assertNotIn("the first errors", out)
        self.assertNotIn("Error: The reference foo", out)

    def test_with_no_after_run_hook_a_passing_check_keeps_only_its_log(self):
        """With no CHECK_LOGS.after-run, a passing check is what it was before the hook: the step passes, and the
        container's temporary folder keeps the build's log and no other file."""
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                rc, out, logs, _ = self.run_check(workflow, rc=0)
                self.assertEqual(rc, 0, out)
                self.assertEqual(files_under(os.path.join(logs, "tmp")), [LOG])

    def after_run_record(self):
        """An empty file, for the lines of the stand-in hook (AFTER_RUN)."""
        d = tempfile.mkdtemp()
        self.addCleanup(self.remove, d)
        record = os.path.join(d, "after-run.log")
        open(record, "w").close()
        return record

    def test_a_failing_after_run_hook_runs_once_after_a_passing_container_and_changes_nothing(self):
        """Another step of the job may read a unit's view and its container's temporary folder after a check that
        passed, before the wrapper deletes the files there: in a merge group, the hook of Dispatch issue OSSV-464
        packs the unit's compiled files.  That step writes CHECK_LOGS.after-run.  The wrapper runs it after the
        container with a writable /work exits 0, before the cleanup, with the view and CHECK_LOGS/tmp; the facts
        container runs no hook.  A hook that fails changes nothing: the step passes, and the cleanup still runs."""
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                record = self.after_run_record()
                rc, out, logs, _ = self.run_check(workflow, rc=0, hook=AFTER_RUN,
                                                  more_env={"FAKE_AFTER_RUN_LOG": record})
                self.assertEqual(rc, 0, out)
                # run_check's WORK, the folder that holds runner/check-logs
                work = os.path.dirname(os.path.dirname(logs))
                tmp = os.path.join(logs, "tmp")
                with open(record) as f:
                    # one call, for the view; the compiled file was still in the folder when the hook ran
                    self.assertEqual(f.read().splitlines(), ["after-run %s %s" % (os.path.join(work, "view"), tmp),
                                                             "holds: oft-check-abc123/proof-1/Proof.vo",
                                                             "holds: " + LOG], out)
                self.assertEqual(files_under(tmp), [LOG])

    def test_a_failing_container_runs_no_after_run_hook(self):
        """The hook runs only after a check that passed: when the container fails, the step fails as it did before
        the hook, and the hook does not run."""
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                record = self.after_run_record()
                rc, out, logs, _ = self.run_check(workflow, rc=1, hook=AFTER_RUN,
                                                  more_env={"FAKE_AFTER_RUN_LOG": record})
                self.assertEqual(rc, 1, out)
                self.assertIn("== the first errors of %s (51602 lines):" % LOG, out)
                with open(record) as f:
                    self.assertEqual(f.read(), "", out)
                self.assertEqual(files_under(os.path.join(logs, "tmp")), [LOG])

    def test_both_workflows_run_the_same_step_and_upload_the_logs_when_it_fails(self):
        runs = []
        sweeps = []
        for workflow in ("pr.yml", "release-check.yml"):
            job = check_job(workflow)
            check = step(job, "check")
            self.assertEqual(check["env"]["CHECK_LOGS"], "${{ runner.temp }}/check-logs")
            runs.append(check["run"])
            # the sweep is between the two, and carries the upload's own condition so that it runs when the job was
            # cancelled and the wrapper's own cleanup never did (in pr.yml, where base/ holds its script: SWEEP_IF)
            sweep = step(job, SWEEP)
            sweeps.append(sweep["run"])
            upload = step(job, "oft check's logs, when the check failed or was stopped")
            self.assertEqual(job["steps"].index(sweep), job["steps"].index(check) + 1)
            self.assertEqual(job["steps"].index(upload), job["steps"].index(sweep) + 1)
            self.assertEqual(sweep["if"], SWEEP_IF[workflow])
            self.assertEqual(upload["if"], "failure() || cancelled()")
            self.assertTrue(upload["uses"].startswith("actions/upload-artifact@"))
            self.assertEqual(upload["with"]["path"].splitlines(), ["${{ runner.temp }}/check-logs/**/*.log",
                                                             "${{ runner.temp }}/check-logs/errors.txt"])
            self.assertEqual(upload["with"]["name"], "check-logs-${{ matrix.job.index }}-${{ github.run_attempt }}")
        self.assertEqual(runs[0], runs[1])
        self.assertEqual(sweeps[0], sweeps[1])


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
class CheckOutputGuard(CheckStep):
    """The check step prints what check-units.sh wrote only after it has exited, between ::stop-commands:: and a token
    drawn then, and what it prints still holds each line the job log's readers read.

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
        (Dispatch issue OSSV-909, the review of #3575).  Here the stand-in check-units.sh takes away the build's log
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

    @unittest.skipUnless(os.path.isdir(STREAM_BIN), NO_STREAM)
    def test_ossv_check_of_record_reads_the_proves_lines_of_a_guarded_log(self):
        """The whole of check-units.log prints inside the block, so the job log's readers read what they read before:
        the check-of-record tool's parse_check reads both proves lines of a passing part in the log as GitHub serves
        it; merge-pr.sh's reading finds its `0 failed` line and both proves lines; watch-fail.sh's finds a failing
        part's FAIL line and its proves lines.  The guard lines, as guarded-block.log shows GitHub writes them, are no
        proves line."""
        parse_check = check_of_record().parse_check
        with open(GUARDED_BLOCK) as f:
            captured = f.read()
        self.assertTrue(all(STAMP.match(line) for line in captured.splitlines()), captured)
        bare = [STAMP.sub("", line, count=1) for line in captured.splitlines()]
        self.assertEqual(bare[0::3], ["::stop-commands::***"] * 2, captured)
        self.assertEqual(bare[2::3], ["::***::"] * 2, captured)
        self.assertEqual(parse_check(captured)["proves"], {})
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                rc, out, _, _ = self.run_guarded(workflow, PASSING)
                self.assertEqual(rc, 0, out)
                served = as_the_job_log_holds_it(out, self.guarded(out)[0])
                bare = [STAMP.sub("", line, count=1) for line in served.splitlines()]
                self.assertEqual((bare[0], bare[-1]), ("::stop-commands::***", "::***::"), served)
                self.assertEqual(parse_check(served)["proves"],
                                 {"zlib/checksum_fuzzer/s1": PROVES[0], "zlib/checksum_fuzzer/s2": PROVES[1]}, served)
                lane = as_the_lane_reads_it(served)
                self.assertEqual(grep(lane, " 0 failed"), [PASSED], served)
                self.assertEqual(grep(lane, "-E", ": proves "), PROVES, served)
                rc, out, _, _ = self.run_guarded(workflow, FAILING, rc=1)
                self.assertEqual(rc, 1, out)
                served = as_the_job_log_holds_it(out, self.guarded(out)[0])
                found = grep(as_the_lane_reads_it(served), "-E", "UNITS|proves|FAIL|[Ee]rror|failed")
                for line in [FAILED] + PROVES:
                    self.assertIn(line, found, served)

    def test_merge_pr_finds_0_failed_only_in_what_oft_check_printed(self):
        """dev/stream/lane/tools/merge-pr.sh (:1017) keeps a check job that concluded success only when its log has a
        ` 0 failed` line, the line oft check prints when no step failed, and only then collects its proves lines.
        GitHub's job log holds the step's own run text too, each line of it under the step's `##[group]Run` header
        (release-check.yml run 45109883036 of this branch, job 137480001694: line 560 of its log is a comment of the
        step's text that holds ` 0 failed`).  So the step's text must hold no such line: else every check job's log
        has one, and the reading keeps a job whose oft check printed none (Dispatch issue OSSV-909, the tester)."""
        no_count = "".join(line + "\n" for line in ["zlib/checksum_fuzzer: statements, in the facts container",
                                                    PROVES[0], PROVES[1]])
        for workflow in ("pr.yml", "release-check.yml"):
            with self.subTest(workflow=workflow):
                rc, out, _, _ = self.run_guarded(workflow, no_count)
                self.assertEqual(rc, 0, out)
                token, _ = self.guarded(out)
                text = step(check_job(workflow), "check")["run"].rstrip("\n").split("\n")
                header = ["##[group]Run " + text[0]] + text + ["##[endgroup]"]
                served = as_the_job_log_holds_it("\n".join(header) + "\n" + out, token)
                self.assertEqual(grep(as_the_lane_reads_it(served), " 0 failed"), [], served)


if __name__ == "__main__":
    unittest.main()
