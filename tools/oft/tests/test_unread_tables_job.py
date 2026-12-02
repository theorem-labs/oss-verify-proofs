"""pr.yml's job `unread_tables` (OSSV-299, R6), by its own step scripts.

The job runs the numeral-table ratchet (TOOL below) and the tool's baseline test on each pull
request and merge-queue group of the internal repository.  Each case reads a step's text, from
.github/workflows/pr.yml or from the script under .github/scripts/pr/ that the step calls
(helpers.with_scripts), and runs it as GitHub runs a `run:` step (`bash --noprofile --norc -eo
pipefail`), in a workspace whose head/ is made as the job's own checkout makes it: blobless, one
commit deep, sparse in non-cone mode, with a fixture repository as its origin.

  Touched  the fuzz targets a change touches: a path under projects/<p>/<h>/ of a fuzz target, or
           its baseline dev/stream/data/unread-tables/<p>__<h>.tsv; a fuzz target's folder is then
           on the disk.
  Overlay  the base's dev/stream/ in place of the change's, but the change's baselines, so no
           module, package or configuration the change adds or edits under dev/stream/ runs; or,
           when neither the base's pr.yml nor a workflow file it calls has the job unread_tables,
           the change's own, with a line that says so.
  Ratchet  the last step: each touched fuzz target with a .v file under its proofs/ is judged,
           every refusal is printed, and the step fails when there is one.
  Legs     each leg ratchets its own list of the plan's legs, a fuzz target with no .v file is
           leg 0's and stays out of the checkout, and a leg fails when the lists do not hold each
           touched fuzz target with a .v file once.
  Packing  the plan's reach step packs those fuzz targets into legs by the bytes of their .v
           files, which it reads from the trees API.
  Callers  the job is the one caller of the tool under .github/, from the script of its ratchet
           step.

These cases live under tools/oft/tests and not under dev/stream/tests because the plan's `tests`
rule runs this directory's tests for every change under .github/, and the `stream_tools` rule
runs dev/stream/tests only for a change under dev/stream/: a change to the job's steps, or a
second caller of the tool under .github/, must run them.  The tool's own cases stay in
dev/stream/tests/test_ossv_unread_tables.py.

Run: cd tools && python3 -B -m unittest oft.tests.test_unread_tables_job
"""

import base64
import functools
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

import yaml

from oft.tests import helpers

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
WORKFLOW = os.path.join(REPO, ".github", "workflows", "pr.yml")
# the tool the job runs, by its path from the top of the tree; this file names it here alone (the publication scan
# reads each name of it as a hit that a reviewed row must clear), and every case reads it from TOOL
TOOL = "dev/stream/bin/ossv-unread-tables"
IDENTITY = ["-c", "user.name=t", "-c", "user.email=t" + "@" + "example.invalid", "-c", "commit.gpgsign=false"]
# A base whose pr.yml has no job unread_tables: the one that adds the job is judged by its own copies.
NO_JOB = "name: pr\njobs:\n  plan:\n    runs-on: ubuntu-slim\n"
# Bases whose job unread_tables is in a workflow file that pr.yml calls (`uses: ./.github/workflows/<file>`), as
# pr-after-lint.yml holds it once OSSV-299's #4000 moves it there: {layout: (pr.yml, {path: text of each other workflow
# file})}, the file that holds the job called by pr.yml itself, or by a file that pr.yml calls; a call that a comment
# names, of a file that the base does not hold, is no call.
AFTER_LINT = "on: workflow_call\njobs:\n  unread_tables:\n    runs-on: ubuntu-slim\n"
CALLED = {
    "pr-yml-calls-it": (
        NO_JOB + "  drafts:\n    uses: ./.github/workflows/fetch-drafts.yml\n"
        "  after_lint:\n    needs: plan\n    uses: ./.github/workflows/pr-after-lint.yml\n",
        {
            ".github/workflows/fetch-drafts.yml": "on: workflow_call\njobs:\n  fetch:\n    runs-on: ubuntu-slim\n",
            ".github/workflows/pr-after-lint.yml": AFTER_LINT,
        },
    ),
    "a-called-file-calls-it": (
        NO_JOB + "  after_plan:\n    uses: ./.github/workflows/pr-after-plan.yml\n",
        {
            ".github/workflows/pr-after-plan.yml": "on: workflow_call\njobs:\n"
            "  after_lint:\n    uses: ./.github/workflows/pr-after-lint.yml\n",
            ".github/workflows/pr-after-lint.yml": AFTER_LINT,
        },
    ),
    "a-comment-calls-a-file-the-base-does-not-hold": (
        NO_JOB + "#  old:\n#    uses: ./.github/workflows/old.yml\n"
        "  after_lint:\n    uses: ./.github/workflows/pr-after-lint.yml\n",
        {".github/workflows/pr-after-lint.yml": AFTER_LINT},
    ),
    "a-call-s-comment-names-a-file-the-base-does-not-hold": (
        NO_JOB + "  drafts:\n    uses: ./.github/workflows/fetch-drafts.yml  # was uses: ./.github/workflows/old.yml\n"
        "  after_lint:\n    uses: ./.github/workflows/pr-after-lint.yml\n",
        {
            ".github/workflows/fetch-drafts.yml": "on: workflow_call\njobs:\n  fetch:\n    runs-on: ubuntu-slim\n",
            ".github/workflows/pr-after-lint.yml": AFTER_LINT,
        },
    ),
}
# What a case gives the steps that take the job's token; the fixture's origin is a file: URL, which the token's
# extraheader (for https://github.com/) does not reach.
TOKEN = "ghs_stand-in-token-of-the-job"


def one_leg(*units):
    """The plan's legs (its output unread_units, the touched step's UNITS) for a job of one leg that ratchets units."""
    return json.dumps([sorted(units)])


# A fuzz target the tool reads: a theory under proofs/lib/ (without one a .v file is outside every theory and is
# not read), and a table of three image numerals.
HARNESS = "statements: {}\n"
LIB_DUNE = "(include_subdirs qualified)\n(rocq.theory\n (name OssFuzzTheorems.Proofs.p.h.lib)\n (package p))\n"
TABLE = "Definition TBL : Z := 0x4ba64 + 0x671000 + 0x142000.\n"


@functools.lru_cache(maxsize=1)
def workflow():
    """pr.yml, parsed once for the whole file, each step that calls a script of .github/scripts/pr/ with that
    script's text (helpers.with_scripts): no case changes what it returns."""
    with open(WORKFLOW, encoding="utf-8") as fh:
        return helpers.with_scripts(yaml.safe_load(fh))


def job():
    if not os.path.exists(WORKFLOW):
        raise unittest.SkipTest("no .github/workflows/pr.yml in this checkout")
    return workflow()["jobs"]["unread_tables"]


def step(step_id):
    found = [s for s in job()["steps"] if s.get("id") == step_id]
    assert len(found) == 1, f"the job unread_tables has {len(found)} step(s) of id {step_id}"
    return found[0]


def git(cwd, *args):
    r = subprocess.run(["git", "-C", cwd, *IDENTITY, *args], capture_output=True, text=True)
    assert r.returncode == 0, (args, r.stdout, r.stderr)
    return r.stdout.strip()


def read(path):
    with open(path, encoding="utf-8") as fh:
        return fh.read()


class Fixture:
    """A repository, origin, whose commits a case writes, and the job's workspace, ws/, whose head/ is a checkout
    of one of them."""

    def __init__(self, tmp_path):
        self.origin = str(tmp_path / "origin")
        self.ws = str(tmp_path / "ws")
        os.makedirs(self.origin)
        git(self.origin, "init", "-q")
        # what GitHub's server allows: a blobless fetch, of a commit named by its id
        git(self.origin, "config", "uploadpack.allowFilter", "true")
        git(self.origin, "config", "uploadpack.allowAnySHA1InWant", "true")
        self.bin = str(tmp_path / "bin")
        os.makedirs(self.bin)
        # the job's setup-python puts `python` on PATH
        with open(os.path.join(self.bin, "python"), "w", encoding="utf-8") as fh:
            fh.write(f'#!/bin/sh\nexec "{sys.executable}" "$@"\n')
        os.chmod(os.path.join(self.bin, "python"), 0o755)

    def commit(self, files, message):
        """Write `files` ({path: text, or None to delete it}) into origin and commit them: the commit's id."""
        for rel, text in files.items():
            path = os.path.join(self.origin, rel)
            if text is None:
                os.remove(path)
                continue
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(text)
        git(self.origin, "add", "-A")
        git(self.origin, "commit", "-qm", message)
        return git(self.origin, "rev-parse", "HEAD")

    def checkout(self, commit):
        """head/ as the job's actions/checkout makes it, from that step's own `with:`: blobless, one commit deep,
        sparse in non-cone mode, and origin its promisor remote, from which git fetches a blob it reads."""
        given = job()["steps"][0]
        assert given["uses"].startswith("actions/checkout@"), given
        assert (given["with"]["path"], given["with"]["filter"], given["with"]["sparse-checkout-cone-mode"]) == (
            "head",
            "blob:none",
            False,
        ), given["with"]
        head = os.path.join(self.ws, "head")
        os.makedirs(head)
        git(head, "init", "-q")
        git(head, "remote", "add", "origin", "file://" + self.origin)
        git(head, "config", "core.sparseCheckout", "true")
        git(head, "config", "core.sparseCheckoutCone", "false")
        with open(os.path.join(head, ".git", "info", "sparse-checkout"), "w", encoding="utf-8") as fh:
            fh.write(given["with"]["sparse-checkout"])
        git(head, "fetch", "-q", "--no-tags", "--filter=blob:none", "--depth=1", "origin", commit)
        git(head, "checkout", "-q", "--detach", commit)
        return head

    def run(self, step_id, **given):
        """The step's script, as GitHub runs it in this workspace, with `given` for its env: (exit, output)."""
        s = step(step_id)
        env = {k: given[k] for k in s.get("env", {})}  # a variable the step gains and a case does not give fails here
        tmp = os.path.join(self.ws, "runner-temp")
        os.makedirs(tmp, exist_ok=True)
        full = dict(
            os.environ,
            PATH=self.bin + os.pathsep + os.environ["PATH"],
            GITHUB_WORKSPACE=self.ws,
            RUNNER_TEMP=tmp,
            GITHUB_OUTPUT=os.path.join(tmp, "output"),
            GITHUB_STEP_SUMMARY=os.path.join(tmp, "summary"),
            GIT_TERMINAL_PROMPT="0",
            **env,
        )
        r = subprocess.run(
            ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", s["run"]],
            cwd=os.path.join(self.ws, s.get("working-directory", ".")),
            env=full,
            capture_output=True,
            text=True,
        )
        return r.returncode, r.stdout + r.stderr

    def listed(self):
        """The fuzz targets the touched step listed, and each one's changed paths."""
        out = os.path.join(self.ws, "runner-temp", "unread-tables")
        units = read(os.path.join(out, "units")).split()
        return units, {u: read(os.path.join(out, "changed", u.replace("/", "__") + ".txt")).split() for u in units}


def env_of(s):
    return s.get("env", {})


class Case(unittest.TestCase):
    """Each case in a directory of its own, removed after it."""

    def setUp(self):
        self.tmp_path = pathlib.Path(tempfile.mkdtemp(prefix="unread-tables-job-"))
        self.addCleanup(shutil.rmtree, self.tmp_path, ignore_errors=True)


class Touched(Case):
    def base(self, fx):
        return fx.commit(
            {
                ".github/workflows/pr.yml": read(WORKFLOW),
                "dev/stream/README.md": "the stream's tools\n",
                "dev/stream/data/unread-tables/p__two.tsv": "# two\n",
                "projects/p/project.yaml": "name: p\n",
                "projects/p/bin/one/one.asan": "an image\n",
                "projects/p/one/harness.yaml": HARNESS,
                "projects/p/one/proofs/lib/A.v": "Definition a : nat := 0.\n",
                "projects/p/two/harness.yaml": HARNESS,
                "projects/p/two/proofs/lib/B.v": "Definition b : nat := 0.\n",
                "theories/T.v": "Definition t : nat := 0.\n",
            },
            "base",
        )

    def test_a_proof_of_one_fuzz_target_and_the_baseline_of_another_list_both(self):
        tmp_path = self.tmp_path
        assert env_of(step("touched")) == {
            "BASE": "${{ needs.plan.outputs.base }}",
            "TOKEN": "${{ github.token }}",
            "LEG": "${{ matrix.leg }}",
            "LEGS": "${{ strategy.job-total }}",
            "UNITS": "${{ needs.plan.outputs.unread_units }}",
        }
        fx = Fixture(tmp_path)
        base = self.base(fx)
        head = fx.commit(
            {
                "projects/p/one/proofs/lib/A.v": "Definition a : nat := 1.\n",
                "dev/stream/data/unread-tables/p__two.tsv": "# two, edited\n",
            },
            "a proof of one, the baseline of two",
        )
        fx.checkout(head)
        rc, out = fx.run("touched", BASE=base, TOKEN=TOKEN, LEG="0", LEGS="1", UNITS=one_leg("p/one", "p/two"))
        assert rc == 0, out
        assert fx.listed() == (
            ["p/one", "p/two"],
            {"p/one": ["projects/p/one/proofs/lib/A.v"], "p/two": ["dev/stream/data/unread-tables/p__two.tsv"]},
        ), out
        # each fuzz target's folder is now on the disk, the change's bytes, and nothing else of projects/ or theories/
        assert read(os.path.join(fx.ws, "head", "projects/p/one/proofs/lib/A.v")) == "Definition a : nat := 1.\n"
        assert os.path.exists(os.path.join(fx.ws, "head", "projects/p/two/proofs/lib/B.v"))
        assert not os.path.exists(os.path.join(fx.ws, "head", "projects/p/project.yaml"))
        assert not os.path.exists(os.path.join(fx.ws, "head", "theories"))

    def test_a_change_under_theories_or_outside_every_fuzz_target_lists_none(self):
        tmp_path = self.tmp_path
        fx = Fixture(tmp_path)
        base = self.base(fx)
        head = fx.commit(
            {
                "theories/T.v": "Definition t : nat := 1.\n",
                "projects/p/project.yaml": "name: p, edited\n",
                "projects/p/bin/one/one.asan": "another image\n",
                # a baseline that names no fuzz target of the tree
                "dev/stream/data/unread-tables/p__gone.tsv": "# gone\n",
            },
            "theories/ and the project's own files",
        )
        fx.checkout(head)
        rc, out = fx.run("touched", BASE=base, TOKEN=TOKEN, LEG="0", LEGS="1", UNITS=one_leg())
        assert rc == 0, out
        assert fx.listed() == ([], {}), out
        assert "this change touches no fuzz target" in out, out

    def test_a_base_that_is_no_commit_fails(self):
        tmp_path = self.tmp_path
        fx = Fixture(tmp_path)
        self.base(fx)
        fx.checkout(fx.commit({"theories/T.v": "Definition t : nat := 1.\n"}, "theories/"))
        for base in ("", "main", "0" * 39):
            rc, out = fx.run("touched", BASE=base, TOKEN=TOKEN, LEG="0", LEGS="1", UNITS=one_leg())
            assert rc == 1, (base, out)
            assert "::error::the plan named no base commit" in out, out


class Overlay(Case):
    EDITED = (
        TOOL,
        "dev/stream/tests/test_ossv_unread_tables.py",
        "dev/stream/tests/ossv_find_tool.py",
        "dev/stream/conftest.py",
        "dev/stream/pyproject.toml",
        "dev/stream/uv.lock",
    )
    ADDED = (
        "dev/stream/bin/argparse.py",
        "dev/stream/__init__.py",
        "dev/stream/src/cmd.py",
        "dev/stream/tests/ossv_find_tool/__init__.py",
        "dev/stream/tests/conftest.py",
        "dev/stream/tests/pytest.ini",
    )
    GONE = "dev/stream/docs/gone.md"
    BASELINES = "dev/stream/data/unread-tables/"

    def change(self, fx, workflow, called=()):
        """A base whose pr.yml is `workflow`, with the other workflow files `called` ({path: text}), and a change that
        edits, adds and deletes files under dev/stream/ and adds, edits and deletes baselines: the checkout of the
        change, and the base's id."""
        base = fx.commit(
            dict(
                {path: "the base's " + path + "\n" for path in self.EDITED + (self.GONE,)},
                **{
                    ".github/workflows/pr.yml": workflow,
                    **dict(called),
                    self.BASELINES + "p__edited.tsv": "# the base's\n",
                    self.BASELINES + "p__deleted.tsv": "# the base's\n",
                    "projects/p/h/harness.yaml": HARNESS,
                    "projects/p/h/proofs/lib/A.v": "Definition a : nat := 0.\n",
                },
            ),
            "base",
        )
        head = fx.commit(
            dict(
                {path: "the change's " + path + "\n" for path in self.EDITED + self.ADDED},
                **{
                    self.GONE: None,
                    self.BASELINES + "p__added.tsv": "# the change's\n",
                    self.BASELINES + "p__edited.tsv": "# the change's\n",
                    self.BASELINES + "p__deleted.tsv": None,
                    "projects/p/h/proofs/lib/A.v": "Definition a : nat := 1.\n",
                },
            ),
            "the change",
        )
        fx.checkout(head)
        rc, out = fx.run("touched", BASE=base, TOKEN=TOKEN, LEG="0", LEGS="1", UNITS=one_leg("p/h"))
        assert rc == 0, out
        return os.path.join(fx.ws, "head"), base

    def overlaid(self, head, base, out, holder):
        """The base's dev/stream/ in head/, but the change's baselines and fuzz target, and the lines that say so and
        name the base's workflow file that holds the job, `holder`."""
        assert f"the base {base} has its job unread_tables in {holder}\n" in out, out
        for path in self.EDITED + (self.GONE,):
            assert read(os.path.join(head, path)) == "the base's " + path + "\n", path
        for path in self.ADDED:
            assert not os.path.exists(os.path.join(head, path)), path
        assert read(os.path.join(head, self.BASELINES + "p__added.tsv")) == "# the change's\n"
        assert read(os.path.join(head, self.BASELINES + "p__edited.tsv")) == "# the change's\n"
        assert not os.path.exists(os.path.join(head, self.BASELINES + "p__deleted.tsv"))
        # the fuzz target's folder is the change's: the overlay is of dev/stream/ alone
        assert read(os.path.join(head, "projects/p/h/proofs/lib/A.v")) == "Definition a : nat := 1.\n"
        assert f"dev/stream/ is the base's ({base})" in out, out

    def test_the_base_s_dev_stream_judges_the_change_s_baselines(self):
        tmp_path = self.tmp_path
        assert env_of(step("overlay")) == {"BASE": "${{ needs.plan.outputs.base }}", "TOKEN": "${{ github.token }}"}
        fx = Fixture(tmp_path)
        head, base = self.change(fx, read(WORKFLOW))
        rc, out = fx.run("overlay", BASE=base, TOKEN=TOKEN)
        assert rc == 0, out
        self.overlaid(head, base, out, ".github/workflows/pr.yml")

    def test_a_base_with_the_job_in_a_file_its_pr_yml_calls_overlays_dev_stream_as_well(self):
        """The job in a workflow file that the base's pr.yml calls, or that a file pr.yml calls calls: the overlay
        finds it there and makes dev/stream/ the base's, as with the job in pr.yml itself, so a job that leaves pr.yml
        does not let a change's own dev/stream/ judge it.  A call that a comment names is none, so a file the base does
        not hold that only a comment names fails nothing."""
        for layout, (workflow, called) in CALLED.items():
            with self.subTest(layout=layout):
                fx = Fixture(self.tmp_path / layout)
                head, base = self.change(fx, workflow, called)
                rc, out = fx.run("overlay", BASE=base, TOKEN=TOKEN)
                assert rc == 0, out
                self.overlaid(head, base, out, ".github/workflows/pr-after-lint.yml")

    def test_a_called_file_the_base_does_not_hold_fails(self):
        """A workflow file that a file of the base calls and the base does not hold fails the step, as a pr.yml the
        base does not hold would: the overlay cannot tell whether that file holds the job, so it neither overlays
        dev/stream/ nor passes with the change's own, and the job fails."""
        workflow, called = CALLED["a-called-file-calls-it"]
        gone = ".github/workflows/pr-after-lint.yml"
        fx = Fixture(self.tmp_path)
        head, base = self.change(fx, workflow, {p: t for p, t in called.items() if p != gone})
        rc, out = fx.run("overlay", BASE=base, TOKEN=TOKEN)
        assert rc == 1, out
        assert f"::error::the base's {gone} cannot be read at {base}" in out, out
        for path in self.EDITED + self.ADDED:
            assert read(os.path.join(head, path)) == "the change's " + path + "\n", path

    def test_a_base_with_no_such_job_leaves_the_change_s_copies_and_says_so(self):
        tmp_path = self.tmp_path
        fx = Fixture(tmp_path)
        head, base = self.change(fx, NO_JOB)
        rc, out = fx.run("overlay", BASE=base, TOKEN=TOKEN)
        assert rc == 0, out
        for path in self.EDITED + self.ADDED:
            assert read(os.path.join(head, path)) == "the change's " + path + "\n", path
        assert not os.path.exists(os.path.join(head, self.GONE))
        assert (
            f"the base {base} has no job unread_tables in its pr.yml or a workflow file it calls: its tools predate"
            " this job, so this change's own dev/stream/ judges it\n" in out
        ), out

    def test_everything_after_the_overlay_reads_dev_stream_as_it_left_it(self):
        """The install of pytest from the lock, the baseline test with its configuration and the ratchet each read
        dev/stream/, so each comes after the overlay, and the overlay after the step that fetched the base."""
        ids = [s.get("id") for s in job()["steps"]]
        for later in ("install", "baseline", "ratchet"):
            assert ids.index("touched") < ids.index("overlay") < ids.index(later), (later, ids)
        assert "-c dev/stream/pyproject.toml" in step("baseline")["run"]


class Ratchet(Case):
    def test_every_refusal_is_printed_and_fails_the_step(self):
        if not os.path.exists(os.path.join(REPO, TOOL)):
            self.skipTest(f"no {TOOL} in this checkout: a release's tree, whose cut removes dev/stream/")
        tmp_path = self.tmp_path
        """Four fuzz targets the change touches: one whose new table its baseline does not hold, one with a .v file
        and no baseline, one whose proofs/ holds no .v file, and one whose baseline holds its table.  The first two
        are refused, each by name, and the step fails; the third is passed with a line; the fourth passes.  With
        the two refused ones left out, the step passes."""
        assert env_of(step("ratchet")) == {}
        fx = Fixture(tmp_path)
        with open(os.path.join(REPO, TOOL), encoding="utf-8") as fh:
            tool = fh.read()
        units = {
            "p/refused": {"proofs/lib/dune": LIB_DUNE, "proofs/lib/T.v": "Definition x : nat := 0.\n"},
            "p/nobase": {"proofs/lib/dune": LIB_DUNE, "proofs/lib/T.v": "Definition x : nat := 0.\n"},
            "p/enrolled": {"proofs/dune": "(include_subdirs no)\n", "proofs/provenance/PROVENANCE.yaml": "x: 1\n"},
            "p/held": {"proofs/lib/dune": LIB_DUNE, "proofs/lib/T.v": "Definition x : nat := 0.\n"},
        }
        files = {TOOL: tool, ".github/workflows/pr.yml": NO_JOB}
        for unit, own in units.items():
            files[f"projects/{unit}/harness.yaml"] = HARNESS
            files.update({f"projects/{unit}/{rel}": text for rel, text in own.items()})
        for unit in ("p/refused", "p/held"):
            files[f"dev/stream/data/unread-tables/{unit.replace('/', '__')}.tsv"] = "# none yet\n"
        base = fx.commit(files, "base")
        fx.commit(
            {
                "projects/p/refused/proofs/lib/T.v": TABLE,
                "projects/p/nobase/proofs/lib/T.v": TABLE,
                "projects/p/enrolled/proofs/provenance/PROVENANCE.yaml": "x: 2\n",
                "projects/p/held/proofs/lib/T.v": TABLE,
                "dev/stream/data/unread-tables/p__held.tsv": "# held\nproofs/lib/T.v\tTBL\n",
            },
            "four fuzz targets",
        )
        fx.checkout(git(fx.origin, "rev-parse", "HEAD"))
        assert fx.run("touched", BASE=base, TOKEN=TOKEN, LEG="0", LEGS="1",
                      UNITS=one_leg("p/held", "p/nobase", "p/refused"))[0] == 0
        rc, out = fx.run("ratchet")
        assert rc == 1, out
        assert "::error::the ratchet refused p/refused" in out, out
        assert "::error::the ratchet refused p/nobase" in out, out
        assert "REFUSED: this unit holds 1 table(s)" in out, out
        assert "no baseline at dev/stream/data/unread-tables/p__nobase.tsv" in out, out
        assert "p/enrolled: its proofs/ holds no .v file" in out, out
        assert "the ratchet refused p/held" not in out, out
        assert "the ratchet refused p/enrolled" not in out, out

        # the same change without the two that are refused
        fx2 = Fixture(tmp_path / "again")
        base = fx2.commit(files, "base")
        fx2.commit(
            {
                "projects/p/enrolled/proofs/provenance/PROVENANCE.yaml": "x: 2\n",
                "projects/p/held/proofs/lib/T.v": TABLE,
                "dev/stream/data/unread-tables/p__held.tsv": "# held\nproofs/lib/T.v\tTBL\n",
            },
            "two fuzz targets",
        )
        fx2.checkout(git(fx2.origin, "rev-parse", "HEAD"))
        assert fx2.run("touched", BASE=base, TOKEN=TOKEN, LEG="0", LEGS="1", UNITS=one_leg("p/held"))[0] == 0
        rc, out = fx2.run("ratchet")
        assert rc == 0, out
        assert "this unit holds no table with no reader that its baseline does not" in out, out


class Credentials(Case):
    def test_the_checkout_keeps_no_credential_and_two_steps_alone_take_the_token(self):
        """The job's checkouts persist no credential (the change's head in head/, and the base's scripts in base/),
        and touched and overlay, whose git commands reach the repository (the base commit, and the blobs a blobless
        checkout fetches when it reads them), take the job's token in their own environment alone: after both ran, no
        file of head/.git holds it, so no later step, which may run the change's dev/stream/, can read it there."""
        steps = job()["steps"]
        checkouts = [s for s in steps if str(s.get("uses", "")).startswith("actions/checkout@")]
        self.assertEqual([s["with"]["path"] for s in checkouts], ["head", "base"], checkouts)
        for s in checkouts:
            self.assertIs(s["with"].get("persist-credentials"), False, s)
        takers = [s.get("id") for s in steps
                  if "github.token" in json.dumps(s.get("env", {})) or "GITHUB_TOKEN" in json.dumps(s.get("env", {}))]
        self.assertEqual(takers, ["touched", "overlay"])
        fx = Fixture(self.tmp_path)
        base = fx.commit(
            {
                ".github/workflows/pr.yml": read(WORKFLOW),
                "dev/stream/README.md": "the base's\n",
                "projects/p/h/harness.yaml": HARNESS,
                "projects/p/h/proofs/lib/A.v": "Definition a : nat := 0.\n",
            },
            "base",
        )
        fx.checkout(fx.commit({"projects/p/h/proofs/lib/A.v": "Definition a : nat := 1.\n"}, "the change"))
        for step_id in ("touched", "overlay"):
            rc, out = fx.run(step_id, BASE=base, TOKEN=TOKEN, LEG="0", LEGS="1", UNITS=one_leg("p/h"))
            self.assertEqual(rc, 0, out)
        head = os.path.join(fx.ws, "head")
        config = subprocess.run(["git", "-C", head, "config", "--list"], capture_output=True, text=True).stdout
        self.assertNotIn("extraheader", config)
        basic = base64.b64encode(("x-access-token:" + TOKEN).encode()).decode()
        for d, _dirs, files in os.walk(os.path.join(head, ".git")):
            for f in files:
                with open(os.path.join(d, f), "rb") as fh:
                    data = fh.read()
                self.assertNotIn(TOKEN.encode(), data, os.path.join(d, f))
                self.assertNotIn(basic.encode(), data, os.path.join(d, f))


class Legs(Case):
    def tree(self, with_v, without_v=()):
        """The files of a base whose fuzz targets with_v have a .v file under proofs/ and without_v have none."""
        files = {".github/workflows/pr.yml": read(WORKFLOW), "dev/stream/README.md": "the stream's tools\n"}
        for unit in with_v:
            files[f"projects/{unit}/harness.yaml"] = HARNESS
            files[f"projects/{unit}/proofs/lib/A.v"] = "Definition a : nat := 0.\n"
        for unit in without_v:
            files[f"projects/{unit}/harness.yaml"] = HARNESS
            files[f"projects/{unit}/proofs/dune"] = "(include_subdirs no)\n"
        return files

    def test_each_leg_ratchets_its_list_of_the_plan_s_legs(self):
        """The plan gives the job one leg for each list of its unread_units, and leg i ratchets the fuzz targets of the
        list at place i: here leg 0 p/a and p/c, and leg 1 p/b, and each puts only its own in the sparse checkout."""
        self.assertEqual(job()["strategy"]["matrix"]["leg"], "${{ fromJSON(needs.plan.outputs.unread_legs) }}")
        self.assertIs(job()["strategy"]["fail-fast"], False)
        self.assertEqual(env_of(step("touched"))["UNITS"], "${{ needs.plan.outputs.unread_units }}")
        units = json.dumps([["p/a", "p/c"], ["p/b"]])
        for leg, want in ((0, ["p/a", "p/c"]), (1, ["p/b"])):
            with self.subTest(leg=leg):
                fx = Fixture(self.tmp_path / str(leg))
                base = fx.commit(self.tree(("p/a", "p/b", "p/c")), "base")
                fx.checkout(fx.commit({f"projects/{u}/proofs/lib/A.v": "Definition a : nat := 1.\n"
                                       for u in ("p/a", "p/b", "p/c")}, "three fuzz targets"))
                rc, out = fx.run("touched", BASE=base, TOKEN=TOKEN, LEG=str(leg), LEGS="2", UNITS=units)
                self.assertEqual(rc, 0, out)
                self.assertEqual(read(os.path.join(fx.ws, "runner-temp", "unread-tables", "units")).split(), want, out)
                for unit in ("p/a", "p/b", "p/c"):
                    on_disk = os.path.exists(os.path.join(fx.ws, "head", "projects", unit, "proofs", "lib", "A.v"))
                    self.assertEqual(on_disk, unit in want, (unit, out))

    def test_a_fuzz_target_with_no_v_file_is_leg_0_s_and_stays_out_of_the_checkout(self):
        """A touched fuzz target with no .v file under proofs/ is in no list of the plan: leg 0 alone lists it, and its
        folder stays out of the sparse checkout, since the ratchet passes it at once.  With four fuzz targets with a
        .v file in two legs and four with none, leg 0 lists its two and the four, and checks out its two alone."""
        with_v, without_v = ("p/a", "p/c", "p/e", "p/g"), ("p/b", "p/d", "p/f", "p/h")
        change = {f"projects/{u}/harness.yaml": "statements: {}\n# touched\n" for u in with_v + without_v}
        units = json.dumps([["p/a", "p/e"], ["p/c", "p/g"]])
        for leg, want, mine in ((0, ["p/a", "p/b", "p/d", "p/e", "p/f", "p/h"], ("p/a", "p/e")),
                                (1, ["p/c", "p/g"], ("p/c", "p/g"))):
            with self.subTest(leg=leg):
                fx = Fixture(self.tmp_path / str(leg))
                base = fx.commit(self.tree(with_v, without_v), "base")
                fx.checkout(fx.commit(change, "eight fuzz targets"))
                rc, out = fx.run("touched", BASE=base, TOKEN=TOKEN, LEG=str(leg), LEGS="2", UNITS=units)
                self.assertEqual(rc, 0, out)
                self.assertEqual(read(os.path.join(fx.ws, "runner-temp", "unread-tables", "units")).split(), want, out)
                for unit in with_v + without_v:
                    on_disk = os.path.exists(os.path.join(fx.ws, "head", "projects", unit, "harness.yaml"))
                    self.assertEqual(on_disk, unit in mine, (unit, out))

    def test_legs_that_do_not_hold_each_touched_fuzz_target_once_fail(self):
        """Each leg reads, from git's index, which fuzz targets the change touches that have a .v file, and fails when
        the plan's lists do not hold each of them once and nothing else: a fuzz target that no leg holds would not be
        judged.  Lists that are not LEGS lists of names fail as well; no lists at all is the case below."""
        fx = Fixture(self.tmp_path)
        base = fx.commit(self.tree(("p/a", "p/b"), ("p/n",)), "base")
        touched = {f"projects/{u}/harness.yaml": "statements: {}\n# touched\n" for u in ("p/a", "p/b", "p/n")}
        fx.checkout(fx.commit(touched, "three fuzz targets"))
        for units, legs, said in (
                ([["p/a"]], "1", "in no leg: p/b"),
                ([["p/a"], []], "2", "in no leg: p/b"),
                ([["p/a", "p/b"], ["p/b"]], "2", "or in two legs: p/b"),
                ([["p/a", "p/b", "p/z"]], "1", "or in two legs: p/z"),
                ([["p/a", "p/b", "p/n"]], "1", "or in two legs: p/n")):
            with self.subTest(units=units):
                rc, out = fx.run("touched", BASE=base, TOKEN=TOKEN, LEG="0", LEGS=legs, UNITS=json.dumps(units))
                self.assertEqual(rc, 1, out)
                self.assertIn("::error::the plan's legs do not hold each fuzz target with a .v file that this change "
                              "touches once", out)
                self.assertIn(said, out)
        for units, legs in (("[]", "1"), ('[["p/a", "p/b"]]', "2"), ('{"0": ["p/a", "p/b"]}', "1"), ("null", "1"),
                            ('[["p/a", 1]]', "1"), ('[["p/a", "p/b"]', "1")):
            with self.subTest(units=units, legs=legs):
                rc, out = fx.run("touched", BASE=base, TOKEN=TOKEN, LEG="0", LEGS=legs, UNITS=units)
                self.assertEqual(rc, 1, out)
                self.assertIn(f"are no list of {legs} lists of fuzz targets", out)
        rc, out = fx.run("touched", BASE=base, TOKEN=TOKEN, LEG="1", LEGS="2", UNITS=json.dumps([["p/b"], ["p/a"]]))
        self.assertEqual(rc, 0, out)
        self.assertEqual(read(os.path.join(fx.ws, "runner-temp", "unread-tables", "units")).split(), ["p/a"], out)

    def test_a_plan_that_gives_no_lists_splits_the_legs_by_place(self):
        """A plan with no output unread_units (one from before the plan packed the legs) gives the step an empty UNITS.
        Leg i of n then takes the fuzz targets with a .v file whose place in the sorted list is i modulo n, as before:
        here two legs split three as p/a and p/c, then p/b, leg 0 alone lists p/n, which has no .v file, and each fuzz
        target is still judged once.  So no mix of an old plan and this script fails a run."""
        fx = Fixture(self.tmp_path)
        base = fx.commit(self.tree(("p/a", "p/b", "p/c"), ("p/n",)), "base")
        touched = {f"projects/{u}/harness.yaml": "statements: {}\n# touched\n" for u in ("p/a", "p/b", "p/c", "p/n")}
        fx.checkout(fx.commit(touched, "four fuzz targets"))
        for leg, want in ((0, ["p/a", "p/c", "p/n"]), (1, ["p/b"])):
            with self.subTest(leg=leg):
                rc, out = fx.run("touched", BASE=base, TOKEN=TOKEN, LEG=str(leg), LEGS="2", UNITS="")
                self.assertEqual(rc, 0, out)
                self.assertIn("the plan gives no lists of the legs (no unread_units)", out)
                self.assertEqual(read(os.path.join(fx.ws, "runner-temp", "unread-tables", "units")).split(), want, out)

    def test_a_leg_that_is_no_leg_of_the_job_fails(self):
        fx = Fixture(self.tmp_path)
        base = fx.commit({".github/workflows/pr.yml": read(WORKFLOW), "theories/T.v": "Definition t : nat := 0.\n"},
                         "base")
        fx.checkout(fx.commit({"theories/T.v": "Definition t : nat := 1.\n"}, "theories/"))
        for leg, legs in (("2", "2"), ("", "1"), ("0", "0"), ("x", "1")):
            with self.subTest(leg=leg, legs=legs):
                rc, out = fx.run("touched", BASE=base, TOKEN=TOKEN, LEG=leg, LEGS=legs, UNITS=one_leg())
                self.assertEqual(rc, 1, out)
                self.assertIn("is no leg of this job", out)


# A stand-in for `gh`: it answers `gh api repos/example/repository/git/trees/<tree>?recursive=1 -q <filter>`, the
# reach step's one call, with jq's output of the filter over the tree its table holds for <tree> (UNREAD_TREES), and
# fails a call of any other form, or of a tree that the table holds as "fail".  Each call is a line of UNREAD_CALLS.
GH = """#!%s
import json, os, re, subprocess, sys
with open(os.environ["UNREAD_CALLS"], "a") as f:
    f.write(json.dumps(sys.argv[1:]) + "\\n")
args = sys.argv[1:]
m = len(args) == 4 and args[0] == "api" and args[2] == "-q" and re.fullmatch(
    r"repos/example/repository/git/trees/([0-9a-f]{40})\\?recursive=1", args[1])
with open(os.environ["UNREAD_TREES"]) as f:
    reply = json.load(f).get(m.group(1)) if m else None
if reply in (None, "fail"):
    sys.exit("gh: HTTP 404: Not Found")
sys.exit(subprocess.run(["jq", "-r", args[3]], input=json.dumps(reply), text=True).returncode)
"""


@unittest.skipUnless(shutil.which("jq"), "jq is not installed")
class Packing(Case):
    """The plan's reach step packs the fuzz targets with a .v file that the change touches into the legs of the job:
    its own lines from `# unread-tables legs` to `# end of unread-tables legs`, run as GitHub runs the step, over a
    commit of a fixture tree checked out in head/, with the stand-in GH above for the trees API.  A fuzz target's
    estimated work is 20 s and 0.5 s for each MB of its .v files, and a leg's stays at 300 s or under
    (docs/checking.md, "unread_tables: the reach step's legs")."""

    MB = 1000000

    def block(self):
        reach = [s for s in workflow()["jobs"]["plan"]["steps"] if s.get("id") == "reach"]
        self.assertEqual(len(reach), 1)
        found = re.findall(r"\n *# unread-tables legs\n(.*?\n) *# end of unread-tables legs\n", reach[0]["run"], re.S)
        self.assertEqual(len(found), 1, "the block's two marks, once each")
        return found[0]

    def legs(self, sizes, changed=None, name="run"):
        """Run the block over a tree whose fuzz target u has proofs/lib/A.v, for each u of sizes, and a change of the
        paths changed (by default each of those files).  sizes[u] is the bytes the trees API gives for A.v, or "fail"
        (the call fails) or "truncated" (a truncated tree); proofs/lib/dune is 999 MB in every tree, and is no .v file.
        (the outputs unread_legs and unread_units, parsed; the calls of gh; the output)."""
        ws = self.tmp_path / name
        head = str(ws / "head")
        os.makedirs(head)
        git(head, "init", "-q")
        for i, unit in enumerate(sorted(sizes)):
            path = os.path.join(head, "projects", unit, "proofs", "lib")
            os.makedirs(path)
            with open(os.path.join(path, "A.v"), "w", encoding="utf-8") as fh:
                fh.write(f"Definition a{i} : nat := 0.\n")
        os.makedirs(os.path.join(head, "theories"))
        with open(os.path.join(head, "theories", "T.v"), "w", encoding="utf-8") as fh:
            fh.write("Definition t : nat := 0.\n")
        git(head, "add", "-A")
        git(head, "commit", "-qm", "a tree")
        trees = {}
        for unit, size in sizes.items():
            entries = [{"path": "lib", "type": "tree"}, {"path": "lib/A.v", "type": "blob",
                                                         "size": size if isinstance(size, int) else 1},
                       {"path": "lib/dune", "type": "blob", "size": 999 * self.MB}]
            trees[git(head, "rev-parse", f"HEAD:projects/{unit}/proofs")] = (
                "fail" if size == "fail" else {"truncated": size == "truncated", "tree": entries})
        bin_dir, tmp = ws / "bin", ws / "runner-temp"
        os.makedirs(bin_dir)
        os.makedirs(tmp)
        with open(bin_dir / "gh", "w", encoding="utf-8") as fh:
            fh.write(GH % sys.executable)
        os.chmod(bin_dir / "gh", 0o755)
        with open(ws / "trees.json", "w", encoding="utf-8") as fh:
            json.dump(trees, fh)
        with open(ws / "changed.txt", "w", encoding="utf-8") as fh:
            fh.write("".join(p + "\n" for p in (changed if changed is not None else
                                                 [f"projects/{u}/proofs/lib/A.v" for u in sorted(sizes)])))
        calls = ws / "calls"
        calls.touch()
        r = subprocess.run(
            ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c",
             "set -euo pipefail\nchanged=%s\n%s" % (ws / "changed.txt", self.block())],
            cwd=ws, capture_output=True, text=True,
            env=dict(os.environ, PATH=str(bin_dir) + os.pathsep + os.environ["PATH"], RUNNER_TEMP=str(tmp),
                     GITHUB_OUTPUT=str(tmp / "output"), GITHUB_REPOSITORY="example/repository",
                     GH_TOKEN=TOKEN, UNREAD_TREES=str(ws / "trees.json"), UNREAD_CALLS=str(calls)))
        out = r.stdout + r.stderr
        self.assertEqual(r.returncode, 0, out)
        got = dict(line.split("=", 1) for line in read(tmp / "output").splitlines())
        return (json.loads(got["unread_legs"]), json.loads(got.get("unread_units", "null")),
                read(calls).splitlines(), out)

    def estimate(self, size):
        return 20 + size / (2 * self.MB)

    def test_the_plan_reads_the_trees_with_its_own_token_and_gives_both_outputs(self):
        plan = workflow()["jobs"]["plan"]
        self.assertEqual(plan["permissions"]["contents"], "read")
        reach = [s for s in plan["steps"] if s.get("id") == "reach"][0]
        self.assertEqual(reach["env"]["GH_TOKEN"], "${{ github.token }}")
        self.assertEqual((plan["outputs"]["unread_legs"], plan["outputs"]["unread_units"]),
                         ("${{ steps.reach.outputs.unread_legs }}", "${{ steps.reach.outputs.unread_units }}"))

    def test_105_fuzz_targets_of_mixed_sizes_pack_into_few_legs_each_in_one(self):
        """105 fuzz targets, as #2680 touches, of 1 MB to 240 MB and three of 700 MB to 1.2 GB: each is in one leg, a
        leg of more than one stays at 300 s of estimated work or under, each of the three is alone, and there are 22
        legs, not 105 (their estimates sum to 22.3 legs of 300 s)."""
        cycle, large = (1, 3, 8, 15, 30, 45, 60, 90, 150, 240), {7: 700, 50: 900, 93: 1200}
        sizes = {"p%d/h%03d" % (i % 7, i): large.get(i, cycle[i % len(cycle)]) * self.MB for i in range(105)}
        legs, units, calls, out = self.legs(sizes)
        self.assertIsNotNone(units, out)
        self.assertEqual(sorted(u for leg in units for u in leg), sorted(sizes), out)
        self.assertEqual(legs, list(range(len(units))), out)
        for leg in units:
            if len(leg) > 1:
                self.assertLessEqual(sum(self.estimate(sizes[u]) for u in leg), 300, leg)
        over = {u for u, size in sizes.items() if self.estimate(size) > 300}
        self.assertEqual(len(over), 3)
        self.assertEqual([leg for leg in units if set(leg) & over], [[u] for u in sorted(over, key=sizes.get)[::-1]])
        self.assertEqual(len(legs), 22, units)
        self.assertEqual(len(calls), 105)

    def test_the_largest_first_each_into_the_first_leg_it_fits(self):
        """First fit, decreasing: 320 s alone; 220 s, and 70 s after it; 95 s, then 30 s and 25 s.  The 999 MB of
        proofs/lib/dune in each tree count for nothing."""
        sizes = {"p/a": 600 * self.MB, "p/b": 400 * self.MB, "p/c": 150 * self.MB, "p/d": 100 * self.MB,
                 "p/e": 20 * self.MB, "p/f": 10 * self.MB}
        legs, units, _calls, out = self.legs(sizes)
        self.assertEqual((legs, units), ([0, 1, 2], [["p/a"], ["p/b", "p/d"], ["p/c", "p/e", "p/f"]]), out)

    def test_the_same_tree_gives_the_same_legs(self):
        """30 fuzz targets of 50 MB each (45 s): six to a leg, in the order of their names, whatever order the eight
        reads at a time end in; and the same again from another checkout of the same tree."""
        sizes = {"p/h%02d" % i: 50 * self.MB for i in range(30)}
        first = self.legs(sizes, name="first")[:2]
        self.assertEqual(first, (list(range(5)), [sorted(sizes)[i:i + 6] for i in range(0, 30, 6)]))
        self.assertEqual(self.legs(sizes, name="again")[:2], first)

    def test_a_size_the_api_does_not_give_gets_a_leg_of_its_own(self):
        """A read that fails, or a tree the API truncates, leaves a fuzz target's size unknown: it gets a leg of its
        own, as every fuzz target did before, and the others pack as before."""
        sizes = {"p/fails": "fail", "p/cut": "truncated", "p/a": self.MB, "p/b": self.MB, "p/c": self.MB}
        legs, units, _calls, out = self.legs(sizes)
        self.assertEqual((legs, units), ([0, 1, 2], [["p/cut"], ["p/fails"], ["p/a", "p/b", "p/c"]]), out)

    def test_a_change_that_touches_none_gets_one_leg_and_reads_no_tree(self):
        """theories/, and a fuzz target with no .v file: one leg, leg 0, with an empty list, and no read of the API."""
        sizes = {"p/a": self.MB}
        for changed in ([], ["theories/T.v"], ["projects/p/n/harness.yaml", "dev/stream/data/unread-tables/p__n.tsv"]):
            with self.subTest(changed=changed):
                legs, units, calls, out = self.legs(sizes, changed=changed, name=str(len(changed)))
                self.assertEqual((legs, units, calls), ([0], [[]], []), out)

    def test_past_256_legs_a_leg_takes_the_lists_i_and_i_plus_256(self):
        """GitHub runs 256 jobs of a matrix at most: 260 fuzz targets of unknown size are 260 lists, and leg i takes
        the lists i and i + 256."""
        sizes = {"p/h%03d" % i: "fail" for i in range(260)}
        legs, units, _calls, out = self.legs(sizes)
        self.assertEqual(legs, list(range(256)), out)
        self.assertEqual(units[:5], [["p/h000", "p/h256"], ["p/h001", "p/h257"], ["p/h002", "p/h258"],
                                     ["p/h003", "p/h259"], ["p/h004"]])
        self.assertEqual(sorted(u for leg in units for u in leg), sorted(sizes))


class Callers(unittest.TestCase):
    RATCHET = ".github/scripts/pr/unread-tables-ratchet.sh"

    def test_one_job_of_pr_yml_calls_the_ratchet(self):
        """pr.yml's job `unread_tables` runs the ratchet on every pull request and merge-queue group
        of the internal repository (OSSV-299, R6), and nothing else under .github/ names
        the tool.  The script of that job's ratchet step (RATCHET) names it, and no other file under
        .github/ does, pr.yml included: a second caller, or a mention in a comment, which the
        publication scan's `hostname` needle counts as one more hit, fails here, and whoever adds one
        must say so here.
        """
        if not os.path.exists(WORKFLOW):
            self.skipTest("no .github/workflows/pr.yml in this checkout")
        name = os.path.basename(TOOL)
        hits = []
        for base, _dirs, files in os.walk(os.path.join(REPO, ".github")):
            for fn in files:
                path = os.path.join(base, fn)
                with open(path, encoding="utf-8", errors="replace") as fh:
                    if name in fh.read():
                        hits.append(os.path.relpath(path, REPO))
        self.assertEqual(hits, [self.RATCHET], "something else under .github/ names the tool")
        with open(WORKFLOW, encoding="utf-8") as fh:
            raw = yaml.safe_load(fh)["jobs"]["unread_tables"]["steps"]
        calls = [helpers.SCRIPT_CALL.fullmatch(s["run"]) for s in raw if s.get("id") == "ratchet"]
        self.assertEqual([m and m.group(1) for m in calls], [self.RATCHET], "the ratchet step does not call its script")
        steps = json.dumps(job()["steps"])
        self.assertGreaterEqual(steps.count(name), 1, "the job unread_tables does not run the tool")
        self.assertEqual(json.dumps(workflow()["jobs"]).count(name), steps.count(name),
                         "a step of pr.yml outside its job unread_tables runs a script that names the tool")


if __name__ == "__main__":
    unittest.main()
