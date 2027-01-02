"""oft ledger: the findings ledger over a change's history, in git repositories made for each test."""
import contextlib
import io
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from oft import ledger, port, yamlio
from oft.tests.helpers import FINDINGS, FIXTURE, NO_PR_YML, REPO, with_scripts
from oft.tests import findings_ledger_rows

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/__main__.py",
    "/tools/oft/approvals.py",
    "/tools/oft/change_ledger.py",
    "/tools/oft/check.py",
    "/tools/oft/check_run.py",
    "/tools/oft/classify.py",
    "/tools/oft/fetch.py",
    "/tools/oft/lps_impact.py",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/plan.py",
    "/tools/oft/prove.py",
    "/tools/oft/revisions.py",
    "/tools/oft/schemas/third-party-proofs.yaml",
    "fixtures/tree/projects/zlib/checksum_fuzzer/harness.yaml",
    "fixtures/tree/release.yaml",
)
TEST_FOLDERS = (
    "/.github/scripts/pr",
    "fixtures/findings",
)
TEST_NAMED = (
    "/.github",
    "/oft",
    "/projects",
    "/release.yaml",
    "/tools",
    ".",
)
CUT_SKIP_REASONS = ("no .github/workflows/pr.yml beside tools/oft",)

KEY = "zlib/checksum_fuzzer/stand-in-abort"
DIR = "findings/" + KEY
YAML = DIR + "/finding.yaml"
UNPATCHED = "findings/zlib/unpatched.yaml"
HARNESS = "projects/zlib/checksum_fuzzer/harness.yaml"
SECOND = "zlib/checksum_fuzzer/second"
# a record's files, in the order the ledger reports them
RECORD = ("0001-stand-in.patch", "control.bin", "finding.yaml", "input.bin")
# the same record and pins in the per-project layout, where ./oft port-layout moves them
NEW_DIR = "projects/zlib/checksum_fuzzer/findings/stand-in-abort"
NEW_YAML = NEW_DIR + "/finding.yaml"
NEW_UNPATCHED = "projects/zlib/unpatched.yaml"

GIT = ["git", "-c", "user.name=oft-tests", "-c", "user.email=oft-tests" + "@" + "example.invalid",
       "-c", "commit.gpgsign=false", "-c", "init.defaultBranch=main"]
GIT_ENV = dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")


class Repo:
    """A git repository in a temporary directory.  Its first commit, tagged base, holds the fixture's harness.yaml of
    zlib/checksum_fuzzer, which a record is judged with, and the fixture's findings/ (one patched record,
    findings/zlib/checksum_fuzzer/stand-in-abort, and the unpatched pins), or the same moved to the per-project layout
    (ported), or no findings."""

    def __init__(self, findings=True, ported=False):
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-ledger-")
        self.root = os.path.join(self._tmp.name, "repo")
        os.mkdir(self.root)
        self.git("init", "-q")
        os.makedirs(os.path.dirname(self.path(HARNESS)))
        shutil.copyfile(os.path.join(FIXTURE, HARNESS), self.path(HARNESS))
        if findings:
            self.add_findings()
            if ported:
                self.port()
        self.base = self.commit("base")
        self.git("tag", "base")

    def port(self):
        """Move the working tree to the per-project layout, as ./oft port-layout does."""
        out = io.StringIO()
        if port.port_worktree(self.root, out=out) != 0:
            raise AssertionError(out.getvalue())

    def close(self):
        self._tmp.cleanup()

    def git(self, *args, check=True):
        r = subprocess.run(GIT + ["-C", self.root] + list(args), env=GIT_ENV, capture_output=True, text=True)
        if check and r.returncode != 0:
            raise AssertionError("git %s: %s" % (" ".join(args), r.stderr))
        return r.stdout.strip()

    def path(self, *p):
        return os.path.join(self.root, *p)

    def write(self, rel, data):
        os.makedirs(os.path.dirname(self.path(rel)), exist_ok=True)
        with open(self.path(rel), "wb" if isinstance(data, bytes) else "w") as f:
            f.write(data)

    def read(self, rel):
        with open(self.path(rel), "rb") as f:
            return f.read()

    def edit(self, rel, change):
        y = yamlio.load_file(self.path(rel))
        change(y)
        self.write(rel, yamlio.dump(y))

    def remove(self, rel):
        p = self.path(rel)
        shutil.rmtree(p) if os.path.isdir(p) else os.remove(p)

    def add_findings(self):
        shutil.copytree(FINDINGS, self.path("findings"), dirs_exist_ok=True)

    def add_record(self, key):
        """A copy of the fixture's record at findings/<key>/."""
        shutil.copytree(os.path.join(FINDINGS, KEY), self.path("findings", key))

    def commit(self, msg):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", msg)
        return self.git("rev-parse", "HEAD")

    def ledger(self, tip="HEAD"):
        found = [str(f) for f in ledger.run(self.root, "base", tip)]
        for ref, rev in (("refs/ossv/base", "base"), ("refs/ossv/head", tip)):
            self.git("update-ref", ref, self.git("rev-parse", rev))
        stream = subprocess.run(GIT + ["-C", self.root, "fast-export", "--full-history", "--sparse",
            "--show-original-ids", "--signed-tags=strip", "--reencode=yes", "refs/ossv/base", "refs/ossv/head", "--",
            *ledger.FINDINGS_FILES, ":(top)release.yaml"], env=dict(GIT_ENV, **ledger.GIT_ENV),
            check=True, capture_output=True).stdout
        judged = findings_ledger_rows.check(b"# 1 commits\n" + stream)
        if found != judged:
            raise AssertionError("ledger over full history differs from its stream:\n%r\n%r" % (found, judged))
        return found


@contextlib.contextmanager
def repo(findings=True, ported=False):
    r = Repo(findings, ported)
    try:
        yield r
    finally:
        r.close()


def deleted(key, commit, names=RECORD):
    return ["paths findings/%s/%s: a finding is never deleted: findings/%s/%s, which %s had"
            % (key, n, key, n, commit[:10]) for n in names]


def changed(name, commit):
    rel = DIR + "/" + name
    return ["paths %s: a finding's %s is never changed: %s, since %s" % (rel, name, rel, commit[:10])]


def runs_changed(commit, builds=("asan", "asan-ubsan"), which=("input",)):
    return ["paths %s: a finding's recorded runs are never changed: %s %s.%s, since %s"
            % (YAML, YAML, w, b, commit[:10]) for w in which for b in builds]


def onto_control(commit):
    """What prune_onto_control changes of a record anchored at commit: its input.bin, and its input's runs of the
    builds where the control's differ (the fixture's input and control agree on plain)."""
    return changed("input.bin", commit) + runs_changed(commit)


def set_runner(r, digest):
    """Pin release.yaml's images.runner, the image CI re-runs findings in, to an image whose digest repeats digest,
    adding the fixture's release.yaml if the tree has none."""
    if not os.path.exists(r.path("release.yaml")):
        shutil.copyfile(os.path.join(FIXTURE, "release.yaml"), r.path("release.yaml"))
    r.edit("release.yaml", lambda y: y["images"].update(
        runner="ghcr.io/theorem-labs/oss-fuzz-theorems-runner@sha256:" + digest * 64))


def retag_base(r, msg):
    """Commit the tree as the new base: the history before it is what CI already judged."""
    r.base = r.commit(msg)
    r.git("tag", "-f", "base")


def drop_pins(r, builds=("asan", "asan-ubsan")):
    r.edit(UNPATCHED, lambda y: [y["harnesses"]["checksum_fuzzer"].pop(b) for b in builds])


def prune_keeping_input(r):
    """The gate's release of a hold: the finding pruned with its input.bin kept and its input's runs recorded as what
    the fixed binaries do with it (its control's runs), and its patch out of the series."""
    r.edit(YAML, lambda y: y.update(state="pruned", input={b: dict(run) for b, run in y["control"].items()}))
    r.write("findings/zlib/checksum_fuzzer/series", "")


def prune_onto_control(r):
    """The adversarial gate's rewrite: the control copied over the input, its runs recorded as the input's, the
    finding pruned and its patch out of the series.  The record is evidence: it loads and meets every rule."""
    shutil.copyfile(r.path(DIR, "control.bin"), r.path(DIR, "input.bin"))
    r.edit(YAML, lambda y: y.update(state="pruned", input={b: dict(run) for b, run in y["control"].items()}))
    r.write("findings/zlib/checksum_fuzzer/series", "")


def narrow(y):
    """asan_agrees alone, with the asan-ubsan runs dropped beside it: a record that is evidence."""
    y["statements"] = ["asan_agrees"]
    for runs in (y["input"], y["control"]):
        del runs["asan-ubsan"]


class Deletion(unittest.TestCase):
    def test_a_file_paths_py_does_not_list_may_go_and_a_record_may_not(self):
        """The rule is net and protects records: a format change may drop the run.sh and VERDICT.md beside a record,
        and a branch that then deletes the record's directory is refused."""
        with repo() as r:
            r.write(DIR + "/run.sh", "#!/bin/sh\n")
            r.write(DIR + "/VERDICT.md", "reproduces\n")
            r.commit("the record, with an old run.sh and verdict beside it")
            r.remove(DIR + "/run.sh")
            r.remove(DIR + "/VERDICT.md")
            r.commit("the new format drops them")
            self.assertEqual(r.ledger(), [])
            r.remove(DIR)
            r.commit("the record goes")
            self.assertEqual(r.ledger(), deleted(KEY, r.base))

    def test_through_a_merge_parent(self):
        """Each parent of a merge counts.  A side branch that adds a record and drops its run.sh merges clean; one
        that adds a record and deletes its directory before the merge is refused, though neither parent of the merge
        has the record; so is a merge that keeps only its first parent's tree, which drops what its second parent
        had while it changes nothing of its first parent's tree."""
        third = "zlib/checksum_fuzzer/third"
        with repo() as r:
            r.git("checkout", "-q", "-b", "side")
            r.add_record(SECOND)
            r.write("findings/%s/run.sh" % SECOND, "#!/bin/sh\n")
            r.commit("a second record, with its run.sh")
            r.remove("findings/%s/run.sh" % SECOND)
            r.commit("the run.sh goes")
            r.git("checkout", "-q", "main")
            r.commit("main moves on")
            r.git("merge", "-q", "--no-edit", "side")
            self.assertEqual(r.ledger(), [])
        with repo() as r:
            r.git("checkout", "-q", "-b", "side")
            r.add_record(third)
            added = r.commit("a third record")
            r.remove("findings/" + third)
            r.commit("and its directory goes")
            r.git("checkout", "-q", "main")
            r.commit("main moves on")
            r.git("merge", "-q", "--no-edit", "side")
            self.assertEqual(r.ledger(), deleted(third, added))
        with repo() as r:
            r.git("checkout", "-q", "-b", "side")
            r.add_record(third)
            added = r.commit("a third record")
            r.git("checkout", "-q", "main")
            r.commit("main moves on")
            r.git("merge", "-q", "--no-edit", "-s", "ours", "side")
            self.assertEqual(r.git("diff", "--name-only", "HEAD^1", "HEAD"), "")
            self.assertEqual(r.ledger(), deleted(third, added))

    def test_a_record_added_and_removed_on_the_branch(self):
        """The case two trees miss: the base and the tip have the same findings/."""
        with repo() as r:
            r.add_record(SECOND)
            added = r.commit("a second record")
            r.remove("findings/" + SECOND)
            r.commit("and it goes")
            self.assertEqual(r.git("diff", "--name-only", "base", "HEAD"), "")
            self.assertEqual(r.ledger(), deleted(SECOND, added))

    def test_restoring_a_deleted_record_clears_the_finding(self):
        with repo() as r:
            r.remove(DIR)
            gone = r.commit("the record goes")
            self.assertEqual(r.ledger(), deleted(KEY, r.base))
            r.git("checkout", "base", "--", DIR)
            r.commit("the record is back")
            self.assertEqual(r.ledger(), [])
            self.assertEqual(r.ledger(tip=gone), deleted(KEY, r.base))

    def test_pr_yml_ledger_step_reads_the_whole_history_of_a_push_with_no_base(self):
        """pr.yml's ledger step, as the lint_records job runs it in a clone one commit deep (the text of the script it
        calls,
        helpers.with_scripts): for a push with no base to compare with (routed false: before all zeros, or a base that
        cannot be fetched) its base is the pushed commit itself, so BASE..TIP would hold nothing; the step judges the
        tip's whole history instead, and a record that history deleted is a finding, while a clean history passes.  A
        routed run with the same BASE judges nothing, as the base step's fallback alone would."""
        path = os.path.join(REPO, ".github", "workflows", "pr.yml")
        if not os.path.exists(path):
            self.skipTest(NO_PR_YML)
        step = next(s for s in with_scripts(yamlio.load_file(path))["jobs"]["lint_records"]["steps"]
                    if s.get("name") == "the findings ledger over the change's history, by the base's rules")
        never_deleted = "a finding is never deleted"
        for deletes, routed, rc in ((True, "false", 1), (True, "true", 0), (False, "false", 0)):
            with self.subTest(deletes=deletes, routed=routed), repo() as r, tempfile.TemporaryDirectory() as d:
                if deletes:
                    r.remove(DIR)
                head = r.commit("the record goes" if deletes else "one more")
                remote = os.path.join(d, "remote.git")
                subprocess.run(GIT + ["clone", "-q", "--bare", r.root, remote], env=GIT_ENV, check=True)
                subprocess.run(GIT + ["clone", "-q", "--depth=1", "file://" + remote, os.path.join(d, "head")],
                               env=GIT_ENV, check=True)
                os.makedirs(os.path.join(d, "base"))
                os.symlink(os.path.dirname(os.path.dirname(os.path.abspath(ledger.__file__))),
                           os.path.join(d, "base", "tools"))
                os.mkdir(os.path.join(d, "bin"))
                with open(os.path.join(d, "bin", "python"), "w") as f:
                    f.write('#!/bin/sh\nexec "%s" "$@"\n' % sys.executable)
                os.chmod(os.path.join(d, "bin", "python"), 0o755)
                env = dict(GIT_ENV, PATH=os.path.join(d, "bin") + os.pathsep + os.environ["PATH"], BASE=head,
                           ROUTED=routed, PYTHONDONTWRITEBYTECODE="1")
                run = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", step["run"]],
                                     cwd=d, env=env, capture_output=True, text=True)
                said = run.stdout + run.stderr
                self.assertEqual(run.returncode, rc, said)
                self.assertEqual(never_deleted in said, rc == 1, said)
                self.assertEqual("reads the tip's whole history" in said, routed == "false", said)

    def test_a_record_s_patch_is_one_of_its_files(self):
        with repo() as r:
            r.remove(DIR + "/0001-stand-in.patch")
            r.commit("the patch goes")
            self.assertEqual(r.ledger(), deleted(KEY, r.base, names=RECORD[:1]))

    def test_unpatched_pins_are_never_deleted(self):
        with repo() as r:
            r.remove(UNPATCHED)
            r.commit("the pins go")
            self.assertEqual(r.ledger(), ["paths %s: a finding's unpatched pins are never deleted: %s, which %s had"
                                          % (UNPATCHED, UNPATCHED, r.base[:10])])

    def test_a_replace_ref_or_a_graft_hides_no_deletion(self):
        """A graft that makes the tip a child of base hides the commit that added the record, so a walk that honoured
        it would see neither the record nor its deletion."""
        for how in ("replace", "grafts"):
            with self.subTest(how=how), repo() as r:
                r.add_record(SECOND)
                added = r.commit("a second record")
                r.remove("findings/" + SECOND)
                tip = r.commit("and it goes")
                if how == "replace":
                    r.git("replace", "--graft", tip, r.base)
                else:
                    r.write(".git/info/grafts", "%s %s\n" % (tip, r.base))
                self.assertEqual(r.git("-c", "advice.graftFileDeprecated=false", "rev-list", "--count", "base..HEAD"),
                                 "1", "the graft is in force for git itself")
                self.assertEqual(r.ledger(), deleted(SECOND, added))


class Drafts(unittest.TestCase):
    """Before its anchor, its first version whose input.bin and control.bin are regular files that begin with a
    complete driver header, each of whose statements is an agreement or halts statement by its name, and whose input
    and control each hold a run of every build those name in the shape `oft check --record` prints, a record is a
    draft that CI never re-ran: it may change in any way, and be renamed or deleted.  Nothing outside the record
    decides it, so no other file and no change to the tools makes a draft."""

    def test_a_draft_may_be_deleted(self):
        with repo(findings=False) as r:
            r.add_findings()
            r.edit(YAML, lambda y: (y.pop("input"), y.pop("control")))
            r.commit("a draft, with no runs")
            r.remove(DIR)
            r.commit("dropped")
            self.assertEqual(r.ledger(), [])

    def test_a_broken_harness_yaml_or_missing_unpatched_yaml_makes_no_draft(self):
        """The adversarial gate's cases: commit A has the finding with its runs while a file outside the record is
        broken; commit B mends that file and pruned the finding onto its control.  A is the anchor all the same."""
        def unknown_key(r):
            with open(r.path(HARNESS), "a") as f:
                f.write("colour: blue\n")

        def lacks_statement(r):
            r.edit(HARNESS, lambda y: y["statements"].pop("asan_ubsan_agrees"))
        for name, breaks in (("an unknown key in harness.yaml", unknown_key),
                             ("harness.yaml lacks a statement", lacks_statement),
                             ("no harness.yaml", lambda r: r.remove(HARNESS)),
                             ("no unpatched.yaml", lambda r: r.remove(UNPATCHED))):
            with self.subTest(name), repo(findings=False) as r:
                r.add_findings()
                breaks(r)
                anchor = r.commit("the finding, with its runs, beside a broken file")
                r.git("checkout", "base", "--", "projects")
                r.add_findings()
                prune_onto_control(r)
                r.commit("the file mended, and the finding pruned onto its control")
                self.assertEqual(r.ledger(), onto_control(anchor))

    def test_a_run_of_a_build_its_statements_do_not_name_beside_them_is_no_draft(self):
        """A run of ubsan beside the runs of the builds the statements name, which lint refuses in the tree: the
        version is evidence all the same, so no extra key turns evidence into a draft."""
        with repo(findings=False) as r:
            r.add_findings()
            r.edit(YAML, lambda y: (y["input"].update(ubsan=dict(y["input"]["plain"])),
                                    y["control"].update(ubsan=dict(y["control"]["plain"]))))
            anchor = r.commit("every run, and one of ubsan")
            prune_onto_control(r)
            r.commit("pruned onto its control")
            self.assertEqual(r.ledger(), onto_control(anchor))


class Evidence(unittest.TestCase):
    def test_what_a_finding_s_runs_are_of_never_changes_and_a_restore_clears_it(self):
        """A record added on the branch and its input or control rewritten in a later commit: the tip's tree is a
        new record that lint's base comparison accepts.  Restoring it clears the finding."""
        for name in ("input.bin", "control.bin"):
            with self.subTest(name=name), repo(findings=False) as r:
                r.add_findings()
                added = r.commit("a finding")
                rel = DIR + "/" + name
                first = r.read(rel)
                r.write(rel, b"\0\0\0\0\0\0another run\n")
                r.commit("its %s is rewritten" % name)
                self.assertEqual(r.ledger(), changed(name, added))
                r.write(rel, first)
                r.commit("and put back")
                self.assertEqual(r.ledger(), [])

    def test_a_state_never_returns_to_open_over_the_history(self):
        """A record added on the branch as patched and set back to open in a later commit: the base has no record, so
        lint's base comparison sees nothing.  For an enrolled project an open finding holds back only its statements,
        while the pinned build still carries the patch."""
        with repo(findings=False) as r:
            r.add_findings()
            added = r.commit("a patched finding")
            r.edit(YAML, lambda y: y.update(state="open"))
            r.commit("and open again")
            self.assertEqual(r.ledger(), ["paths %s: a finding's state never returns to open: %s was patched at %s"
                                          % (YAML, YAML, added[:10])])
            r.edit(YAML, lambda y: y.update(state="patched"))
            r.commit("patched once more")
            self.assertEqual(r.ledger(), [])

    def test_statements_never_shrink_and_their_order_does_not_count(self):
        with repo() as r:
            r.edit(YAML, lambda y: y.update(statements=list(reversed(y["statements"]))))
            r.commit("the same statements, in another order")
            self.assertEqual(r.ledger(), [])
            r.edit(YAML, narrow)
            r.commit("narrowed")
            self.assertEqual(r.ledger(), ["paths %s: a finding's statements only grow: %s no longer names "
                                          "asan_ubsan_agrees, which %s recorded" % (YAML, YAML, r.base[:10])]
                             + runs_changed(r.base, builds=("asan-ubsan",), which=("input", "control")))

    def test_the_unpatched_pins_of_a_harness_with_a_finding_never_change(self):
        with repo() as r:
            r.edit(UNPATCHED, lambda y: y["harnesses"]["checksum_fuzzer"]["asan"].update(sha256="8" * 64))
            r.commit("repinned")
            self.assertEqual(r.ledger(), ["paths %s: a finding's unpatched pins are never changed: %s "
                                          "harnesses.checksum_fuzzer.asan, since %s"
                                          % (UNPATCHED, UNPATCHED, r.base[:10])])

    def test_a_new_runner_may_record_the_runs_of_a_record_from_the_base_again(self):
        """The record is anchored in the base, so the checked merge that brought it there re-ran its runs against its
        pins.  A commit that pins another runner image may record a run again, and a prune whose runs are what the new
        runner gives is clean too (CI's re-run then checks that the input shows no statement false).  Back on the
        anchor's runner, the anchor's runs hold again."""
        with repo(findings=False) as r:
            r.add_findings()
            set_runner(r, "1")
            retag_base(r, "base: the record, run in runner 1")
            set_runner(r, "2")
            r.edit(YAML, lambda y: [run.update(stdout_sha256="0" * 64) for run in y["control"].values()])
            r.commit("runner 2, and the control's runs, which it prints otherwise, recorded again")
            self.assertEqual(r.ledger(), [])
            r.add_findings()
            prune_keeping_input(r)
            r.commit("pruned, its input's runs those of the control")
            self.assertEqual(r.ledger(), [])
            set_runner(r, "1")
            r.commit("back to runner 1")
            self.assertEqual(r.ledger(), runs_changed(r.base))

    def test_a_base_record_is_judged_against_the_base_s_runner_and_runs(self):
        """The final gate's P3: the record anchored under runner 1, then main moves to runner 2.  A proof-branch push
        on runner 2 that prunes it is refused, as lint refuses it: the base's runner is the tip's.  When main's move to
        runner 2 also recorded the runs again, the base's runs are the ones that hold, and a later change on runner 2
        must keep them."""
        for rerecorded in (False, True):
            with self.subTest(rerecorded=rerecorded), repo(findings=False) as r:
                r.add_findings()
                set_runner(r, "1")
                anchor = r.commit("the record, run in runner 1")
                set_runner(r, "2")
                if rerecorded:
                    r.edit(YAML, lambda y: [run.update(stdout_sha256="0" * 64) for run in y["control"].values()])
                retag_base(r, "main moves to runner 2" + (", the runs recorded again" if rerecorded else ""))
                rerun = yamlio.load_file(r.path(YAML))
                prune_keeping_input(r)
                r.commit("pruned on runner 2")
                # with the base's runs recorded again, the control's plain run copied into the input differs from the
                # base's input plain run too
                self.assertEqual(r.ledger(), runs_changed(anchor, builds=("plain", "asan", "asan-ubsan")
                                                          if rerecorded else ("asan", "asan-ubsan")))
                r.edit(YAML, lambda y: y.update(input=rerun["input"], control=rerun["control"]))
                r.commit("the base's runs back")
                self.assertEqual(r.ledger(), [])

    def test_a_criss_cross_history_is_judged_against_every_merge_base(self):
        """Two merge bases of BASE and TIP after a criss-cross merge, a on main's first-parent line and b merged by
        main's next commit, which keeps b's runs: the two commits where they entered main disagree in a control run,
        so TIP agrees with each of them or is refused, whichever runs it keeps.  With one merge base only, one of the
        two tips would pass."""
        with repo(findings=False) as r:
            r.add_findings()
            set_runner(r, "1")
            anchor = r.commit("the record, run in runner 1")
            r.git("checkout", "-q", "-b", "a")
            r.write("notes-a.txt", "a\n")
            a = r.commit("a")
            r.git("checkout", "-q", "-b", "b", anchor)
            r.edit(YAML, lambda y: y["control"]["plain"].update(stdout_sha256="0" * 64))
            b = r.commit("b: a control run recorded otherwise")
            ma = r.git("commit-tree", b + "^{tree}", "-p", a, "-p", b, "-m", "main merges b, keeping b's runs")
            r.git("tag", "-f", "base", ma)
            r.base = ma
            for kept in (a, b):
                with self.subTest(kept="a's runs" if kept == a else "b's runs"):
                    tip = r.git("commit-tree", kept + "^{tree}", "-p", b, "-p", a, "-m", "b merges a")
                    self.assertEqual(sorted(r.git("merge-base", "--all", ma, tip).split()), sorted((a, b)))
                    self.assertEqual(r.ledger(tip=tip), runs_changed(anchor, builds=("plain",), which=("control",)))

    def test_a_history_that_only_adds_records_is_clean(self):
        with repo(findings=False) as r:
            r.add_findings()
            r.commit("a finding")
            r.add_record(SECOND)
            r.commit("another")
            self.assertEqual(r.ledger(), [])


class Anchors(unittest.TestCase):
    """The anchors of a record are found by ancestry: two branches that each record the slug have two, and two that
    differ are refused whichever way the branches merge."""

    def assert_two_anchors(self, found, a, b, what):
        self.assertEqual(len(found), 1, found)
        prefix = "paths %s: a finding is first recorded once: %s was first recorded by " % (DIR, DIR)
        self.assertTrue(found[0].startswith(prefix), found[0])
        self.assertIn(found[0][len(prefix):], ["%s and by %s, which differ in its %s" % (x[:10], y[:10], what)
                                               for x, y in ((a, b), (b, a))])

    def test_the_gate_s_porcelain_merge_in_all_four_parent_orders(self):
        """A branch from main records the slug with the control copied over the input and the finding pruned, and
        merges the proof branch: by `git merge -s ours` either way round, and by a merge whose tree is its second
        parent's either way round."""
        with repo(findings=False) as r:
            r.git("checkout", "-q", "-b", "proofs/zlib")
            r.add_findings()
            proof = r.commit("the finding")
            r.git("checkout", "-q", "-b", "side", "base")
            r.add_findings()
            prune_onto_control(r)
            side = r.commit("the same slug, pruned onto its control")
            for first, second in ((side, proof), (proof, side)):
                with self.subTest(first=first == proof and "proof" or "side", tree="first parent's"):
                    r.git("checkout", "-q", "--detach", first)
                    r.git("merge", "-q", "--no-edit", "-s", "ours", second)
                    self.assert_two_anchors(r.ledger(), proof, side, "input.bin and recorded runs")
                with self.subTest(first=first == proof and "proof" or "side", tree="second parent's"):
                    merge = r.git("commit-tree", second + "^{tree}", "-p", first, "-p", second, "-m", "merge")
                    self.assert_two_anchors(r.ledger(tip=merge), proof, side, "input.bin and recorded runs")

    def test_an_add_add_conflict_resolved_either_way(self):
        """A lane from main records the slug with a re-minimized input and merges the proof branch; git reports an
        add/add conflict on input.bin."""
        for side in ("--ours", "--theirs"):
            with self.subTest(side=side), repo(findings=False) as r:
                r.git("checkout", "-q", "-b", "proofs/zlib")
                r.add_findings()
                proof = r.commit("the finding")
                r.git("checkout", "-q", "-b", "lane", "base")
                r.add_findings()
                r.write(DIR + "/input.bin", b"\0\0\0\0\0\0\nasan: abort\nasan-ubsan: abort\nminimized\n")
                lane = r.commit("the same slug, re-minimized")
                r.git("merge", "-q", "--no-edit", "proofs/zlib", check=False)
                self.assertIn("input.bin", r.git("diff", "--name-only", "--diff-filter=U"))
                r.git("checkout", side, "--", DIR + "/input.bin")
                r.commit("merged")
                self.assert_two_anchors(r.ledger(), proof, lane, "input.bin")

    def test_a_merge_with_s_ours_that_keeps_the_original_is_clean(self):
        """A branch from the proof branch rewrites the input; one anchor, so a merge that keeps the original is clean
        and one that keeps the rewrite is refused."""
        with repo() as r:
            r.git("checkout", "-q", "-b", "side")
            prune_onto_control(r)
            r.commit("rewritten")
            r.git("checkout", "-q", "main")
            r.commit("main moves on")
            r.git("merge", "-q", "--no-edit", "-s", "ours", "side")
            self.assertEqual(r.ledger(), [])
            r.git("checkout", "-q", "side")
            r.git("merge", "-q", "--no-edit", "-s", "ours", "main")
            self.assertEqual(r.ledger(), onto_control(r.base))

    def test_two_anchors_that_differ_in_runs_are_refused(self):
        """Two branches from main each record the slug, one with the input's asan runs those of the control: either
        tree kept is refused, whether or not either anchor pinned the builds."""
        for pinned in (False, True):
            with self.subTest(pinned=pinned), repo(findings=False) as r:
                r.git("checkout", "-q", "-b", "proofs/zlib")
                r.add_findings()
                drop_pins(r)
                proof = r.commit("the finding")
                r.git("checkout", "-q", "-b", "side", "base")
                r.add_findings()
                if not pinned:
                    drop_pins(r)
                r.edit(YAML, lambda y: y["input"].update(asan=y["control"]["asan"], **{
                    "asan-ubsan": y["control"]["asan-ubsan"]}))
                side = r.commit("the same slug, other runs of its asan builds")
                merge = r.git("commit-tree", side + "^{tree}", "-p", proof, "-p", side, "-m", "merge")
                self.assert_two_anchors(r.ledger(tip=merge), proof, side, "recorded runs")


class Layouts(unittest.TestCase):
    """A record is the same record in the old layout, findings/<project>/<harness>/<slug>/, and in the per-project
    one, projects/<project>/<harness>/findings/<slug>/, and a project's unpatched pins are the same pins at
    findings/<project>/unpatched.yaml and projects/<project>/unpatched.yaml: the move ./oft port-layout makes deletes
    and renames nothing."""

    def test_a_record_moved_by_port_layout_is_the_same_record(self):
        """The record and its pins anchored in the old layout, in the base or on the branch, then a commit that is
        port-layout's move: no finding.  The move anchors nothing again: the record's input.bin and its pins changed
        in the very commit that moves them are refused, and so is their deletion after the move, by the paths the
        history had them at."""
        for anchored in ("in the base", "on the branch"):
            with self.subTest(anchored=anchored), repo(findings=anchored == "in the base") as r:
                if anchored == "on the branch":
                    r.add_findings()
                    r.commit("the finding, with its runs")
                r.port()
                r.commit("./oft port-layout")
                self.assertEqual(r.git("ls-tree", "--name-only", "HEAD"), "projects", "the move is made")
                self.assertEqual(r.ledger(), [])
        with repo() as r:
            r.port()
            shutil.copyfile(r.path(NEW_DIR, "control.bin"), r.path(NEW_DIR, "input.bin"))
            r.edit(NEW_UNPATCHED, lambda y: y["harnesses"]["checksum_fuzzer"]["asan"].update(sha256="8" * 64))
            r.commit("ported, with its input rewritten and repinned")
            self.assertEqual(r.ledger(), [
                "paths %s/input.bin: a finding's input.bin is never changed: %s/input.bin, since %s"
                % (NEW_DIR, NEW_DIR, r.base[:10]),
                "paths %s: a finding's unpatched pins are never changed: %s harnesses.checksum_fuzzer.asan, since %s"
                % (NEW_UNPATCHED, NEW_UNPATCHED, r.base[:10])])
        with repo() as r:
            r.port()
            r.commit("./oft port-layout")
            r.remove(NEW_DIR)
            r.remove(NEW_UNPATCHED)
            r.commit("the record and its pins go")
            self.assertEqual(r.ledger(), deleted(KEY, r.base) + [
                "paths %s: a finding's unpatched pins are never deleted: %s, which %s had"
                % (UNPATCHED, UNPATCHED, r.base[:10])])

    def test_a_record_in_both_layouts_is_refused(self):
        """A commit of BASE..TIP that holds a record, or a project's unpatched.yaml, in both layouts is refused, and
        stays refused when a later commit drops one of the two: which of them is the record is not known.  Such a
        commit in the base is the base's, not the change's."""
        for what, old, new in (("the record", DIR, NEW_DIR), ("the pins", UNPATCHED, NEW_UNPATCHED)):
            with self.subTest(what=what), repo() as r:
                (shutil.copytree if what == "the record" else shutil.copyfile)(r.path(old), r.path(new))
                both = r.commit(what + ", copied into the per-project layout")
                refused = ["paths %s: in both layouts at %s" % (new, both[:10])]
                self.assertEqual(r.ledger(), refused)
                r.remove(old)
                r.commit("the old copy goes")
                self.assertEqual(r.ledger(), refused)
                r.git("tag", "-f", "base", both)
                self.assertEqual(r.ledger(), [])

    def test_a_per_project_history_is_held_to_the_same_rules(self):
        """A history in the per-project layout alone, from a base that holds the record and its pins there: each rule
        holds them by their per-project paths, and the runs of a record from the base are read from the base there."""
        with repo(ported=True) as r:
            r.remove(NEW_DIR)
            r.remove(NEW_UNPATCHED)
            r.commit("the record and its pins go")
            self.assertEqual(r.ledger(), ["paths %s/%s: a finding is never deleted: %s/%s, which %s had"
                                          % (NEW_DIR, n, NEW_DIR, n, r.base[:10]) for n in RECORD] + [
                "paths %s: a finding's unpatched pins are never deleted: %s, which %s had"
                % (NEW_UNPATCHED, NEW_UNPATCHED, r.base[:10])])
            r.git("checkout", "base", "--", "projects")
            r.commit("and back")
            self.assertEqual(r.ledger(), [])
        with repo(ported=True) as r:
            shutil.copyfile(r.path(NEW_DIR, "control.bin"), r.path(NEW_DIR, "input.bin"))
            r.edit(NEW_YAML, lambda y: y.update(state="open", input={b: dict(run) for b, run in y["control"].items()}))
            r.edit(NEW_UNPATCHED, lambda y: y["harnesses"]["checksum_fuzzer"]["asan"].update(sha256="8" * 64))
            r.commit("its input and its input's runs those of the control, open again, and repinned")
            self.assertEqual(r.ledger(), [
                "paths %s: a finding's state never returns to open: %s was patched at %s"
                % (NEW_YAML, NEW_YAML, r.base[:10]),
                "paths %s/input.bin: a finding's input.bin is never changed: %s/input.bin, since %s"
                % (NEW_DIR, NEW_DIR, r.base[:10])] + [
                "paths %s: a finding's recorded runs are never changed: %s input.%s, since %s"
                % (NEW_YAML, NEW_YAML, b, r.base[:10]) for b in ("asan", "asan-ubsan")] + [
                "paths %s: a finding's unpatched pins are never changed: %s harnesses.checksum_fuzzer.asan, since %s"
                % (NEW_UNPATCHED, NEW_UNPATCHED, r.base[:10])])
        with repo(findings=False) as r:
            r.add_findings()
            r.port()
            set_runner(r, "1")
            retag_base(r, "base: the record, in the per-project layout, run in runner 1")
            set_runner(r, "2")
            r.edit(NEW_YAML, lambda y: [run.update(stdout_sha256="0" * 64) for run in y["control"].values()])
            r.commit("runner 2, and the control's runs, which it prints otherwise, recorded again")
            self.assertEqual(r.ledger(), [])


class Errors(unittest.TestCase):
    def test_a_shallow_clone_or_an_unknown_commit_is_an_error(self):
        with repo() as r:
            r.commit("one more")
            shallow = os.path.join(r._tmp.name, "shallow")
            subprocess.run(GIT + ["clone", "-q", "--depth=1", "file://" + r.root, shallow], env=GIT_ENV, check=True)
            with self.assertRaisesRegex(ledger.LedgerError, "a shallow clone"):
                ledger.run(shallow, "HEAD")
            with self.assertRaisesRegex(ledger.LedgerError, "not a commit: nosuch"):
                ledger.run(r.root, "nosuch")

    def test_the_command(self):
        tools = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

        def oft(r, *args):
            return subprocess.run([sys.executable, "-B", "-m", "oft", "--root", r.root, "ledger"] + list(args),
                                  cwd=tools, env=dict(GIT_ENV, PYTHONPATH=tools), capture_output=True, text=True)
        with repo() as r:
            ok = oft(r, "--base", "base")
            self.assertEqual((ok.returncode, ok.stdout), (0, "oft ledger: 0 finding(s)\n"))
            r.remove(DIR)
            r.commit("the record goes")
            bad = oft(r, "--base", "base")
            self.assertEqual((bad.returncode, bad.stdout), (1, "\n".join(deleted(KEY, r.base))
                                                            + "\noft ledger: 4 finding(s)\n"))
            self.assertEqual(oft(r, "--base", "base", "--tip", "base").returncode, 0)
            err = oft(r, "--base", "nosuch")
            self.assertEqual((err.returncode, err.stdout), (1, "FAIL not a commit: nosuch\n"))


class Fetches(unittest.TestCase):
    """A clone fetched without blobs, as pr.yml's lint_records holds the history: the ledger fetches the findings
    files the walk lists in one request from origin, not one a blob as git's fetch on demand would (OSSV-1380's rule of
    one request, not one a object); a fetch that fails is an error, and no read fetches a blob after it."""

    def clone(self, r):
        """A blobless clone of r over file:// (uploadpack.allowFilter, as GitHub serves this repository), each of whose
        requests to origin goes through a wrapper of git upload-pack that adds a line to the count file: (the clone,
        the count file), the clone's own request not counted."""
        r.git("config", "uploadpack.allowFilter", "true")
        count, wrapper = os.path.join(r._tmp.name, "requests"), os.path.join(r._tmp.name, "upload-pack")
        with open(wrapper, "w") as f:
            f.write('#!/bin/sh\necho request >> "%s"\nexec git upload-pack "$@"\n' % count)
        os.chmod(wrapper, 0o755)
        clone = os.path.join(r._tmp.name, "clone")
        subprocess.run(GIT + ["clone", "-q", "--filter=blob:none", "--no-checkout", "--upload-pack", wrapper,
                              "file://" + r.root, clone], env=GIT_ENV, check=True)
        subprocess.run(GIT + ["-C", clone, "config", "remote.origin.uploadpack", wrapper], env=GIT_ENV, check=True)
        os.remove(count)
        return clone, count

    @staticmethod
    def requests(count):
        if not os.path.exists(count):
            return 0
        with open(count) as f:
            return len(f.read().splitlines())

    def history(self, r):
        """Two more versions of the record's finding.yaml after base, so the walk reads blobs of three commits."""
        r.edit(YAML, lambda y: y.update(summary="a second summary"))
        r.commit("a second summary")
        r.edit(YAML, lambda y: y.update(summary="a third summary"))
        r.commit("a third summary")

    def test_the_findings_files_come_in_one_request(self):
        """The clone answers as the full repository does, after one request.  With the prefetch a no-op (the control),
        git fetches each blob as the walk reads it, a request each: more than one."""
        with repo() as r:
            self.history(r)
            want = r.ledger()
            clone, count = self.clone(r)
            self.assertEqual([str(f) for f in ledger.run(clone, "base")], want)
            self.assertEqual(self.requests(count), 1)
        with repo() as r:
            self.history(r)
            clone, count = self.clone(r)
            with mock.patch.object(ledger._Git, "prefetch", lambda self, oids: None):
                ledger.run(clone, "base")
            self.assertGreater(self.requests(count), 1)

    def test_a_fetch_that_fails_is_an_error_and_no_blob_is_fetched_after_it(self):
        """The one request is made, and fails; a read that fell back to git's fetch on demand would make more."""
        with repo() as r:
            self.history(r)
            clone, count = self.clone(r)
            subprocess.run(GIT + ["-C", clone, "config", "remote.origin.url", "file://" + r.root + "-gone"],
                           env=GIT_ENV, check=True)
            with self.assertRaisesRegex(ledger.LedgerError, r"the fetch of \d+ blob\(s\) of the findings from origin "
                                                            r"failed"):
                ledger.run(clone, "base")
            self.assertEqual(self.requests(count), 1)


if __name__ == "__main__":
    unittest.main()
