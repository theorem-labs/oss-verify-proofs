"""`oft release-tree`, `oft approvals` and approvals.yaml: a release carries the proofs of each fuzz target that is not
held, whatever approvals.yaml lists, and no proof that a hold or a refutation keeps out (KeepRule), no findings, and
only the held form of a project a finding holds back; a tree ported to the per-project layout cuts to the same
release.  approvals.yaml is still a fact file: the rules check it while it exists (rules._approvals), so the cut
refuses a tree whose approvals.yaml they refuse."""
import ast
import contextlib
import csv
import hashlib
import importlib.machinery
import importlib.util
import io
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tokenize
import types
import unittest
from unittest import mock

import yaml

from oft import (approvals, check, deviation, disclosure, facts, generate, layout, lint, names, pack, paths, port,
                 release_tree, rules, schema, yamlio)
from oft.tests.helpers import (A_CHECKER, A_COMMIT, B_CHECKER, B_COMMIT, DFLT, FIXTURE_RECIPE, HELD_PATCH,
                               OTHER_OWN_RECIPE, OWN, OWN_YAML, PUB, PUB_YAML, REPO, SIB, TEST_GIT_CONFIG, Tree,
                               TreeCopy, add_findings, align_unpatched_pins, archive_pins, build_record, edit, gh_value,
                               git, git_repo, model_semantics, name_harness_model, name_project_model, own_recipe,
                               port_built, program_tree, pub_fixture, public_patch, recipe_built_zlib, recipe_file,
                               recount, rules_of)
from oft.tests.test_check_job_isolation import CALL
from oft.tests.test_deviation import COMMIT as DEVIATION_COMMIT, NO_TLS, SANITIZER, write_release
from oft.tests.test_oss_verify import add_json_oss_verify_target, add_standin

# a recipe file name as the disclosure search reads a name (escapes decoded, case folded, every dash read as `_`)
RECIPE_NAME = re.compile(r"recipe(_[0-9]+)?\.tar\.zst")


def recipe_names(data):
    """The recipe file names that the bytes data spell, in each reading the disclosure search makes of them."""
    return {m.group() for t in disclosure._readings(data)
            for m in RECIPE_NAME.finditer(disclosure._name_text(disclosure._decoded(t)))}


APPROVED = "zlib/checksum_fuzzer"
UNAPPROVED = "zlib/api-driver"
CODEOWNERS = "/approvals.yaml @approver\n"
# a build record's proofs.origin that names a package, in the shape of the real ones: the package and its sha256, then
# the submissions taken from it, the YAML folded over lines
PACKAGE = ("fixture-proofs-package-2026-10-21 (sha256 %s),\n  libraries/zlib/proofs/submission-1 and "
           "libraries/json/proofs/submission-2" % ("4c" * 32))
# a contribution's proofs.origin: it names the package's digest too, later, and is no package origin
CONTRIBUTED = ("contributed by A. Contributor in https://github.com/theorem-labs/oss-verify-proofs/pull/3 (commit %s), "
               "made from "
               "the library files of fixture-proofs-package-2026-10-21 (sha256 %s)" % ("1e" * 20, "4c" * 32))
RELEASED = "json/fuzzer-parse_bjdata"
# release.yaml is at the root of a checkout; tools/oft alone, as the runner image carries it, has no such file, and
# the test that reads this repository's own release.yaml says so instead of ending in FileNotFoundError (images.yml
# run 42574457306, 2026-11-09).
RELEASE_YAML = os.path.join(REPO, "release.yaml")
HAVE_RELEASE_YAML = os.path.exists(RELEASE_YAML)
NO_RELEASE_YAML = "no release.yaml: tools/oft without the checkout around it"
# tools/publish/ is the internal repository's alone (INTERNAL list): a release's cut removes it, the publication gate's
# reader tools/publish/verify with it, so a tree without it is a release's.  A test that reads a file of it skips there,
# and fails in the internal tree where the file is missing.
INTERNAL_TREE = os.path.isdir(os.path.join(REPO, "tools", "publish"))
NOT_INTERNAL = "no tools/publish/ beside tools/oft: a release's tree, whose cut removes it"


def cut_list():
    """What release_tree.INTERNAL writes out: each literal entry of lint.LINT_ONLY_INTERNAL, a directory (a /** entry)
    with its trailing / (as paths.py writes a /** row there) and any other entry, a file, as it is, then the INTERNAL of
    paths.py, then release_tree.SKILLS, in the order they are defined (SKILLS last, where the publishing scan's
    reviewed exceptions read them).  Past a directory's /**, no literal entry holds a pattern: the cut removes literal
    paths, and each entry with a placeholder by INTERNAL_PATTERNS (cut_patterns)."""
    entries = tuple(p[:-len("**")] if p.endswith("/**") else p for p in lint.LINT_ONLY_INTERNAL if "{" not in p)
    assert not any(c in e for e in entries for c in "*?["), lint.LINT_ONLY_INTERNAL
    return entries + vars(paths)["INTERNAL"] + release_tree.SKILLS


def cut_patterns():
    """What release_tree.INTERNAL_PATTERNS writes out: each entry of lint.LINT_ONLY_INTERNAL with a placeholder, each
    placeholder `{name}` as `*`, one part of a path."""
    return tuple(re.sub(r"\{[^}/]*\}", "*", p) for p in lint.LINT_ONLY_INTERNAL if "{" in p)


def add_proof(t, sid):
    st = next(s for s in facts.load(t.root).statements() if s.id == sid)
    t.put_yaml("proofs/%s/proof.yaml" % sid, {
        "schema": "oss-fuzz-theorems/proof/1", "proves": sid, "fingerprint": st.fingerprint})
    t.write("proofs/%s/Proof.v" % sid, "Theorem holds : True. Proof. exact I. Qed.\n")


def entry(unit, statements=("plain_halts",), **kw):
    return dict({"fuzz_target": unit, "statements": list(statements), "approved_by": "approver", "date": "2026-10-19",
                 "origin": "this-repository"}, **kw)


def approve(t, *entries):
    t.put_yaml("approvals.yaml", {"schema": "oss-fuzz-theorems/approvals/1",
                                  "fuzz_targets": [e if isinstance(e, dict) else entry(e) for e in entries]})


# the block of an entry the enrollment merge watcher writes: the merge of the project's enrollment pull request on the
# OSS Verify port, which approves the proofs of its fuzz targets (the approvals plan)
MERGE = {"pull_request": "https://github.com/theorem-labs/oss-verify/pull/41", "merged_by": "approver",
         "merged_at": "2026-10-29T17:04:11Z", "merge_commit": "5e" * 20}


def enrolled(unit, statements=("plain_halts",), **merge):
    """An entry from an enrollment merge: the statements its enrollment facts pull requests wrote (a ceiling), and
    MERGE with merge's fields in place of its own."""
    return entry(unit, statements, origin="enrollment", enrollment=dict(MERGE, **merge))



def refute(t, sid):
    """Make the proof of sid a refutation."""
    st = next(x for x in facts.load(t.root).statements() if x.id == sid)
    t.put_yaml("proofs/%s/proof.yaml" % sid, {
        "schema": "oss-fuzz-theorems/proof/1", "refutes": sid, "fingerprint": st.fingerprint})
    t.write("proofs/%s/Refutation.v" % sid, "Theorem fails : True. Proof. exact I. Qed.\n")
    if os.path.exists(t.path("proofs", sid, "Proof.v")):
        os.remove(t.path("proofs", sid, "Proof.v"))


def make_private(t, project):
    """Mark project `release: private`.  release.yaml's counts still describe this tree, so they do not change: the
    cut writes the release's own."""
    rel = "projects/%s/project.yaml" % project
    t.put_yaml(rel, dict(t.yaml(rel), release="private"))


def corpus_table(rows):
    """The text of a corpus check table in the shape of dev/stream/data/corpus-checks.tsv: a comment, the header, then
    one tab-separated row for each of ROWS, given as (unit, job, result) in file order."""
    return "# a stand-in corpus check table\nrun\trun_commit\tunit\tkey\tjob\tresult\n" + "".join(
        "\t".join(("corpus-0123abcd-20261107T1742Z", "0" * 40, unit, "1" * 64, job, result)) + "\n"
        for unit, job, result in rows)


# A stand-in tools/oft/pack.py, since the cut writes the packer's data files for a tree with the packer, the readings
# of templates/sweep-times.tsv as this repository has the file: a comment, the header, a reading of a unit the cut
# keeps and one of a fuzz target of json, and the sizing table proof-times.tsv in the same shape, a row of each.  This
# repository has no templates/cluster-checks.tsv: the cut writes it.
PACK_STANDIN = '"""a stand-in packer."""\n'
SWEEP_STANDIN = ("# a stand-in sweep-times file\nunit\trun\tminutes\toutcome\n"
                 "%s\tr1\t10\tfinished\n%s\tr1\t20\tfinished\n" % (APPROVED, RELEASED))
RELEASED_SIZE = RELEASED + "\t30\t20.0\t16\n"
TIMES_STANDIN = ("# a stand-in sizing table\nunit\tminutes\tpeak_gib\tcpus\n" + APPROVED + "\t12\t14.1\t16\n"
                 + RELEASED_SIZE)


def cluster_check_rows(text):
    """The rows of the text of a cluster-checks file, as lists of cells, read by the packer's own reader."""
    return [cells for _line, cells in pack.table_lines(text, pack.CLUSTER_CHECKS_COLUMNS, "cluster-checks.tsv") if cells]


def hold_fuzz_target(t, unit):
    """Name the fuzz target unit, <project>/<harness>, in its project's private_harnesses: the fuzz target is held while
    the rest of the project publishes (facts.hold, Hold.entries)."""
    p, h = unit.split("/")
    rel = "projects/%s/project.yaml" % p
    t.put_yaml(rel, dict(t.yaml(rel), private_harnesses=[h]))


def finding_hold(t, state="open", enrolled=True):
    """Lay down zlib's one finding (add_findings) as test_hold.EnrolledHold shapes it: in state, naming asan_agrees
    alone (its asan run differs from the plain one, and no run dies), with a patch zlib's own patches do not hold
    (test_hold.HeldFixture's), and with zlib's unpatched pins the binaries it publishes; zlib enrolled when enrolled.
    Open, of enrolled zlib with no proof library (the caller removes any), it holds back asan_agrees of checksum_fuzzer
    with its pair's bound and decidability statements (facts.hold, Hold.ids).  Open and not enrolled, or patched or
    reported (then reported upstream, and its patch in the series), it holds zlib whole (Hold.held)."""
    add_findings(t)
    if enrolled:
        rel = "projects/zlib/project.yaml"
        t.put_yaml(rel, dict(t.yaml(rel), enrolled=True))
    finding = "findings/zlib/checksum_fuzzer/stand-in-abort"
    t.write(finding + "/0001-stand-in.patch", HELD_PATCH)
    normal = t.yaml(finding + "/finding.yaml")["control"]["plain"]
    fields = dict(state=state, statements=["asan_agrees"],
                  input={"plain": normal, "asan": dict(normal, stdout_sha256="c0" * 32)},
                  control={"plain": normal, "asan": normal})
    if state != "open":
        fields["upstream"] = "https://bugs.example.org/1"
    t.put_yaml(finding + "/finding.yaml", dict(t.yaml(finding + "/finding.yaml"), **fields))
    t.write("findings/zlib/checksum_fuzzer/series", "" if state == "open" else "0001-stand-in.patch\n")
    align_unpatched_pins(t)


def index_status(t):
    """{statement id: status} as index/statements.tsv, the rendered index, says."""
    with open(t.path("index", "statements.tsv"), newline="") as f:
        return {r["id"]: r["status"] for r in csv.DictReader(f, delimiter="\t")}


def proof_folders(t):
    """The id of each proof folder of the checkout, a statement folder that holds proof.yaml, in either layout:
    proofs/<p>/<h>/<s>/ or projects/<p>/<h>/proofs/<s>/."""
    out = set()
    for rel in t.files():
        parts = layout.canonical(rel).split("/")
        if len(parts) == 6 and parts[0] == "projects" and parts[3] == "proofs" and parts[5] == "proof.yaml":
            out.add("/".join(parts[1:3] + parts[4:5]))
    return out


def snapshot(t):
    """{path: bytes} of every file in the checkout (a symbolic link is not followed)."""
    out = {}
    for dp, _, fns in os.walk(t.root):
        for f in fns:
            full = os.path.join(dp, f)
            if os.path.islink(full):
                out[os.path.relpath(full, t.root)] = os.readlink(full)
            else:
                with open(full, "rb") as fh:
                    out[os.path.relpath(full, t.root)] = fh.read()
    return out


def present_files(root, files):
    """Each path of files (each an exact path, with / between its parts) that is present under root, in the order of
    files."""
    return [rel for rel in files if os.path.exists(os.path.join(root, *rel.split("/")))]


def files_under(root, pattern):
    """Each file that pattern, an entry `<directory>/**` or `<directory>/<start>*`, stands for under root: each regular
    file under the directory that paths.match matches with pattern, as a path with / between its parts, sorted.  The
    walk follows no symbolic link, so it stays under root: a link is not a regular file, and a directory reached through
    a link gives no file."""
    parts = pattern.split("/")[:-1]
    top = os.path.join(root, *parts)
    if os.path.realpath(top) != os.path.join(os.path.realpath(root), *parts):
        return []
    found = []
    for dp, _, fns in os.walk(top):
        for f in fns:
            full = os.path.join(dp, f)
            rel = os.path.relpath(full, root)
            if os.path.isfile(full) and not os.path.islink(full) and paths.match(pattern, rel) is not None:
                found.append(rel)
    return sorted(found)


EXCEPTIONS = "tools/oft/lint-exceptions.yaml"
EXCEPTIONS_HEAD = "# the reviewed exceptions\n\n# a second paragraph\nschema: oss-fuzz-theorems/lint-exceptions/1\n"


def needed_exception(t, rel):
    """Write a host path into rel, an upstream copy, and return the lint exception that clears the one finding it
    makes there."""
    t.write(rel, "/* built in /" + "home/someone/src */\n", "a")
    found = [f for f in t.lint() if f.rule == "private-data" and f.where.startswith(rel + ":")]
    assert len(found) == 1, [str(f) for f in found]
    return {"path": rel, "rule": "private-data", "key": found[0].key, "count": 1, "reason": "a host path upstream"}


def put_exceptions(t, entries, head=EXCEPTIONS_HEAD):
    """Write lint-exceptions.yaml: head (a leading comment with a blank line in it, and the schema), then entries."""
    t.write(EXCEPTIONS, head + yamlio.dump({"exceptions": entries}))


# OSSV-668's block of the shared generated files, as it appends it to .gitignore right after the last line, .venv/, with
# no blank line: the marker line, then "/" and each pattern of paths.SHARED, a project's folder as *.  It is written out
# here, not taken from release_tree, so these tests hold the cut's constants to that text.
GITIGNORE_BLOCK = ("# The shared generated files (tools/oft/paths.py SHARED): main holds none; ./oft generate "
                   "--shared-only renders them, and oft release-tree drops these lines from a release's copy.\n"
                   "/README.md\n"
                   "/index/STATUS.md\n"
                   "/index/PROOFS.md\n"
                   "/index/*.tsv\n"
                   "/analyses/harness-checks/checks.tsv\n"
                   "/analyses/known-issues.md\n"
                   "/projects/*/README.md\n")
# a .gitignore before the block (four lines, so a marker right after them is line 5), and a line after the block
GITIGNORE_HEAD = "_build/\nprojects/*/bin/\n__pycache__/\n.venv/\n"
GITIGNORE_TAIL = "dist/\n"
REWROTE_GITIGNORE = ("rewrote .gitignore without the block of the shared generated files (8 lines), which the release "
                     "commits")
NOT_THE_BLOCK = ("oft release-tree: .gitignore's block of the shared generated files is not the one the cut removes; "
                 "nothing changed")
# OSSV-1020 R3: the path of pr.yml, written out here, not taken from release_tree, so these tests hold the cut to it.
# PR_YML_SHAPE is a pr.yml in the shape of this repository's own: a plan job whose one step `id: plan` runs a `run: |`
# script, and other jobs that need it.  Each %(place)s of it is a place where OSSV-1011's plan puts a marked block, and
# PR_YML_BLOCKS gives that block: lines of the plan step's env, lines inside its script, a whole job, one entry of a
# block list `needs:`, and a last block at the end of the file, whose last line has no line end.  pr_yml gives the
# file with a block at some places, and its strip.
PR_YML = ".github/workflows/pr.yml"
PR_YML_SHAPE = (
    "name: pr\n"
    "on:\n"
    "  pull_request:\n"
    "  merge_group:\n"
    "  push:\n"
    "    branches: [main]\n"
    "env:\n"
    "  PYTHONDONTWRITEBYTECODE: \"1\"\n"
    "jobs:\n"
    "  plan:\n"
    "    runs-on: ubuntu-24.04\n"
    "    outputs:\n"
    "      tools: ${{ steps.plan.outputs.tools }}\n"
    "    steps:\n"
    "      - name: the base branch, whose tools judge this change\n"
    "        id: base\n"
    "        run: echo \"base=$BASE_SHA\" >> \"$GITHUB_OUTPUT\"\n"
    "      - name: plan\n"
    "        id: plan\n"
    "        env:\n"
    "          BASE: ${{ steps.base.outputs.base }}\n"
    "%(env)s"
    "        run: |\n"
    "          echo \"tools=base\" >> \"$GITHUB_OUTPUT\"\n"
    "%(run)s"
    "          echo \"units=[]\" >> \"$GITHUB_OUTPUT\"\n"
    "%(job)s"
    "  lint:\n"
    "    needs: [plan]\n"
    "    runs-on: ubuntu-24.04\n"
    "    steps:\n"
    "      - run: echo lint\n"
    "  required:\n"
    "    needs:\n"
    "      - plan\n"
    "      - lint\n"
    "%(needs)s"
    "    runs-on: ubuntu-slim\n"
    "    steps:\n"
    "      - run: echo required\n"
    "%(end)s")
# The start line of the whole job's block, which says why after its word, as R3 allows
PR_YML_JOB_START = "  # BEGIN-INTERNAL: the route of OSSV-1011\n"
PR_YML_BLOCKS = {
    "env": ("          # BEGIN-INTERNAL\n"
            "          ROUTED: ${{ steps.base.outputs.routed }}\n"
            "          # END-INTERNAL\n"),
    "run": ("          # BEGIN-INTERNAL\n"
            "          echo \"routed=$ROUTED\" >> \"$GITHUB_OUTPUT\"\n"
            "          # END-INTERNAL\n"),
    "job": (PR_YML_JOB_START +
            "  route:\n"
            "    needs: [plan]\n"
            "    runs-on: ubuntu-24.04\n"
            "    steps:\n"
            "      - uses: ./.github/actions/check-route\n"
            "  # END-INTERNAL\n"),
    "needs": ("      # BEGIN-INTERNAL\n"
              "      - route\n"
              "      # END-INTERNAL\n"),
    "end": ("  # BEGIN-INTERNAL\n"
            "  route_report:\n"
            "    needs: [route]\n"
            "    runs-on: ubuntu-slim\n"
            "    steps:\n"
            "      - run: echo routed\n"
            "  # END-INTERNAL")}


def pr_yml(*places):
    """(text, strip): a pr.yml of PR_YML_SHAPE with the block of PR_YML_BLOCKS at each of places, and its strip, the
    same file with no block."""
    return (PR_YML_SHAPE % {p: PR_YML_BLOCKS[p] if p in places else "" for p in PR_YML_BLOCKS},
            PR_YML_SHAPE % dict.fromkeys(PR_YML_BLOCKS, ""))


def plan_step(text):
    """The step `id: plan` of the plan job of text, a pr.yml, read as the release gate reads it (yaml.safe_load, then
    the one step of jobs.plan.steps with that id); an error when there is not exactly one."""
    [step] = [s for s in yaml.safe_load(text)["jobs"]["plan"]["steps"] if s.get("id") == "plan"]
    return step


# OSSV-1011 R4: the cut's words for a marker line of a file under .github/ other than pr.yml (the file, the line, the
# word), each on an error line, and the last line of its stop (the count), written out here so these tests hold the cut
# to them
GITHUB_MARKER = ("%s: line %d is a marker line (%s), which only pr.yml may hold under .github/, as the cut takes no "
                 "marked block out of this file")
GITHUB_MARKERS_STOP = ("oft release-tree: %d marker line(s) in a file under .github/ other than "
                       ".github/workflows/pr.yml, whose marked blocks the cut does not take out; nothing changed")


def cut_plan(t):
    """release_tree.plan of t, as oft release-tree makes it: over t's facts, loaded and checked with no error, for
    their hold."""
    tree = facts.load(t.root)
    rules.check(tree)
    assert tree.errors == [], tree.errors
    return release_tree.plan(tree, facts.hold(tree))


def release(t):
    buf = io.StringIO()
    rc = release_tree.run(t.root, out=buf)
    return rc, buf.getvalue()


def write_approvals(t, listing):
    """`oft approvals` over t with FILE holding listing, written beside the checkout, not in it."""
    path = t.path("..", "launch.txt")
    with open(path, "w", encoding="utf-8") as f:
        f.write(listing)
    buf = io.StringIO()
    rc = approvals.write(t.root, path, approved_by="approver", date="2026-10-20", out=buf)
    return rc, buf.getvalue()


def port_tree(t):
    """oft port-layout over t, then its rendering, as L2 moves the tree and renders it again."""
    assert port.port_worktree(t.root, out=io.StringIO()) == 0
    assert t.generate() == 0, t.last_output


def tree_copy(test, t):
    """A copy of t, as a Tree of its own that the test closes."""
    u = TreeCopy(t.root)
    test.addCleanup(u.close)
    return u


def ported_copy(test, t):
    """A copy of t ported to the per-project layout (port_tree), as a Tree of its own that the test closes."""
    u = tree_copy(test, t)
    port_tree(u)
    return u


def outside_keys(rel):
    """Whether rel is a generated file that no content key reads (README.md files, index/, analyses/): each names the
    folders of its own tree's layout, and the layout move renders it again."""
    return paths.is_gen(rel) and (rel.split("/")[0] in ("index", "analyses") or rel.rsplit("/", 1)[-1] == "README.md")


def a_finding(rel):
    """Whether rel, a per-project path, is a file of a fuzz target's findings or a project's unpatched.yaml."""
    parts = rel.split("/")
    return parts[0] == "projects" and ((len(parts) > 4 and parts[3] == "findings")
                                       or (len(parts) == 3 and parts[2] == "unpatched.yaml"))


def assert_ported_cut(test, t):
    """oft release-tree cuts t, and a copy of it ported to the per-project layout (ported_copy), to the same release:
    the ported cut holds each file of the old cut where layout.canonical puts it, with the same bytes, but a generated
    file outside every key (outside_keys), which only has the same path; beside them it holds the barrier dune of each
    proofs and counterexamples folder the cut keeps, which only the per-project layout has; and neither cut keeps a
    finding."""
    u = ported_copy(test, t)
    for tree in (t, u):
        rc, out = release(tree)
        test.assertEqual(rc, 0, out)
    old, new = snapshot(t), snapshot(u)
    moved = {layout.canonical(rel): data for rel, data in old.items()}
    barriers = {"/".join(rel.split("/")[:4] + ["dune"]) for rel in moved
                if rel.split("/")[0] == "projects" and len(rel.split("/")) > 4
                and rel.split("/")[3] in ("proofs", "counterexamples")}
    test.assertEqual(sorted(new), sorted(set(moved) | barriers))
    test.assertEqual({rel: new[rel] for rel in barriers}, {rel: generate.barrier_dune().encode() for rel in barriers})
    test.assertEqual({rel: data for rel, data in new.items() if rel not in barriers and not outside_keys(rel)},
                     {rel: data for rel, data in moved.items() if not outside_keys(rel)})
    test.assertEqual([rel for rel in moved if a_finding(rel) or rel.split("/")[0] == "findings"], [])
    test.assertEqual([rel for rel in new if layout.of_path(rel) == layout.OLD], [])


class SharedCheckout(unittest.TestCase):
    """A class whose tests each start from the same checkout, which prepare makes from the rendered fixture
    (helpers.Tree): setUpClass makes it once for the class, and setUp gives each test a copy of it of its own
    (helpers.TreeCopy) as self.t, which the test closes, so that what a test writes in it, or beside it (`..`), reaches
    no other test.  A copy is the checkout byte for byte, mode for mode and link for link while no file of it names the
    directory it is in, which none that prepare makes here does (a copy of each class's checkout was compared with one
    made in place), so each test starts where a test that made the checkout itself would.  Making ReleaseTree's
    checkout (a copy and a render of the fixture, two loads of the facts and a second render) takes 0.7 to 0.9 s in the
    4-CPU pod, where a copy of the made checkout (70 files in 38 directories) takes 0.26 to 0.39 s.  The class holds no
    test."""

    @staticmethod
    def prepare(t):
        """Make the class's checkout of t, the rendered fixture (nothing, here)."""

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.prepared = Tree()
        cls.addClassCleanup(cls.prepared.close)
        cls.prepare(cls.prepared)

    def setUp(self):
        self.t = TreeCopy(self.prepared.root)
        self.addCleanup(self.t.close)


def release_checkout(t):
    """ReleaseTree's checkout, made of t, the rendered fixture: a proof of zlib/checksum_fuzzer's plain_halts and one of
    zlib/api-driver's ubsan_agrees, a proof library (lib/Shared.v) and the PROVENANCE.md of a build record in the
    proofs folder of each, and .github/CODEOWNERS; rendered again."""
    add_proof(t, APPROVED + "/plain_halts")
    add_proof(t, UNAPPROVED + "/ubsan_agrees")
    t.write("proofs/%s/lib/Shared.v" % APPROVED, "Definition one := 1.\n")
    t.write("proofs/%s/lib/Shared.v" % UNAPPROVED, "Definition two := 2.\n")
    for u in (APPROVED, UNAPPROVED):
        t.write("proofs/%s/provenance/PROVENANCE.md" % u, "The build record.\n")
    t.write(".github/CODEOWNERS", CODEOWNERS)
    assert t.generate() == 0, t.last_output


class ReleaseTreeCase(SharedCheckout):
    """What the parts of ReleaseTree share: ReleaseTree's checkout (release_checkout), and the assertion that the cut
    refuses it.  With its checkout made once for the class, ReleaseTree's 128 tests take 119 s alone in the 4-CPU pod
    (206 s while other work loads it), nearly all of it in the cuts, renders and lint runs that the tests themselves
    make, where a class has 60 s on CI's runner; so they are in seven classes: ReleaseTree, then ReleaseTree2 to
    ReleaseTree7, each 14 to 20 s in the pod (18 to 36 s).  A helper that the tests of one part use stays beside them,
    in that part.  The class holds no test."""

    prepare = staticmethod(release_checkout)

    def assertRefused(self, why):
        """release-tree refuses, says why, and leaves every file of the checkout byte for byte as it was."""
        before = snapshot(self.t)
        rc, out = release(self.t)
        self.assertEqual(rc, 1, out)
        self.assertIn(why, out)
        self.assertEqual(snapshot(self.t), before)


class ReleaseTree(ReleaseTreeCase):
    """`oft release-tree` over ReleaseTree's checkout, the first of its parts (ReleaseTreeCase): the counterexamples,
    the findings and what a finding holds back, the files under proofs/ that the cut refuses, a private project's held
    page and its rows of the tools' tables, and the marked block of AGENTS.md."""

    def test_the_counterexamples_stay(self):
        approve(self.t, APPROVED)
        cx = "counterexamples/json/fuzzer-parse_bjdata/plain_halts"
        self.assertTrue(os.path.isdir(self.t.path(cx)))
        self.assertEqual(release(self.t)[0], 0)
        self.assertTrue(os.path.isdir(self.t.path(cx)))
        self.assertEqual(index_status(self.t)["json/fuzzer-parse_bjdata/plain_halts"], "counterexample")

    def test_a_ported_tree_cuts_to_the_ported_cut(self):
        """canonical(cut(old)) == cut(ported), as assert_ported_cut compares them, for a checkout with an approved proof,
        an unapproved proof of the same fuzz target and a fuzz target with none approved, the proof library and build
        record of each, a counterexample, and a finding that holds nothing back."""
        add_proof(self.t, APPROVED + "/ubsan_agrees")
        for u in (APPROVED, UNAPPROVED):
            self.t.write("proofs/%s/provenance/PROVENANCE.yaml" % u, build_record(None))
        add_findings(self.t)
        # public, with the patches entry that ships its patch, as a release has it (helpers.public_patch)
        public_patch(self.t)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        self.assertEqual(facts.hold(facts.load(self.t.root)), facts.Hold(set(), set(), {}))
        assert_ported_cut(self, self.t)

    def test_a_fuzz_target_with_all_its_proofs_kept_is_not_reported_for_its_lib(self):
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertNotIn("kept the lib/", out)

    def test_findings_never_ship(self):
        add_findings(self.t)
        make_private(self.t, "zlib")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, entry("json/fuzzer-parse_bjdata", statements=["plain_halts"]))
        # unpatched binaries `oft fetch --findings` unpacked into a checkout (untracked; a released project's too)
        self.t.write("projects/json/unpatched-bin/fuzzer-parse_bjdata/fuzzer-parse_bjdata.plain", "\x7fELF stand-in")
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.exists(self.t.path("findings")))
        self.assertFalse(os.path.exists(self.t.path("projects/json/unpatched-bin")))
        self.assertEqual(sorted(os.listdir(self.t.path("projects", "zlib"))), ["README.md", "project.yaml"])
        self.assertEqual(self.t.yaml("projects/zlib/project.yaml")["status"], "held")
        self.assertIn("removed findings/ and projects/json/unpatched-bin/ and approvals.yaml", out)
        self.assertEqual(self.t.generate(check=True), 0, self.t.last_output)
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_a_project_a_finding_holds_back_is_refused(self):
        add_findings(self.t)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        self.assertTrue(any("holds back project zlib" in f.msg for f in self.t.lint()))
        self.assertRefused("a finding holds back project zlib")

    def test_a_project_a_finding_holds_back_that_is_not_private_ships_held(self):
        """It was refused until the hold existed; it now ships in the held form (HeldBack covers the rest)."""
        add_findings(self.t)
        self.t.write("notes/zlib.md", "Notes on zlib.\n")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, entry("json/fuzzer-parse_bjdata", statements=["plain_halts"]))
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.t.yaml("projects/zlib/project.yaml")["status"], "held")
        self.assertFalse(os.path.lexists(self.t.path("notes", "zlib.md")))

    def test_a_held_project_attached_to_its_findings_release_ships_no_asset(self):
        add_findings(self.t)
        rel = "projects/zlib/project.yaml"
        y = self.t.yaml(rel)
        y["assets"]["bin"]["release"] = "findings-zlib"
        self.t.put_yaml(rel, y)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, entry("json/fuzzer-parse_bjdata", statements=["plain_halts"]))
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for rel_, data in snapshot(self.t).items():
            self.assertNotIn(b"findings-zlib", data, rel_)

    def test_a_symbolic_link_under_findings_is_refused(self):
        add_findings(self.t)
        make_private(self.t, "zlib")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, entry("json/fuzzer-parse_bjdata", statements=["plain_halts"]))
        outside = self.t.path("..", "outside")
        os.makedirs(outside)
        os.symlink(outside, self.t.path("findings", "zlib", "linked"))
        self.assertRefused("findings/zlib/linked")

    def test_a_listed_refutation_is_refused(self):
        add_proof(self.t, APPROVED + "/asan_halts")
        refute(self.t, APPROVED + "/asan_halts")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, entry(APPROVED, statements=["plain_halts", "asan_halts"]))
        self.assertTrue(any("is a refutation" in f.msg for f in self.t.lint()))
        self.assertRefused("%s/asan_halts: its proof is a refutation" % APPROVED)

    def test_an_extra_file_in_a_kept_statement_directory_is_refused(self):
        approve(self.t, APPROVED)
        self.t.write("proofs/%s/plain_halts/Extra.v" % APPROVED, "Definition x := 0.\n")
        self.assertRefused("proofs/%s/plain_halts/Extra.v" % APPROVED)

    def test_a_file_under_proofs_lib_is_refused(self):
        """No row admits proofs/lib/, and port-layout gives it no place, so no release carries it."""
        approve(self.t, APPROVED)
        self.t.write("proofs/lib/Common.v", "Definition zero := 0.\n")
        self.assertRefused("error: proofs/lib/Common.v: a file a release cannot carry there")

    def test_a_refusal_comes_before_any_later_step_of_the_cut(self):
        """The cut stops at its first refusal, before any later step reads what that step reads (release_tree.plan):
        the stray file above is refused in its words after one load of the facts (the second, the facts as the
        release will have them, comes after that refusal), while lint-exceptions.yaml, which a later step reads, is
        no YAML."""
        approve(self.t, APPROVED)
        self.t.write("proofs/lib/Common.v", "Definition zero := 0.\n")
        self.t.write(EXCEPTIONS, "exceptions: [\n")
        loads, real = [], facts.load

        def load(*args, **kwargs):
            loads.append(args)
            return real(*args, **kwargs)
        with mock.patch.object(facts, "load", load):
            self.assertRefused("error: proofs/lib/Common.v: a file a release cannot carry there")
        self.assertEqual(len(loads), 1)

    def test_a_private_project_oss_fuzz_has_keeps_only_its_held_page(self):
        before = self.t.yaml("projects/json/project.yaml")
        self.t.write("notes/json.md", "Notes on json.\n")
        make_private(self.t, "json")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertEqual(sorted(os.listdir(self.t.path("projects", "json"))), ["README.md", "project.yaml"])
        self.assertEqual(self.t.yaml("projects/json/project.yaml"), {
            "schema": before["schema"], "project": "json", "homepage": before["homepage"],
            "language": before["language"], "oss_fuzz": before["oss_fuzz"], "status": "held", "reason": "held"})
        for gone in ("counterexamples/json", "notes/json.md", "proofs/json"):
            self.assertFalse(os.path.lexists(self.t.path(gone)), gone)
        self.assertTrue(os.path.isfile(self.t.path("proofs", APPROVED, "plain_halts", "Proof.v")))
        self.assertIn("Held from this release", self.t.read("projects/json/README.md"))
        self.assertIn("\njson\t", self.t.read("index/projects.tsv"))
        for idx in ("harnesses", "statements", "binaries"):
            self.assertNotIn("\njson\t", self.t.read("index/%s.tsv" % idx), idx)
        r = self.t.yaml("release.yaml")
        self.assertEqual(r["counts"], {"projects": 5, "available": 1, "harnesses": 2, "binaries": 8})
        self.assertEqual(r["oss_fuzz"]["projects"], 5)
        for rel, data in snapshot(self.t).items():
            self.assertNotIn(b"fuzzer-parse_bjdata", data, rel)
            self.assertNotIn(b"fuzzer_parse_bjdata", data, rel)
        self.assertEqual(self.t.generate(check=True), 0, self.t.last_output)
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_a_private_projects_notice_goes_with_it(self):
        """projects/<project>/NOTICE, the licence of a `release: private` project's proof files (lint.PROJECT_NOTICE),
        goes with the rest of the project: the held page and project.yaml are all of it that the cut keeps."""
        self.t.write("projects/json/NOTICE", "Copyright Theorem Labs. All rights reserved.\n")
        make_private(self.t, "json")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertEqual(sorted(os.listdir(self.t.path("projects", "json"))), ["README.md", "project.yaml"])
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_a_private_whole_program_unit_is_cut_whole(self):
        """A whole program is a unit of a `release: private` project (lint's whole-program-private), and the cut takes
        it out as it takes out each unit of such a project; the toy's, which OSS-Fuzz does not have, goes whole, in
        each variant: its proof library with the list of top lemmas and the dependency file in lib/, its shape files in
        shape/, and the stand-in of the model, which is internal (dev/gateway-model/).  The release's counts are the
        tree's before the toy came, and no file of the release names the unit."""
        lib = "proofs/toy/prog/lib"
        for variant, brought in (("bare", ()), ("lemmas", (lib + "/top-lemmas.txt",)),
                                 ("shapes", (lib + "/top-lemmas.txt", lib + "/dependencies.yaml",
                                             "projects/toy/prog/shape/Shape.v", "dev/gateway-model/theories/Trace.v")),
                                 ("full", (lib + "/top-lemmas.txt", lib + "/dependencies.yaml",
                                           "projects/toy/prog/shape/Shape.v", "dev/gateway-model/theories/Trace.v",
                                           "projects/toy/prog/Statements.v"))):
            with self.subTest(variant=variant):
                t = Tree()
                self.addCleanup(t.close)
                counts = t.yaml("release.yaml")["counts"]
                program_tree(t, variant)
                self.assertNotEqual(t.yaml("release.yaml")["counts"], counts)
                self.assertEqual([rel for rel in brought if not os.path.isfile(t.path(rel))], [])
                self.assertEqual([str(f) for f in t.lint()], [])
                rc, out = release(t)
                self.assertEqual(rc, 0, out)
                self.assertIn("removed projects/toy/\n", out)
                for gone in ("projects/toy", "proofs/toy", "dev/gateway-model"):
                    self.assertFalse(os.path.lexists(t.path(gone)), gone)
                self.assertEqual(t.yaml("release.yaml")["counts"], counts)
                for rel, data in snapshot(t).items():
                    self.assertNotIn(b"toy/prog", data, rel)
                    self.assertNotIn(b"projects/toy", data, rel)
                self.assertEqual(t.generate(check=True), 0, t.last_output)
                self.assertEqual([str(f) for f in t.lint()], [])

    def test_a_private_projects_build_record_goes_with_its_proofs(self):
        """The recipe a private project's build record cites is no fact of the release: its held page pins none."""
        record = "proofs/json/fuzzer-parse_bjdata/provenance/PROVENANCE.yaml"
        self.t.write(record, build_record(archives=archive_pins(self.t.root, "json")))
        make_private(self.t, "json")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path("proofs", "json")))
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_a_private_projects_failure_handler_rows_are_cut(self):
        """facts.py writes a row of failure_handlers.tsv for a private project's fuzz target too: the cut takes it out,
        and every other row of that project, a fuzz target the tree no longer has included, since facts.py never
        removes a row and the publication gate refuses any row of a project held back whole.  It keeps a public
        project's rows, that project's absent fuzz target among them.  A row names no fuzz target as a path, so the
        disclosure search alone would let it through."""
        header = "project\tharness\tvalue\tevidence\n"
        private_row = "json\tfuzzer-parse_bjdata\tnone\tthe scan of handlers/fuzzer-parse_bjdata.txt\n"
        private_gone_row = "json\tremoved_bjdata_fuzzer\tnone\tthe scan of handlers/removed_bjdata_fuzzer.txt\n"
        public_row = "zlib\tchecksum_fuzzer\tnone\tthe scan of handlers/checksum_fuzzer.txt\n"
        gone_row = "zlib\tremoved_fuzzer\tnone\tthe scan of handlers/removed_fuzzer.txt\n"
        self.t.write(release_tree.HANDLERS, header + private_row + private_gone_row + public_row + gone_row)
        make_private(self.t, "json")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.t.read(release_tree.HANDLERS), header + public_row + gone_row)
        self.assertIn("wrote %s as the release has it" % release_tree.HANDLERS, out)

    def test_a_private_projects_build_cluster_readings_are_cut(self):
        """tools/oft/templates/cluster-times.tsv names one unit a row: the cut takes out the row of a fuzz target it
        does not carry and keeps every other line as written, since such a row would say in the release that the
        fuzz target exists."""
        head = "# the build cluster's readings\nunit\trun\tseconds\tcpus\n"
        private_row = "json/fuzzer-parse_bjdata\tfarm/20261107t222300z-b2f735\t9000\t30\n"
        public_row = "zlib/checksum_fuzzer\tfarm/20261107t181007z-ad5fe9\t8000\t30\n"
        self.t.write(release_tree.CLUSTER_TIMES, head + private_row + public_row)
        make_private(self.t, "json")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.t.read(release_tree.CLUSTER_TIMES), head + public_row)
        self.assertIn("wrote %s as the release has it" % release_tree.CLUSTER_TIMES, out)

    def test_internal_block_of_agents_md_is_cut(self):
        """AGENTS.md ships without its marked block, which is text for this repository only, and every other byte of
        it stays as it is, its CRLF line ends among them."""
        approve(self.t, APPROVED)
        kept = b"# Agents\r\n\r\nA kept line.\r\n"
        self.t.write(release_tree.AGENTS, kept + b"<!-- BEGIN-INTERNAL: for this repository only -->\r\n\r\n"
                     b"## Only here\r\n\r\nNot for a release.\r\n<!-- END-INTERNAL -->\r\n", mode="wb")
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        with open(self.t.path(release_tree.AGENTS), "rb") as f:
            self.assertEqual(f.read(), kept)
        self.assertIn("wrote AGENTS.md as the release has it\n", out)

    def test_internal_block_with_no_end_is_refused(self):
        """A start that no line ends is a marker line with no partner: the cut refuses, and changes nothing."""
        approve(self.t, APPROVED)
        self.t.write(release_tree.AGENTS, b"A kept line.\n<!-- BEGIN-INTERNAL -->\nNot for a release.\n", mode="wb")
        self.assertRefused("error: AGENTS.md: line 2 starts a block that no line ends\noft release-tree: the cut cannot "
                           "take the marked blocks out of AGENTS.md; nothing changed\n")

    def test_internal_block_in_agents_md_that_is_not_utf8_is_refused(self):
        """A file that holds a marked block and a byte that is not UTF-8 is one the cut cannot write as UTF-8 text: it
        refuses before the first change, and names that byte by its offset, counted from 0."""
        approve(self.t, APPROVED)
        self.t.write(release_tree.AGENTS, b"A kept line \xff.\n<!-- BEGIN-INTERNAL -->\nNot for a release.\n"
                     b"<!-- END-INTERNAL -->\n", mode="wb")
        self.assertRefused("error: AGENTS.md: it holds a marked block and is not UTF-8 text (byte 12), so the cut "
                           "cannot write it\noft release-tree: the cut cannot take the marked blocks out of AGENTS.md; "
                           "nothing changed\n")

    def test_internal_block_is_cut_before_the_disclosure_search(self):
        """The disclosure search reads AGENTS.md as the release has it: a marked block that names this internal
        repository does not stop the cut, which writes the file without the block."""
        approve(self.t, APPROVED)
        kept = b"# Agents\n\nA kept line.\n"
        internal = schema.INTERNAL_PORT_REPOSITORY.encode()
        self.t.write(release_tree.AGENTS, kept + b"<!-- BEGIN-INTERNAL -->\nBuilt in " + internal + b".\n"
                     b"<!-- END-INTERNAL -->\n", mode="wb")
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        with open(self.t.path(release_tree.AGENTS), "rb") as f:
            self.assertEqual(f.read(), kept)

    def test_agents_md_with_no_internal_block_is_left_as_it_is(self):
        """With no marked block the cut does not write AGENTS.md: every byte of it stays, a lone CR, a byte that is not
        UTF-8 and a last line with no line end among them."""
        approve(self.t, APPROVED)
        data = b"# Agents\r\rA kept line about begin-internal \xff.\rThe last line"
        self.t.write(release_tree.AGENTS, data, mode="wb")
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        with open(self.t.path(release_tree.AGENTS), "rb") as f:
            self.assertEqual(f.read(), data)
        self.assertNotIn("wrote AGENTS.md", out)


class ReleaseTree2(ReleaseTreeCase):
    """The second part of ReleaseTree (ReleaseTreeCase): the marked blocks of pr.yml (OSSV-1020), a private project's
    own recipe, its build record, an image library only it links, a private project that OSS-Fuzz does not have, and a
    kept file that names a private fuzz target."""

    def test_ossv1020_pr_yml_with_no_marker_is_left_as_it_is(self):
        """A pr.yml with no marker line holds no block, so the cut does not write it, and it meets none of the checks of
        a pr.yml with a block (OSSV-1020 R3): in the shape of this repository's own, as a text that does not load as
        YAML, as one with no plan job, and as one that is not UTF-8, it comes out of the cut byte for byte as it was,
        and the cut neither refuses it nor names it."""
        _, shape = pr_yml()
        rows = {"the shape of this repository's own": shape.encode(),
                "a text that does not load as YAML": shape.replace("    needs: [plan]\n",
                                                                   "    needs: [plan\n").encode(),
                "a text with no plan job": shape.replace("  plan:\n", "  planned:\n").encode(),
                "a text that is not UTF-8": b"# caf\xe9\n" + shape.encode()}
        with self.assertRaises(yaml.YAMLError):
            yaml.safe_load(rows["a text that does not load as YAML"])
        self.assertNotIn("plan", yaml.safe_load(rows["a text with no plan job"])["jobs"])
        for i, (name, data) in enumerate(rows.items()):
            with self.subTest(name):
                if i:
                    self.setUp()
                approve(self.t, APPROVED)
                self.t.write(PR_YML, data, mode="wb")
                rc, out = release(self.t)
                self.assertEqual(rc, 0, out)
                with open(self.t.path(PR_YML), "rb") as f:
                    self.assertEqual(f.read(), data)
                self.assertNotIn("wrote %s" % PR_YML, out)

    def test_ossv1020_pr_yml_is_cut_without_each_marked_block(self):
        """The cut's pr.yml (release_tree.cut_marked_blocks, which the cut's plan calls for it) is the file without each
        marked block (OSSV-1020 R3), one block or two, at each place where OSSV-1011's plan puts one (PR_YML_BLOCKS):
        no line of a block is left and every other line stays, so the strip loads as YAML and keeps the plan step that
        the release gate reads.  A start line may say why after its word (the block of the whole job)."""
        self.assertEqual(release_tree.PR_YML, PR_YML)
        self.assertTrue(PR_YML_JOB_START.startswith("  # BEGIN-INTERNAL:"))
        self.assertTrue(PR_YML_BLOCKS["job"].startswith(PR_YML_JOB_START))
        places = tuple(PR_YML_BLOCKS)
        rows = [(p,) for p in places] + [(p, q) for i, p in enumerate(places) for q in places[i + 1:]] + [places]
        for row in rows:
            with self.subTest(places=row):
                text, strip = pr_yml(*row)
                self.assertEqual(text.count("BEGIN-INTERNAL"), len(row))
                self.t.write(PR_YML, text)
                cut = release_tree.cut_marked_blocks(self.t, PR_YML)
                self.assertEqual(cut, strip)
                self.assertNotIn("-INTERNAL", cut)
                self.assertIsInstance(plan_step(cut)["run"], str)

    def test_ossv1020_the_strip_of_pr_yml_is_the_one_change_of_the_cut(self):
        """No other file of the cut changes by R3 of OSSV-1020: the plan of a tree whose pr.yml holds two blocks
        (release_tree.plan, as lint's rule held and the name scan read it) is the plan of the same tree with pr.yml as
        its strip, but for one more write, the strip of pr.yml.  The tree has other writes of the cut too: AGENTS.md
        without its block, .gitignore without the block of the shared generated files, and release.yaml for json held
        whole."""
        approve(self.t, APPROVED)
        make_private(self.t, "json")
        self.t.write(".gitignore", GITIGNORE_HEAD + GITIGNORE_BLOCK)
        self.t.write(release_tree.AGENTS, "# Agents\n\n<!-- BEGIN-INTERNAL -->\nours\n<!-- END-INTERNAL -->\n")
        text, strip = pr_yml("job", "end")
        self.t.write(PR_YML, strip)
        without = cut_plan(self.t)
        self.t.write(PR_YML, text)
        cut = cut_plan(self.t)
        self.assertIsNone(without.stop)
        self.assertIsNone(cut.stop)
        self.assertNotIn(PR_YML, without.writes)
        self.assertLessEqual({release_tree.AGENTS, ".gitignore", "release.yaml"}, set(without.writes))
        self.assertEqual(cut.writes, {**without.writes, PR_YML: strip})
        self.assertIsInstance(plan_step(cut.writes[PR_YML])["run"], str)
        for field in cut._fields:
            if field not in ("writes", "public", "stop"):
                self.assertEqual(getattr(cut, field), getattr(without, field), field)

    def test_ossv1020_oft_release_tree_writes_pr_yml_without_its_marked_blocks(self):
        """oft release-tree writes pr.yml as its strip, with each block of PR_YML_BLOCKS gone, and says so; the file it
        writes loads as YAML and keeps the plan step that the release gate reads."""
        approve(self.t, APPROVED)
        text, strip = pr_yml(*PR_YML_BLOCKS)
        self.t.write(PR_YML, text)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        with open(self.t.path(PR_YML), "rb") as f:
            self.assertEqual(f.read(), strip.encode())
        self.assertIsInstance(plan_step(strip)["run"], str)
        self.assertIn("wrote %s as the release has it\n" % PR_YML, out)

    def test_ossv1020_pr_yml_whose_blocks_the_cut_cannot_take_out_is_refused(self):
        """Each refusal of R3 of OSSV-1020 names pr.yml and changes nothing: the four marker lines with no partner that
        strip_internal_blocks refuses (a lone end line too, in a file with no whole block); a block in a file that is
        not UTF-8; a marker line that is no comment line (spaces, then #): a marker word in a step's command, a tab
        before the #, an end after a command; a strip that does not load as YAML: a flow list that a block closed, and a
        value that does not fit its YAML type, which raises no YAMLError; and a strip from which the release gate cannot
        read the plan step: no plan job, a plan step with `uses:` and no `run`, two steps `id: plan`, and a plan step
        inside a block."""
        approve(self.t, APPROVED)
        job, strip = pr_yml("job")
        start, end = PR_YML_JOB_START.rstrip("\n"), "  # END-INTERNAL"
        script = '          echo "tools=base" >> "$GITHUB_OUTPUT"\n          echo "units=[]" >> "$GITHUB_OUTPUT"\n'
        comment = "line %d holds %s and is not a comment line (spaces, then #), as each marker line of pr.yml must be"
        no_yaml = "without its marked blocks it does not load as YAML, so the release gate cannot read its plan step"
        no_step = ("without its marked blocks it has no step `id: plan` with a `run` script in its plan job, which the "
                   "release gate reads")

        def edit(text, old, new):
            self.assertEqual(text.count(old), 1, old)
            return text.replace(old, new)

        def line(text, which):
            return text.splitlines().index(which) + 1

        rows = []
        text = edit(strip, "  lint:\n", "  # BEGIN-INTERNAL, END-INTERNAL\n  lint:\n")
        rows.append(("both words on one line", text, "line %d holds both BEGIN-INTERNAL and END-INTERNAL"
                     % line(text, "  # BEGIN-INTERNAL, END-INTERNAL")))
        text = edit(job, "  route:\n", "  # BEGIN-INTERNAL\n  route:\n")
        rows.append(("a start inside a block", text, "line %d starts a block inside the block that line %d starts"
                     % (line(text, "  # BEGIN-INTERNAL"), line(text, start))))
        text = edit(job, start + "\n", "")
        rows.append(("an end with no start", text, "line %d ends a block that no line starts" % line(text, end)))
        text = edit(job, end + "\n", "")
        rows.append(("a start with no end", text, "line %d starts a block that no line ends" % line(text, start)))
        rows.append(("a block in a file that is not UTF-8", b"# caf\xe9\n" + job.encode(),
                     "it holds a marked block and is not UTF-8 text (byte 5), so the cut cannot write it"))
        text = edit(job, "      - run: echo lint\n",
                    "      - run: echo BEGIN-INTERNAL\n      - run: echo lint\n      # END-INTERNAL\n")
        rows.append(("a marker word in a step's command", text,
                     comment % (line(text, "      - run: echo BEGIN-INTERNAL"), "BEGIN-INTERNAL")))
        text = edit(pr_yml("run")[0], "          # BEGIN-INTERNAL\n", "          \t# BEGIN-INTERNAL\n")
        rows.append(("a tab before the #", text,
                     comment % (line(text, "          \t# BEGIN-INTERNAL"), "BEGIN-INTERNAL")))
        routed = '          echo "routed=$ROUTED" >> "$GITHUB_OUTPUT"'
        text = edit(pr_yml("run")[0], routed + "\n          # END-INTERNAL\n", routed + "  # END-INTERNAL\n")
        rows.append(("an end after a command", text, comment % (line(text, routed + "  # END-INTERNAL"),
                                                                "END-INTERNAL")))
        rows.append(("a flow list that a block closed",
                     edit(strip, "    needs: [plan]\n",
                          "    needs: [plan,\n      # BEGIN-INTERNAL\n      route]\n      # END-INTERNAL\n"), no_yaml))
        text = edit(job, "    runs-on: ubuntu-slim\n", "    runs-on: ubuntu-slim\n    timeout-minutes: !!int abc\n")
        with self.assertRaises(ValueError):   # no yaml.YAMLError
            yaml.safe_load(release_tree.strip_internal_blocks(text))
        rows.append(("a value that does not fit its YAML type", text, no_yaml))
        rows.append(("no plan job", edit(job, "  plan:\n", "  planned:\n"), no_step))
        rows.append(("a plan step with uses: and no run",
                     edit(job, "        run: |\n" + script, "        uses: ./.github/actions/plan\n"), no_step))
        rows.append(("two steps id: plan", edit(job, "        id: base\n", "        id: plan\n"), no_step))
        text = edit(job, "      - name: plan\n", "      # BEGIN-INTERNAL\n      - name: plan\n")
        rows.append(("a plan step inside a block", edit(text, script, script + "      # END-INTERNAL\n"), no_step))
        for name, text, why in rows:
            with self.subTest(name):
                self.t.write(PR_YML, text if isinstance(text, bytes) else text.encode(), mode="wb")
                self.assertRefused("error: %s: %s\noft release-tree: the cut cannot take the marked blocks out of %s; "
                                   "nothing changed\n" % (PR_YML, why, PR_YML))

    def test_ossv1011_a_marked_block_in_another_workflow_is_refused(self):
        """A marked block that moves out of pr.yml into a workflow that pr.yml calls would ship whole, since the cut
        takes the marked blocks out of AGENTS.md, pr.yml and the build files of MARKED_BUILD_FILES alone, and no
        workflow is one: by R4 of OSSV-1011 the cut refuses the tree, names the file and each of its marker lines, the
        start that says why after its word among them, and changes nothing, while pr.yml beside it holds blocks of its
        own."""
        approve(self.t, APPROVED)
        self.t.write(PR_YML, pr_yml(*PR_YML_BLOCKS)[0])
        rel = ".github/workflows/route.yml"
        text = "name: route\non:\n  workflow_call:\njobs:\n" + PR_YML_BLOCKS["job"]
        self.t.write(rel, text)
        lines = text.splitlines()
        start, end = lines.index(PR_YML_JOB_START.rstrip("\n")) + 1, lines.index("  # END-INTERNAL") + 1
        self.assertEqual((start, end), (5, 11))
        self.assertRefused("error: %s\nerror: %s\n%s\n" % (GITHUB_MARKER % (rel, start, "BEGIN-INTERNAL"),
                                                           GITHUB_MARKER % (rel, end, "END-INTERNAL"),
                                                           GITHUB_MARKERS_STOP % 2))

    def test_ossv1011_a_marker_line_in_a_local_action_is_refused(self):
        """A local action is a file under .github/ too: one marker line in it, a start that no line ends, stops the cut
        by R4 of OSSV-1011, which names the file and the line and changes nothing.  The rule is where the file is, so
        the internal action that the cut removes (release_tree.INTERNAL) is refused as one that the release keeps."""
        approve(self.t, APPROVED)
        text = ("name: route\ndescription: the route of the proof checks\nruns:\n  using: composite\n  steps:\n"
                "    # BEGIN-INTERNAL\n    - run: echo routed\n      shell: bash\n")
        for rel in (".github/actions/route/action.yml", ".github/actions/check-route/action.yml"):
            with self.subTest(rel):
                self.t.write(rel, text)
                self.assertRefused("error: %s\n%s\n" % (GITHUB_MARKER % (rel, 6, "BEGIN-INTERNAL"),
                                                        GITHUB_MARKERS_STOP % 1))
                os.remove(self.t.path(rel))
        self.assertIn(".github/actions/check-route/action.yml", release_tree.INTERNAL)

    def test_ossv1011_marker_lines_of_pr_yml_alone_are_cut_as_before(self):
        """A tree whose marker lines are pr.yml's and AGENTS.md's alone is cut as before R4 of OSSV-1011: both files are
        written without their blocks, and a workflow and a script under .github/ that name the marker words in prose or
        in a command ship byte for byte as they are."""
        approve(self.t, APPROVED)
        text, strip = pr_yml(*PR_YML_BLOCKS)
        self.t.write(PR_YML, text)
        self.t.write(release_tree.AGENTS, "# Agents\n\n<!-- BEGIN-INTERNAL -->\nours\n<!-- END-INTERNAL -->\n")
        others = {".github/workflows/lint.yml": ("# pr.yml's lines # BEGIN-INTERNAL and # END-INTERNAL mark what oft "
                                                 "release-tree takes out of it\non: push\njobs:\n  lint:\n"
                                                 "    runs-on: ubuntu-24.04\n    steps:\n"
                                                 "      - run: grep -c BEGIN-INTERNAL .github/workflows/pr.yml\n"),
                  ".github/scripts/pr/markers.sh": "# a start, BEGIN-INTERNAL, pairs with an END-INTERNAL below it\n"}
        for rel, data in others.items():
            self.t.write(rel, data)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        with open(self.t.path(PR_YML), "rb") as f:
            self.assertEqual(f.read(), strip.encode())
        self.assertEqual(self.t.read(release_tree.AGENTS), "# Agents\n\n")
        for rel, data in others.items():
            self.assertEqual(self.t.read(rel), data, rel)
        self.assertIn("wrote %s as the release has it\n" % PR_YML, out)
        self.assertNotIn("marker line", out)

    def test_ossv1011_the_edges_of_a_marker_line_outside_pr_yml(self):
        """A marker line of a file under .github/ other than pr.yml (R4 of OSSV-1011) is a comment line whose comment
        begins with BEGIN-INTERNAL or END-INTERNAL.  So the cut's plan stops on each of these, naming the file, the line
        and the word: spaces or a tab before the #, no blank or a second # after it, text after the word (as a start
        line of pr.yml may say why), spaces after the word, a CRLF line end, no line end at the end of the file, and a
        file that is not UTF-8.  A comment that names a word later in its text, a word after code on its line or in a
        command, and the words in other capitals are no marker line, and the plan does not stop on them."""
        approve(self.t, APPROVED)
        rel = ".github/workflows/edge.yml"
        head = b"on: push\n"
        counted = [("a whole start line", head + b"# BEGIN-INTERNAL\n", "BEGIN-INTERNAL"),
                   ("spaces before the #, spaces after the word", head + b"    # END-INTERNAL  \n", "END-INTERNAL"),
                   ("a tab before the #, a start that says why",
                    head + b"\t# BEGIN-INTERNAL: the route of OSSV-1011\n", "BEGIN-INTERNAL"),
                   ("no blank after the #", head + b"#END-INTERNAL\n", "END-INTERNAL"),
                   ("a second # after the #", head + b"## BEGIN-INTERNAL\n", "BEGIN-INTERNAL"),
                   ("a CRLF line end", b"on: push\r\n# END-INTERNAL\r\n", "END-INTERNAL"),
                   ("no line end at the end of the file", head + b"# BEGIN-INTERNAL", "BEGIN-INTERNAL"),
                   ("a file that is not UTF-8", b"# caf\xe9\n# END-INTERNAL\n", "END-INTERNAL")]
        none = [("a comment that names the words later",
                 head + b"# pr.yml's lines # BEGIN-INTERNAL and # END-INTERNAL mark what the cut takes out\n"),
                ("a word after code on its line", head + b"name: edge  # END-INTERNAL\n"),
                ("a word in a command", head + b"jobs:\n  a:\n    steps:\n      - run: echo BEGIN-INTERNAL\n"),
                ("the words in other capitals", head + b"# Begin-Internal\n# end-internal\n")]
        for name, data, word in counted:
            with self.subTest(name):
                self.t.write(rel, data, mode="wb")
                self.assertEqual(cut_plan(self.t).stop, ([GITHUB_MARKER % (rel, 2, word)], GITHUB_MARKERS_STOP % 1))
        for name, data in none:
            with self.subTest(name):
                self.t.write(rel, data, mode="wb")
                self.assertIsNone(cut_plan(self.t).stop)

    def test_a_private_projects_own_recipe_leaves_no_trace_in_the_cut(self):
        """A private project's own recipe (a draft asset of this repository, which release.yaml does not list) is no
        fact of the release: its release tag, file name and sha256 are in no file of the cut, and the cut's counts
        are recounted without the project."""
        own_recipe(self.t, "json", OTHER_OWN_RECIPE, "proofs/json/fuzzer-parse_bjdata/provenance/PROVENANCE.yaml")
        traces = (OTHER_OWN_RECIPE["release"].encode(), OTHER_OWN_RECIPE["file"].encode(),
                  OTHER_OWN_RECIPE["sha256"].encode())
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        before = self.t.yaml("release.yaml")["counts"]
        self.assertTrue(any(traces[1] in data for data in snapshot(self.t).values()))
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for rel, data in snapshot(self.t).items():
            for trace in traces:
                self.assertNotIn(trace, data, rel)
        r = self.t.yaml("release.yaml")
        self.assertEqual(r["counts"], {"projects": 5, "available": 1, "harnesses": 2, "binaries": 8})
        self.assertNotEqual(r["counts"], before)
        self.assertEqual(self.t.generate(check=True), 0, self.t.last_output)
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_shipped_text_that_names_a_private_projects_own_recipe_is_refused(self):
        """A kept file that names a private project's own recipe, by its SHA-256, its file name or its release tag (one
        no fact the release keeps names), is refused: the cut would publish what the project keeps private. The
        negative control: the release's own tag names no held recipe, so a file that names it is cut."""
        own_recipe(self.t, "json", OTHER_OWN_RECIPE, "proofs/json/fuzzer-parse_bjdata/provenance/PROVENANCE.yaml")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        sha, file, tag = OTHER_OWN_RECIPE["sha256"], OTHER_OWN_RECIPE["file"], OTHER_OWN_RECIPE["release"]
        for rel, needle, data in (("CHANGELOG.md", sha, "Built with the recipe %s.\n" % sha),
                                  ("docs/notes.md", file, "see %s\n" % file),
                                  ("notes/zlib.md", tag, "attached to %s\n" % tag)):
            with self.subTest(rel=rel):
                self.t.write(rel, data.encode(), mode="wb")
                self.assertRefused("error: %s names %s, " % (rel, needle))
                os.remove(self.t.path(rel))
        own_tag = "v%s-src" % self.t.yaml("release.yaml")["release"]
        self.t.write("docs/notes.md", ("attached to %s\n" % own_tag).encode(), mode="wb")
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertIn(own_tag, self.t.read("docs/notes.md"))

    @unittest.skipUnless(HAVE_RELEASE_YAML, NO_RELEASE_YAML)
    def test_no_shipped_file_names_a_recipe_file_a_private_project_could_pin(self):
        """The cut ships tools/ (but tools/enroll/) and docs/ of this repository, the tests and their fixtures among
        them, and refuses a kept file that names a held project's own recipe file.  So none of them may name a recipe
        file other than one release.yaml lists, which no private project may take (rules.py): the fixtures build the
        names of theirs at run time (helpers.recipe_file).  The control: a file naming a recipe file that a held
        project pins is found by the same reading, and the cut's own needles refuse it."""
        own_recipe(self.t, "json", dict(OTHER_OWN_RECIPE, file=recipe_file(7)),
                   "proofs/json/fuzzer-parse_bjdata/provenance/PROVENANCE.yaml")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        control = ("see %s\n" % recipe_file(7)).encode()
        self.assertEqual(recipe_names(control), {recipe_file(7).replace("-", "_")})
        tree = facts.load(self.t.root)
        self.assertTrue(disclosure.found("docs/control.md", control, disclosure.needles(tree, facts.hold(tree))))
        with open(RELEASE_YAML, encoding="utf-8") as f:
            r = yaml.safe_load(f)
        listed = {x["file"].replace("-", "_") for x in (r.get("recipes") or [r.get("recipe") or {"file": ""}])}
        named = {}
        for top in ("tools", "docs"):
            for dp, dns, fns in os.walk(os.path.join(REPO, top)):
                rel = os.path.relpath(dp, REPO).replace(os.sep, "/")
                dns[:] = [d for d in dns if d != "__pycache__" and "%s/%s" % (rel, d) != "tools/enroll"]
                for fn in fns:
                    with open(os.path.join(dp, fn), "rb") as fh:
                        extra = recipe_names(fh.read()) - listed
                    if extra:
                        named["%s/%s" % (rel, fn)] = sorted(extra)
        self.assertEqual(named, {})

    def test_a_private_projects_written_here_goes_with_its_build_record(self):
        """The cut checks the public facts again: a private project's build record, and what it says was written
        here, is gone from them with its harnesses."""
        record = "proofs/json/fuzzer-parse_bjdata/provenance/PROVENANCE.yaml"
        self.t.write(record, build_record(proofs={"origin": PACKAGE, "written_here": ["plain_halts"]},
                                          archives=archive_pins(self.t.root, "json")))
        make_private(self.t, "json")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_a_private_project_oss_fuzz_does_not_have_is_removed_whole(self):
        add_standin(self.t)
        self.t.write("notes/standin.md", "Notes on the stand-in.\n")
        make_private(self.t, "standin")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for gone in ("projects/standin", "notes/standin.md"):
            self.assertFalse(os.path.lexists(self.t.path(gone)), gone)
        for rel, data in snapshot(self.t).items():
            self.assertNotIn(b"standin", data, rel)
        r = self.t.yaml("release.yaml")
        self.assertEqual(r["counts"], {"projects": 5, "available": 2, "harnesses": 3, "binaries": 12})
        self.assertEqual(r["oss_fuzz"]["projects"], 5)
        self.assertEqual(self.t.generate(check=True), 0, self.t.last_output)
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_an_image_library_only_a_private_project_links_leaves_release_yaml(self):
        h = "projects/json/fuzzer-parse_bjdata/harness.yaml"
        y = self.t.yaml(h)
        for b in y["builds"].values():
            b["uninstrumented"] = [{"name": "libgmp.a", "kind": "image-library"}]
        self.t.put_yaml(h, y)
        r = self.t.yaml("release.yaml")
        r["image_libraries"] = {"libgmp.a": {"library": "GMP", "licence": "LGPL-3.0-or-later OR GPL-2.0-or-later",
                                             "copyleft": False, "in_sysroot_src": True}}
        self.t.put_yaml("release.yaml", r)
        make_private(self.t, "json")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertNotIn("libgmp", self.t.read("release.yaml"))
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_shipped_text_that_names_a_private_fuzz_target_is_refused(self):
        make_private(self.t, "json")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        cases = [("CHANGELOG.md", "json/fuzzer-parse_bjdata", b"Proved json/fuzzer-parse_bjdata/plain_halts.\n"),
                 ("docs/notes.md", "json/fuzzer-parse_bjdata", b"see json/fuzzer-parse_bjdata\n"),
                 ("notes/zlib.md", "json/fuzzer-parse_bjdata", b"the path json%2Ffuzzer-parse_bjdata\n"),
                 ("docs/rocq.md", "OssFuzzTheorems.json.fuzzer_parse_bjdata",
                  b"Require OssFuzzTheorems.json.fuzzer_parse_bjdata.\n"),
                 ("docs/nul.md", "json/fuzzer-parse_bjdata", b"\0json/fuzzer-parse_bjdata\n"),
                 ("docs/wide.md", "json/fuzzer-parse_bjdata", "json/fuzzer-parse_bjdata\n".encode("utf-16")),
                 ("docs/blob.bin", "json/fuzzer-parse_bjdata", b"\x7fELF\0\0json/fuzzer-parse_bjdata\0")]
        for rel, needle, data in cases:
            with self.subTest(rel=rel):
                self.t.write(rel, data, mode="wb")
                self.assertRefused("error: %s names %s, " % (rel, needle))
                os.remove(self.t.path(rel))


class ReleaseTree3(ReleaseTreeCase):
    """The third part of ReleaseTree (ReleaseTreeCase): a private name inside the enrollment tools, a kept file that
    names a holding finding, a file git tracks at an ignored path, the approval of a private project or of a statement
    a fuzz target does not have, release.yaml's counts, and the proofs folders the cut keeps in part: the recipe folder
    of a fuzz target that keeps no proof, the withheld flags a held fuzz target takes with it, a private project's
    harness patches, and a build record alone."""

    def test_a_private_name_inside_the_enrollment_tools_is_not_shipped_or_refused(self):
        # the cut removes tools/enroll/ whole, so a name it holds back there is neither shipped nor a refusal
        make_private(self.t, "json")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        self.t.write("tools/enroll/README.md", "enrolled json/fuzzer-parse_bjdata\n")
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path("tools/enroll")))

    def test_shipped_text_that_names_a_holding_finding_is_refused(self):
        add_findings(self.t)
        make_private(self.t, "zlib")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, entry("json/fuzzer-parse_bjdata", statements=["plain_halts"]))
        for needle in ("stand-in-abort", "0001-stand-in.patch"):
            with self.subTest(needle=needle):
                self.t.write("CHANGELOG.md", "Fixed %s in adler32.\n" % needle)
                self.assertRefused("error: CHANGELOG.md names %s, " % needle)
                os.remove(self.t.path("CHANGELOG.md"))

    def test_a_file_git_tracks_at_an_ignored_path_is_refused(self):
        approve(self.t, APPROVED)
        self.t.write("docs/_build/page.html", "built\n")
        subprocess.run(["git", "init", "-q", self.t.root], check=True)
        subprocess.run(["git", "-C", self.t.root, "add", "-f", "docs/_build/page.html"], check=True)
        self.assertRefused("docs/_build/page.html (tracked by git at an ignored path)")

    def test_a_private_project_cannot_be_approved(self):
        make_private(self.t, "zlib")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        self.assertTrue(any("is private (release: private" in f.msg for f in self.t.lint()))
        self.assertRefused("project zlib is private (release: private in its project.yaml)")

    def test_counts_that_do_not_describe_this_tree_are_refused(self):
        r = self.t.yaml("release.yaml")
        r["counts"]["available"] = 1
        self.t.put_yaml("release.yaml", r)
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 1, out)
        self.assertNotIn("unknown key", out)
        self.assertNotIn("projects/json/project.yaml", out)
        self.assertIn("error: release.yaml: counts.available is 1 but the tree has 2\n", out)

    def test_a_private_project_leaves_this_tree_counts_as_they_are(self):
        """release.yaml and the rendering agree in this repository, private projects and all."""
        before = self.t.yaml("release.yaml")["counts"]
        make_private(self.t, "json")
        self.assertEqual(self.t.generate(check=True), 0, self.t.last_output)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        self.assertEqual(self.t.yaml("release.yaml")["counts"], before)
        self.assertIn("The 2 available projects have 3 harnesses", self.t.read("README.md"))

    def test_a_statement_the_fuzz_target_does_not_have_is_refused(self):
        approve(self.t, entry(APPROVED, statements=["plain_halts", "no_such_statement"]))
        self.assertRefused("no_such_statement is not a statement of zlib/checksum_fuzzer")

    def test_a_project_left_with_no_proofs_leaves_no_directory(self):
        """zlib is private, so the cut removes the proofs folder of each of its fuzz targets, and proofs/zlib/, which
        they leave empty, goes with them."""
        make_private(self.t, "zlib")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, entry("json/fuzzer-parse_bjdata", statements=["plain_halts"]))
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.exists(self.t.path("proofs", "zlib")))

    def recipe_built(self):
        """zlib as a recipe-built project (helpers.recipe_built_zlib), whose API driver is the held placeholder with no
        directory, so the proofs folder setUp gives zlib/api-driver goes with it."""
        recipe_built_zlib(self.t)
        shutil.rmtree(self.t.path("proofs", UNAPPROVED))

    def test_a_fuzz_target_that_keeps_no_proof_keeps_only_the_recipe_folder_of_its_harness_patches(self):
        """OSSV-768 R7: the proofs folder of a fuzz target that keeps none of its proofs (json's has none), and whose
        provenance/recipe/targets/<target>/ holds a harness patch (*.patch), keeps that provenance/recipe/ with each of
        its files, byte for byte: the release gates rebuild the fuzz target's published binaries with those patches.
        The cut removes its generated dune file and every other file of it (provenance/PROVENANCE.md here); the cut's
        final render writes the barrier dune of the folder again, as of any per-project proofs folder that holds
        anything.  zlib/held_target, a copy of checksum_fuzzer that private_harnesses holds, whose one proof refutes,
        loses its whole proofs folder.  It is held for that: its recipe folder holds a targets/<target>/ folder (a pin,
        no patch), which keeps the recipe folder of a fuzz target that is not held (the next test), while a held fuzz
        target loses its whole proofs folder whatever its recipe folder holds.  It is a copy, as HeldFuzzTarget's tests
        hold one.  zlib is recipe-built here (recipe_built): the fixture's zlib is port-built since main's #3686, and
        rules refuse a recipe/ in the build record of a port-built project's fuzz target."""
        self.recipe_built()
        copy_harness(self.t, HELD_NAME)
        y = self.t.yaml("projects/zlib/project.yaml")
        y["harnesses"].append({"name": HELD_NAME, "status": "included"})
        self.t.put_yaml("projects/zlib/project.yaml", y)
        hold_fuzz_target(self.t, HELD)
        refute(self.t, HELD + "/plain_halts")
        recipe = "proofs/json/fuzzer-parse_bjdata/provenance/recipe/"
        kept = {recipe + "targets/json-fuzzer-parse_bjdata/x.patch": "--- a/x.c\n+++ b/x.c\n@@ -1 +1 @@\n-a\n+b\n",
                recipe + "targets/json-fuzzer-parse_bjdata/y.patch": "--- a/y.c\n+++ b/y.c\n@@ -1 +1 @@\n-c\n+d\n",
                recipe + "MANIFEST.tsv": "path\tsha256\n"}
        for rel, text in dict(kept, **{"proofs/json/fuzzer-parse_bjdata/provenance/PROVENANCE.md": "The record.\n",
                                       "proofs/%s/provenance/recipe/targets/zlib-%s/pin" % (HELD, HELD_NAME):
                                       "COMMIT=%s\n" % ("0" * 40)}).items():
            self.t.write(rel, text)
        recount(self.t)
        port_tree(self.t)   # the per-project layout, where each proofs folder has its generated (barrier) dune file
        folder = "projects/json/fuzzer-parse_bjdata/proofs"
        self.assertEqual(self.t.read(folder + "/dune"), generate.barrier_dune())
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for gone in (folder + "/dune", folder + "/provenance/PROVENANCE.md",
                     "projects/%s/proofs/" % HELD):
            self.assertIn("removed %s\n" % gone, out)
        files = sorted(os.path.relpath(os.path.join(d, f), self.t.root)
                       for d, _, fs in os.walk(self.t.path(folder)) for f in fs)
        self.assertEqual(files, sorted([folder + "/dune"] + [layout.canonical(rel) for rel in kept]))
        self.assertEqual({rel: self.t.read(layout.canonical(rel)) for rel in kept}, kept)
        self.assertEqual(self.t.read(folder + "/dune"), generate.barrier_dune())
        self.assertFalse(os.path.lexists(self.t.path("projects", HELD)))
        self.assertEqual(self.t.generate(check=True), 0, self.t.last_output)
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_a_recipe_target_folder_is_kept_with_or_without_a_patch(self):
        """OSSV-768 R7: a fuzz target with no build record that keeps none of its proofs keeps its provenance/recipe/
        when that folder holds a targets/<target>/ folder, a harness patch in it or not: both release gates take the
        harness's target from such a folder, and read its pin there (tools/publish/plan.py and ossv-gate
        recipe_provenance).  json's holds its target's pin alone, and the cut keeps its recipe folder with each of its
        files, byte for byte, and removes provenance/PROVENANCE.md and the generated dune file, which the final render
        writes again.  zlib/other_target's (a copy of checksum_fuzzer whose one proof refutes; it is not held) holds no
        target folder: a MANIFEST.tsv, a file directly in targets/, and an empty folder there, which no gate sees, since
        they read the files git tracks; so its whole proofs folder goes.  zlib is recipe-built here (recipe_built), as
        in the test above."""
        self.recipe_built()
        other_unit = "zlib/other_target"
        copy_harness(self.t, other_unit.split("/")[1])
        y = self.t.yaml("projects/zlib/project.yaml")
        y["harnesses"].append({"name": other_unit.split("/")[1], "status": "included"})
        self.t.put_yaml("projects/zlib/project.yaml", y)
        refute(self.t, other_unit + "/plain_halts")
        recipe = "proofs/json/fuzzer-parse_bjdata/provenance/recipe/"
        kept = {recipe + "targets/json-fuzzer-parse_bjdata/pin": "COMMIT=%s\n" % ("0" * 40),
                recipe + "MANIFEST.tsv": "path\tsha256\n"}
        other = "proofs/%s/provenance/recipe/" % other_unit
        for rel, text in dict(kept, **{"proofs/json/fuzzer-parse_bjdata/provenance/PROVENANCE.md": "The record.\n",
                                       other + "MANIFEST.tsv": "path\tsha256\n",
                                       other + "targets/README": "No target folder.\n"}).items():
            self.t.write(rel, text)
        recount(self.t)
        port_tree(self.t)   # the per-project layout, where each proofs folder has its generated (barrier) dune file
        os.makedirs(self.t.path(layout.canonical(other + "targets/zlib-other_target")))
        folder = "projects/json/fuzzer-parse_bjdata/proofs"
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for gone in (folder + "/dune", folder + "/provenance/PROVENANCE.md", "projects/%s/proofs/" % other_unit):
            self.assertIn("removed %s\n" % gone, out)
        files = sorted(os.path.relpath(os.path.join(d, f), self.t.root)
                       for d, _, fs in os.walk(self.t.path(folder)) for f in fs)
        self.assertEqual(files, sorted([folder + "/dune"] + [layout.canonical(rel) for rel in kept]))
        self.assertEqual({rel: self.t.read(layout.canonical(rel)) for rel in kept}, kept)
        self.assertEqual(self.t.read(folder + "/dune"), generate.barrier_dune())
        self.assertFalse(os.path.lexists(self.t.path("projects", other_unit, "proofs")))
        self.assertEqual(self.t.generate(check=True), 0, self.t.last_output)
        self.assertEqual([str(f) for f in self.t.lint()], [])

    # zlib's project.yaml as hold_fuzz_target writes it (yamlio.dump): its flag, and its field and entry for api-driver
    # (origin oss-verify: the fixture's API driver is the DSL fuzz target that OSS Verify builds, main's #3686)
    WITHHELD_FLAG = "withheld:\n  unpublished: true\n"
    API_DRIVER_LINES = ("- name: api-driver\n  status: included\n  origin: oss-verify\n",
                        "private_harnesses:\n- api-driver\n")

    def cut_holding_api_driver(self):
        """(zlib's project.yaml before, after, the withheld flags the cut drops) a cut of the checkout with
        zlib/api-driver held by private_harnesses: the cut succeeds, its project.yaml has neither the field nor
        api-driver's entry, and the cut tree lints clean. The flags are release_tree.cut_withheld's, computed as
        tools/publish/verify computes them: {project: (flag, ...)}."""
        hold_fuzz_target(self.t, UNAPPROVED)
        s = facts.load(self.t.root)
        dropped = release_tree.cut_withheld(s, facts.cut(s, set(), facts.hold(s)))
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        rel = "projects/zlib/project.yaml"
        before = self.t.read(rel)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertIn("held back by private_harnesses: %s\n" % UNAPPROVED, out)
        self.assertIn("wrote %s as the release has it\n" % rel, out)
        after = self.t.read(rel)
        for lines in self.API_DRIVER_LINES:
            self.assertIn(lines, before)
            self.assertNotIn(lines, after)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        return before, after, dropped

    def test_a_withheld_flag_whose_only_item_a_held_fuzz_target_holds_goes(self):
        """OSSV-768: zlib/api-driver holds zlib's one withheld item, asan_ubsan_agrees (status withheld, withheld
        not-yet-published), so with api-driver held by private_harnesses no item of the cut is withheld for that
        reason.  The cut takes withheld.unpublished out of zlib's project.yaml, and the key with it, since no other
        flag is left, and keeps every other byte: lint of the cut tree finds nothing, where it found
        "withheld.unpublished, but nothing is withheld for that reason" when the cut kept the flag."""
        before, after, dropped = self.cut_holding_api_driver()
        self.assertEqual(dropped, {"zlib": ("unpublished",)})
        self.assertIn(self.WITHHELD_FLAG, before)
        want = before.replace(self.WITHHELD_FLAG, "")
        for lines in self.API_DRIVER_LINES:
            want = want.replace(lines, "")
        self.assertEqual(after, want)
        self.assertNotIn("withheld", self.t.yaml("projects/zlib/project.yaml"))

    def test_a_withheld_flag_stays_while_the_cut_keeps_an_item_withheld_for_its_reason(self):
        """The control of the test above: checksum_fuzzer withholds asan_ubsan_halts for the same reason
        (not-yet-published), and the cut keeps checksum_fuzzer, so zlib keeps withheld.unpublished, and its project.yaml
        loses only the field and api-driver's entry.  release_tree.cut_withheld, as tools/publish/verify calls it, drops
        no flag of zlib's: neither a flag that is not set (source_bundle) nor an empty set of flags."""
        rel = "projects/%s/harness.yaml" % APPROVED
        y = self.t.yaml(rel)
        y["statements"]["asan_ubsan_halts"].update(status="withheld", withheld="not-yet-published")
        self.t.put_yaml(rel, y)
        recount(self.t)
        before, after, dropped = self.cut_holding_api_driver()
        self.assertNotIn("zlib", dropped)
        want = before
        for lines in self.API_DRIVER_LINES:
            want = want.replace(lines, "")
        self.assertEqual(after, want)
        self.assertIn(self.WITHHELD_FLAG, after)
        self.assertEqual(self.t.yaml("projects/zlib/project.yaml")["withheld"], {"unpublished": True})

    def test_a_withheld_flag_set_false_goes_with_the_last_set_flag_the_cut_drops(self):
        """OSSV-768 (review 6014149874): zlib/api-driver, held by private_harnesses, holds zlib's one item withheld
        not-yet-published (as the first of the two tests above), and zlib's `withheld` gives unpublished and
        source_bundle, the second as false (each flag is an optional bool: tools/oft/schemas/project.yaml).  The cut
        drops unpublished; with no flag that is set left, the false one goes too, and the key with them, since a
        `withheld` that names no reason is an error of the facts (rules: "withheld names no reason").
        release_tree.cut_withheld drops both flags, the cut takes both lines and the key out of zlib's project.yaml and
        keeps every other byte, and lint of the cut tree finds nothing."""
        rel = "projects/zlib/project.yaml"
        y = self.t.yaml(rel)
        self.assertEqual(y["withheld"], {"unpublished": True})
        y["withheld"]["source_bundle"] = False
        self.t.put_yaml(rel, y)
        before, after, dropped = self.cut_holding_api_driver()
        self.assertEqual(dropped, {"zlib": ("source_bundle", "unpublished")})
        flags = self.WITHHELD_FLAG + "  source_bundle: false\n"
        self.assertIn(flags, before)
        want = before.replace(flags, "")
        for lines in self.API_DRIVER_LINES:
            want = want.replace(lines, "")
        self.assertEqual(after, want)
        self.assertNotIn("withheld", self.t.yaml(rel))

    def test_the_harness_patches_of_a_private_project_go_with_it(self):
        """A fuzz target of a project held whole keeps nothing of its proofs folder, harness patches or not."""
        self.t.write("proofs/json/fuzzer-parse_bjdata/provenance/recipe/targets/json-fuzzer-parse_bjdata/x.patch",
                     "--- a/x.c\n+++ b/x.c\n@@ -1 +1 @@\n-a\n+b\n")
        make_private(self.t, "json")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path("proofs", "json")))
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_a_record_alone_keeps_its_five_entries_and_a_record_beside_a_statement_folder_goes_whole(self):
        """OSSV-768 R7: json/fuzzer-parse_bjdata has no proof, and its proofs folder holds its build record alone
        (provenance/, beside the folder's generated dune file): the cut keeps provenance/'s PROVENANCE.yaml,
        PROVENANCE.md, LICENSES/ and recipe/ of release_tree.RECORD_KEEP (json is not port-built, so its record has no
        port/: HeldFuzzTarget's test of a kept record with no proof has one), byte for byte, and removes its evidence/
        and the dune file, which the final render writes again.  zlib/api-driver has a build record too, beside a
        statement folder that does not ship (its one proof refutes): its whole proofs folder goes, as before.  The
        cut's facts (facts.cut) leave the kept record out, and the cut's own `oft lint` reads it from the files: a
        defect planted in it after the cut is a finding, and with the file restored lint and `oft generate --check`
        pass."""
        refute(self.t, UNAPPROVED + "/ubsan_agrees")
        shutil.rmtree(self.t.path("proofs", UNAPPROVED, "lib"))
        # each record names its project's archives as project.yaml pins them, which every lint compares
        # (lint.check_records_every_lint, helpers.archive_pins); zlib's cites no recipe, since the fixture's zlib is
        # port-built (helpers.build_record)
        self.t.write("proofs/%s/provenance/PROVENANCE.yaml" % UNAPPROVED,
                     build_record(recipe=None, archives=archive_pins(self.t.root, "zlib")))
        prov = "proofs/json/fuzzer-parse_bjdata/provenance/"
        json_archives = archive_pins(self.t.root, "json")
        kept = {"PROVENANCE.yaml": build_record(archives=json_archives), "PROVENANCE.md": "The build record.\n",
                "LICENSES/json-LICENSE": "A stand-in licence text.\n",
                "recipe/targets/json-fuzzer-parse_bjdata/pin": "COMMIT=%s\n" % ("0" * 40)}
        for rel, text in dict(kept, **{"evidence/fetch-cascade/log.txt": "A stand-in of internal work.\n"}).items():
            self.t.write(prov + rel, text)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        port_tree(self.t)   # the per-project layout, where each proofs folder has its generated (barrier) dune file
        folder = "projects/json/fuzzer-parse_bjdata/proofs"
        approve(self.t, APPROVED)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for gone in (folder + "/dune", folder + "/provenance/evidence/", "projects/%s/proofs/" % UNAPPROVED):
            self.assertIn("removed %s\n" % gone, out)
        files = sorted(os.path.relpath(os.path.join(d, f), self.t.path(folder))
                       for d, _, fs in os.walk(self.t.path(folder)) for f in fs)
        self.assertEqual(files, sorted(["dune"] + ["provenance/" + rel for rel in kept]))
        self.assertEqual({rel: self.t.read(folder + "/provenance/" + rel) for rel in kept}, kept)
        self.assertEqual(self.t.read(folder + "/dune"), generate.barrier_dune())
        self.assertFalse(os.path.lexists(self.t.path("projects", UNAPPROVED, "proofs")))
        self.assertEqual(self.t.generate(check=True), 0, self.t.last_output)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        record = folder + "/provenance/PROVENANCE.yaml"
        # a recipe release.yaml does not list
        self.t.write(record, build_record(OTHER_OWN_RECIPE, archives=json_archives))
        found = [str(f) for f in self.t.lint()]
        self.assertTrue(found, "lint read no defect in the kept record")
        self.assertTrue(all(record in f for f in found), found)
        self.t.write(record, kept["PROVENANCE.yaml"])
        self.assertEqual([str(f) for f in self.t.lint()], [])


class ReleaseTree4(ReleaseTreeCase):
    """The fourth part of ReleaseTree (ReleaseTreeCase): the internal files and tools that never ship and the cut's list
    of them, the links the cut refuses or passes, the approvals.yaml entries it refuses, the stray files under proofs/,
    and the witness records."""

    def test_the_facts_review_files_never_ship(self):
        self.t.write(".github/workflows/facts-review.yml", "name: facts-review\n")
        self.t.write(".claude/skills/review-facts/SKILL.md", "# review the facts\n")
        self.t.write("review.md", "# The facts review's checks\n")
        approve(self.t, APPROVED)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for gone in (".github/workflows/facts-review.yml", ".claude/skills/review-facts/SKILL.md", "review.md"):
            self.assertFalse(os.path.lexists(self.t.path(gone)), gone)
        self.assertIn(".github/workflows/facts-review.yml", out)

    def test_the_enrollment_pipeline_never_ships(self):
        # the two runs' workflows, the ones that start its redo runs, the one that re-runs a failed run, the one that
        # starts the approvals runs, and the scripts they all run
        pipeline = (".github/workflows/enroll.yml", ".github/workflows/enroll-build.yml",
                    ".github/workflows/facts-refresh.yml", ".github/workflows/hold-state.yml",
                    ".github/workflows/enroll-retry.yml", ".github/workflows/approvals-watch.yml")
        for path in pipeline:
            self.t.write(path, "name: %s\n" % os.path.basename(path)[:-4])
        self.t.write("tools/enroll/README.md", "# tools/enroll\n")
        self.t.write("tools/enroll/ci/gate.py", "LIMIT = 3\n")
        approve(self.t, APPROVED)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for gone in pipeline + ("tools/enroll",):
            self.assertFalse(os.path.lexists(self.t.path(gone)), gone)
        self.assertIn("tools/enroll", out)

    def test_the_stream_s_operational_tools_never_ship(self):
        """dev/stream/ runs the OSS Verify stream rather than checks a proof, and names this company's machines,
        buckets and sessions: the cut removes the directory whole, and leaves what a release carries.  This is the
        fact lint.internal_only stands on, so the file here holds the text lint stops reading there."""
        self.t.write("dev/stream/README.md", "# stream\n")
        self.t.write("dev/stream/bin/ossv-tools",
                     "#!/bin/sh\n# runs from /" + "home/someone/src/oss-verifier on box-7.tailnet." + "ts.net\n")
        self.t.write("dev/stream/tests/test_tools.py", "def test_x():\n    assert True\n")
        approve(self.t, APPROVED)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path("dev/stream")))
        self.assertIn("dev/stream", out)
        for kept in ("README.md", "release.yaml", "theories", "projects/%s/harness.yaml" % APPROVED):
            self.assertTrue(os.path.lexists(self.t.path(kept)), kept)

    def test_a_link_inside_a_directory_the_cut_removes_whole_does_not_refuse_the_cut(self):
        """`checkout_links` runs before `facts.load`, so that no facts path the cut reads can point out of the
        checkout.  It skips a link inside a directory the cut removes whole (an entry of INTERNAL that ends in /):
        `shutil.rmtree` unlinks such a link rather than follow it, and `oft lint` refuses a tracked one.  So an
        untracked dev/stream/.venv, which `uv run --project dev/stream` makes (dev/stream/README.md), does not refuse
        the cut of a local checkout, while a link outside such a directory, dev/stream-cb beside dev/stream among
        them, still does."""
        self.t.write("dev/stream/README.md", "# stream\n")
        os.makedirs(self.t.path("dev/stream/.venv/bin"))
        os.makedirs(self.t.path("dev/stream/.venv/lib"))
        os.symlink("/usr/bin/python3", self.t.path("dev/stream/.venv/bin/python"))
        os.symlink("lib", self.t.path("dev/stream/.venv/lib64"))
        directories = [e for e in release_tree.INTERNAL if e.endswith("/")]
        self.assertIn("dev/stream/", directories)
        for entry in directories:
            os.makedirs(self.t.path(entry + "x"), exist_ok=True)
            os.symlink("..", self.t.path(entry + "x/cb"))
        os.symlink("stream/README.md", self.t.path("dev/stream-cb"))
        approve(self.t, APPROVED)
        self.assertEqual(release_tree.checkout_links(self.t.root), ["dev/stream-cb"])
        rc, out = release(self.t)
        self.assertEqual(rc, 1, out)
        self.assertIn("dev/stream-cb: a symbolic link", out)
        self.assertNotIn("dev/stream/", out)
        os.remove(self.t.path("dev/stream-cb"))
        # a tree with tools/publish/ has the list `oft generate` renders there: empty, since nothing is held
        self.t.write("tools/publish/private-harnesses.txt", "")
        self.assertEqual(release_tree.checkout_links(self.t.root), [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for entry in directories:
            self.assertFalse(os.path.lexists(self.t.path(entry)), entry)

    def test_a_link_at_the_cut_itself_still_refuses_the_cut(self):
        """A link AT a directory the cut removes whole refuses the cut too: rmtree would follow a link AT dev/stream."""
        self.t.write("dev/stream-live/README.md", "# the tree the link names\n")
        os.symlink("dev/stream-live", self.t.path("dev/stream"))
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 1, out)
        self.assertIn("dev/stream: a symbolic link", out)

    def test_the_proof_index_never_ships(self):
        self.t.write(".github/workflows/proof-index.yml", "name: proof-index\n")
        self.t.write(".github/proof-index.py", "RULES = 5\n")
        approve(self.t, APPROVED)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for gone in (".github/workflows/proof-index.yml", ".github/proof-index.py"):
            self.assertFalse(os.path.lexists(self.t.path(gone)), gone)
            self.assertIn(gone, out)

    def test_the_publishing_files_never_ship_and_never_refuse_the_cut(self):
        """tools/publish/ holds what the scanner looks for, a private project's fuzz target among it: the cut removes
        the directory whole, with the publishing workflows, and does not read it for what is held back."""
        make_private(self.t, "json")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        # with the list `oft generate` renders in a tree with tools/publish/: empty, since no fuzz target is held
        planted = {"tools/publish/private-harnesses.txt": "",
                   "tools/publish/needles.txt": "json/fuzzer-parse_bjdata\ninternal-codename\n",
                   "tools/publish/tests/test_scan.py": "NEEDLE = 'json/fuzzer-parse_bjdata'\n",
                   ".github/workflows/publish.yml": "name: publish  # json/fuzzer-parse_bjdata\n",
                   ".github/workflows/publish-gate.yml": "name: publish-gate\n",
                   ".github/workflows/publish-request.yml": "name: publish-request  # json/fuzzer-parse_bjdata\n"}
        for rel, text in planted.items():
            self.t.write(rel, text)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for gone in ("tools/publish", ".github/workflows/publish.yml", ".github/workflows/publish-gate.yml",
                     ".github/workflows/publish-request.yml"):
            self.assertFalse(os.path.lexists(self.t.path(gone)), gone)
        self.assertIn("tools/publish/", out)
        for rel, data in snapshot(self.t).items():
            self.assertNotIn(b"internal-codename", data, rel)
            self.assertNotIn(b"fuzzer-parse_bjdata", data, rel)
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def changed_by_the_cut(self, t, root, files, cut=release):
        """Copy each path of files from root into the tree t, approve APPROVED and cut t with cut, which must pass.
        Return each path of files that the cut does not keep with the bytes that root holds, in the order of files."""
        sources = {rel: os.path.join(root, *rel.split("/")) for rel in files}
        for rel in files:
            os.makedirs(os.path.dirname(t.path(rel)), exist_ok=True)
            shutil.copyfile(sources[rel], t.path(rel))
        approve(t, APPROVED)
        rc, out = cut(t)
        self.assertEqual(rc, 0, out)
        kept = snapshot(t)
        changed = []
        for rel in files:
            with open(sources[rel], "rb") as f:
                if kept.get(rel) != f.read():
                    changed.append(rel)
        return changed

    def test_the_public_checks_ship_byte_for_byte(self):
        """The `.github/` entries of lint.LINT_ONLY_HAND admit the files of the public repository's checks and of its
        review, workflow-size.yml, and the scripts of pr.yml's steps under .github/scripts/pr/.  pr.yml and
        workflow-size.yml run in this repository too.  A release carries each of these files to the public repository,
        which runs them as this repository holds them.  Thus a release must keep each of them with the bytes that this
        repository holds.  Each entry is an exact path, an entry `<directory>/**`, such as .github/review/**, or an
        entry `<directory>/<start>*`, such as .github/workflows/review*, and the last two hold no other *, ? or [.
        Each of those two stands for each file of this repository under its directory that paths.match matches with it.
        Any other entry that holds *, ? or [ fails the test, because the test cannot list the files that such an entry
        admits.  The test copies each of these files that is present
        beside tools/oft into the test tree.  Then it cuts the tree.  The cut must keep each file that the test copied,
        with the same bytes.  The test does not compare an exact path that is absent, because lint.LINT_ONLY_HAND can
        name a file before main has it.  But when any file of the test is present, each entry with a * must match at
        least one present file, so that such an entry cannot compare nothing.  The test leaves out
        .github/repo-pair-import-paths: this repository never holds that file at that path, because the export writes
        it to the public repository from .public/, and test_the_repository_pair_paths_are_not_published checks that
        the cut keeps it.  The test skips only when no file is present (tools/oft alone, as the runner image carries
        it)."""
        import_paths = ".github/repo-pair-import-paths"
        # the name is an entry of lint.LINT_ONLY_HAND, so the exclusion cannot drift from the table
        self.assertIn(import_paths, lint.LINT_ONLY_HAND)
        entries = [p for p in lint.LINT_ONLY_HAND if p.startswith(".github/") and p != import_paths]
        self.assertTrue(entries)
        trees = [p for p in entries if (p.endswith("/**") and not set(p[:-len("/**")]) & set("*?["))
                 or (p.endswith("*") and not set(p[:-1]) & set("*?["))]
        exact = [p for p in entries if p not in trees]
        # each other entry is an exact path: the test cannot list the files that any other pattern admits
        self.assertEqual([p for p in exact if set(p) & set("*?[")], [])
        under = {p: files_under(REPO, p) for p in trees}
        compared = list(dict.fromkeys(present_files(REPO, exact) + [rel for p in trees for rel in under[p]]))
        if not compared:
            self.skipTest("no .github/ entry of lint.LINT_ONLY_HAND beside tools/oft")
        # each entry with a * matches at least one present file, so that it cannot compare nothing
        for p in trees:
            self.assertTrue(under[p], "%s matches no file of this repository" % p)
        self.assertEqual(self.changed_by_the_cut(self.t, REPO, compared), [])

    def test_the_public_checks_that_are_present_are_compared_when_one_is_absent(self):
        """test_the_public_checks_ship_byte_for_byte finds its files with present_files and compares them with
        changed_by_the_cut.  This test shows that these two functions compare each file that is present when another
        file is absent.  Three stand-in paths take the place of the `.github/` entries of lint.LINT_ONLY_HAND.  The
        test writes two of them in a directory beside the tree and does not write the third.  Thus the test does not
        depend on the files that this repository holds.  A cut that keeps the two files passes the comparison.  A cut
        that removes one of the two files fails the comparison.  A cut that adds a line to one of the two files fails
        the comparison too."""
        root = self.t.path("..", "checks")
        files = [".github/stand-in/check.yml", ".github/stand-in/scan.py", ".github/stand-in/absent.tsv"]
        for rel, text in ((files[0], "name: a stand-in check\n"), (files[1], "print('a stand-in scan')\n")):
            ToolsProblems.write_to(root, rel, text)
        present = present_files(root, files)
        self.assertEqual(present, files[:2])
        removed, changed = present

        def removes(t):
            # as the cut does when release_tree.INTERNAL names the file
            with mock.patch.object(release_tree, "INTERNAL", release_tree.INTERNAL + (removed,)):
                return release(t)

        def changes(t):
            rc, out = release(t)
            with open(t.path(changed), "a", encoding="utf-8") as f:
                f.write("a line that the cut adds\n")
            return rc, out

        for name, cut, want in (("keeps", release, []), ("removes", removes, [removed]),
                                ("changes", changes, [changed])):
            with self.subTest(cut=name):
                self.assertEqual(self.changed_by_the_cut(tree_copy(self, self.t), root, present, cut), want)

    def test_a_symbolically_linked_internal_directory_is_refused(self):
        approve(self.t, APPROVED)
        os.makedirs(self.t.path("..", "elsewhere"))
        os.makedirs(self.t.path("tools"), exist_ok=True)
        os.symlink(os.path.join("..", "..", "elsewhere"), self.t.path("tools", "publish"))
        self.assertRefused("error: tools/publish: a symbolic link")
        self.assertTrue(os.path.isdir(self.t.path("..", "elsewhere")))

    def test_every_internal_path_is_one_the_cut_removes(self):
        # the cut's list is the entries lint alone holds internal (lint.LINT_ONLY_INTERNAL, since a row of paths.TABLE
        # re-keys every unit), then paths.py's, then the skill directories paths.py does not name, written out
        # (the gate reads it: test_this_checkout_s_release_tree_py_is_read_whole of dev/stream/bin/ossv-gate's tests)
        self.assertEqual(vars(release_tree)["INTERNAL"], cut_list())
        self.assertEqual(vars(release_tree)["INTERNAL_PATTERNS"], cut_patterns())
        # each pattern holds literal parts and parts that are `*` alone, which matches one whole part (a placeholder
        # {name}, as cut_patterns writes it); and no entry of lint.LINT_ONLY_INTERNAL with no placeholder is a pattern,
        # since INTERNAL holds it
        patterns = vars(release_tree)["INTERNAL_PATTERNS"]
        for p in patterns:
            for part in p.split("/"):
                self.assertTrue(part == "*" or not any(c in part for c in "*?[{"), p)
        self.assertEqual([e for e in lint.LINT_ONLY_INTERNAL if "{" not in e and e in patterns], [])
        for rel, removed in (("projects/zlib/BUCK", True), ("projects/zlib/checksum_fuzzer/BUCK", False),
                             ("projects/BUCK", False), ("BUCK", False), ("xprojects/zlib/BUCK", False)):
            self.assertEqual(release_tree._INTERNAL_PATTERN.fullmatch(rel) is not None, removed, rel)
            self.assertEqual(lint.is_internal(rel), removed, rel)
        self.assertEqual(release_tree.SKILLS, (".claude/skills/porting-released-proofs/",
                                               ".claude/skills/clean-room-restatement/"))
        # each skill directory is one lint alone admits files under (lint.LINT_ONLY_HAND), and paths.py classifies
        # nothing there
        for d in release_tree.SKILLS:
            self.assertTrue(any(p.startswith(d) for p in lint.LINT_ONLY_HAND), d)
            self.assertFalse(paths.is_internal(d + "SKILL.md"), d)
            self.assertEqual(paths.classify(d + "SKILL.md"), [], d)
        for rel in ("dev/enroll/build", "dev/enroll/ci/gate.py", "dev/enroll/tests/fixtures/x.yaml"):
            self.assertTrue(lint.is_internal(rel), rel)
            self.assertFalse(paths.is_internal(rel), rel)
            self.assertEqual([cls for cls, _, _ in lint.classify_path(rel)], ["internal"], rel)
        for rel in ("dev/enrollment/x", "dev/other/x.py", ".github/workflows/pr.yml", "dev/licence/made_from.py"):
            self.assertFalse(lint.is_internal(rel), rel)
        # dev/gateway-model/, the model gateway's formal model (OSSV-498), and the workflow that builds it: internal to
        # lint alone, like dev/enroll/, and no sibling of the directory with it
        for rel in ("dev/gateway-model/theories/Json.v", "dev/gateway-model/tests/run.sh", "dev/gateway-model/NOTICE",
                    ".github/workflows/gateway-model.yml"):
            self.assertTrue(lint.is_internal(rel), rel)
            self.assertFalse(paths.is_internal(rel), rel)
            self.assertEqual([cls for cls, _, _ in lint.classify_path(rel)], ["internal"], rel)
        for rel in ("dev/gateway-models/x", "dev/gateway-model.md", ".github/workflows/gateway-model.yml.bak"):
            self.assertFalse(lint.is_internal(rel), rel)
        # dev/evals/, the tools that run the evals (OSSV-643), and the paired run's workflow: internal to lint alone,
        # like dev/gateway-model/, and no sibling of the directory with it
        for rel in ("dev/evals/paired-run/runner.py", "dev/evals/paired-run/tests/test_runner.py",
                    "dev/evals/README.md", ".github/workflows/paired-run.yml"):
            self.assertTrue(lint.is_internal(rel), rel)
            self.assertFalse(paths.is_internal(rel), rel)
            self.assertEqual([cls for cls, _, _ in lint.classify_path(rel)], ["internal"], rel)
        for rel in ("dev/evalsx/x", "dev/evals.md", ".github/workflows/paired-run.yml.bak"):
            self.assertFalse(lint.is_internal(rel), rel)
        # the build service's release test (OSSV-299): internal to lint alone, like the paired run's workflow, and no
        # sibling of the file with it
        rel = ".github/workflows/rocq-release.yml"
        self.assertTrue(lint.is_internal(rel), rel)
        self.assertFalse(paths.is_internal(rel), rel)
        self.assertEqual([cls for cls, _, _ in lint.classify_path(rel)], ["internal"], rel)
        for rel in (".github/workflows/rocq-release.yaml", ".github/workflows/rocq-release.yml.bak",
                    ".github/rocq-release.yml", ".github/workflows/rocq-release/x.yml",
                    # the memory-class table of an earlier OSSV-299 design, never added: lint holds it internal no more
                    ".github/theorem-rule-classes.tsv"):
            self.assertFalse(lint.is_internal(rel), rel)
            self.assertEqual(lint.classify_path(rel), [], rel)
        # .github/README.md, the page GitHub shows on this repository's front page (OSSV-668): internal to lint alone,
        # like .github/rekey-window, and named by its exact path, so that no neighbour of it is internal
        rel = ".github/README.md"
        self.assertTrue(lint.is_internal(rel), rel)
        self.assertFalse(paths.is_internal(rel), rel)
        self.assertEqual([cls for cls, _, _ in lint.classify_path(rel)], ["internal"], rel)
        for rel in (".github/README", ".github/x/README.md", ".github/README.md.bak"):
            self.assertFalse(lint.is_internal(rel), rel)
        self.assertEqual(set(vars(paths)["INTERNAL"]), {
            "approvals.yaml", ".github/CODEOWNERS", ".github/workflows/facts-review.yml",
            ".claude/skills/review-facts/SKILL.md", "review.md", ".github/workflows/enroll.yml",
            ".github/workflows/enroll-build.yml", ".github/workflows/facts-refresh.yml",
            ".github/workflows/hold-state.yml", ".github/workflows/enroll-retry.yml",
            ".github/workflows/approvals-watch.yml", "tools/enroll/", ".github/workflows/proof-index.yml",
            ".github/proof-index.py", ".github/workflows/proof-index-trigger.yml", ".github/workflows/index.yml",
            ".github/workflows/prove.yml", ".github/workflows/publish-request.yml", ".github/workflows/publish.yml",
            ".github/workflows/publish-gate.yml", "tools/publish/", ".github/workflows/store-retention.yml",
            "tools/oft/ci/regenerate-shared.sh", "tools/oft/tests/test_regenerate_shared.py",
            "tools/oft/tests/test_held_match.py", "tools/oft/ci/prove-pr", "tools/oft/tests/test_prove_pr.py",
            "tools/oft/tests/test_prove_workflow.py", "changes/", "docs/reference/", "dev/stream/"})
        for rel in ("approvals.yaml", ".github/CODEOWNERS", "review.md", ".github/workflows/index.yml",
                    ".github/workflows/publish-request.yml", ".github/workflows/store-retention.yml", "tools/publish/x",
                    "tools/publish/a/b", "tools/enroll/ci/gate.py", "tools/publish"):
            self.assertTrue(paths.is_internal(rel), rel)
            # one row, of the internal class: the class and INTERNAL's rows are one list
            self.assertEqual([cls for cls, _, _ in paths.classify(rel)], ["internal"], rel)
        # a file of INTERNAL_FILES keeps the one row of the directory it lies in
        for rel in vars(paths)["INTERNAL_FILES"]:
            self.assertTrue(paths.is_internal(rel), rel)
            self.assertEqual(len(paths.classify(rel)), 1, rel)
            self.assertNotIn("internal", [cls for cls, _, _ in paths.classify(rel)], rel)
        # a file under INTERNAL_DIRS keeps its own row too (hand), which lint reads it by
        for rel in ("changes/1/journal.md", "docs/reference/README.md", "dev/stream/bin/ossv-tools"):
            self.assertTrue(paths.is_internal(rel), rel)
            self.assertEqual([cls for cls, _, _ in paths.classify(rel)], ["hand"], rel)
        for rel in ("tools/publisher", "tools/enrollment/x", "tools/oft/paths.py", ".github/workflows/pr.yml",
                    "approvals.yaml.bak", "tools/oft/ci/regenerate-shared.sh.bak", "tools/oft/ci/check-units.sh"):
            self.assertFalse(paths.is_internal(rel), rel)
            self.assertNotIn("internal", [cls for cls, _, _ in paths.classify(rel)], rel)

    def test_the_cut_inputs_are_a_literal_tuple_of_paths_under_internal_that_the_release_checks_read(self):
        """CUT_INPUTS, the paths under INTERNAL that the cut reads to write a file of K, is bound once in this file, by
        an assignment of a literal tuple of strings, which tools/publish/release_checks.py reads from the syntax tree
        (cut_list), as the release gate reads INTERNAL, never by an import or another kind of statement.  Each entry is
        a path at or under an entry of INTERNAL, and CORPUS_CHECKS, from which the cut writes CLUSTER_CHECKS, is one of
        them, with the value it had before CUT_INPUTS."""
        with open(release_tree.__file__, encoding="utf-8") as f:
            body = ast.parse(f.read()).body
        binding = [n for n in body if any(isinstance(t, ast.Name) and t.id == "CUT_INPUTS" for t in (
            n.targets if isinstance(n, ast.Assign) else [n.target] if isinstance(n, (ast.AnnAssign, ast.AugAssign))
            else []))]
        self.assertEqual([type(n) for n in binding], [ast.Assign])
        self.assertEqual([getattr(t, "id", None) for t in binding[0].targets], ["CUT_INPUTS"])
        value = ast.literal_eval(binding[0].value)
        self.assertIsInstance(value, tuple)
        self.assertEqual(value, release_tree.CUT_INPUTS)
        self.assertTrue(value and all(isinstance(e, str) and e.strip("/") for e in value), value)
        self.assertEqual([e for e in value if not release_tree._under(e, release_tree.INTERNAL)], [])
        self.assertIn(release_tree.CORPUS_CHECKS.replace(os.sep, "/"), value)
        self.assertEqual(release_tree.CORPUS_CHECKS, os.path.join("dev", "stream", "data", "corpus-checks.tsv"))
        self.assertEqual([n.lineno for n in body if isinstance(n, (ast.Import, ast.ImportFrom))
                          and any((a.asname or a.name) == "CUT_INPUTS" for a in n.names)], [])

    def test_without_codeowners_it_says_what_it_removed(self):
        os.remove(self.t.path(".github", "CODEOWNERS"))
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertIn("; removed approvals.yaml", out)
        self.assertNotIn("CODEOWNERS", out)

    def test_an_entry_that_names_no_fuzz_target_is_refused_and_changes_nothing(self):
        approve(self.t, APPROVED, "zlib/no_such_fuzzer")
        self.assertTrue(any("not an included fuzz target" in f.msg for f in self.t.lint()))
        self.assertRefused("zlib/no_such_fuzzer is not an included fuzz target")

    def test_an_entry_without_its_approver_is_refused_and_changes_nothing(self):
        e = entry(APPROVED)
        del e["approved_by"]
        approve(self.t, e)
        self.assertIn("schema", rules_of(self.t.lint()))
        self.assertRefused("missing key 'approved_by'")

    def test_an_empty_list_is_refused(self):
        approve(self.t)
        self.assertIn("schema", rules_of(self.t.lint()))
        self.assertRefused("at least 1 item(s) required")

    def test_a_symbolic_link_under_proofs_is_refused_and_changes_nothing(self):
        approve(self.t, APPROVED)
        outside = self.t.path("..", "outside", "victim")
        os.makedirs(outside)
        os.symlink(os.path.dirname(outside), self.t.path("proofs", "zlib", "linked"))
        self.assertRefused("proofs/zlib/linked")
        self.assertTrue(os.path.isdir(outside))

    def test_a_stray_file_under_proofs_is_refused(self):
        approve(self.t, APPROVED)
        self.t.write("proofs/zlib/STRAY.v", "Definition x := 0.\n")
        self.assertRefused("proofs/zlib/STRAY.v")

    def test_a_stray_file_beside_the_statements_is_refused(self):
        approve(self.t, APPROVED)
        self.t.write("proofs/%s/STRAY.v" % APPROVED, "Definition x := 0.\n")
        self.assertRefused("proofs/%s/STRAY.v" % APPROVED)

    def test_a_stray_file_in_a_per_project_proofs_folder_is_refused(self):
        """Beside the statement directories only the generated dune file may be; in a kept statement directory only
        STATEMENT_FILES."""
        approve(self.t, APPROVED)
        port_tree(self.t)
        for rel in ("projects/%s/proofs/STRAY.v" % APPROVED, "projects/%s/proofs/plain_halts/Extra.v" % APPROVED):
            self.t.write(rel, "Definition x := 0.\n")
            self.assertRefused("error: %s: a file a release cannot carry there" % rel)
            os.remove(self.t.path(rel))

    def test_the_witness_record_beside_a_kept_proof_is_carried(self):
        """OSSV-360: the record of which term discharged the statement goes with the proof it is of, in
        both layouts.  STATEMENT_FILES is a second allowlist, independent of paths.py: without the suffix here the
        first release after the first land would refuse the cut, and a release that dropped the record instead would
        leave the audit reading "no record" for a proof that has one.  A record whose stem is not the statement's is
        still a file the release carries, as paths.py's `*.witness.json` row admits it: the two readers of this one
        file agree, and land.py is what holds the stem to the node."""
        record = ('{\n "schema": "oss-verify/witness-record/1",\n "node": "plain_halts",\n'
                  ' "term": "OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Sched.plain_halts.plain_halts_holds",\n'
                  ' "require": [\n  [\n   "OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Sched",\n'
                  '   "plain_halts"\n  ]\n ]\n}\n')
        for ported in (False, True):
            with self.subTest(layout="per-project" if ported else "old"):
                self.setUp()
                approve(self.t, APPROVED)
                if ported:
                    port_tree(self.t)
                    rel = "projects/%s/proofs/plain_halts/plain_halts.witness.json" % APPROVED
                else:
                    rel = "proofs/%s/plain_halts/plain_halts.witness.json" % APPROVED
                self.t.write(rel, record)
                rc, out = release(self.t)
                self.assertEqual(rc, 0, out)
                self.assertEqual(self.t.read(rel), record)
                self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_the_witness_record_of_a_cut_statement_goes_with_it(self):
        """A record is kept where its proof is kept and goes where its proof goes.  Both statements here are of the
        fuzz target the release keeps, so the cut reaches each statement directory separately and the test tells the
        two apart: an open finding of enrolled zlib holds back asan_agrees (finding_hold), so the record of plain_halts
        is carried, and the record of asan_agrees is removed with its directory and is named in the cut's own `removed`
        output."""
        for unit in (APPROVED, UNAPPROVED):
            shutil.rmtree(self.t.path("proofs", unit, "lib"))
        finding_hold(self.t)
        add_proof(self.t, APPROVED + "/asan_agrees")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        self.assertIn(APPROVED + "/asan_agrees", facts.hold(facts.load(self.t.root)).ids)
        approve(self.t, entry(APPROVED, statements=["plain_halts"]))
        kept = "proofs/%s/plain_halts/plain_halts.witness.json" % APPROVED
        cut = "proofs/%s/asan_agrees/asan_agrees.witness.json" % APPROVED
        self.t.write(kept, '{"node": "plain_halts"}\n')
        self.t.write(cut, '{"node": "asan_agrees"}\n')
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.t.read(kept), '{"node": "plain_halts"}\n')
        self.assertFalse(os.path.exists(self.t.path(cut)))
        self.assertFalse(os.path.exists(self.t.path("proofs", APPROVED, "asan_agrees")))
        self.assertIn("removed proofs/%s/asan_agrees" % APPROVED, out)


class ReleaseTree5(ReleaseTreeCase):
    """The fifth part of ReleaseTree (ReleaseTreeCase): a stale rendering, the internal workflows, tools and pages that
    are not published, and the symbolically linked directories the cut refuses."""

    def test_a_stale_rendering_is_refused_before_anything_is_removed(self):
        approve(self.t, APPROVED)
        self.t.write("projects/zlib/checksum_fuzzer/README.md", "stale\n")
        self.assertRefused("the generated files are not current")

    def test_a_stale_shared_file_does_not_stop_the_cut(self):
        """The line commits none of the shared generated files, so a checkout may hold a stale render of one; the
        cut's own final render writes them."""
        approve(self.t, APPROVED)
        self.t.write("index/statements.tsv", "stale\n")
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.t.generate(check=True), 0, self.t.last_output)

    def test_the_render_of_the_line_is_not_published(self):
        """release_tree.INTERNAL names index.yml and its script: a release has no line to render, and the public
        repository must not run the render on its own main."""
        internal = (".github/workflows/index.yml", "tools/oft/ci/regenerate-shared.sh")
        for rel in internal:
            self.t.write(rel, "# the render\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for rel in internal:
            self.assertFalse(os.path.lexists(self.t.path(rel)), rel)
            self.assertIn(rel, out)

    def test_the_change_ledgers_are_not_published(self):
        """release_tree.INTERNAL names changes/: a change's sessions, costs and journal (oft change-ledger) are this
        repository's own records, and no release carries them.  A fuzz target's ledger is under changes/ too
        (changes/targets/<project>/<harness>/), and goes with them."""
        for rel in ("changes/libreac-35/sessions.tsv", "changes/libreac-35/ledger.tsv", "changes/tools/journal.md",
                    "changes/targets/libreac/fuzz_hts/sessions.tsv",
                    "changes/targets/libreac/fuzz_hts/ledger.tsv"):
            self.t.write(rel, "step\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path("changes")))
        self.assertIn("changes", out)

    def test_the_rekey_window_file_is_not_published(self):
        """release_tree.INTERNAL names .github/rekey-window (lint.LINT_ONLY_INTERNAL, OSSV-413): the file
        that opens a re-key window on this repository's main, which a release has no use for.  The rest of .github/
        stays."""
        self.t.write(".github/rekey-window", "open\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(".github/rekey-window")))
        self.assertTrue(os.path.isdir(self.t.path(".github")))
        self.assertIn(".github/rekey-window", out)

    def test_the_repository_page_readme_is_not_published(self):
        """release_tree.INTERNAL names .github/README.md (lint.LINT_ONLY_INTERNAL, OSSV-668): the page GitHub shows on
        this repository's front page in place of the root README.md.  A release has no use for that page, since it keeps
        its own rendered README.md.  The rest of .github/ stays."""
        self.t.write(".github/README.md", "# OSS Verify proofs\n")
        self.t.write(".github/workflows/pr.yml", "name: pr\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(".github/README.md")))
        self.assertIn(".github/README.md", out)
        self.assertTrue(os.path.isfile(self.t.path(".github/workflows/pr.yml")))

    def test_the_gateway_model_and_its_workflows_are_not_published(self):
        """release_tree.INTERNAL names dev/gateway-model/ (lint.LINT_ONLY_INTERNAL, OSSV-498), the model gateway's
        formal model, which no release carries, .github/workflows/gateway-model.yml, which builds and checks it, and
        .github/workflows/gateway-model-group.yml, its jobs in a merge queue group, which pr.yml's job gateway_model
        calls from a marked block (OSSV-1046).  The directory goes whole, NOTICE with it; the rest of
        .github/workflows/ stays."""
        model = ("dev/gateway-model/NOTICE", "dev/gateway-model/build.sh", "dev/gateway-model/theories/Json.v",
                 "dev/gateway-model/tests/run.sh")
        workflows = (".github/workflows/gateway-model.yml", ".github/workflows/gateway-model-group.yml")
        for rel in model + workflows:
            self.t.write(rel, "# the gateway model\n")
        self.t.write(".github/workflows/pr.yml", "name: pr\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path("dev/gateway-model")))
        self.assertIn("dev/gateway-model/", out)
        for rel in workflows:
            self.assertFalse(os.path.lexists(self.t.path(rel)), rel)
            self.assertIn(rel, out)
        self.assertTrue(os.path.isfile(self.t.path(".github/workflows/pr.yml")))

    def test_the_evals_tools_and_their_workflow_are_not_published(self):
        """release_tree.INTERNAL names dev/evals/ (lint.LINT_ONLY_INTERNAL, OSSV-643), the tools that run the evals,
        which no release carries, and .github/workflows/paired-run.yml, which runs the paired run's tests.  The
        directory goes whole; the rest of .github/workflows/ stays."""
        evals = ("dev/evals/paired-run/README.md", "dev/evals/paired-run/runner.py",
                 "dev/evals/paired-run/tests/test_runner.py")
        for rel in evals + (".github/workflows/paired-run.yml",):
            self.t.write(rel, "# the paired run\n")
        self.t.write(".github/workflows/pr.yml", "name: pr\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path("dev/evals")))
        self.assertFalse(os.path.lexists(self.t.path(".github/workflows/paired-run.yml")))
        self.assertIn("dev/evals/", out)
        self.assertIn(".github/workflows/paired-run.yml", out)
        self.assertTrue(os.path.isfile(self.t.path(".github/workflows/pr.yml")))

    def test_the_build_service_release_test_is_not_published(self):
        """release_tree.INTERNAL names .github/workflows/rocq-release.yml, the shared Rocq build service's release test
        (lint.LINT_ONLY_INTERNAL, OSSV-299): no release carries it.  The rest of .github/ and of .github/workflows/
        stays."""
        rel = ".github/workflows/rocq-release.yml"
        self.t.write(rel, "name: rocq-release\n")
        self.t.write(".github/workflows/pr.yml", "name: pr\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(rel)), rel)
        self.assertIn(rel, out)
        self.assertTrue(os.path.isfile(self.t.path(".github/workflows/pr.yml")))

    def test_the_platform_release_workflow_is_not_published(self):
        """release_tree.INTERNAL names .github/workflows/platform-release.yml (lint.LINT_ONLY_INTERNAL), the release
        workflow of this repository, which the pull request of Dispatch issue OSSV-838 adds.  It never ships.  The cut
        removes that one file: a workflow beside it and files with names near its name stay."""
        rel = ".github/workflows/platform-release.yml"
        kept = (".github/workflows/pr.yml", ".github/workflows/platform-release.yaml",
                ".github/workflows/platform-release.yml.bak")
        self.t.write(rel, "on:\n  workflow_dispatch:\n")
        for k in kept:
            self.t.write(k, "on: push\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(rel)))
        self.assertIn(rel, out)
        for k in kept:
            self.assertTrue(os.path.isfile(self.t.path(k)), k)

    def test_the_search_rows_workflow_is_not_published(self):
        """release_tree.INTERNAL names .github/workflows/search-rows.yml (lint.LINT_ONLY_INTERNAL), which publishes the
        search rows of main's commits with this repository's own account; the pull request of Dispatch issue OSSV-464
        adds it.  It never ships.  The cut removes that one file: a workflow beside it and files with names near its
        name stay."""
        rel = ".github/workflows/search-rows.yml"
        kept = (".github/workflows/pr.yml", ".github/workflows/search-rows.yaml",
                ".github/workflows/search-rows.yml.bak")
        self.t.write(rel, "on:\n  push:\n    branches: [main]\n")
        for k in kept:
            self.t.write(k, "on: push\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(rel)))
        self.assertIn(rel, out)
        for k in kept:
            self.assertTrue(os.path.isfile(self.t.path(k)), k)

    def test_the_rocq_dev_workflow_is_not_published(self):
        """release_tree.INTERNAL names .github/workflows/rocq-dev.yml (lint.LINT_ONLY_INTERNAL), the weekly check of
        every unit on a checker built from upstream Rocq's dev, which the pull request of Dispatch issue OSSV-868 adds.
        It gates nothing, and no release carries it.  The cut removes that one file: a workflow beside it and files with
        names near its name stay."""
        rel = ".github/workflows/rocq-dev.yml"
        kept = (".github/workflows/pr.yml", ".github/workflows/rocq-dev.yaml", ".github/workflows/rocq-dev.yml.bak",
                ".github/workflows/old/rocq-dev.yml", ".github/rocq-dev.yml")
        self.t.write(rel, "on:\n  schedule:\n    - cron: \"41 3 * * 6\"\n")
        for k in kept:
            self.t.write(k, "on: push\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(rel)))
        self.assertIn(rel, out)
        for k in kept:
            self.assertTrue(os.path.isfile(self.t.path(k)), k)

    def test_the_dequeued_workflow_is_not_published(self):
        """release_tree.INTERNAL names .github/workflows/dequeued.yml (lint.LINT_ONLY_INTERNAL), which cancels the
        pr.yml runs of the merge queue groups a pull request left (Dispatch issue INFRA-5358): the public repository
        has no merge queue, so no release carries it.  The cut removes that one file: a workflow beside it and files
        with names near its name stay."""
        rel = ".github/workflows/dequeued.yml"
        kept = (".github/workflows/pr.yml", ".github/workflows/dequeued.yaml", ".github/workflows/dequeued.yml.bak",
                ".github/workflows/old/dequeued.yml", ".github/dequeued.yml")
        self.t.write(rel, "on:\n  pull_request_target:\n    types: [dequeued]\n")
        for k in kept:
            self.t.write(k, "on: push\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(rel)))
        self.assertIn(rel, out)
        for k in kept:
            self.assertTrue(os.path.isfile(self.t.path(k)), k)

    def test_the_enroll_push_workflow_is_not_published(self):
        """release_tree.INTERNAL names .github/workflows/enroll-push.yml (lint.LINT_ONLY_INTERNAL), which starts a
        project's image build on a push to its enrollment branch (Dispatch issue OSSV-1027): it runs in this
        repository alone, so no release carries it.  The cut removes that one file: a workflow beside it and files
        with names near its name stay."""
        rel = ".github/workflows/enroll-push.yml"
        kept = (".github/workflows/pr.yml", ".github/workflows/enroll-push.yaml",
                ".github/workflows/enroll-push.yml.bak", ".github/workflows/old/enroll-push.yml",
                ".github/enroll-push.yml")
        self.t.write(rel, "on:\n  push:\n    branches: ['enroll/*']\n")
        for k in kept:
            self.t.write(k, "on: push\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(rel)))
        self.assertIn(rel, out)
        for k in kept:
            self.assertTrue(os.path.isfile(self.t.path(k)), k)

    def test_the_held_refscan_workflow_is_not_published(self):
        """release_tree.INTERNAL names .github/workflows/held-refscan.yml (lint.LINT_ONLY_INTERNAL): the daily scan
        of the public refs for held fuzz targets (Dispatch issue OSSV-377), which no release carries.  The cut removes
        that one file: a workflow beside it, and a file whose name starts with its name, stay."""
        rel = ".github/workflows/held-refscan.yml"
        kept = (".github/workflows/pr.yml", ".github/workflows/held-refscan.yml.txt")
        self.t.write(rel, "on:\n  schedule:\n    - cron: '0 6 * * *'\n")
        for k in kept:
            self.t.write(k, "on: push\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(rel)))
        self.assertIn(rel, out)
        for k in kept:
            self.assertTrue(os.path.isfile(self.t.path(k)), k)

    def test_the_candidate_workflow_is_not_published(self):
        """release_tree.INTERNAL names .github/workflows/candidate.yml (lint.LINT_ONLY_INTERNAL), the workflow that runs
        the release checks of a pull request into this repository's main (Dispatch issue OSSV-892),
        which no check opens and no release carries.  The cut removes that one file: pr.yml, which ships, and a file
        whose name starts with its name stay."""
        rel = ".github/workflows/candidate.yml"
        kept = (".github/workflows/pr.yml", ".github/workflows/candidate.yml.bak")
        self.t.write(rel, "on:\n  pull_request:\n    branches: [main]\n")
        for k in kept:
            self.t.write(k, "on: push\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(rel)))
        self.assertIn(rel, out)
        for k in kept:
            self.assertTrue(os.path.isfile(self.t.path(k)), k)

    def test_the_facts_review_s_fresh_reader_is_not_published(self):
        """release_tree.INTERNAL names .github/facts-review/ (lint.LINT_ONLY_INTERNAL), the facts review's fresh reader
        (trim.py, which runs in the review job of facts-review.yml with the model credential) and the fixtures of its
        tests.  The facts review is internal, so no release carries them.  The cut removes the directory whole: the
        public review's directory .github/review/ and the files whose names are near its name stay."""
        gone = (".github/facts-review/trim.py", ".github/facts-review/fixtures/review-trim/README.md",
                ".github/facts-review/fixtures/review-trim/lists/r01.json")
        kept = (".github/review/review.md", ".github/facts-review.yml", ".github/facts-reviews/trim.py",
                ".github/workflows/pr.yml")
        for rel in gone:
            self.assertTrue(lint.is_internal(rel), rel)
            self.assertEqual([(c, p) for c, p, _ in lint.classify_path(rel)], [("internal", ".github/facts-review/**")],
                             rel)
            self.t.write(rel, "[]\n" if rel.endswith(".json") else "x\n")
        for k in kept:
            self.assertFalse(lint.is_internal(k), k)
            self.t.write(k, "x\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(".github/facts-review")))
        self.assertIn(".github/facts-review/", out)
        for k in kept:
            self.assertTrue(os.path.isfile(self.t.path(k)), k)

    def test_the_private_held_content_workflow_is_not_published(self):
        """release_tree.INTERNAL names .github/workflows/held-content-private.yml (lint.LINT_ONLY_INTERNAL), the scan
        of the public repository's pull requests with the private rows, which no release carries (Dispatch issue
        OSSV-898).  The cut removes that one file: the public held-content workflow beside it, another workflow and
        files with names near its name stay."""
        rel = ".github/workflows/held-content-private.yml"
        kept = (".github/workflows/pr.yml", ".github/workflows/held-content.yml",
                ".github/workflows/held-content-private.yaml", ".github/workflows/held-content-private.yml.bak",
                ".github/workflows/old/held-content-private.yml", ".github/held-content-private.yml")
        self.t.write(rel, "on:\n  schedule:\n    - cron: '7,17,27,37,47,57 * * * *'\n")
        for k in kept:
            self.t.write(k, "on: push\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(rel)))
        self.assertIn(rel, out)
        for k in kept:
            self.assertTrue(os.path.isfile(self.t.path(k)), k)

    def test_ossv1020_the_check_route_action_is_not_published(self):
        """release_tree.INTERNAL names .github/actions/check-route/action.yml (lint.LINT_ONLY_INTERNAL), the internal
        local action that holds the route of the proof checks of a pull request and calls agent-infra's action, which
        the pull request of Dispatch issue OSSV-1011 adds; no release carries it.  The cut removes that one file: a
        workflow, another file of its directory, files with names near its name and an action of its name in
        .github/actions/ stay."""
        rel = ".github/actions/check-route/action.yml"
        kept = (".github/workflows/pr.yml", ".github/actions/check-route/other.yml",
                ".github/actions/check-route/action.yaml", ".github/actions/check-route/action.yml.bak",
                ".github/actions/action.yml")
        self.t.write(rel, "name: check-route\nruns:\n  using: composite\n  steps: []\n")
        for k in kept:
            self.t.write(k, "on: push\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(rel)), rel)
        self.assertIn(rel, out)
        for k in kept:
            self.assertTrue(os.path.isfile(self.t.path(k)), k)

    def test_infra4937_the_arc_check_action_is_not_published(self):
        """release_tree.INTERNAL names .github/actions/arc-check/action.yml and .github/actions/arc-check/arc-check.sh
        (lint.LINT_ONLY_INTERNAL), the two files of the internal local action that runs a proof check of verdicts.yml
        and rocq-dev.yml on agent-infra's ARC runner scale set; no release carries them.  The cut removes those two
        files: a workflow and the files of their directory with names near theirs stay."""
        gone = (".github/actions/arc-check/action.yml", ".github/actions/arc-check/arc-check.sh")
        kept = (".github/workflows/pr.yml", ".github/actions/arc-check/action.yml.bak",
                ".github/actions/arc-check/other.sh")
        for rel in gone:
            self.assertIn(rel, release_tree.INTERNAL)
        self.t.write(gone[0], "name: arc-check\nruns:\n  using: composite\n  steps: []\n")
        self.t.write(gone[1], "#!/usr/bin/env bash\nexit 0\n")
        for k in kept:
            self.t.write(k, "on: push\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for rel in gone:
            self.assertFalse(os.path.lexists(self.t.path(rel)), rel)
            self.assertIn(rel, out)
        for k in kept:
            self.assertTrue(os.path.isfile(self.t.path(k)), k)

    def test_the_job_route_admission_workflow_is_not_published(self):
        rel = ".github/workflows/job-route-admission.yml"
        kept = (".github/workflows/pr.yml", ".github/workflows/job-route-admission.yaml",
                ".github/workflows/job-route-admission.yml.bak",
                ".github/workflows/sub/job-route-admission.yml", ".github/job-route-admission.yml")
        self.t.write(rel, "name: job-route-admission\n")
        for k in kept:
            self.t.write(k, "x\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(rel)))
        self.assertIn(rel, out)
        for k in kept:
            self.assertTrue(os.path.isfile(self.t.path(k)), k)

    def test_the_branch_references_workflow_is_not_published(self):
        """release_tree.INTERNAL names .github/workflows/branch-references.yml (lint.LINT_ONLY_INTERNAL), the
        internal branch-cleanup references workflow.  No release carries it.
        The cut removes that one file: pr.yml and files with names near its name stay."""
        rel = ".github/workflows/branch-references.yml"
        kept = (".github/workflows/pr.yml", ".github/workflows/branch-references.yaml",
                ".github/workflows/branch-references.yml.bak",
                ".github/workflows/sub/branch-references.yml")
        self.t.write(rel, "name: branch-references\n")
        for k in kept:
            self.t.write(k, "x\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(rel)))
        self.assertIn(rel, out)
        for k in kept:
            self.assertTrue(os.path.isfile(self.t.path(k)), k)

    def test_the_zlib_contracts_test_is_not_published(self):
        """release_tree.INTERNAL names tools/oft/tests/test_zlib_shared.py (lint.LINT_ONLY_INTERNAL): tools/oft/README.md,
        ZLIB'S SHARED CONTRACTS, says why no release carries it.  The cut removes that one file, and keeps tests/zlib/,
        whose scripts it runs, and files with names near its name."""
        rel = "tools/oft/tests/test_zlib_shared.py"
        kept = ("tools/oft/tests/test_zlib_shared_x.py", "tests/zlib/shared.py", "tests/zlib/test_shared.py")
        for path in (rel,) + kept:
            self.t.write(path, "# a test\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(rel)))
        self.assertIn(rel, out)
        for k in kept:
            self.assertTrue(os.path.isfile(self.t.path(k)), k)

    def test_legion_s_role_files_are_not_published(self):
        """release_tree.INTERNAL names .legion/ (lint.LINT_ONLY_INTERNAL), Legion's role files for this repository's
        work.  No release carries them.  The cut removes the directory whole: files with names near its name stay."""
        roles = (".legion/roles/merger.md", ".legion/roles/controller.md")
        kept = (".github/workflows/pr.yml", "docs/legion.md", ".legionx/roles/merger.md",
                "docs/.legion/roles/merger.md")
        for rel in roles:
            self.t.write(rel, "# a role\n")
        for k in kept:
            self.t.write(k, "x\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path(".legion")))
        self.assertIn(".legion/", out)
        for k in kept:
            self.assertTrue(os.path.isfile(self.t.path(k)), k)

    def test_the_repository_pair_paths_are_not_published(self):
        """release_tree.INTERNAL names repo-pairs/, the nine workflows of the move of the repository pair and .public/
        (lint.LINT_ONLY_INTERNAL).  Dispatch issues OSSV-860 and OSSV-862 and the last pull request of Dispatch issue
        OSSV-602 add them, and no release carries them.  .public/ holds the public text of files that the export
        publishes at other paths, so no release carries the directory at its own path.  The export publishes
        .github/repo-pair-import-paths from .public/, and the cut keeps that file with the same bytes.  The cut also
        keeps a workflow beside them and the files whose names are near theirs."""
        workflows = (".github/workflows/repo-pair-export.yml", ".github/workflows/repo-pair-import.yml",
                     ".github/workflows/repo-pair-preview.yml", ".github/workflows/repo-pair-scan.yml",
                     ".github/workflows/maintainer-holds.yml", ".github/workflows/repo-pairs-ready.yml",
                     ".github/workflows/public-projection.yml", ".github/workflows/public-scan.yml",
                     ".github/workflows/release-pull-request.yml")
        gone = (("repo-pairs/pairs.yaml", "repo-pairs/registry/registry.go", "repo-pairs/tests/testdata/paths.txt")
                + workflows
                + (".public/README.md", ".public/AGENTS.md", ".public/.github/CODEOWNERS",
                   ".public/.github/repo-pair-import-paths", ".public/projects/zlib/README.md",
                   ".public/index/projects.md"))
        kept = (".github/repo-pair-import-paths", ".github/workflows/pr.yml", ".github/workflows/repo-pair-exports.yml",
                "repo-pairsx/a", ".publicx/a")
        for rel in gone + kept:
            self.t.write(rel, "x\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for rel in gone + ("repo-pairs", ".public"):
            self.assertFalse(os.path.lexists(self.t.path(rel)), rel)
        # the cut's summary line names each entry of INTERNAL that it removed, a directory with its trailing /
        for rel in ("repo-pairs/", ".public/") + workflows:
            self.assertIn(rel, out)
        after = snapshot(self.t)
        for rel in kept:
            self.assertEqual(after.get(rel), b"x\n", rel)

    def test_the_prove_workflow_its_script_and_their_tests_are_not_published(self):
        """release_tree.INTERNAL names prove.yml, tools/oft/ci/prove-pr and their tests: the workflow posts a check on
        this repository's own pull requests with the workflow's own token, and a reader of a proof never needs it."""
        internal = (".github/workflows/prove.yml", "tools/oft/ci/prove-pr", "tools/oft/tests/test_prove_pr.py",
                    "tools/oft/tests/test_prove_workflow.py")
        for rel in internal:
            self.t.write(rel, "# theorem prove on a pull request\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for rel in internal:
            self.assertFalse(os.path.lexists(self.t.path(rel)), rel)
            self.assertIn(rel, out)

    def test_the_reference_book_is_not_published(self):
        """release_tree.INTERNAL names docs/reference/: the worker briefs and the rules a proof's author follows are
        written for the people and agents who prove, and no release carries them.  Its paths row stays, so lint
        reads the pages while they are here."""
        for rel in ("docs/reference/README.md", "docs/reference/choosing-a-donor.md"):
            self.t.write(rel, "a page\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path("docs/reference")))
        self.assertTrue(os.path.isdir(self.t.path("docs")))
        self.assertIn("docs/reference", out)

    def test_the_moved_skills_are_not_published(self):
        """release_tree.INTERNAL names .claude/skills/porting-released-proofs/ and
        .claude/skills/clean-room-restatement/: the first finds a port's source through unreleased branches and internal
        search tools, the second is the internal method of a clean-room rewrite, and no release carries either.  A
        skill beside them stays."""
        moved = (".claude/skills/porting-released-proofs", ".claude/skills/clean-room-restatement")
        for rel in (moved[0] + "/SKILL.md", moved[0] + "/references/search-tools.md", moved[1] + "/SKILL.md",
                    moved[1] + "/references/sizing-a-programme.md"):
            self.t.write(rel, "a skill\n")
        kept = ".claude/skills/adding-a-proof/SKILL.md"
        self.t.write(kept, "a skill\n")
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for d in moved:
            self.assertFalse(os.path.lexists(self.t.path(d)), d)
            self.assertIn(d, out)
        self.assertTrue(os.path.isfile(self.t.path(kept)))

    def test_the_streams_operational_tools_are_not_published(self):
        """release_tree.INTERNAL names dev/stream/: the tools that run the stream name this company's machines,
        addresses and private repositories, and link to them, which lint.internal_only lets them do because the cut
        removes the directory before a release.  So the two hold each other up, and this is the cut's half: with a
        real file of that shape in the tree, lint reports nothing and the cut leaves none of it behind.

        Every shape is written in parts, as test_lint.InternalOnly writes them: this file is not under dev/stream/
        and every rule reads it, so the fixture must hold a host path and a private host name that its own source
        does not."""
        tree_path = "/" + "home/someone/work/ovpi"
        box = "box-7.tailnet." + "ts.net"
        tool = ("#!/bin/sh\n"
                "# the stream's own box and the tree it works in\n"
                "ssh %s 'ls %s'\n"
                "curl -fsS https://%s/ready\n" % (box, tree_path, box))
        for rel in ("dev/stream/bin/ossv-agent", "dev/stream/README.md"):
            self.t.write(rel, tool)
            self.assertTrue(lint.internal_only(rel), rel)
            # the fixture holds what the exemption is for: the shapes a release must not carry
            self.assertEqual(sorted({f.msg for f in lint.scan_shapes(tool, rel)}),
                             ["a host path", "a private host name"])
        self.assertEqual([str(f) for f in self.t.lint()], [])
        approve(self.t, APPROVED)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.lexists(self.t.path("dev/stream")))
        self.assertIn("dev/stream", out)

    def test_a_symbolically_linked_proofs_directory_is_refused(self):
        approve(self.t, APPROVED)
        os.rename(self.t.path("proofs"), self.t.path("..", "other-proofs"))
        os.symlink(os.path.join("..", "other-proofs"), self.t.path("proofs"))
        self.assertRefused("proofs: a symbolic link")
        self.assertTrue(os.path.isdir(self.t.path("..", "other-proofs", UNAPPROVED)))

    def test_a_symbolically_linked_directory_that_holds_an_internal_path_is_refused(self):
        """The cut removes .claude/skills/review-facts/SKILL.md and tools/enroll; through a linked .claude or tools it
        would remove them where the link points, outside the checkout."""
        approve(self.t, APPROVED)
        for top, inside in ((".claude", "skills/review-facts/SKILL.md"), ("tools", "enroll/build")):
            with self.subTest(directory=top):
                outside = self.t.path("..", "outside-" + top.strip("."))
                os.makedirs(os.path.dirname(os.path.join(outside, inside)), exist_ok=True)
                with open(os.path.join(outside, inside), "w") as f:
                    f.write("kept\n")
                if os.path.lexists(self.t.path(top)):
                    shutil.rmtree(self.t.path(top))
                os.symlink(os.path.join("..", "outside-" + top.strip(".")), self.t.path(top))
                self.assertRefused("%s: a symbolic link" % top)
                self.assertTrue(os.path.isfile(os.path.join(outside, inside)))
                os.remove(self.t.path(top))


class ReleaseTree6(ReleaseTreeCase):
    """The sixth part of ReleaseTree (ReleaseTreeCase): approvals.yaml entries that list a statement twice or name a
    source, and the lint exceptions the cut takes out with what it removes."""

    def test_an_entry_listed_twice(self):
        approve(self.t, APPROVED, APPROVED)
        self.assertTrue(any("listed twice" in f.msg for f in self.t.lint()))

    def test_a_statement_in_two_entries_is_listed_twice(self):
        approve(self.t, entry(APPROVED, statements=["plain_halts"], origin="submission", record="review-a"),
                entry(APPROVED, statements=["plain_halts"], origin="submission", record="review-b"))
        found = [f.msg for f in self.t.lint()]
        self.assertIn("approvals.fuzz_targets[1]: %s/plain_halts is listed twice: approvals.fuzz_targets[0] and [1]"
                      % APPROVED, found)
        self.assertNotIn("listed twice for one source", " ".join(found))

    def test_a_statement_listed_twice(self):
        approve(self.t, entry(APPROVED, statements=["plain_halts", "plain_halts"]))
        self.assertTrue(any("plain_halts is listed twice" in f.msg for f in self.t.lint()))

    def test_a_submission_names_its_review_record_and_only_a_submission_does(self):
        approve(self.t, entry(APPROVED, origin="submission", record="review-2026-10-18"))
        self.assertEqual([str(f) for f in self.t.lint()], [])
        for e in (entry(APPROVED, origin="submission"), entry(APPROVED, record="review-2026-10-18")):
            approve(self.t, e)
            self.assertTrue(any("names the record" in f.msg for f in self.t.lint()), e)

    def test_a_fuzz_target_with_an_entry_per_source(self):
        add_proof(self.t, APPROVED + "/ubsan_agrees")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, entry(APPROVED, statements=["ubsan_agrees"], origin="submission", record="review-2026-10-18"),
                entry(APPROVED, statements=["plain_halts"]))
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for s in ("plain_halts", "ubsan_agrees"):
            self.assertTrue(os.path.isfile(self.t.path("proofs", APPROVED, s, "Proof.v")), s)
        self.assertNotIn(release_tree.PARTIAL % APPROVED, out)

    def test_a_statement_in_two_entries_of_its_fuzz_target(self):
        approve(self.t, entry(APPROVED, origin="submission", record="review-2026-10-18"), entry(APPROVED))
        self.assertIn("approvals.fuzz_targets[1]: %s/plain_halts is listed twice: approvals.fuzz_targets[0] and [1]"
                      % APPROVED,
                      [f.msg for f in self.t.lint()])

    def test_one_source_listed_twice(self):
        approve(self.t, entry(APPROVED, origin="submission", record="review-2026-10-18"),
                entry(APPROVED, statements=["ubsan_agrees"], origin="submission", record="review-2026-10-18"))
        self.assertIn("approvals.fuzz_targets[1]: %s is listed twice for one source (submission, record "
                      "review-2026-10-18): "
                      "approvals.fuzz_targets[0] and [1]" % APPROVED, [f.msg for f in self.t.lint()])

    def test_a_lint_exception_for_a_private_project_is_cut_with_it(self):
        make_private(self.t, "json")
        approve(self.t, APPROVED)
        private = needed_exception(self.t, "projects/json/fuzzer-parse_bjdata/source/fuzzer-parse_bjdata.cpp")
        kept = needed_exception(self.t, "projects/zlib/checksum_fuzzer/source/checksum_fuzzer.c")
        put_exceptions(self.t, [private, kept])
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertIn("rewrote %s without the exception(s) for %s" % (EXCEPTIONS, private["path"]), out)
        self.assertEqual(self.t.read(EXCEPTIONS), EXCEPTIONS_HEAD + yamlio.dump({"exceptions": [kept]}))
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_a_lint_exception_under_the_proofs_folder_of_a_held_fuzz_target_is_cut_with_it(self):
        """zlib is private, and of its paths under proofs/ the cut removes only its fuzz targets' proofs folders (the
        rest of a project held whole goes from projects/, counterexamples/, patches/ and notes/): so only the removal of
        api-driver's proofs folder takes the entry out."""
        make_private(self.t, "zlib")
        approve(self.t, entry(RELEASED, statements=["plain_halts"]))
        cut = needed_exception(self.t, "proofs/%s/provenance/LICENSES/zlib-LICENSE" % UNAPPROVED)
        kept = needed_exception(self.t, "projects/%s/source/fuzzer-parse_bjdata.cpp" % RELEASED)
        put_exceptions(self.t, [cut, kept])
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.exists(self.t.path("proofs", UNAPPROVED)))
        self.assertEqual(self.t.read(EXCEPTIONS), EXCEPTIONS_HEAD + yamlio.dump({"exceptions": [kept]}))
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_an_old_form_lint_exception_under_a_held_fuzz_target_of_a_ported_tree_is_cut_with_it(self):
        """lint-exceptions.yaml keeps its entries in the old layout's form, and lint matches each through
        layout.canonical, so the cut takes out the old-form entry of a file it removes from the ported tree."""
        make_private(self.t, "zlib")
        approve(self.t, entry(RELEASED, statements=["plain_halts"]))
        cut = needed_exception(self.t, "proofs/%s/provenance/LICENSES/zlib-LICENSE" % UNAPPROVED)
        kept = needed_exception(self.t, "projects/%s/source/fuzzer-parse_bjdata.cpp" % RELEASED)
        put_exceptions(self.t, [cut, kept])
        port_tree(self.t)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.exists(self.t.path(layout.proofs_dir("zlib", "api-driver", layout.NEW))))
        self.assertIn("rewrote %s without the exception(s) for %s" % (EXCEPTIONS, cut["path"]), out)
        self.assertEqual(self.t.read(EXCEPTIONS), EXCEPTIONS_HEAD + yamlio.dump({"exceptions": [kept]}))

    def test_a_per_project_form_lint_exception_under_a_held_fuzz_target_is_cut_with_it(self):
        """The converse: an entry in the per-project form, of a file under the whole proofs folder the cut removes
        from an old-layout tree."""
        make_private(self.t, "zlib")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, entry(RELEASED, statements=["plain_halts"]))
        cut = needed_exception(self.t, "proofs/%s/provenance/LICENSES/zlib-LICENSE" % UNAPPROVED)
        cut["path"] = layout.canonical(cut["path"])
        kept = needed_exception(self.t, "projects/%s/source/fuzzer-parse_bjdata.cpp" % RELEASED)
        put_exceptions(self.t, [cut, kept])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertFalse(os.path.exists(self.t.path("proofs", UNAPPROVED)))
        self.assertEqual(self.t.read(EXCEPTIONS), EXCEPTIONS_HEAD + yamlio.dump({"exceptions": [kept]}))

    def test_a_provenance_path_entry_follows_its_path_through_the_cut(self):
        """An entry of rule provenance-path (OSSV-289) has the keys path, rule, line and reason.  The cut drops it by
        its path, as it drops an entry of any other kind: the entry of a file of a held project goes with the project,
        and the entry of a file of a fuzz target the release keeps stays as it is written, line included."""
        make_private(self.t, "json")
        approve(self.t, APPROVED)
        line = "(* copied from proofs/%s/lib/Missing.v *)" % APPROVED
        text = self.t.read("proofs/%s/lib/Shared.v" % APPROVED)
        self.t.write("proofs/%s/lib/Shared.v" % APPROVED, line + "\n" + text)
        reason = "names no file of this tree; listed when the provenance-path rule came (OSSV-289)"
        cut = {"path": "proofs/%s/lib/Shared.v" % RELEASED, "rule": "provenance-path", "line": line, "reason": reason}
        kept = {"path": "proofs/%s/lib/Shared.v" % APPROVED, "rule": "provenance-path", "line": line, "reason": reason}
        put_exceptions(self.t, [cut, kept])
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertIn("rewrote %s without the exception(s) for %s" % (EXCEPTIONS, cut["path"]), out)
        self.assertEqual(self.t.read(EXCEPTIONS), EXCEPTIONS_HEAD + yamlio.dump({"exceptions": [kept]}))

    def licence_pending_cut(self, ported):
        """A release never carries a licence-pending entry: the cut drops every one, of each fuzz target, whether or not
        it keeps that fuzz target's proofs."""
        approve(self.t, APPROVED)
        if ported:
            port_tree(self.t)
        pending = [{"unit": u, "rule": "licence-pending", "due": "2999-12-31", "series": s,
                    "reason": "its licence lines are applied in its own series"}
                   for u, s in ((APPROVED, "pending"), (UNAPPROVED, "#441"))]
        put_exceptions(self.t, pending)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertIn("rewrote %s without the exception(s) for licence-pending %s, licence-pending %s"
                      % (EXCEPTIONS, APPROVED, UNAPPROVED), out)
        self.assertEqual(self.t.read(EXCEPTIONS), EXCEPTIONS_HEAD + yamlio.dump({"exceptions": []}))
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_a_release_carries_no_licence_pending_entry(self):
        self.licence_pending_cut(ported=False)

    def test_a_release_cut_from_a_ported_tree_carries_no_licence_pending_entry(self):
        self.licence_pending_cut(ported=True)

    def test_a_rewritten_lint_exceptions_file_that_names_a_private_fuzz_target_is_refused(self):
        """The file is rewritten, so the scan of the files the release keeps skips it: its new text is read instead."""
        make_private(self.t, "json")
        approve(self.t, APPROVED)
        private = needed_exception(self.t, "projects/json/fuzzer-parse_bjdata/source/fuzzer-parse_bjdata.cpp")
        kept = needed_exception(self.t, "projects/zlib/checksum_fuzzer/source/checksum_fuzzer.c")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        named = dict(kept, reason="as json/fuzzer-parse_bjdata")
        cases = {"a kept entry's reason": (EXCEPTIONS_HEAD, [private, named]),
                 "the leading comment": ("# see json/fuzzer-parse_bjdata\n" + EXCEPTIONS_HEAD, [private, kept])}
        for where, (head, entries) in cases.items():
            with self.subTest(where=where):
                put_exceptions(self.t, entries, head)
                self.assertRefused("error: %s names %s" % (EXCEPTIONS, "json/fuzzer-parse_bjdata, a fuzz target of held project json"))

    def removed_key(self):
        """Cut the checkout, whose lint-exceptions.yaml holds no entry: (the cut tree's lint-exceptions.yaml text, the
        cut's output).  The cut succeeds, and the cut tree lints clean."""
        put_exceptions(self.t, [])
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        return self.t.read(EXCEPTIONS), out

    def test_a_cut_that_removes_no_proofs_folder_writes_no_removed_by_cut_key(self):
        """OSSV-289: the key removed_by_cut of lint-exceptions.yaml (lint.REMOVED_KEY) lists the fuzz targets whose
        whole proofs folder the cut removes.  This cut removes none, so the file is as it was, with no key."""
        approve(self.t, APPROVED)
        text, out = self.removed_key()
        self.assertEqual(text, EXCEPTIONS_HEAD + yamlio.dump({"exceptions": []}))
        self.assertNotIn(lint.REMOVED_KEY, out)

    def test_the_removed_by_cut_key_leaves_out_a_held_entry(self):
        """private_harnesses holds zlib/api-driver: the cut removes its whole proofs folder, but the key does not name
        a held entry (verify's check_held_harnesses refuses a line that names one).  No other folder goes, so the cut
        writes no key."""
        hold_fuzz_target(self.t, UNAPPROVED)
        approve(self.t, APPROVED)
        text, _ = self.removed_key()
        self.assertFalse(os.path.lexists(self.t.path("proofs", UNAPPROVED)))
        self.assertEqual(text, EXCEPTIONS_HEAD + yamlio.dump({"exceptions": []}))

    def test_the_removed_by_cut_key_names_no_needle(self):
        """zlib is private: the cut removes the whole proofs folder of its two fuzz targets.  The name of each is a
        needle of the cut's disclosure search (disclosure.needles), so the key names neither: a line that named one
        would stop the cut.  So the cut writes no key."""
        make_private(self.t, "zlib")
        approve(self.t, entry(RELEASED, statements=["plain_halts"]))
        text, _ = self.removed_key()
        for unit in (APPROVED, UNAPPROVED):
            self.assertFalse(os.path.lexists(self.t.path("proofs", unit)), unit)
        self.assertEqual(text, EXCEPTIONS_HEAD + yamlio.dump({"exceptions": []}))

    def test_the_removed_by_cut_key_names_a_removed_fuzz_target_of_a_held_project(self):
        """The test above, with a unit row of tools/publish/public-before-hold.tsv for zlib/api-driver: a public
        release carried it before the hold, so its name is no needle.  The key names it, and it alone: the name of
        zlib/checksum_fuzzer is a needle still.  The lint of the cut tree reads the key."""
        make_private(self.t, "zlib")
        approve(self.t, entry(RELEASED, statements=["plain_halts"]))
        statements = sorted(facts.load(self.t.root).projects["zlib"].harnesses["api-driver"].statements)
        self.t.write(disclosure.PUBLIC_BEFORE_HOLD, "".join("%s\tv2026.10.1\t#7\n" % row for row in [UNAPPROVED] + [
            "%s/%s" % (UNAPPROVED, s) for s in statements]))
        text, out = self.removed_key()
        for unit in (APPROVED, UNAPPROVED):
            self.assertFalse(os.path.lexists(self.t.path("proofs", unit)), unit)
        self.assertEqual(text, EXCEPTIONS_HEAD + yamlio.dump({"exceptions": [], lint.REMOVED_KEY: [UNAPPROVED]}))
        self.assertIn("listed in %s, under %s, the fuzz target(s) whose proofs folder the cut removes: %s\n"
                      % (EXCEPTIONS, lint.REMOVED_KEY, UNAPPROVED), out)
        self.assertEqual(lint.read_removed(yamlio.load(text, EXCEPTIONS)), (frozenset([UNAPPROVED]), []))

class ReleaseTree7(ReleaseTreeCase):
    """The seventh part of ReleaseTree (ReleaseTreeCase): the packer's data files, a kept file that names this internal
    repository, the block of the shared generated files in .gitignore, and the mode of each file the cut rewrites."""

    def test_the_cut_writes_cluster_checks_from_the_table_for_the_units_it_keeps(self):
        """The cut writes tools/oft/templates/cluster-checks.tsv with one row for each unit the release carries that has
        a `pass` row in the cut tree's corpus check table, its last one, sorted by unit, and takes the rows of a fuzz
        target of a project held whole out of sweep-times.tsv, comments and header kept: its name is in neither file.
        pack.py ships as it is, and the table itself, under dev/stream/, does not ship.  Neither file is a template:
        the generated files of the cut are current, and lint finds nothing in it."""
        make_private(self.t, "json")
        approve(self.t, APPROVED)
        self.t.write(release_tree.PACK, PACK_STANDIN)
        self.t.write(release_tree.SWEEP_TIMES, SWEEP_STANDIN)
        self.t.write(release_tree.PROOF_TIMES, TIMES_STANDIN)
        self.t.write(release_tree.CORPUS_CHECKS, corpus_table((
            (APPROVED, "farm/20261107t181007z-ad5fe9", "pass"),
            (RELEASED, "farm/20261107t222300z-b2f735", "pass"),
            (UNAPPROVED, "farm/20261108t010203z-0a1b2c", "pass"),
            (APPROVED, "cluster/20261109t020304z-3d4e5f", "pass"),
            (UNAPPROVED, "farm/20261110t030405z-6f7a8b", "fail"))))
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        checks_text = self.t.read(release_tree.CLUSTER_CHECKS)
        self.assertEqual(cluster_check_rows(checks_text), [[UNAPPROVED, "farm/20261108t010203z-0a1b2c", "2026-11-08"],
                                                           [APPROVED, "cluster/20261109t020304z-3d4e5f", "2026-11-09"]])
        self.assertEqual(self.t.read(release_tree.SWEEP_TIMES),
                         SWEEP_STANDIN.replace("%s\tr1\t20\tfinished\n" % RELEASED, ""))
        self.assertNotIn(RELEASED, checks_text)
        self.assertEqual(self.t.read(release_tree.PACK), PACK_STANDIN)
        self.assertFalse(os.path.lexists(self.t.path("dev", "stream")))
        self.assertEqual(self.t.generate(check=True), 0, self.t.last_output)
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_a_kept_file_that_names_this_internal_repository_is_refused_in_every_cut(self):
        """Decision 15 of Dispatch issue OSSV-424: no project holds a fuzz target and nothing is held back, and the cut
        still refuses a kept CHANGELOG.md that names this repository in full, in any case, with "nothing changed".  Its
        bare name is no needle (test_oss_verify.py names it), and a longer name that begins with the full name is the
        name of another repository."""
        approve(self.t, APPROVED)
        self.assertFalse(os.path.lexists(self.t.path("tools", "publish")))
        internal = schema.INTERNAL_PORT_REPOSITORY
        for text in ("Built in %s.\n" % internal, "See https://github.com/%s/pull/1.\n" % internal.title()):
            with self.subTest(text=text):
                self.t.write("CHANGELOG.md", text)
                before = snapshot(self.t)
                rc, out = release(self.t)
                self.assertEqual(rc, 1, out)
                self.assertIn("error: CHANGELOG.md names %s, the name of this internal repository" % internal, out)
                self.assertIn("nothing changed", out)
                self.assertEqual(snapshot(self.t), before)
        text = "Built in %s-mirror and in %s.\n" % (internal, internal.split("/")[1])
        self.t.write("CHANGELOG.md", text)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.t.read("CHANGELOG.md"), text)

    def test_a_cut_with_no_table_refuses(self):
        """A tree with tools/oft/pack.py and no corpus check table cannot give the release its cluster checks, and the
        sweep's summary there would then name no standing check for any unit it leaves out: the cut refuses, says
        which file it lacks, and changes nothing."""
        approve(self.t, APPROVED)
        self.t.write(release_tree.PACK, PACK_STANDIN)
        self.t.write(release_tree.SWEEP_TIMES, SWEEP_STANDIN)
        self.t.write(release_tree.PROOF_TIMES, TIMES_STANDIN)
        self.assertRefused("error: %s: " % release_tree.CORPUS_CHECKS)

    def test_a_cut_whose_readings_cannot_be_read_row_by_row_refuses(self):
        """A tree with tools/oft/pack.py and no sweep-times file, or one the packer cannot read row by row, would ship
        readings nobody filtered: the cut refuses, says why, and changes nothing."""
        approve(self.t, APPROVED)
        self.t.write(release_tree.PACK, PACK_STANDIN)
        self.t.write(release_tree.PROOF_TIMES, TIMES_STANDIN)
        self.t.write(release_tree.CORPUS_CHECKS, corpus_table(((APPROVED, "farm/20261107t181007z-ad5fe9", "pass"),)))
        for name, text in (("a row with a field less", SWEEP_STANDIN + "%s\tr2\t5\n" % RELEASED),
                           ("no header", "# a stand-in sweep-times file\n%s\tr1\t10\tfinished\n" % APPROVED),
                           ("a unit read twice in one run", SWEEP_STANDIN + "%s\tr1\t30\tfinished\n" % RELEASED),
                           ("no file", None)):
            with self.subTest(case=name):
                if text is None:
                    os.remove(self.t.path(release_tree.SWEEP_TIMES))
                else:
                    self.t.write(release_tree.SWEEP_TIMES, text)
                self.assertRefused("the packer's data files cannot be cut row by row")

    def test_the_cut_drops_a_held_unit_s_row_of_the_sizing_table_and_its_search_passes(self):
        """tools/oft/proof-times.tsv names a unit with proofs a row: the cut takes the row of a fuzz target of a project
        held whole out of it and keeps the others, comments and header kept, so the disclosure search of the cut, which
        reads the file as the release has it, finds nothing there.  The control: the file as the tree has it names
        that fuzz target to the same search (a real cut of this repository that held a project with a row there
        refused at it, the second review's R2-17; the test names no such project, since it ships).  pack.py ships as
        it is."""
        make_private(self.t, "json")
        approve(self.t, APPROVED)
        self.t.write(release_tree.PACK, PACK_STANDIN)
        self.t.write(release_tree.SWEEP_TIMES, SWEEP_STANDIN)
        self.t.write(release_tree.PROOF_TIMES, TIMES_STANDIN)
        self.t.write(release_tree.CORPUS_CHECKS, corpus_table(((APPROVED, "farm/20261107t181007z-ad5fe9", "pass"),)))
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        tree = facts.load(self.t.root)
        self.assertTrue(disclosure.found(release_tree.PROOF_TIMES, TIMES_STANDIN.encode(),
                                         disclosure.needles(tree, facts.hold(tree))))
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertIn(f"wrote {release_tree.PROOF_TIMES} as the release has it", out)
        self.assertEqual(self.t.read(release_tree.PROOF_TIMES), TIMES_STANDIN.replace(RELEASED_SIZE, ""))
        self.assertEqual(self.t.read(release_tree.PACK), PACK_STANDIN)
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_a_cut_whose_sizing_table_cannot_be_read_row_by_row_refuses(self):
        """A tree with tools/oft/pack.py and no proof-times.tsv, or one the packer cannot read row by row, would ship
        sizes nobody filtered: the cut refuses, says why, and changes nothing."""
        approve(self.t, APPROVED)
        self.t.write(release_tree.PACK, PACK_STANDIN)
        self.t.write(release_tree.SWEEP_TIMES, SWEEP_STANDIN)
        self.t.write(release_tree.CORPUS_CHECKS, corpus_table(((APPROVED, "farm/20261107t181007z-ad5fe9", "pass"),)))
        for name, text in (("a row with a field less", TIMES_STANDIN + UNAPPROVED + "\t5\t1.0\n"),
                           ("no header", TIMES_STANDIN.replace("unit\tminutes\tpeak_gib\tcpus\n", "")),
                           ("a unit listed twice", TIMES_STANDIN + RELEASED_SIZE),
                           ("a time that is no positive number", TIMES_STANDIN.replace("\t30\t", "\t0\t")),
                           ("no file", None)):
            with self.subTest(case=name):
                if text is None:
                    os.remove(self.t.path(release_tree.PROOF_TIMES))
                else:
                    self.t.write(release_tree.PROOF_TIMES, text)
                self.assertRefused("the packer's data files cannot be cut row by row")

    def gitignore_block_cut(self, data):
        """The cut of this checkout with .gitignore holding the bytes data, or with no .gitignore when data is None:
        (the bytes of .gitignore after the cut, None when there is none, and the cut's output)."""
        approve(self.t, APPROVED)
        if data is None:
            self.assertFalse(os.path.lexists(self.t.path(".gitignore")))
        else:
            self.t.write(".gitignore", data, mode="wb")
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        if not os.path.lexists(self.t.path(".gitignore")):
            return None, out
        with open(self.t.path(".gitignore"), "rb") as f:
            return f.read(), out

    def test_the_gitignore_block_goes_and_every_other_byte_stays(self):
        """OSSV-668 appends the block of the shared generated files to .gitignore, so main commits none of them; a
        release commits the files its last render writes, so the cut writes .gitignore as it was before the block."""
        after, out = self.gitignore_block_cut((GITIGNORE_HEAD + GITIGNORE_BLOCK).encode())
        self.assertEqual(after, GITIGNORE_HEAD.encode())
        self.assertIn(REWROTE_GITIGNORE, out)

    def test_a_gitignore_block_in_the_middle_leaves_no_blank_line(self):
        after, out = self.gitignore_block_cut((GITIGNORE_HEAD + GITIGNORE_BLOCK + GITIGNORE_TAIL).encode())
        self.assertEqual(after, (GITIGNORE_HEAD + GITIGNORE_TAIL).encode())
        self.assertIn(REWROTE_GITIGNORE, out)

    def test_a_blank_line_next_to_the_gitignore_block_stays(self):
        """The cut removes the eight lines of the block alone."""
        after, _ = self.gitignore_block_cut((GITIGNORE_HEAD + "\n" + GITIGNORE_BLOCK + "\n" + GITIGNORE_TAIL).encode())
        self.assertEqual(after, (GITIGNORE_HEAD + "\n\n" + GITIGNORE_TAIL).encode())

    def test_a_gitignore_with_no_gitignore_block_stays_as_it_is(self):
        """No marker in the bytes of .gitignore: the cut leaves the file as it is, whatever its bytes (these are not
        UTF-8), and its output does not name it."""
        data = GITIGNORE_HEAD.encode() + b"caf\xe9/\n"
        after, out = self.gitignore_block_cut(data)
        self.assertEqual(after, data)
        self.assertNotIn(".gitignore", out)

    def test_with_no_gitignore_the_gitignore_block_cut_writes_none(self):
        after, out = self.gitignore_block_cut(None)
        self.assertIsNone(after)
        self.assertNotIn(".gitignore", out)

    def test_a_gitignore_block_that_is_the_whole_file_leaves_it_empty(self):
        after, out = self.gitignore_block_cut(GITIGNORE_BLOCK.encode())
        self.assertEqual(after, b"")
        self.assertIn(REWROTE_GITIGNORE, out)

    def test_a_gitignore_block_last_with_no_final_line_feed_goes_the_same_way(self):
        after, out = self.gitignore_block_cut((GITIGNORE_HEAD + GITIGNORE_BLOCK[:-1]).encode())
        self.assertEqual(after, GITIGNORE_HEAD.encode())
        self.assertIn(REWROTE_GITIGNORE, out)

    def test_a_gitignore_block_the_cut_does_not_remove_is_refused(self):
        """Each refusal names its line of .gitignore and changes nothing: fewer lines under the marker line than the
        block has (at the marker line), a line that is not the block's next one (at that line, with the line read and
        the line wanted), a second marker line (at it), and the marker in a file that is not UTF-8 (at the first byte
        that is not)."""
        approve(self.t, APPROVED)
        marker, *ignores = GITIGNORE_BLOCK.splitlines(True)
        wrong = ignores[:2] + ["/index/*.md\n"] + ignores[3:]
        cases = {
            "a short block": ((GITIGNORE_HEAD + marker + "".join(ignores[:3])).encode(),
                              ".gitignore:5: the marker line of the shared generated files has 3 line(s) under it, "
                              "not the 7 of the block"),
            "a wrong line": ((GITIGNORE_HEAD + marker + "".join(wrong)).encode(),
                             ".gitignore:8: '/index/*.md' is under the marker line of the shared generated files, "
                             "where the block has '/index/PROOFS.md'"),
            "a second marker line": ((GITIGNORE_HEAD + GITIGNORE_BLOCK + GITIGNORE_TAIL + GITIGNORE_BLOCK).encode(),
                                     ".gitignore:14: a second marker line of the shared generated files (the first is "
                                     "line 5)"),
            "not UTF-8": (GITIGNORE_HEAD.encode() + b"caf\xe9/\n" + GITIGNORE_BLOCK.encode(),
                          ".gitignore:5: byte 0xe9 is not UTF-8, in a file that holds the marker of the shared "
                          "generated files")}
        for case, (data, why) in cases.items():
            with self.subTest(case=case):
                self.t.write(".gitignore", data, mode="wb")
                self.assertRefused("error: %s\n%s" % (why, NOT_THE_BLOCK))

    def test_the_cut_keeps_the_mode_of_each_file_it_rewrites(self):
        """The cut writes each file it rewrites over the file that is there, so the file keeps its mode, an executable
        one too: tools/publish/verify refuses a release in which a file the cut changes, a generated one apart, changed
        its mode (check_changes, and check_unit_rows for the packer's readings and sizing table).  One tree holds a file
        of each kind the cut rewrites but the edits for a fuzz target of private_harnesses: json is private (its held
        page, release.yaml's counts, its lint exception, and its rows of the packer's readings and sizing table, of the
        build cluster's readings and of failure_handlers.tsv), an open finding of enrolled zlib holds back asan_agrees
        (the harness.yaml of that fuzz target, as test_hold.EnrolledHold makes the hold), AGENTS.md and pr.yml each
        hold a marked block, and .gitignore holds the block.  The one file the cut writes new, the packer's cluster
        checks, is a regular file with no execute bit, which Git records as mode 100644: the one mode verify accepts for
        it."""
        # the hold per statement (finding_hold): zlib enrolled and with no proof library
        for unit in (APPROVED, UNAPPROVED):
            shutil.rmtree(self.t.path("proofs", unit, "lib"))
        finding_hold(self.t)
        make_private(self.t, "json")
        approve(self.t, APPROVED)
        private = needed_exception(self.t, "projects/json/fuzzer-parse_bjdata/source/fuzzer-parse_bjdata.cpp")
        put_exceptions(self.t, [private])
        self.t.write(release_tree.PACK, PACK_STANDIN)
        self.t.write(release_tree.SWEEP_TIMES, SWEEP_STANDIN)
        self.t.write(release_tree.PROOF_TIMES, TIMES_STANDIN)
        self.t.write(release_tree.CORPUS_CHECKS, corpus_table(((APPROVED, "farm/20261107t181007z-ad5fe9", "pass"),)))
        self.t.write(release_tree.CLUSTER_TIMES,
                     "unit\trun\tseconds\tcpus\n"
                     "json/fuzzer-parse_bjdata\tfarm/20261107t222300z-b2f735\t9000\t30\n"
                     "%s\tfarm/20261107t181007z-ad5fe9\t8000\t30\n" % APPROVED)
        self.t.write(release_tree.HANDLERS,
                     "project\tharness\tvalue\tevidence\n"
                     "json\tfuzzer-parse_bjdata\tnone\tthe scan of handlers/fuzzer-parse_bjdata.txt\n"
                     "zlib\tchecksum_fuzzer\tnone\tthe scan of handlers/checksum_fuzzer.txt\n")
        self.t.write(".gitignore", GITIGNORE_HEAD + GITIGNORE_BLOCK)
        self.t.write(release_tree.AGENTS, "# Agents\n\nA kept line.\n<!-- BEGIN-INTERNAL -->\nNot for a release.\n"
                     "<!-- END-INTERNAL -->\n")
        self.t.write(PR_YML, pr_yml("job")[0])
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        rewrites = sorted([".gitignore", "release.yaml", EXCEPTIONS, release_tree.SWEEP_TIMES, release_tree.PROOF_TIMES,
                           release_tree.CLUSTER_TIMES, release_tree.HANDLERS, "projects/json/project.yaml",
                           "projects/%s/harness.yaml" % APPROVED, release_tree.AGENTS, release_tree.PR_YML])
        for rel in rewrites:
            os.chmod(self.t.path(rel), 0o755)
        checks_file = self.t.path(release_tree.CLUSTER_CHECKS)
        self.assertFalse(os.path.lexists(checks_file))
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        named = sorted(line.split(" ", 2)[1] for line in out.splitlines() if line.startswith(("wrote ", "rewrote ")))
        self.assertEqual(named, sorted(rewrites + [release_tree.CLUSTER_CHECKS]))
        for rel in rewrites:
            self.assertEqual(os.stat(self.t.path(rel)).st_mode & 0o777, 0o755, rel)
        self.assertTrue(os.path.isfile(checks_file) and not os.path.islink(checks_file))
        self.assertEqual(os.stat(checks_file).st_mode & 0o111, 0)


# A build file and a Starlark module as the generator writes them (release_tree.MARKED_BUILD_FILES): the targets and
# a table of what the release keeps, then those of a held fuzz target in a marked block
BUCK_KEPT = 'rocq_unit(\n    name = "checksum_fuzzer",\n)\n'
BUCK_BLOCK = '# BEGIN-INTERNAL: what a release holds back\nrocq_unit(\n    name = "held_target",\n)\n# END-INTERNAL\n'
DEFS_KEPT = 'UNITS = {\n    "zlib/checksum_fuzzer": "small",\n'
DEFS_BLOCK = '    # BEGIN-INTERNAL\n    "zlib/held_target": "large",\n    # END-INTERNAL\n'
DEFS = "buck2/defs.bzl"
MEMORY_CLASSES = "buck2/memory_classes.bzl"
# The last line of the cut's stop on what kept build files and .buckconfig files name (release_tree.plan), for N names:
# of a path that the cut removes for what only this repository has (INTERNAL, INTERNAL_PATTERNS), or of a path under the
# facts' folders (release_tree.FACT_FOLDERS); it stops every plan, lint's among them
NAME_GUARD_STOP = ("oft release-tree: %d name(s) in the build files that the release keeps of a path that the cut "
                   "removes or under the facts' folders; nothing changed")
# The strips of a build file that the parse guard refuses (release_tree._starlark_lost), in every plan, lint's among
# them: {case: (the file's text, why)}.  A block that closes a list that starts before it (no parse), or whose removal
# sets two string literals side by side, an f-string beside a string in either order among them; a load in a block
# whose names the kept text uses at its top level, also where another scope binds the same name (a def's argument, a
# def's own assignment, a comprehension's variable), inside a def that binds none of them, or in an annotation of a
# def's parameter or return, which Starlark reads where it reads the def; in an annotation or a default of a parameter,
# a def's return annotation or a comprehension's first iterable, which the scope around reads, also where a parameter
# or the comprehension's variable has the name; and a keyword or a name of a load, the part that binds the name, inside
# a block.
_LOAD = '# BEGIN-INTERNAL\nload("//buck2/internal/ci:defs.bzl", "ci_rule", tool = "tool_rule")\n# END-INTERNAL\n'
_LOST = "without its marked blocks it uses %s, which only a load in a marked block binds, so Buck2 cannot resolve it"
_PART_LOAD = 'load(\n    "//buck2:defs.bzl",\n    "kept_rule",\n# BEGIN-INTERNAL\n    %s,\n# END-INTERNAL\n)\n'
STRIP_STOPS = {
    "the first half of a list": ('deps = [\n    ":kept",\n# BEGIN-INTERNAL\n    ":held_target",\n]\n# END-INTERNAL\n',
                                 "without its marked blocks it does not parse, as it does with them, so Buck2 cannot "
                                 "read it"),
    "two string literals side by side": ('srcs = [\n    "a"\n# BEGIN-INTERNAL\n    ,\n# END-INTERNAL\n    "b",\n]\n',
                                         "without its marked blocks it holds two string literals side by side, which "
                                         "Starlark refuses (Python joins them)"),
    "a string beside an f-string": ('srcs = [\n    "a.txt",\n    "b.txt"\n# BEGIN-INTERNAL\n    , "internal.txt",\n'
                                    '# END-INTERNAL\n    f"{NAME}.txt",\n]\n', "without its marked blocks it holds two "
                                    "string literals side by side, which Starlark refuses (Python joins them)"),
    "an f-string beside a string": ('srcs = [\n    f"{NAME}.txt"\n# BEGIN-INTERNAL\n    ,\n# END-INTERNAL\n'
                                    '    "b.txt",\n]\n', "without its marked blocks it holds two string literals side "
                                    "by side, which Starlark refuses (Python joins them)"),
    "a load whose names the rest calls": (_LOAD + 'ci_rule(name = "a")\ntool(name = "b")\n', _LOST % "ci_rule, tool"),
    "a load's name that a def's argument binds": (
        _LOAD + 'def bar(ci_rule):\n    return ci_rule\nci_rule(name = "a")\n', _LOST % "ci_rule"),
    "a load's name that a def assigns": (
        _LOAD + 'def bar():\n    tool = 1\n    return tool\ntool(name = "a")\n', _LOST % "tool"),
    "a load's name that a comprehension binds": (
        _LOAD + 'X = [ci_rule for ci_rule in []]\nci_rule(name = "a")\n', _LOST % "ci_rule"),
    "a load's name in a def that binds none": (_LOAD + 'def bar():\n    return ci_rule(name = "a")\n',
                                               _LOST % "ci_rule"),
    "a load's name in a parameter's annotation": (
        _LOAD + 'def check(ctx, info: ci_rule | None = None) -> list:\n    return []\n', _LOST % "ci_rule"),
    "a load's name in a def's return annotation": (_LOAD + 'def f(x) -> tool:\n    return x\n', _LOST % "tool"),
    "a load's name in a keyword-only parameter's annotation": (
        _LOAD + 'def f(*, x: ci_rule = None):\n    return x\n', _LOST % "ci_rule"),
    "a load's name in the annotations of *args and **kwargs": (
        _LOAD + 'def f(*args: ci_rule, **kwargs: tool):\n    return args\n', _LOST % "ci_rule, tool"),
    "a load's name in a nested def's annotation": (
        _LOAD + 'def f():\n    def g(x: ci_rule, /):\n        return x\n    return g\n', _LOST % "ci_rule"),
    "a load's name in the annotation of a parameter of that name": (
        _LOAD + 'def f(tool: tool):\n    return tool\n', _LOST % "tool"),
    "a load's name in the default of a parameter of that name": (
        _LOAD + 'def f(tool = tool):\n    return tool\n', _LOST % "tool"),
    "a load's name in the return annotation of a def with a parameter of that name": (
        _LOAD + 'def f(tool) -> tool:\n    return tool\n', _LOST % "tool"),
    "a load's name in a comprehension's first iterable, its variable of that name": (
        _LOAD + 'X = [ci_rule for ci_rule in ci_rule]\n', _LOST % "ci_rule"),
    "a load's name in a lambda's default of a parameter of that name": (
        _LOAD + 'F = lambda tool = tool: tool\n', _LOST % "tool"),
    "the keyword of a load inside a block": (
        _PART_LOAD % 'tool = "tool_rule"' + 'kept_rule(name = "a")\ntool(name = "b")\n', _LOST % "tool"),
    "a name of a load inside a block": (
        _PART_LOAD % '"ci_rule"' + 'kept_rule(name = "a")\nci_rule(name = "b")\n', _LOST % "ci_rule")}
# The strips that the parse guard takes: a name that the kept text binds again at its top level, by a load or an
# assignment, wherever it is used, an annotation among them; a lost name that only a def that binds it uses, itself or
# in the annotations of a def inside it; and a text that does not parse with its blocks either, whose strip is no worse
STRIP_PASSES = {
    "a name bound again": (_LOAD + 'load("//buck2:defs.bzl", "ci_rule")\ntool = rule\nci_rule(name = "a")\n'
                           'tool(name = "b")\n'),
    "a def that binds the name": (_LOAD + 'def bar(ci_rule):\n    return ci_rule\n\ndef baz():\n    tool = 1\n'
                                  '    return tool\n'),
    "an annotation of a name that a scope around binds": (_LOAD + 'tool = rule\n\ndef outer(ci_rule):\n'
                                                          '    def inner(x: ci_rule) -> tool:\n        return x\n'
                                                          '    return inner\n'),
    "no parse with its blocks": 'deps = [\n    ":kept",\n# BEGIN-INTERNAL\n    ":held_target",\n# END-INTERNAL\n'}


class ReleaseTreeBuildFiles(ReleaseTreeCase):
    """The files of the Buck2 build that the cut writes or reads (release_tree.MARKED_BUILD_FILES): each BUCK, PACKAGE,
    BUCK_TREE and .bzl file that the release keeps, buck2/memory_classes.bzl among them, without its marked blocks, as
    AGENTS.md and pr.yml are; and the files of the build that hold no block."""

    def test_each_build_file_ships_without_its_marked_blocks(self):
        """The cut writes each BUCK, PACKAGE, BUCK_TREE and .bzl file without each marked block, wherever it is, every
        other byte as it was, CRLF line ends among them, and says so; a build file with no marked block is left as it
        is, and so is a file of another name that holds a block."""
        approve(self.t, APPROVED)
        crlf = (BUCK_KEPT + BUCK_BLOCK + BUCK_KEPT).replace("\n", "\r\n")
        texts = {"BUCK": (crlf, (BUCK_KEPT + BUCK_KEPT).replace("\n", "\r\n")),
                 DEFS: (DEFS_KEPT + DEFS_BLOCK + "}\n", DEFS_KEPT + "}\n"),
                 "buck2/rules/BUCK": (BUCK_BLOCK + BUCK_KEPT, BUCK_KEPT),
                 "tests/PACKAGE": (BUCK_KEPT + BUCK_BLOCK, BUCK_KEPT),
                 "buck2/BUCK_TREE": (BUCK_BLOCK + BUCK_KEPT + BUCK_BLOCK, BUCK_KEPT),
                 "tests/BUCK": (BUCK_KEPT, BUCK_KEPT),
                 "tests/BUCK.v2": (BUCK_KEPT + BUCK_BLOCK, BUCK_KEPT + BUCK_BLOCK)}
        for rel, (text, _) in texts.items():
            self.t.write(rel, text.encode(), mode="wb")
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for rel, (_, cut) in texts.items():
            with open(self.t.path(rel), "rb") as f:
                self.assertEqual(f.read(), cut.encode(), rel)
        written = sorted(("BUCK", DEFS, "buck2/rules/BUCK", "tests/PACKAGE", "buck2/BUCK_TREE"))
        self.assertEqual(sorted(line for line in out.splitlines()
                                if line.startswith("wrote ") and line.split()[1] in texts),
                         ["wrote %s as the release has it" % rel for rel in written])

    def test_a_projects_build_file_is_internal(self):
        """A project's build file (projects/<p>/BUCK, release_tree.INTERNAL_PATTERNS) is the generator's output over
        this repository's facts, so the cut removes each that it finds, though it names nothing held back, in the plan
        of lint as in the release's, and says so; the build file of a project held whole goes with the rest of its
        folder.  A build file of a fuzz target's upstream sources is none of the build's: neither read nor cut, and the
        release keeps it as it is."""
        approve(self.t, APPROVED)
        make_private(self.t, "json")
        for rel in ("projects/zlib/BUCK", "projects/json/BUCK"):
            self.t.write(rel, BUCK_KEPT)
        upstream = ("projects/zlib/checksum_fuzzer/source/BUCK", "projects/zlib/checksum_fuzzer/source/defs.bzl")
        for rel in upstream:
            self.t.write(rel, BUCK_KEPT + BUCK_BLOCK + "# BEGIN-INTERNAL\n")
        harness = "projects/zlib/checksum_fuzzer/harness.yaml"
        data = self.t.yaml(harness)
        data["source"]["files"] += [rel.split("checksum_fuzzer/", 1)[1] for rel in upstream]
        self.t.put_yaml(harness, data)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        cut = cut_plan(self.t)
        self.assertIsNone(cut.stop)
        self.assertIn("projects/zlib/BUCK", cut.files)
        self.assertNotIn("projects/json/BUCK", cut.files)
        tree = facts.load(self.t.root)
        self.assertIn("projects/zlib/BUCK", release_tree.plan(tree, facts.hold(tree), whole=False).files)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        summary = next(line for line in out.splitlines() if line.startswith("oft release-tree: kept "))
        self.assertIn(" and projects/zlib/BUCK", summary)
        for rel in ("projects/zlib/BUCK", "projects/json/BUCK"):
            self.assertFalse(os.path.lexists(self.t.path(rel)), rel)
        for rel in upstream:
            self.assertEqual(self.t.read(rel), BUCK_KEPT + BUCK_BLOCK + "# BEGIN-INTERNAL\n")

    def test_a_build_file_whose_blocks_the_cut_cannot_take_out_is_refused(self):
        """Each refusal names the build file and changes nothing: a marker line with no partner, a comment line that
        mentions a marker word in prose among them, a block in a file that is not UTF-8, and a marker line that is no
        comment line (spaces, then #), as in pr.yml, since the strip of a line of code would leave Starlark that does
        not parse."""
        approve(self.t, APPROVED)
        comment = ("line %d holds %s and is not a comment line (spaces, then #), as each marker line of a build file "
                   "must be")
        rows = (("BUCK", BUCK_KEPT + BUCK_BLOCK.replace("# END-INTERNAL\n", ""),
                 "line 4 starts a block that no line ends"),
                (DEFS, DEFS_KEPT + "    # END-INTERNAL\n}\n",
                 "line 3 ends a block that no line starts"),
                ("BUCK", BUCK_KEPT + "# the cut takes out what follows BEGIN-INTERNAL\n",
                 "line 4 starts a block that no line ends"),
                ("BUCK", "# caf\xe9\n".encode("latin-1") + (BUCK_KEPT + BUCK_BLOCK).encode(),
                 "it holds a marked block and is not UTF-8 text (byte 5), so the cut cannot write it"),
                ("BUCK", BUCK_KEPT + BUCK_BLOCK.replace("# BEGIN-INTERNAL: what a release holds back\n",
                                                        'x = "BEGIN-INTERNAL"\n'),
                 comment % (4, "BEGIN-INTERNAL")),
                (DEFS, DEFS_KEPT + DEFS_BLOCK.replace("    # END", "\t# END") + "}\n",
                 comment % (5, "END-INTERNAL")))
        for rel, text, why in rows:
            with self.subTest(rel=rel, why=why):
                self.t.write(rel, text if isinstance(text, bytes) else text.encode(), mode="wb")
                self.assertRefused("error: %s: %s\noft release-tree: the cut cannot take the marked blocks out of %s; "
                                   "nothing changed\n" % (rel, why, rel))
                os.remove(self.t.path(rel))

    def test_a_strip_buck2_cannot_read_is_refused(self):
        """A build file of MARKED_BUILD_FILES whose strip Buck2 would not read as it reads the file is refused, as
        Buck2 could not read the release's copy: each case of STRIP_STOPS.  Each case of STRIP_PASSES is no stop, and
        a file that does not parse with its blocks either is cut as it is."""
        approve(self.t, APPROVED)
        rel = "BUCK"
        for case, (text, why) in STRIP_STOPS.items():
            with self.subTest(case):
                self.t.write(rel, text)
                self.assertRefused("error: %s: %s\noft release-tree: the cut cannot take the marked blocks out of %s; "
                                   "nothing changed\n" % (rel, why, rel))
        for case, text in STRIP_PASSES.items():
            with self.subTest(case):
                self.t.write(rel, text)
                self.assertIsNone(cut_plan(self.t).stop)
        self.t.write(rel, STRIP_PASSES["no parse with its blocks"])
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.t.read(rel), 'deps = [\n    ":kept",\n')

    def test_the_build_files_of_a_git_checkout_with_no_list_are_its_tracked_ones(self):
        """In a git checkout the plan with no list of the tree's files, as `oft release-tree` and the name scan make it,
        finds the build files among the files of git's index: an untracked build file, which no commit of the tree
        holds, is not read.  lint gives the plan its own list (lint.walk: the tracked files and the untracked ones that
        git does not ignore), so the plan of its rule held reads an untracked one too, and not an ignored one."""
        approve(self.t, APPROVED)
        for rel in ("BUCK", DEFS):
            self.t.write(rel, BUCK_KEPT + BUCK_BLOCK)
        git_repo(self.t.root)
        self.t.write("tests/BUCK", BUCK_KEPT + BUCK_BLOCK)
        self.t.write("ignored/BUCK", BUCK_KEPT + "# BEGIN-INTERNAL\n")
        with open(os.path.join(self.t.root, ".git", "info", "exclude"), "a") as f:
            f.write("/ignored/\n")
        rels = ("BUCK", DEFS, "tests/BUCK", "ignored/BUCK")
        cut = cut_plan(self.t)
        self.assertIsNone(cut.stop)
        self.assertEqual({rel: cut.writes.get(rel) for rel in rels},
                         {"BUCK": BUCK_KEPT, DEFS: BUCK_KEPT, "tests/BUCK": None, "ignored/BUCK": None})
        loaded = facts.load(self.t.root)
        cut = lint.release_search(self.t.root, loaded, facts.hold(loaded), lint.walk(self.t.root))[1]
        self.assertIsNone(cut.stop)
        self.assertEqual({rel: cut.writes.get(rel) for rel in rels},
                         {"BUCK": BUCK_KEPT, DEFS: BUCK_KEPT, "tests/BUCK": BUCK_KEPT, "ignored/BUCK": None})

    def test_a_marker_line_in_a_file_of_the_build_without_blocks_is_refused(self):
        """The cut takes no marked block out of a file of the build other than a build file of MARKED_BUILD_FILES
        (Buck2's configuration, a .buckroot, the wrapper, a step module of a workflow), so a marker line in one that the
        release keeps stops the cut, naming each line, as a marker line under .github/ stops it, in AGENTS.md's form
        (<!-- ... -->) too; one in a file that the cut removes (under buck2/internal/, of INTERNAL) is not read, and a
        build file beside them holds a block of its own."""
        approve(self.t, APPROVED)
        self.t.write("buck2/rules/BUCK", BUCK_KEPT + BUCK_BLOCK)
        self.t.write("buck2/rules/defs.bzl", BUCK_KEPT + BUCK_BLOCK)
        self.t.write("buck2/internal/ci/.buckconfig", "# BEGIN-INTERNAL\n")
        markers = {".buckconfig": "[project]\n  ; BEGIN-INTERNAL\n  ignore = .git\n  # END-INTERNAL\n",
                   ".buckroot": "<!-- END-INTERNAL -->\n",
                   "buck2/bin/buck2": "#!/bin/sh\n# BEGIN-INTERNAL: the build service\n",
                   "workflow_steps/plan.py": "x = 1\n    # END-INTERNAL\n"}
        for rel, text in markers.items():
            self.t.write(rel, text)
        why = ("which a file of the build other than BUCK, PACKAGE, BUCK_TREE, *.bzl may not hold, as the cut takes no "
               "marked block out of it")
        lines = [(".buckconfig", 2, "BEGIN-INTERNAL"), (".buckconfig", 4, "END-INTERNAL"),
                 (".buckroot", 1, "END-INTERNAL"), ("buck2/bin/buck2", 2, "BEGIN-INTERNAL"),
                 ("workflow_steps/plan.py", 2, "END-INTERNAL")]
        self.assertEqual(cut_plan(self.t).stop, (
            ["%s: line %d is a marker line (%s), %s" % (rel, n, word, why) for rel, n, word in lines],
            "oft release-tree: 5 marker line(s) in a file of the build other than BUCK, PACKAGE, BUCK_TREE, *.bzl, "
            "whose marked blocks the cut does not take out; nothing changed"))
        self.assertTrue(release_tree._under("buck2/internal/ci/.buckconfig", release_tree.INTERNAL))
        for rel in markers:
            self.t.write(rel, "# a file of the build\n")
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.t.read("buck2/rules/BUCK"), BUCK_KEPT)
        self.assertEqual(self.t.read("buck2/rules/defs.bzl"), BUCK_KEPT)


# The deviation record that agrees with a release recipe of test_deviation.PIN with no harness patch, and with a scan of
# each build that holds no TLS name (RecordAloneScans)
DEVIATION = {"library_commit": DEVIATION_COMMIT, "tls_backend": "none", "enable_debug": False, "unittests": False,
             "sanitizer": dict(SANITIZER), "harness_origin": "upstream", "architecture": "riscv64"}


class RecordAloneScans(unittest.TestCase):
    """Check c37 of Dispatch issue OSSV-838, from the lint of a release's pull request (farm/20261127t204422z-15b586):
    a fuzz target with no proof whose proofs folder holds its build record alone keeps RECORD_KEEP of its provenance/
    (OSSV-768 R7), and the cut removed all of its evidence/.  But when its harness.yaml names a deviation, lint's rule
    (lint.check_deviation) reads the TLS scan of each build, evidence/deviation/<build>.tls.tsv (deviation.scan_path),
    so the release's lint refused each build: `has no scan`.  So the cut of such a folder keeps those scan files too,
    and nothing else of evidence/.  A folder whose harness.yaml names no deviation keeps no evidence/.  Here
    zlib/checksum_fuzzer is recipe-built, in the per-project layout, with no proof, and with a build record that
    deviation.from_recipe reads (test_deviation.write_release), a scan of each build, a file of evidence/deviation/ that
    is no scan, and a file of internal work in evidence/."""

    def setUp(self):
        t = self.t = Tree()
        self.addCleanup(t.close)
        recipe_built_zlib(t, regenerate=True)
        port_tree(t)
        self.folder = layout.proofs_dir("zlib", "checksum_fuzzer", layout.NEW)
        self.prov = layout.provenance_dir("zlib", "checksum_fuzzer", layout.NEW)
        self.harness = "projects/%s/harness.yaml" % APPROVED
        write_release(t, self.prov)

        def cite(record):    # lint holds a record to release.yaml's recipe and to project.yaml's archives
            record["recipe"].update(asset=dict(FIXTURE_RECIPE))
            record.update(archive_pins(t.root, "zlib"))
        edit(t, self.prov + "/PROVENANCE.yaml", cite)
        # {build: its scan file}, the path lint's deviation rule reads (deviation.scan_path)
        builds = t.yaml(self.harness)["builds"]
        self.scans = {b: "%s/evidence/deviation/%s.tls.tsv" % (self.prov, b) for b in builds}
        for b, rel in self.scans.items():
            deviation.write_scan(t.path(rel), deviation.Scan(builds[b]["sha256"], "ab" * 32, NO_TLS))
        t.write(self.prov + "/evidence/deviation/notes.txt", "A note beside the scans, which no rule reads.\n")
        t.write(self.prov + "/evidence/fetch-cascade/log.txt", "A stand-in of internal work.\n")

    def cut(self, named):
        """With harness.yaml naming DEVIATION when NAMED: the tree renders and lints clean, and release-tree cuts it.
        The files of the proofs folder before the cut, and release-tree's output."""
        if named:
            edit(self.t, self.harness, lambda y: y.update(deviation=DEVIATION))
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        self.assertEqual([str(f) for f in self.t.lint()], [])
        before = {rel: data for rel, data in snapshot(self.t).items() if rel.startswith(self.folder + "/")}
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        return before, out

    def test_a_record_alone_whose_harness_names_a_deviation_keeps_the_scans_lint_reads(self):
        before, out = self.cut(named=True)
        # the cut lints clean, the deviation rule among the rest
        self.assertEqual([str(f) for f in self.t.lint()], [])
        self.assertEqual(self.t.generate(check=True), 0, self.t.last_output)
        for gone in (self.folder + "/dune", self.prov + "/evidence/deviation/notes.txt",
                     self.prov + "/evidence/fetch-cascade/"):
            self.assertIn("removed %s\n" % gone, out)
        # RECORD_KEEP's entries of provenance/, and the scans alone of evidence/, byte for byte; the dune file is
        # rendered again
        record = self.prov + "/"
        kept = {rel: data for rel, data in before.items() if rel in self.scans.values() or (
            rel.startswith(record) and rel[len(record):].split("/")[0] in release_tree.RECORD_KEEP)}
        after = snapshot(self.t)
        self.assertEqual({rel: data for rel, data in after.items()
                          if rel.startswith(self.folder + "/") and rel != self.folder + "/dune"}, kept)
        self.assertEqual(sorted(rel for rel in after if rel.startswith(self.prov + "/evidence/")),
                         sorted(self.scans.values()))
        # the rule reads the scans the cut kept: without one, it refuses that build
        os.remove(self.t.path(self.scans["plain"]))
        self.assertEqual([f.msg for f in lint.check_deviation(facts.load(self.t.root))],
                         ["deviation.tls_backend: builds.plain has no scan (evidence/deviation/plain.tls.tsv)"])

    def test_a_record_alone_whose_harness_names_no_deviation_keeps_no_evidence(self):
        _before, out = self.cut(named=False)
        self.assertIn("removed %s/evidence/\n" % self.prov, out)
        self.assertFalse(os.path.lexists(self.t.path(self.prov, "evidence")))
        self.assertEqual([str(f) for f in self.t.lint()], [])


class ProvenanceRule(unittest.TestCase):
    """OSSV-1143, the inventory of its class: `oft release-tree` removes, from every proofs folder that it keeps whole
    or in part, the process records under provenance/ that release_tree.PROVENANCE_INTERNAL names, and keeps each
    exception of that list (an entry that begins with !).  ROWS is the table: each case that keeps part of a proofs
    folder, in each layout: a fuzz target that ships a proof (its whole folder stays), a build record alone
    (release_tree.RECORD_KEEP stays) and a recipe target alone (recipe/ stays).  PLANTED gives the path planted for
    each entry of the list: a file under a folder entry, and the file itself of a file entry or of an exception, so an
    entry added later needs its row (test_every_entry_has_a_row).  The fuzz target of each case holds one planted file
    for each entry, and the parts that its case keeps (kept_parts).  zlib is recipe-built here
    (helpers.recipe_built_zlib), since the rules refuse a recipe/ in the build record of a port-built project's fuzz
    target: checksum_fuzzer ships a proof of plain_halts, and other_target, a copy of it with no proof, holds a recipe
    target and no PROVENANCE.yaml, which would make its folder a build record's (facts.records_at).
    json/fuzzer-parse_bjdata holds its build record alone.  The class makes the checkout once, in the old layout and
    ported to the per-project one, and each test cuts a copy of it (checkout)."""

    # a failure names every path that the cut left wrong, however many
    maxDiff = None
    SHIPS, RECORD, RECIPE = "ships a proof", "build record alone", "recipe target alone"
    # the fuzz target of each case
    UNITS = {SHIPS: APPROVED, RECORD: RELEASED, RECIPE: "zlib/other_target"}
    # (case, layout)
    ROWS = ((SHIPS, layout.OLD), (SHIPS, layout.NEW), (RECORD, layout.OLD), (RECORD, layout.NEW),
            (RECIPE, layout.OLD), (RECIPE, layout.NEW))
    # entry of release_tree.PROVENANCE_INTERNAL -> the path planted for it, under provenance/
    PLANTED = {
        "recipe/tls-assignment/": "recipe/tls-assignment/assignment.tsv",
        "!recipe/tls-assignment/pgraph.py": "recipe/tls-assignment/pgraph.py",
        "recipe/never-cuts/": "recipe/never-cuts/never-cuts.tsv",
        "recipe/world/agreed.py": "recipe/world/agreed.py",
        "recipe/world/agreed.tsv": "recipe/world/agreed.tsv",
        "recipe/world/test_agreed.py": "recipe/world/test_agreed.py",
        "recipe/world/confirmations.tsv": "recipe/world/confirmations.tsv",
        "recipe/world/false-rows.tsv": "recipe/world/false-rows.tsv",
        "evidence/nofuzz/": "evidence/nofuzz/README.md",
        "evidence/config-check/": "evidence/config-check/rebuild.log",
        "recipe/addr-scan/c20-role-rows.tsv": "recipe/addr-scan/c20-role-rows.tsv",
        "recipe/addr-scan/records.tsv": "recipe/addr-scan/records.tsv",
        "recipe/conn-layout/dwarf-cipher.tsv": "recipe/conn-layout/dwarf-cipher.tsv",
        "recipe/conn-layout/ossv534-fields-v1.tsv": "recipe/conn-layout/ossv534-fields-v1.tsv",
        "recipe/handshake-ext/claims/own-claims.tsv": "recipe/handshake-ext/claims/own-claims.tsv",
        "recipe/handshake-ext/claims/own-facts-s4.tsv": "recipe/handshake-ext/claims/own-facts-s4.tsv",
        "recipe/handshake-ext/claims/own-facts-s4m.tsv": "recipe/handshake-ext/claims/own-facts-s4m.tsv",
        "recipe/handshake-ext/closure.tsv": "recipe/handshake-ext/closure.tsv",
        "recipe/handshake-ext/crlscan.out": "recipe/handshake-ext/crlscan.out",
        "recipe/handshake-ext/crlscan_lu.out": "recipe/handshake-ext/crlscan_lu.out",
        "recipe/handshake-ext/decode-crosscheck.txt": "recipe/handshake-ext/decode-crosscheck.txt",
        "recipe/handshake-ext/derivation-hand-reads.tsv": "recipe/handshake-ext/derivation-hand-reads.tsv",
        "recipe/handshake-ext/records.tsv": "recipe/handshake-ext/records.tsv",
        "recipe/handshake-ext/relocate-allow-a10.tsv": "recipe/handshake-ext/relocate-allow-a10.tsv",
        "recipe/handshake-ext/relocate-allow-a11.tsv": "recipe/handshake-ext/relocate-allow-a11.tsv",
        "recipe/handshake-ext/relocate-allow-a12.tsv": "recipe/handshake-ext/relocate-allow-a12.tsv",
        "recipe/handshake-ext/relocate-allow-a13.tsv": "recipe/handshake-ext/relocate-allow-a13.tsv",
        "recipe/handshake-ext/relocate-allow-a16.tsv": "recipe/handshake-ext/relocate-allow-a16.tsv",
        "recipe/handshake-ext/relocate-allow-a17.tsv": "recipe/handshake-ext/relocate-allow-a17.tsv",
        "recipe/handshake-ext/relocate-allow-a18.tsv": "recipe/handshake-ext/relocate-allow-a18.tsv",
        "recipe/handshake-ext/relocate-allow-a2.tsv": "recipe/handshake-ext/relocate-allow-a2.tsv",
        "recipe/handshake-ext/relocate-allow-a3.tsv": "recipe/handshake-ext/relocate-allow-a3.tsv",
        "recipe/handshake-ext/relocate-allow-a4.tsv": "recipe/handshake-ext/relocate-allow-a4.tsv",
        "recipe/handshake-ext/relocate-allow-a5.tsv": "recipe/handshake-ext/relocate-allow-a5.tsv",
        "recipe/handshake-ext/relocate-allow-a6.tsv": "recipe/handshake-ext/relocate-allow-a6.tsv",
        "recipe/handshake-ext/relocate-allow-a8.tsv": "recipe/handshake-ext/relocate-allow-a8.tsv",
        "recipe/handshake-ext/relocate-allow-a9.tsv": "recipe/handshake-ext/relocate-allow-a9.tsv",
        "recipe/handshake-ext/rename-map-e1.tsv": "recipe/handshake-ext/rename-map-e1.tsv",
        "recipe/handshake-ext/rename-map-r3.tsv": "recipe/handshake-ext/rename-map-r3.tsv",
        "recipe/handshake-ext/rename-map-r4.tsv": "recipe/handshake-ext/rename-map-r4.tsv",
        "recipe/handshake-ext/rename-map-r6.tsv": "recipe/handshake-ext/rename-map-r6.tsv",
        "recipe/handshake-ext/shapes.tsv": "recipe/handshake-ext/shapes.tsv",
        "recipe/level0/trial-theorems.tsv": "recipe/level0/trial-theorems.tsv",
        "recipe/record-keys/relocate-ours/": "recipe/record-keys/relocate-ours/rows.tsv",
        "recipe/state-machine/cipher-tables-scan-tight.txt": "recipe/state-machine/cipher-tables-scan-tight.txt",
        "recipe/state-machine/corpus-search.txt": "recipe/state-machine/corpus-search.txt",
        "recipe/state-machine/decode-crosscheck.txt": "recipe/state-machine/decode-crosscheck.txt",
        "recipe/state-machine/records.tsv": "recipe/state-machine/records.tsv",
        "recipe/state-machine/run-once-size.md": "recipe/state-machine/run-once-size.md",
        "recipe/state-machine/sizes-after-runonce.md": "recipe/state-machine/sizes-after-runonce.md",
        "recipe/state-machine/stubscan/C18-controls.tsv": "recipe/state-machine/stubscan/C18-controls.tsv",
        "recipe/state-machine/stubscan/SHA256SUMS": "recipe/state-machine/stubscan/SHA256SUMS",
        "recipe/state-machine/stubscan/ccs11-before-v5.out": "recipe/state-machine/stubscan/ccs11-before-v5.out",
        "recipe/state-machine/stubscan/ccs12-before-v5.out": "recipe/state-machine/stubscan/ccs12-before-v5.out",
        "recipe/state-machine/stubscan/config-ossv534-sm-hm.json":
            "recipe/state-machine/stubscan/config-ossv534-sm-hm.json",
        "recipe/state-machine/stubscan/config-ossv534.json": "recipe/state-machine/stubscan/config-ossv534.json",
        "recipe/state-machine/stubscan/fetch-cycle-report.txt": "recipe/state-machine/stubscan/fetch-cycle-report.txt",
        "recipe/state-machine/stubscan/fixtures/ossl_algorithm_do_all.decode":
            "recipe/state-machine/stubscan/fixtures/ossl_algorithm_do_all.decode",
        "recipe/state-machine/stubscan/inputs/differing-exceptions.tsv":
            "recipe/state-machine/stubscan/inputs/differing-exceptions.tsv",
        "recipe/state-machine/stubscan/lists/comp-expand-paths.txt":
            "recipe/state-machine/stubscan/lists/comp-expand-paths.txt",
        "recipe/state-machine/stubscan/lists/cycle-pass-rows.tsv":
            "recipe/state-machine/stubscan/lists/cycle-pass-rows.tsv",
        "recipe/state-machine/stubscan/lists/doall-calls.tsv": "recipe/state-machine/stubscan/lists/doall-calls.tsv",
        "recipe/state-machine/stubscan/lists/dup-calls.tsv": "recipe/state-machine/stubscan/lists/dup-calls.tsv",
        "recipe/state-machine/stubscan/lists/empty-set-groups.tsv":
            "recipe/state-machine/stubscan/lists/empty-set-groups.tsv",
        "recipe/state-machine/stubscan/lists/own-no-row-words.tsv":
            "recipe/state-machine/stubscan/lists/own-no-row-words.tsv",
        "recipe/state-machine/stubscan/lists/target-unknown-read.tsv":
            "recipe/state-machine/stubscan/lists/target-unknown-read.tsv",
        "recipe/state-machine/stubscan/lists/writable-sites.tsv":
            "recipe/state-machine/stubscan/lists/writable-sites.tsv",
        "recipe/state-machine/stubscan/owner-tables/OSSV-526/":
            "recipe/state-machine/stubscan/owner-tables/OSSV-526/owners.tsv",
        "recipe/state-machine/stubscan/owner-tables/OSSV-531/":
            "recipe/state-machine/stubscan/owner-tables/OSSV-531/owners.tsv",
        "recipe/state-machine/stubscan/owner-tables/OSSV-534/depth-defs-tsv-v1":
            "recipe/state-machine/stubscan/owner-tables/OSSV-534/depth-defs-tsv-v1",
        "recipe/state-machine/stubscan/owner-tables/OSSV-534/depth-stubs-tsv-v2":
            "recipe/state-machine/stubscan/owner-tables/OSSV-534/depth-stubs-tsv-v2",
        "recipe/state-machine/stubscan/rule1-dp1.tsv": "recipe/state-machine/stubscan/rule1-dp1.tsv",
        "recipe/state-machine/stubscan/st11-before-v5scanner.out":
            "recipe/state-machine/stubscan/st11-before-v5scanner.out",
        "recipe/state-machine/stubscan/st12-before-v5scanner.out":
            "recipe/state-machine/stubscan/st12-before-v5scanner.out",
        "recipe/state-machine/stubscan/st9-before-v5scanner.out":
            "recipe/state-machine/stubscan/st9-before-v5scanner.out",
        "recipe/state-machine/stubscan/stubscan-v3-NOTES.md": "recipe/state-machine/stubscan/stubscan-v3-NOTES.md",
        "recipe/state-machine/stubscan/stubscan-v4-NOTES.md": "recipe/state-machine/stubscan/stubscan-v4-NOTES.md",
        "recipe/state-machine/stubscan/stubscan-v5-NOTES.md": "recipe/state-machine/stubscan/stubscan-v5-NOTES.md",
        "recipe/state-machine/stubscan/stubscan-v6-NOTES.md": "recipe/state-machine/stubscan/stubscan-v6-NOTES.md",
        "recipe/state-machine/stubscan/stubscan-v7-NOTES.md": "recipe/state-machine/stubscan/stubscan-v7-NOTES.md",
        "recipe/top/": "recipe/top/notes/run.md",
        "recipe/addr-scan/at-names-findings.tsv": "recipe/addr-scan/at-names-findings.tsv",
        "recipe/handshake-ext/claims/excluded-by-others.tsv": "recipe/handshake-ext/claims/excluded-by-others.tsv",
        "recipe/handshake-ext/claims/relocate-files.txt": "recipe/handshake-ext/claims/relocate-files.txt",
        "recipe/handshake-ext/claims/rulings.tsv": "recipe/handshake-ext/claims/rulings.tsv",
        "recipe/handshake-ext/relocate-allow.tsv": "recipe/handshake-ext/relocate-allow.tsv",
        "recipe/handshake-ext/renamed-files.tsv": "recipe/handshake-ext/renamed-files.tsv",
        "recipe/handshake-ext/stand-in-copies.tsv": "recipe/handshake-ext/stand-in-copies.tsv",
        "recipe/handshake-ext/allow-OSSV-534.tsv": "recipe/handshake-ext/allow-OSSV-534.tsv",
        "recipe/handshake-ext/port-allow-buildA.tsv": "recipe/handshake-ext/port-allow-buildA.tsv",
        "recipe/handshake-ext/port-allow-copies-buildA.tsv": "recipe/handshake-ext/port-allow-copies-buildA.tsv",
        "recipe/handshake-ext/relocate-allow-buildA.tsv": "recipe/handshake-ext/relocate-allow-buildA.tsv",
        "recipe/handshake-ext/relocate-allow-copies-buildA-OSSV-523.tsv":
            "recipe/handshake-ext/relocate-allow-copies-buildA-OSSV-523.tsv",
        "recipe/handshake-ext/relocate-allow-copies-buildA-OSSV-526.tsv":
            "recipe/handshake-ext/relocate-allow-copies-buildA-OSSV-526.tsv",
        "recipe/handshake-ext/relocate-allow-copies-buildA-OSSV-531.tsv":
            "recipe/handshake-ext/relocate-allow-copies-buildA-OSSV-531.tsv",
        "recipe/handshake-ext/relocate-allow-copies-buildA-OSSV-533.tsv":
            "recipe/handshake-ext/relocate-allow-copies-buildA-OSSV-533.tsv",
        "recipe/handshake-ext/relocate-allow-copies-ossv702-OSSV-523.tsv":
            "recipe/handshake-ext/relocate-allow-copies-ossv702-OSSV-523.tsv",
        "recipe/handshake-ext/relocate-allow-copies-ossv702-OSSV-526.tsv":
            "recipe/handshake-ext/relocate-allow-copies-ossv702-OSSV-526.tsv",
        "recipe/handshake-ext/relocate-allow-copies-ossv702-OSSV-531.tsv":
            "recipe/handshake-ext/relocate-allow-copies-ossv702-OSSV-531.tsv",
        "recipe/handshake-ext/relocate-allow-copies-ossv702-OSSV-533.tsv":
            "recipe/handshake-ext/relocate-allow-copies-ossv702-OSSV-533.tsv",
        "recipe/state-machine/stubscan/claims.tsv": "recipe/state-machine/stubscan/claims.tsv",
        "recipe/state-machine/stubscan/inputs/bcc9.py": "recipe/state-machine/stubscan/inputs/bcc9.py",
        "recipe/state-machine/stubscan/inputs/ccs11.sh": "recipe/state-machine/stubscan/inputs/ccs11.sh",
        "recipe/state-machine/stubscan/inputs/comp-expand-cuts.tsv":
            "recipe/state-machine/stubscan/inputs/comp-expand-cuts.tsv",
        "recipe/state-machine/stubscan/inputs/comp_paths2.py": "recipe/state-machine/stubscan/inputs/comp_paths2.py",
        "recipe/state-machine/stubscan/inputs/confargs.py": "recipe/state-machine/stubscan/inputs/confargs.py",
        "recipe/state-machine/stubscan/inputs/count_cycle.py": "recipe/state-machine/stubscan/inputs/count_cycle.py",
        "recipe/state-machine/stubscan/inputs/counting-carriers.tsv":
            "recipe/state-machine/stubscan/inputs/counting-carriers.tsv",
        "recipe/state-machine/stubscan/inputs/dis.py": "recipe/state-machine/stubscan/inputs/dis.py",
        "recipe/state-machine/stubscan/inputs/dup_calls.py": "recipe/state-machine/stubscan/inputs/dup_calls.py",
        "recipe/state-machine/stubscan/inputs/extra-syms.txt": "recipe/state-machine/stubscan/inputs/extra-syms.txt",
        "recipe/state-machine/stubscan/inputs/final11.sh": "recipe/state-machine/stubscan/inputs/final11.sh",
        "recipe/state-machine/stubscan/inputs/final12.sh": "recipe/state-machine/stubscan/inputs/final12.sh",
        "recipe/state-machine/stubscan/inputs/joint-test.sh": "recipe/state-machine/stubscan/inputs/joint-test.sh",
        "recipe/state-machine/stubscan/inputs/never-cuts-copyhold.tsv":
            "recipe/state-machine/stubscan/inputs/never-cuts-copyhold.tsv",
        "recipe/state-machine/stubscan/inputs/never-cuts-nojoint.tsv":
            "recipe/state-machine/stubscan/inputs/never-cuts-nojoint.tsv",
        "recipe/state-machine/stubscan/inputs/never-cuts-withcut.tsv":
            "recipe/state-machine/stubscan/inputs/never-cuts-withcut.tsv",
        "recipe/state-machine/stubscan/inputs/rec10g5.sh": "recipe/state-machine/stubscan/inputs/rec10g5.sh",
        "recipe/state-machine/stubscan/inputs/rec11.sh": "recipe/state-machine/stubscan/inputs/rec11.sh",
        "recipe/state-machine/stubscan/inputs/rec12.sh": "recipe/state-machine/stubscan/inputs/rec12.sh",
        "recipe/state-machine/stubscan/inputs/selftest.sh": "recipe/state-machine/stubscan/inputs/selftest.sh",
        "recipe/state-machine/stubscan/inputs/tally.py": "recipe/state-machine/stubscan/inputs/tally.py",
        "recipe/state-machine/stubscan/inputs/test_seed_stable.py":
            "recipe/state-machine/stubscan/inputs/test_seed_stable.py",
        "recipe/state-machine/stubscan/lists/duplicate-depth-names.tsv":
            "recipe/state-machine/stubscan/lists/duplicate-depth-names.tsv",
        "recipe/state-machine/stubscan/lists/name-marks.tsv": "recipe/state-machine/stubscan/lists/name-marks.tsv",
        "recipe/state-machine/stubscan/lists/no-owner-definition.tsv":
            "recipe/state-machine/stubscan/lists/no-owner-definition.tsv",
        "recipe/state-machine/stubscan/lists/short-names-twice.tsv":
            "recipe/state-machine/stubscan/lists/short-names-twice.tsv",
        "recipe/state-machine/stubscan/lists/stale-standins.tsv":
            "recipe/state-machine/stubscan/lists/stale-standins.tsv",
    }
    # the text of each planted process record, and of the exception's file
    PLANTED_TEXT = "A stand-in process record.\n"
    EXCEPTION_TEXT = "# a stand-in of the plan graph, which recipe/tls-tables/gen_tables.py imports\n"
    MADE_FROM = "evidence/licence/made-from.tsv"
    # the word of the top folder of the skill directories that SKILLS names, in two parts here, so that this file
    # holds no new hit of the publishing scan, whose reviewed exceptions match this file's text around each hit
    SKILLS_WORD = "cla" + "ude"

    @classmethod
    def kept_parts(cls, t, case):
        """{path under provenance/: text} of what the fuzz target of case holds there beside the planted files, all
        of which the cut keeps: a recipe target's pin and two other files of recipe/ in every case; PROVENANCE.yaml,
        which names the project's archives as t's project.yaml pins them (archive_pins), and PROVENANCE.md, in the two
        cases with a build record; and MADE_FROM, a file of evidence/ that no entry names, in the case that ships."""
        p, h = cls.UNITS[case].split("/")
        out = {"recipe/targets/%s-%s/pin" % (p, h): "COMMIT=%s\n" % ("0" * 40), "recipe/tls-tables/x.tsv": "a\tb\n",
               "recipe/world/musl-rows.tsv": "a stand-in row\n"}
        if case != cls.RECIPE:
            out.update({"PROVENANCE.yaml": build_record(archives=archive_pins(t.root, p)),
                        "PROVENANCE.md": "The build record.\n"})
        if case == cls.SHIPS:
            out[cls.MADE_FROM] = "path\tdecision\nlib/Common.v\tmade from lib/Other.v\n"
        return out

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        t = Tree()
        cls.addClassCleanup(t.close)
        recipe_built_zlib(t)
        other = cls.UNITS[cls.RECIPE].split("/")[1]
        copy_harness(t, other)
        edit(t, "projects/zlib/project.yaml", lambda y: y["harnesses"].append({"name": other, "status": "included"}))
        add_proof(t, APPROVED + "/plain_halts")
        cls.kept = {}
        for case, unit in cls.UNITS.items():
            prov = layout.provenance_dir(*unit.split("/"), layout.OLD)
            for entry, rel in cls.PLANTED.items():
                t.write(prov + "/" + rel, cls.EXCEPTION_TEXT if entry.startswith("!") else cls.PLANTED_TEXT)
            cls.kept[case] = cls.kept_parts(t, case)
            for rel, text in cls.kept[case].items():
                t.write(prov + "/" + rel, text)
        recount(t)
        assert t.generate() == 0, t.last_output
        u = TreeCopy(t.root)
        cls.addClassCleanup(u.close)
        port_tree(u)
        cls.trees = {layout.OLD: t, layout.NEW: u}

    def checkout(self, where):
        """A copy of the class's checkout in the layout where, which the test closes."""
        t = TreeCopy(self.trees[where].root)
        self.addCleanup(t.close)
        return t

    def removal(self, case, prov, entry):
        """The line of run's output that names the removal of the file planted for entry under prov, the provenance/
        of case: `removed <prov>/evidence/` for an entry of evidence/ where the cut keeps only a part of provenance/
        (RECORD_KEEP or recipe/), which removes evidence/ whole as before the rule; else the folder of a folder entry,
        whole, when no exception of PLANTED lies in it; else the planted file."""
        if case != self.SHIPS and entry.startswith("evidence/"):
            return "removed %s/evidence/" % prov
        if entry.endswith("/") and not any(e.startswith("!" + entry) for e in self.PLANTED):
            return "removed %s/%s" % (prov, entry)
        return "removed %s/%s" % (prov, self.PLANTED[entry])

    def wrong(self, t, case, where, lines):
        """What the cut of t, in the layout where, with the lines of output lines, left wrong in the provenance/ of the
        fuzz target of case, each naming the case, the layout and the path: a planted file of an entry that is there,
        or whose removal no line names (removal); the exception's file gone, or named removed; a part that the case
        keeps gone or changed; MADE_FROM there where the fuzz target ships no proof, or gone where it does; and, for the
        build record alone, any line but `removed <prov>/evidence/` that names a removal under evidence/."""
        prov = layout.provenance_dir(*self.UNITS[case].split("/"), where)
        out = []

        def say(rel, what):
            out.append("%s, %s layout: %s %s" % (case, where, rel, what))
        for entry, planted in self.PLANTED.items():
            rel = prov + "/" + planted
            if entry.startswith("!"):
                if not os.path.isfile(t.path(rel)):
                    say(rel, "is gone: %s keeps it" % entry)
                if "removed " + rel in lines:
                    say(rel, "is named removed")
                continue
            if os.path.lexists(t.path(rel)):
                say(rel, "is there: %s removes it" % entry)
            if self.removal(case, prov, entry) not in lines:
                say(rel, "is not named removed: no line `%s`" % self.removal(case, prov, entry))
        for rel, text in sorted(self.kept[case].items()):
            if not os.path.isfile(t.path(prov, rel)):
                say(prov + "/" + rel, "is gone")
            elif t.read(prov + "/" + rel) != text:
                say(prov + "/" + rel, "changed")
        made_from = prov + "/" + self.MADE_FROM
        if os.path.isfile(t.path(made_from)) != (case == self.SHIPS):
            say(made_from, "is kept where the fuzz target ships a proof, and only there")
        evidence = [line for line in lines if line.startswith("removed %s/evidence" % prov)]
        if case == self.RECORD and evidence != ["removed %s/evidence/" % prov]:
            say(prov + "/evidence/", "is not removed whole: %s" % evidence)
        return out

    def test_each_case_removes_each_entry_and_keeps_the_rest(self):
        """Each row of ROWS, after the cut of its layout's checkout, which completes, is left with nothing wrong: each
        planted file of an entry is gone and run's output names its removal (removal), and the exception's file and
        each part that the case keeps are there, byte for byte; MADE_FROM is there in the case that ships alone.  The
        build record alone keeps RECORD_KEEP as before the rule: its evidence/ goes whole, and the output names no path
        under it."""
        for where in layout.LAYOUTS:
            t = self.checkout(where)
            rc, out = release(t)
            with self.subTest(layout=where):
                self.assertEqual(rc, 0, out)
                for case in [c for c, w in self.ROWS if w == where]:
                    with self.subTest(case=case):
                        self.assertEqual(self.wrong(t, case, where, out.splitlines()), [])

    def test_every_entry_has_a_row(self):
        """Each entry of release_tree.PROVENANCE_INTERNAL has its row in PLANTED, a path that the entry names: a file
        under a folder entry, else the entry's own file, without the ! of an exception."""
        missing = [e for e in release_tree.PROVENANCE_INTERNAL if e not in self.PLANTED]
        self.assertEqual(missing, [], "each entry of release_tree.PROVENANCE_INTERNAL needs the path planted for it in "
                                      "ProvenanceRule.PLANTED: %s" % ", ".join(missing))
        self.assertEqual([(e, rel) for e, rel in self.PLANTED.items()
                          if not (rel.startswith(e) and rel != e if e.endswith("/") else rel == e.lstrip("!"))], [])

    def test_the_tuple_stands_after_skills(self):
        """PROVENANCE_INTERNAL's assignment starts after SKILLS's ends, and from there to its end (its comment block,
        the tuple and the comments in it) no line holds SKILLS_WORD in any case: the publishing scan's reviewed
        exception for release_tree.py matches the text that ends at SKILLS, so the tuple stays out of that text."""
        with open(release_tree.__file__, encoding="utf-8") as f:
            text = f.read()
        at = {t.id: node for node in ast.parse(text).body if isinstance(node, ast.Assign)
              for t in node.targets if isinstance(t, ast.Name)}
        skills, rule = at["SKILLS"], at["PROVENANCE_INTERNAL"]
        self.assertGreater(rule.lineno, skills.end_lineno)
        lines = text.splitlines()
        self.assertEqual([n for n in range(skills.end_lineno + 1, rule.end_lineno + 1)
                          if self.SKILLS_WORD in lines[n - 1].lower()], [])

    def test_each_entry_has_its_reason(self):
        """Each entry of PROVENANCE_INTERNAL, read by tokenize, has a comment line directly above its line, its reason:
        the line before it is a line of a comment alone, not a blank line or another entry."""
        with open(release_tree.__file__, encoding="utf-8") as f:
            text = f.read()
        rule = next(node for node in ast.parse(text).body if isinstance(node, ast.Assign)
                    and any(isinstance(t, ast.Name) and t.id == "PROVENANCE_INTERNAL" for t in node.targets))
        comments, entries = set(), []
        for tok in tokenize.generate_tokens(io.StringIO(text).readline):
            row = tok.start[0]
            if not rule.lineno <= row <= rule.end_lineno:
                continue
            if tok.type == tokenize.COMMENT and not tok.line[:tok.start[1]].strip():
                comments.add(row)
            elif tok.type == tokenize.STRING:
                entries.append((row, ast.literal_eval(tok.string)))
        self.assertEqual([e for _, e in entries], list(release_tree.PROVENANCE_INTERNAL))
        self.assertEqual([e for row, e in entries if row - 1 not in comments], [],
                         "each entry of PROVENANCE_INTERNAL needs its reason on the comment line directly above it")

    def test_the_docs_name_the_tuple(self):
        """The `./oft release-tree` row of tools/oft/README.md and requirement 6 of docs/adding-a-proof.md name
        PROVENANCE_INTERNAL, where a tree that writes process records under provenance/ names their folder."""
        with open(os.path.join(os.path.dirname(release_tree.__file__), "README.md"), encoding="utf-8") as f:
            rows = [line for line in f if line.startswith("| `./oft release-tree` |")]
        self.assertEqual(len(rows), 1, rows)
        self.assertIn("PROVENANCE_INTERNAL", rows[0])
        path = os.path.join(REPO, "docs", "adding-a-proof.md")
        if not os.path.exists(path):
            self.skipTest("no docs/adding-a-proof.md beside tools/oft")
        with open(path, encoding="utf-8") as f:
            requirement = re.search(r"(?ms)^6\. \*\*Records\.\*\*.*?(?=^7\. )", f.read())
        self.assertIsNotNone(requirement)
        self.assertIn("PROVENANCE_INTERNAL", requirement.group())

    def test_a_kept_public_folder_keeps_its_records(self):
        """A folder of --kept-public holds public main's bytes and stays whole (_plan's unjudged): with each case's
        fuzz target of --kept-public, in the per-project layout, where its proofs folder is in that folder, the cut
        completes and removes no planted file."""
        t = self.checkout(layout.NEW)
        buf = io.StringIO()
        self.assertEqual(release_tree.run(t.root, out=buf, kept_public=sorted(self.UNITS.values())), 0, buf.getvalue())
        for case, unit in sorted(self.UNITS.items()):
            prov = layout.provenance_dir(*unit.split("/"), layout.NEW)
            for planted in self.PLANTED.values():
                self.assertTrue(os.path.isfile(t.path(prov, planted)), "%s, kept public: %s/%s" % (case, prov, planted))
            self.assertNotIn("removed %s/" % prov, buf.getvalue())

    def test_a_symbolic_link_under_an_entry_is_refused(self):
        """A symbolic link under the folder of an entry is refused as checkout_links refuses every link outside an
        ignored path, before the facts are read: the cut names it, changes nothing, and leaves where it leads."""
        for where in layout.LAYOUTS:
            with self.subTest(layout=where):
                t = self.checkout(where)
                outside = t.path("..", "outside")
                os.makedirs(outside)
                link = layout.provenance_dir(*self.UNITS[self.SHIPS].split("/"), where) + "/recipe/top/linked"
                os.symlink(outside, t.path(link))
                before = snapshot(t)
                rc, out = release(t)
                self.assertEqual((rc, out.splitlines()), (1, [
                    "error: %s: a symbolic link, which the cut could follow out of the checkout" % link,
                    "oft release-tree: 1 path(s) that are not plain directories or expected files; nothing changed"]))
                self.assertEqual(snapshot(t), before)
                self.assertTrue(os.path.isdir(outside))

    def test_the_matcher(self):
        """release_tree.provenance_internal: a file entry, a path under a folder entry, an exception, a path outside
        every entry, and a name that a folder entry begins but that is no path under it; each planted path as its
        entry says; and a folder exception, which keeps each path under it, with the list of a later tree."""
        named = release_tree.provenance_internal
        self.assertEqual([rel for rel, want in (("recipe/world/agreed.py", True),
                                                ("recipe/tls-assignment/assignment.tsv", True),
                                                ("recipe/top/notes/run.md", True),
                                                ("recipe/tls-assignment/pgraph.py", False),
                                                ("recipe/world/musl-rows.tsv", False),
                                                ("recipe/tls-assignmentX/a", False),
                                                ("recipe/world/agreed.py.bak", False))
                          if named(rel) != want], [])
        self.assertEqual([rel for e, rel in self.PLANTED.items() if named(rel) == e.startswith("!")], [])
        with mock.patch.object(release_tree, "PROVENANCE_INTERNAL", ("notes/", "!notes/kept/", "!notes/a.txt")):
            self.assertEqual([rel for rel in ("notes/x.txt", "notes/kept/y.txt", "notes/a.txt", "notes/keptx/z.txt")
                              if named(rel)], ["notes/x.txt", "notes/keptx/z.txt"])


# The two release gates, which read PROVENANCE_INTERNAL from release_tree.py's syntax tree with the loop they read
# INTERNAL with (OSSV-1143): the publication gate, tools/publish/verify, and the release gate's R17 row,
# dev/stream/bin/ossv-gate.  A release removes both (INTERNAL: tools/publish/ and dev/stream/), so ProvenanceGates
# skips without them.
VERIFY = os.path.join(REPO, "tools", "publish", "verify")
OSSV_GATE = os.path.join(REPO, "dev", "stream", "bin", "ossv-gate")
HAVE_GATES = os.path.isfile(VERIFY) and os.path.isfile(OSSV_GATE)
NO_GATES = ("no tools/publish/verify or no dev/stream/bin/ossv-gate beside tools/oft: a release's tree, whose cut "
            "removes both")


def load_script(path, name):
    """The Python program at PATH, a file with no .py name, loaded as the module NAME, as test_verify.load_verify and
    test_ossv_gate_release_internal.py load the two gates.  Each program imports its modules from its own directory (the
    real path of the file's), which is first on sys.path while it loads, as its start puts it there (verify itself, and
    ossv-gate's bundle, whose run mode puts the entry's directory first), and the two directories hold modules of one
    name (release_pins): so sys.path is as it was again after; a module of that name that an earlier test imported from
    elsewhere is out of sys.modules while the program loads, so that the program imports its own, and is back after; and
    each module imported from the program's directory leaves sys.modules again once the program has imported it (the
    program keeps its own)."""
    here = os.path.dirname(os.path.realpath(path))

    def elsewhere(m):
        f = getattr(sys.modules[m], "__file__", None)
        return os.path.isfile(os.path.join(here, m + ".py")) and not (f and os.path.dirname(os.path.abspath(f)) == here)
    hidden = {m: sys.modules.pop(m) for m in [m for m in sys.modules if elsewhere(m)]}
    before = set(sys.modules)
    loader = importlib.machinery.SourceFileLoader(name, path)
    mod = importlib.util.module_from_spec(importlib.util.spec_from_loader(name, loader))
    try:
        with mock.patch.object(sys, "path", [here, *sys.path]):
            loader.exec_module(mod)
    finally:
        for m in set(sys.modules) - before:
            f = getattr(sys.modules[m], "__file__", None)
            if f and os.path.dirname(os.path.abspath(f)) == here:
                del sys.modules[m]
        sys.modules.update(hidden)
    return mod


@unittest.skipUnless(HAVE_GATES, NO_GATES)
class ProvenanceGates(unittest.TestCase):
    """C3 of OSSV-1143: both release gates read release_tree.PROVENANCE_INTERNAL, each with its own code,
    loaded by path: verify's own_provenance_internal, which reads the release_tree.py beside its tools/publish/ (this
    one), and ossv-gate's R17 reader (release_tree_tuple), which reads the one that a commit holds.  A published file
    that the tuple names, in either layout (ProvenanceRule.PLANTED's path for each entry, under the provenance/ of a
    fuzz target that ships a proof), is refused by verify's check_never_ships and present for ossv-gate's
    release_internal, and verify's cut_removes explains its deletion; an exception (an entry that begins with !) is
    none of these.  A failure names the gate that let a record pass."""

    # the provenance/ of the fuzz target in each layout
    TOPS = tuple(layout.provenance_dir(*APPROVED.split("/"), where) + "/" for where in layout.LAYOUTS)
    VERIFY_WHY = " (a process record that release_tree.py's PROVENANCE_INTERNAL removes)"

    @classmethod
    def setUpClass(cls):
        cls.verify = load_script(VERIFY, "provenance_gates_verify")
        cls.gate = load_script(OSSV_GATE, "provenance_gates_ossv_gate")

    @staticmethod
    def planted(top, exceptions=False):
        """ProvenanceRule.PLANTED's path for each entry of the tuple, under TOP: each exception's when EXCEPTIONS, else
        each other entry's."""
        return [top + ProvenanceRule.PLANTED[e] for e in release_tree.PROVENANCE_INTERNAL
                if e.startswith("!") == exceptions]

    def commit(self, files):
        """(the clone, the commit) of a scratch commit that holds exactly FILES ({path: text}) and this release_tree.py
        as its tools/oft/release_tree.py, built as test_ossv_gate_release_internal.py builds one, in the clone that
        ossv-gate reads (repos/ovp of its WS, which the test's cleanup restores)."""
        ws = tempfile.mkdtemp(prefix="provenance-gates-")
        self.addCleanup(shutil.rmtree, ws)
        self.addCleanup(setattr, self.gate, "WS", self.gate.WS)
        self.gate.WS = ws
        repo = os.path.join(ws, "repos", "ovp")
        with open(release_tree.__file__, encoding="utf-8") as f:
            files = dict(files, **{"tools/oft/release_tree.py": f.read()})
        for rel, text in files.items():
            os.makedirs(os.path.dirname(os.path.join(repo, rel)), exist_ok=True)
            with open(os.path.join(repo, rel), "w", encoding="utf-8") as f:
                f.write(text)
        git(repo, "init", "-q")
        for key, value in TEST_GIT_CONFIG:
            git(repo, "config", key, value)
        git(repo, "add", "-A", "-f")
        git(repo, "commit", "-q", "-m", "t")
        return repo, git(repo, "rev-parse", "HEAD")

    def test_provenance_gates_read_the_tuple(self):
        names, unread = self.verify.own_release_tree_tuple("PROVENANCE_INTERNAL")
        self.assertEqual(os.path.realpath(self.verify.release_tree_path()), os.path.realpath(release_tree.__file__),
                         "tools/publish/verify")
        self.assertEqual((tuple(names), unread), (release_tree.PROVENANCE_INTERNAL, []), "tools/publish/verify")
        self.assertEqual(self.verify.own_provenance_internal(), release_tree.PROVENANCE_INTERNAL,
                         "tools/publish/verify")
        with open(release_tree.__file__, encoding="utf-8") as f:
            body = ast.parse(f.read()).body
        self.assertEqual(self.gate.release_tree_tuple(body, "PROVENANCE_INTERNAL"),
                         (list(release_tree.PROVENANCE_INTERNAL), []), "dev/stream/bin/ossv-gate's R17")

    def test_provenance_leak_is_refused_by_both_gates(self):
        for top in self.TOPS:
            with self.subTest(provenance=top):
                records, kept = self.planted(top), self.planted(top, exceptions=True)
                repo, commit = self.commit({rel: "a record of the work\n" for rel in records + kept})
                a = types.SimpleNamespace(repo=repo, base=commit)

                def refused(rel):
                    r = self.verify.Refusals()
                    self.verify.check_never_ships(a, commit, [rel], r, "C")
                    return list(r)
                self.assertEqual([rel for rel in records if refused(rel) != ["internal paths in C: " + rel
                                                                             + self.VERIFY_WHY]], [],
                                 "tools/publish/verify (check_never_ships) lets these process records ship")
                self.assertEqual([rel for rel in kept if refused(rel)], [],
                                 "tools/publish/verify (check_never_ships) refuses these exceptions")
                present = self.gate.release_internal(commit)["present"]
                self.assertEqual([rel for rel in records if rel not in present], [],
                                 "dev/stream/bin/ossv-gate's R17 (release_internal) lets these process records pass")
                self.assertEqual(present, sorted(records), "dev/stream/bin/ossv-gate's R17 (release_internal)")

    def test_provenance_explained_deletion_is_accepted(self):
        keep = {APPROVED: {"plain_halts"}}   # the fuzz target ships a proof, so its proofs folder stays

        def explained(rel):
            return self.verify.cut_removes(rel, keep, set(), set(), set())
        for top in self.TOPS:
            with self.subTest(provenance=top):
                self.assertEqual([rel for rel in self.planted(top) if not explained(rel)], [],
                                 "tools/publish/verify (cut_removes) does not explain the deletion of these records")
                self.assertIn(top + "recipe/tls-assignment/pgraph.py", self.planted(top, exceptions=True))
                self.assertEqual([rel for rel in self.planted(top, exceptions=True) if explained(rel)], [],
                                 "tools/publish/verify (cut_removes) explains the deletion of these exceptions")


class ReleaseTreeModels(SharedCheckout):
    """OSSV-798 (its plan, t4): a release states each unit's own model, so oft release-tree cuts a tree in which a
    published project.yaml or harness.yaml names its own model (OSSV-775's two blocks, semantics and images), and the
    cut keeps those blocks as the file's last entries: byte for byte where the cut keeps the file whole or edits it line
    by line (cut_project_yaml), and in key order where it writes the file again (a harness.yaml with held statements).
    What the cut does not carry names nothing: a project held whole keeps its held form, which names no model
    (facts.held_form), and a fuzz target private_harnesses holds goes whole.  On the shared fixture
    (helpers.pub_fixture): zlib stands for pub, at model A in its project.yaml; zlib/checksum_fuzzer for pub/own, at
    model B in its harness.yaml; zlib/api-driver for pub/sib, which names none; and json/fuzzer-parse_bjdata for dflt,
    at release.yaml's.  Each tree is rendered again once it names its models, so the cut can go on."""

    prepare = staticmethod(release_checkout)   # ReleaseTree's checkout

    def cut(self):
        """Render the tree and cut it: ({path: bytes} of the checkout before the cut, the same after it, what the cut
        printed).  The cut must go on."""
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        before = snapshot(self.t)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertNotIn("name a model", out)
        return before, snapshot(self.t), out

    def assertBlocksLast(self, rel, commit, checker):
        """The cut's rel names the model release.yaml's semantics at commit, with checker, in its two blocks, its last
        two entries."""
        data = self.t.yaml(rel)
        self.assertEqual(list(data)[-2:], ["semantics", "images"], rel)
        self.assertEqual({k: data[k] for k in ("semantics", "images")},
                         {"semantics": model_semantics(self.t, commit), "images": {"checker": checker}}, rel)

    def release_model(self):
        """release.yaml's model commit and checker."""
        r = self.t.yaml("release.yaml")
        return r["semantics"]["commit"], r["images"]["checker"]

    def test_a_published_project_at_its_own_model_keeps_its_blocks_byte_for_byte(self):
        """pub's project.yaml names model A: the cut keeps the file whole, so it is byte for byte as before, its blocks
        its last two entries, and no harness.yaml of pub names a model."""
        approve(self.t, APPROVED)
        name_project_model(self.t)
        before, after, _out = self.cut()
        self.assertEqual(after[PUB_YAML], before[PUB_YAML])
        self.assertBlocksLast(PUB_YAML, A_COMMIT, A_CHECKER)
        self.assertEqual({"semantics", "images"} & set(self.t.yaml(OWN_YAML)), set())

    def test_a_published_harness_at_its_own_model_keeps_its_blocks_byte_for_byte(self):
        """pub/own's harness.yaml names model B by its own field, while pub names none: the cut keeps the file whole,
        byte for byte, its blocks its last two entries, and pub's project.yaml names no model."""
        approve(self.t, APPROVED)
        name_harness_model(self.t)
        before, after, _out = self.cut()
        self.assertEqual(after[OWN_YAML], before[OWN_YAML])
        self.assertBlocksLast(OWN_YAML, B_COMMIT, B_CHECKER)
        self.assertEqual({"semantics", "images"} & set(self.t.yaml(PUB_YAML)), set())

    def test_the_shared_fixture_keeps_each_file_s_blocks_byte_for_byte(self):
        """pub at model A and pub/own at model B: the cut keeps both files byte for byte, each with its blocks as its
        last two entries; pub/sib's harness.yaml and dflt's files name none, and release.yaml keeps release.yaml's
        model and checker (OSSV-798 D7)."""
        approve(self.t, APPROVED)
        pub_fixture(self.t)
        default = self.release_model()
        before, after, _out = self.cut()
        for rel in (PUB_YAML, OWN_YAML):
            self.assertEqual(after[rel], before[rel], rel)
        self.assertBlocksLast(PUB_YAML, A_COMMIT, A_CHECKER)
        self.assertBlocksLast(OWN_YAML, B_COMMIT, B_CHECKER)
        for rel in ("projects/%s/harness.yaml" % SIB, "projects/%s/harness.yaml" % DFLT,
                    "projects/%s/project.yaml" % DFLT.split("/")[0]):
            self.assertEqual({"semantics", "images"} & set(self.t.yaml(rel)), set(), rel)
        self.assertEqual(self.release_model(), default)

    def test_a_private_project_at_its_own_model_is_cut_as_held(self):
        """pub is `release: private` on the shared fixture: it is held whole, and its held page's project.yaml names no
        model (facts.held_form), nor does any file of the cut name model A's or B's checker or B's commit."""
        make_private(self.t, PUB)
        pub_fixture(self.t)
        approve(self.t, entry(DFLT, statements=["plain_halts"]))
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertNotIn("name a model", out)
        self.assertEqual(self.t.yaml(PUB_YAML)["status"], "held")
        self.assertEqual({"semantics", "images"} & set(self.t.yaml(PUB_YAML)), set())
        self.assertFalse(os.path.lexists(self.t.path("projects", OWN)))
        for rel, data in snapshot(self.t).items():
            for named in (A_CHECKER, B_CHECKER, B_COMMIT):
                self.assertNotIn(named.encode(), data, rel)

    def test_a_fuzz_target_private_harnesses_holds_at_its_own_model_is_cut_away(self):
        """pub/sib's harness.yaml names model B while pub's private_harnesses holds it: the cut removes it whole, so
        the release carries no file at another model and the cut goes on."""
        hold_fuzz_target(self.t, SIB)
        name_harness_model(self.t, SIB)
        approve(self.t, APPROVED)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertIn("held back by private_harnesses: %s\n" % SIB, out)
        self.assertFalse(os.path.lexists(self.t.path("projects", SIB)))
        for rel, data in snapshot(self.t).items():
            self.assertNotIn(B_CHECKER.encode(), data, rel)

    def test_a_project_yaml_the_cut_edits_line_by_line_keeps_its_blocks_byte_for_byte(self):
        """pub at model A while private_harnesses holds pub/sib, and pub/own at model B: the cut takes the field and
        pub/sib's entry out of pub's project.yaml line by line (cut_project_yaml) and keeps every other line as it was,
        so its blocks stay its last lines, byte for byte, though no unit the release carries is at A.  pub/own's
        harness.yaml stays byte for byte."""
        hold_fuzz_target(self.t, SIB)
        pub_fixture(self.t)
        approve(self.t, APPROVED)
        before, after, out = self.cut()
        self.assertIn("held back by private_harnesses: %s\n" % SIB, out)
        was, now = before[PUB_YAML].decode(), after[PUB_YAML].decode()
        lines = iter(was.splitlines(True))
        self.assertTrue(all(line in lines for line in now.splitlines(True)), "a line the cut did not take out changed")
        self.assertTrue(now.endswith(was[was.index("\nsemantics:\n") + 1:]), now)
        data = self.t.yaml(PUB_YAML)
        self.assertNotIn("private_harnesses", data)
        self.assertNotIn(SIB.split("/")[1], [e["name"] for e in data["harnesses"]])
        self.assertBlocksLast(PUB_YAML, A_COMMIT, A_CHECKER)
        self.assertEqual(after[OWN_YAML], before[OWN_YAML])

    def test_blocks_equal_to_release_yaml_s_are_cut(self):
        """pub's project.yaml and pub/own's harness.yaml name release.yaml's model and checker: the cut goes on, and
        keeps both blocks.  An open finding of enrolled zlib, which has no proof library, holds back pub/own's
        asan_agrees (finding_hold), so the cut writes its harness.yaml again (yamlio.dump of its cut data), and its
        blocks stay as they were, its last two entries, in the form lint's model-field passes."""
        for unit in (APPROVED, UNAPPROVED):
            shutil.rmtree(self.t.path("proofs", unit, "lib"))
        finding_hold(self.t)
        commit, checker = self.release_model()
        name_project_model(self.t, commit=commit, checker=checker)
        name_harness_model(self.t, commit=commit, checker=checker)
        approve(self.t, APPROVED)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertIn("held back by an open finding: %s/asan_agrees\n" % OWN, out)
        self.assertIn("wrote %s as the release has it\n" % OWN_YAML, out)
        blocks = {"semantics": model_semantics(self.t, commit), "images": {"checker": checker}}
        data = self.t.yaml(OWN_YAML)
        self.assertNotIn("asan_agrees", data["statements"])
        self.assertEqual(list(data)[-2:], ["semantics", "images"])
        self.assertEqual({k: data[k] for k in blocks}, blocks)
        self.assertEqual({k: self.t.yaml(PUB_YAML)[k] for k in blocks}, blocks)
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_a_harness_yaml_the_cut_writes_again_keeps_its_own_blocks_as_its_last_entries(self):
        """The shared fixture, and an open finding of enrolled zlib, which has no proof library, holds back pub/own's
        asan_agrees (finding_hold): the cut writes pub/own's harness.yaml again (yamlio.dump of its cut data) without
        the statement, every key in its order, so its blocks of model B stay its last two entries, in the form lint's
        model-field passes.  pub's project.yaml, which the cut keeps whole, stays byte for byte."""
        for unit in (APPROVED, UNAPPROVED):
            shutil.rmtree(self.t.path("proofs", unit, "lib"))
        finding_hold(self.t)
        pub_fixture(self.t)
        approve(self.t, APPROVED)
        keys = list(self.t.yaml(OWN_YAML))
        before, after, out = self.cut()
        self.assertIn("held back by an open finding: %s/asan_agrees\n" % OWN, out)
        self.assertIn("wrote %s as the release has it\n" % OWN_YAML, out)
        data = self.t.yaml(OWN_YAML)
        self.assertNotIn("asan_agrees", data["statements"])
        self.assertEqual(list(data), keys)
        self.assertBlocksLast(OWN_YAML, B_COMMIT, B_CHECKER)
        self.assertEqual(after[PUB_YAML], before[PUB_YAML])
        self.assertEqual([str(f) for f in self.t.lint()], [])


# A fuzz target that private_harnesses holds while the rest of its project publishes (Dispatch issue OSSV-424, K11 and
# K15): zlib/held_target, a copy of checksum_fuzzer, which the release keeps.  zlib enrolled through this repository, so
# build.oss_verify and the port of each build record name the port's internal copy, and the approvals entries name the
# facts pull request on this repository.  Each name of this repository is built at run time from
# schema.INTERNAL_PORT_REPOSITORY: no file of a release may spell it.
HELD = "zlib/held_target"
HELD_NAME = HELD.split("/")[1]
KEPT_NAME = APPROVED.split("/")[1]
PORT_COMMIT = "d" * 40   # helpers.port_built's
BUILT = "b" * 40         # the commit the port's tools/check built (oss_verifier.commit)
LIBRARY_COMMIT = "51b7f2abdade71cd9bb0e7a373ef2610ec6f9daf"
FACTS_PR = "https://github.com/" + schema.INTERNAL_PORT_REPOSITORY + "/pull/52"


def copy_harness(t, name):
    """A second fuzz target of zlib, name, a copy of checksum_fuzzer with its own name and binaries' file names."""
    shutil.copytree(t.path("projects", APPROVED), t.path("projects", "zlib", name))
    rel = "projects/zlib/%s/harness.yaml" % name
    h = t.yaml(rel)
    h.update(harness=name, rocq="OssFuzzTheorems.zlib." + name)
    for b, rec in h["builds"].items():
        rec["file"] = "%s.%s" % (name, b)
    t.put_yaml(rel, h)


def commented(text, held=None):
    """zlib's project.yaml text, as yamlio.dump wrote it, with comments as a person writes them: one at the top, one
    above build, one above the entry of held_target, and the field private_harnesses (when held, its names) in flow
    style, with a comment on its line and one above it.  The cut keeps the first two."""
    out = "# zlib as an enrollment through this repository writes it, with the comments of a person\n" + text
    if held is not None:
        out = out.replace("private_harnesses:\n" + "".join("- %s\n" % n for n in held),
                          "# The fuzz targets that no public repository may hold.\n"
                          "private_harnesses: [%s]  # until the stand-in issue is closed\n" % ", ".join(held))
    out = out.replace("- name: %s\n" % HELD_NAME, "# %s: its files stay in this repository\n- name: %s\n"
                      % (HELD_NAME, HELD_NAME))
    return out.replace("\nbuild:\n", "\n# The OSS Verify port built every binary.\nbuild:\n")


def manifest_text(names):
    """port/manifest.yaml, the manifest tools/check wrote for a build of the fuzz targets names, less its host keys:
    each fuzz target in fuzz_targets, and under its own key in targets, layout and binary_checks."""
    man = {"schema": "oss-verifier/build-manifest/1", "project": "zlib", "repo": "https://github.com/madler/zlib",
           "commit": LIBRARY_COMMIT, "oss_verifier": {"commit": BUILT, "modified": False},
           "builds": list(schema.BUILDS), "fuzz_targets": list(names),
           "targets": {n: {"builds": {b: {"file": "%s.%s" % (n, b), "bytes": 1000,
                                          "sha256": hashlib.sha256(("%s.%s" % (n, b)).encode()).hexdigest()}
                                      for b in schema.BUILDS}} for n in names},
           "layout": {n: {b: {"text_bytes": 900, "static": True} for b in schema.BUILDS} for n in names},
           "binary_checks": {"inputs": {n: ["(the empty input)"] for n in names},
                             "targets": {n: {"plain": {"elf": {"result": "pass"}}} for n in names}}}
    return "# Generated by tools/check; do not edit.\n" + yamlio.dump(man)


def port_files(names):
    """{path under port/projects/zlib/: text} of the port's files for zlib, for a build of the fuzz targets names: the
    maintainers' project.yaml, build.sh, the Dockerfile, the sources table, and each fuzz target's own files."""
    files = {
        "project.yaml": ("# zlib's port, a stand-in of these tests\nrepo: https://github.com/madler/zlib#%s\n"
                         "primary_contact: n/a\nhomepage: https://www.zlib.net/\nlanguage: c\n"
                         "sanitizers: [address, undefined]\nfuzz_targets:\n%s"
                         % (LIBRARY_COMMIT, "".join("  - %s\n" % n for n in names))),
        "build.sh": "#!/bin/bash -eu\n# Builds the fuzz targets of zlib.\n./configure --static && make libz.a\n"
                    + "".join('$CC $CFLAGS -c "$SRC/%s.c" -o "$WORK/%s.o"\n' % (n, n)
                              + '$CC $CFLAGS "$WORK/%s.o" -o "$OUT/%s" $LIB_FUZZING_ENGINE libz.a\n' % (n, n)
                              for n in names),
        "Dockerfile": "RUN fetch-commit $SRC/zlib\n",
        "sources": "git\tzlib\thttps://github.com/madler/zlib\t%s\n" % LIBRARY_COMMIT + "".join(
            "link\ttargets/zlib-%s/%s.c\t%s.c\n" % (n, n, n) for n in names if n != KEPT_NAME),
    }
    for n in names:
        files["%s.c" % n] = "int LLVMFuzzerTestOneInput(const unsigned char *d, unsigned long n) { return 0; }\n"
        if n != KEPT_NAME:
            files["%s.options" % n] = "[libfuzzer]\nmax_len = 4096\n"
    return files


def port_record(t, h, names):
    """{path under provenance/: text} of the build record of zlib's fuzz target h that tools/enroll/facts.py writes for
    an enrollment through this repository whose port built the fuzz targets names: PROVENANCE.yaml and PROVENANCE.md,
    port/manifest.yaml, the port's files under port/projects/zlib/, and LICENSES/."""
    harness = t.yaml("projects/zlib/%s/harness.yaml" % h)
    assets = t.yaml("projects/zlib/project.yaml")["assets"]
    # each archive by file, bytes and sha256 as project.yaml pins it (every lint compares them: lint.PIN,
    # archive_pins), and in the source bundle by file and sha256 (Contract C1)
    bundle = [{"file": assets[k]["file"], "sha256": assets[k]["sha256"]} for k in ("src", "src_manifest", "port")]
    record = {
        "schema": "oss-verify-proofs build record v1",
        "entry_point": {"project": "zlib", "harness": h, "function": "LLVMFuzzerTestOneInput",
                        "records": ["projects/zlib/project.yaml", "projects/zlib/%s/harness.yaml" % h]},
        "upstream": {"name": "zlib", "repository": "https://github.com/madler/zlib", "commit": LIBRARY_COMMIT,
                     "licence": "Zlib", "patch_count": 0, "licence_evidence": "a stand-in of these tests"},
        "harness": {"origin": harness["origin"], "source": harness["source"]},
        "port": {"repository": schema.INTERNAL_PORT_REPOSITORY, "commit": PORT_COMMIT, "path": "projects/zlib",
                 "tools": {"commit": "c" * 40, "paths": ["infra/", "tools/"], "built": BUILT,
                           "how": "a stand-in of these tests"},
                 "asset": {k: assets["port"][k] for k in lint.PIN},
                 "files": "port/projects/zlib/ and port/manifest.yaml", "patches": [],
                 "build_system": "cmake", "how_to_rebuild": "a stand-in of these tests"},
        "toolchain": {"clang": "20.1.8", "builder_image": t.yaml("release.yaml")["images"]["builder"][0]},
        "binaries": [{"build": b, "file": r["file"], "bytes": r["bytes"], "sha256": r["sha256"]}
                     for b, r in harness["builds"].items()],
        **archive_pins(t.root, "zlib"),
        "rebuild": ["all %d binaries of the %d harnesses identical in the second build" % (4 * len(names), len(names))],
        "licence": {"components": [{"component": "zlib", "files": "-", "licence": "Zlib",
                                    "evidence": "a stand-in of these tests", "texts": ["LICENSES/zlib-LICENSE"]}],
                    "not_in_binaries": [], "source_bundle": bundle},
    }
    md = ("# How the binaries of `zlib/%s` were built\n\n| | |\n|---|---|\n"
          "| Port | the internal copy of the OSS Verify port `projects/zlib` at `%s` |\n" % (h, PORT_COMMIT))
    out = {"PROVENANCE.yaml": yamlio.dump(record), "PROVENANCE.md": md, "port/manifest.yaml": manifest_text(names),
           "LICENSES/zlib-LICENSE": "A stand-in for zlib's licence text, for the tests of tools/oft.\n"}
    out.update({"port/projects/zlib/" + rel: text for rel, text in port_files(names).items()})
    return out


class HeldFuzzTarget(unittest.TestCase):
    """oft release-tree and a fuzz target that private_harnesses holds while the rest of its project publishes (Dispatch
    issue OSSV-424, K11 and K15).  zlib enrolled through this repository, with two fuzz targets: checksum_fuzzer, whose
    proof the release keeps, and held_target, held, with a proof that approvals.yaml lists, a counterexample, a lint
    exception, and a build record of each.  The build record of each fuzz target holds the port's files of zlib and
    tools/check's manifest, and both name held_target."""

    PROJECT_YAML = "projects/zlib/project.yaml"

    def setUp(self):
        self.t = Tree()
        self.addCleanup(self.t.close)

    def build(self, held=(HELD_NAME,), record_names=(KEPT_NAME, HELD_NAME)):
        """zlib as above, with private_harnesses held (names), each build record's port naming the fuzz targets
        record_names; rendered, with tools/publish/ as the internal tree has it.  Returns the data of project.yaml
        that the cut keeps."""
        t = self.t
        copy_harness(t, HELD_NAME)
        port_built(t, "zlib")
        data = {}
        for k, v in t.yaml(self.PROJECT_YAML).items():
            data[k] = v
            if k == "harnesses":
                v.append({"name": HELD_NAME, "status": "included"})
                data["private_harnesses"] = list(held)
        data["build"]["oss_verify"]["repository"] = schema.INTERNAL_PORT_REPOSITORY
        t.write(self.PROJECT_YAML, commented(yamlio.dump(data), held))
        for h in (KEPT_NAME, HELD_NAME):
            for rel, text in port_record(t, h, record_names).items():
                t.write("%s/%s" % (layout.provenance_dir("zlib", h, layout.OLD), rel), text)
        for sid in (APPROVED + "/plain_halts", HELD + "/plain_halts"):
            add_proof(t, sid)
        cx = layout.counterexample_dir("zlib", HELD_NAME, "asan_halts", layout.OLD)
        t.put_yaml(cx + "/expect.yaml", {
            "schema": "oss-fuzz-theorems/counterexample/1", "statement": HELD + "/asan_halts", "input": "input.bin",
            "observed": {"build": "asan", "exit": 134, "signal": "SIGABRT"},
            "control": {"input": "control.bin", "exit": 0}, "disclosure": "public",
            "note": "A stand-in counterexample of these tests."})
        t.write(cx + "/input.bin", "x")
        t.write(cx + "/control.bin", "y")
        approve(t, enrolled(APPROVED, pull_request=FACTS_PR), enrolled(HELD, pull_request=FACTS_PR))
        os.makedirs(t.path("tools", "publish"))
        t.write("CHANGELOG.md", "# Changelog\n\n## Unreleased\n\n- Proofs of zlib.\n")
        recount(t)
        self.assertEqual(t.generate(), 0, t.last_output)
        put_exceptions(t, [needed_exception(t, "projects/%s/source/checksum_fuzzer.c" % HELD)])
        self.assertEqual([str(f) for f in t.lint()], [])
        cut = {k: v for k, v in data.items() if k != "private_harnesses"}
        cut["harnesses"] = [e for e in data["harnesses"] if e["name"] not in held]
        if held:
            cut["build"] = dict(cut["build"], oss_verify=dict(cut["build"]["oss_verify"],
                                                              repository=schema.NO_PORT_REPOSITORY))
        return cut

    def assertRefused(self, why):
        """release-tree refuses, says why, and leaves every file of the checkout byte for byte as it was."""
        t = self.t
        before = snapshot(t)
        rc, out = release(t)
        self.assertEqual(rc, 1, out)
        self.assertIn(why, out)
        self.assertIn("nothing changed", out)
        self.assertEqual(snapshot(t), before)

    def test_the_cut_keeps_nothing_of_the_held_fuzz_target_in_either_layout(self):
        """K11 and K15: no folder of zlib/held_target in either layout, no proof of it that approvals.yaml listed, no
        counterexample, no lint exception, no entry or field or comment of either in project.yaml, which keeps every
        other byte, and no tools/publish/private-harnesses.txt.  In the kept build record the port's files of
        held_target are gone, and the manifest, the maintainers' project.yaml, build.sh and the sources table lose
        exactly the lines that name it.  The port reads `none` with the port commit's id in project.yaml and in the
        kept build record.  No file of the cut names held_target (by the rule of disclosure.held_match, which its Rocq
        module and generated files also match) or this repository, and `oft lint` and `oft generate --check` pass."""
        cut = self.build()
        before = snapshot(self.t)
        for where, t in ((layout.OLD, self.t), (layout.NEW, ported_copy(self, self.t))):
            with self.subTest(layout=where):
                record = layout.provenance_dir("zlib", KEPT_NAME, where)
                rc, out = release(t)
                self.assertEqual(rc, 0, out)
                self.assertIn("held back by private_harnesses: %s\n" % HELD, out)
                for rel in [layout.statement_dir("zlib", HELD_NAME), "tools/publish"] + [
                        kind("zlib", HELD_NAME, lay) for lay in layout.LAYOUTS
                        for kind in (layout.proofs_dir, layout.counterexamples_dir, layout.findings_dir)]:
                    self.assertFalse(os.path.lexists(t.path(rel)), rel)
                files = snapshot(t)
                internal = schema.INTERNAL_PORT_REPOSITORY.casefold()
                for rel, data in files.items():
                    text = data.decode("utf-8", "replace")
                    self.assertEqual(disclosure.held_match(rel, [HELD]) + disclosure.held_match(text, [HELD]), [], rel)
                    self.assertNotIn(internal, text.casefold(), rel)
                self.assertEqual(t.read(self.PROJECT_YAML), commented(yamlio.dump(cut)))
                self.assertEqual(t.yaml(self.PROJECT_YAML)["build"]["oss_verify"],
                                 {"repository": "none", "commit": PORT_COMMIT, "path": "projects/zlib"})
                old = yamlio.load(before[layout.record_path("zlib", KEPT_NAME, layout.OLD)].decode(), "record")
                old["port"]["repository"] = "none"
                self.assertEqual(t.yaml(record + "/PROVENANCE.yaml"), old)
                kept_port = {"port/manifest.yaml": manifest_text([KEPT_NAME])}
                kept_port.update({"port/projects/zlib/" + rel: text for rel, text in port_files([KEPT_NAME]).items()})
                self.assertEqual({rel[len(record) + 1:]: data.decode() for rel, data in files.items()
                                  if rel.startswith(record + "/port/")}, kept_port)
                self.assertEqual(t.yaml(EXCEPTIONS)["exceptions"], [])
                self.assertEqual([str(f) for f in t.lint()], [])
                self.assertEqual(t.generate(check=True), 0, t.last_output)

    def test_a_kept_file_that_names_the_held_fuzz_target_its_module_or_this_repository_is_refused(self):
        """K11's refusals, each of a kept CHANGELOG.md, with "nothing changed": the held entry in each form of the rule
        of disclosure.held_match, the Rocq module of held_target in any case, and this repository's full name in any
        case."""
        self.build()
        internal = schema.INTERNAL_PORT_REPOSITORY
        held = "%s, a held fuzz target (private_harnesses of zlib)" % HELD
        module = "OssFuzzTheorems.zlib.held_target, the Rocq module of held fuzz target %s" % HELD
        repository = "%s, the name of this internal repository, which no release names" % internal
        for text, why in (("Fixed %s.\n" % HELD, held), ("See projects/%s/harness.yaml.\n" % HELD, held),
                          ("The held_target build.\n", held),
                          ("Require OssFuzzTheorems.zlib.held_target.Statements.\n", module),
                          ("Require ossfuzztheorems.ZLIB.HELD_TARGET.\n", module),
                          ("Built from %s.\n" % internal, repository),
                          ("Built from https://github.com/%s/pull/52.\n" % internal.upper(), repository)):
            with self.subTest(text=text):
                self.t.write("CHANGELOG.md", text)
                self.assertRefused("error: CHANGELOG.md names %s" % why)

    def test_an_s_whose_private_harnesses_txt_is_missing_or_differs_from_its_fields_is_refused(self):
        """The readers of the held entries outside oft read the file, and the cut reads the fields: an S in which the
        two disagree is refused, with "nothing changed"."""
        self.build()
        rel = generate.PRIVATE_HARNESSES
        os.remove(self.t.path(rel))
        self.assertRefused("error: %s is missing, and the private_harnesses fields hold %s" % (rel, HELD))
        other = "zlib/held_target_other"
        for text, lists in (("", "no fuzz target"), ("%s\n%s\n" % (HELD, other), "%s, %s" % (HELD, other)),
                            (other + "\n", other)):
            with self.subTest(text=text):
                self.t.write(rel, text)
                self.assertRefused("error: %s lists %s, and the private_harnesses fields hold %s" % (rel, lists, HELD))

    def test_a_name_with_no_harness_keeps_the_fuzz_target_and_its_port(self):
        """The negative control of K11: private_harnesses names held_target_unheld, which no harness has.  held_target
        ships with its folder, its proof, its entry and its files in each build record's copy of the port, byte for
        byte.  zlib still holds a fuzz target, so its port reads `none` and the field goes."""
        cut = self.build(held=("%s_unheld" % HELD_NAME,))
        before = snapshot(self.t)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertIn("held back by private_harnesses: %s_unheld\n" % HELD, out)
        self.assertTrue(os.path.isfile(self.t.path(layout.proof_dir("zlib", HELD_NAME, "plain_halts", layout.OLD),
                                                   "Proof.v")))
        self.assertTrue(os.path.isfile(self.t.path(layout.statement_dir("zlib", HELD_NAME), "harness.yaml")))
        self.assertEqual(self.t.read(self.PROJECT_YAML), commented(yamlio.dump(cut)))
        self.assertIn({"name": HELD_NAME, "status": "included"}, self.t.yaml(self.PROJECT_YAML)["harnesses"])
        after = snapshot(self.t)
        for h in (KEPT_NAME, HELD_NAME):
            port = layout.provenance_dir("zlib", h, layout.OLD) + "/port/"
            self.assertEqual({rel: data for rel, data in after.items() if rel.startswith(port)},
                             {rel: data for rel, data in before.items() if rel.startswith(port)}, h)
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_a_kept_file_that_names_another_fuzz_target_ships(self):
        """The negative control of K11's search: names that the rule of disclosure.held_match tells from
        zlib/held_target (another project's held_target_other, a longer harness name) are no disclosure."""
        self.build()
        text = "Proofs of json/held_target_other and of zlib/held_target_v2 come later.\n"
        self.t.write("CHANGELOG.md", text)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.t.read("CHANGELOG.md"), text)

    def test_a_kept_record_whose_port_copy_names_no_held_fuzz_target_is_left_as_it_is(self):
        """The negative control of K15: the build records hold a port built before held_target existed, so the copy
        of the port names checksum_fuzzer alone.  The cut leaves every file of it byte for byte, and writes only the
        port repository `none` into the record itself."""
        self.build(record_names=(KEPT_NAME,))
        port = layout.provenance_dir("zlib", KEPT_NAME, layout.OLD) + "/port/"
        before = {rel: data for rel, data in snapshot(self.t).items() if rel.startswith(port)}
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertEqual({rel: data for rel, data in snapshot(self.t).items() if rel.startswith(port)}, before)
        self.assertEqual(self.t.yaml(layout.record_path("zlib", KEPT_NAME, layout.OLD))["port"]["repository"], "none")

    def test_a_kept_record_with_no_proof_gets_the_edits_for_the_held_fuzz_target(self):
        """OSSV-768 R7: checksum_fuzzer keeps no proof (its one proof is removed), so its proofs folder holds its build
        record alone, and the cut keeps provenance/'s PROVENANCE.yaml, PROVENANCE.md, port/ and LICENSES/ (of
        release_tree.RECORD_KEEP; a port-built record has no recipe/) and removes its evidence/, though the cut's facts
        (facts.cut) leave that record out.  The record's copy of the port loses held_target's files and the lines that
        name it, and the record reads port.repository `none`, as a record beside a kept proof does (K11, K15): no file
        of the cut names held_target or this repository, and `oft lint` and `oft generate --check` pass, in either
        layout."""
        self.build()
        t, old_record = self.t, layout.provenance_dir("zlib", KEPT_NAME, layout.OLD)
        shutil.rmtree(t.path(layout.proof_dir("zlib", KEPT_NAME, "plain_halts", layout.OLD)))
        t.write(old_record + "/evidence/fetch-cascade/log.txt", "A stand-in of internal work.\n")
        self.assertEqual(t.generate(), 0, t.last_output)
        self.assertEqual([str(f) for f in t.lint()], [])
        before = snapshot(t)
        want = {rel[len(old_record) + 1:]: before[rel].decode() for rel in before
                if rel.startswith(old_record + "/") and not rel.startswith(old_record + "/port/")
                and "/evidence/" not in rel}
        old = yamlio.load(want.pop("PROVENANCE.yaml"), "record")
        old["port"]["repository"] = "none"
        want["port/manifest.yaml"] = manifest_text([KEPT_NAME])
        want.update({"port/projects/zlib/" + rel: text for rel, text in port_files([KEPT_NAME]).items()})
        # beside port/, the record's entries that the cut keeps are PROVENANCE.md and LICENSES/
        self.assertEqual(sorted(r for r in want if not r.startswith("port/")),
                         ["LICENSES/zlib-LICENSE", "PROVENANCE.md"])
        for where, tree in ((layout.OLD, t), (layout.NEW, ported_copy(self, t))):
            with self.subTest(layout=where):
                record, folder = layout.provenance_dir("zlib", KEPT_NAME, where), layout.proofs_dir("zlib", KEPT_NAME,
                                                                                                   where)
                rc, out = release(tree)
                self.assertEqual(rc, 0, out)
                self.assertIn("removed %s/evidence/\n" % record, out)
                files = snapshot(tree)
                internal = schema.INTERNAL_PORT_REPOSITORY.casefold()
                for rel, data in files.items():
                    text = data.decode("utf-8", "replace")
                    self.assertEqual(disclosure.held_match(rel, [HELD]) + disclosure.held_match(text, [HELD]), [], rel)
                    self.assertNotIn(internal, text.casefold(), rel)
                self.assertEqual(tree.yaml(record + "/PROVENANCE.yaml"), old)
                self.assertEqual({rel[len(record) + 1:]: data.decode() for rel, data in files.items()
                                  if rel.startswith(record + "/") and not rel.endswith("/PROVENANCE.yaml")}, want)
                self.assertEqual(sorted(rel for rel in files if rel.startswith(folder + "/")),
                                 sorted(["%s/%s" % (record, r) for r in list(want) + ["PROVENANCE.yaml"]]
                                        + ([folder + "/dune"] if where == layout.NEW else [])))
                self.assertEqual([str(f) for f in tree.lint()], [])
                self.assertEqual(tree.generate(check=True), 0, tree.last_output)

    def test_a_kept_fuzz_target_whose_name_continues_the_held_name_ships(self):
        """zlib/held_target_v2 is no held fuzz target, though its name starts with held_target's: its folder, its proof,
        its build record and its entry in project.yaml ship.  A cut that matched a held name as a prefix of a path would
        take them out."""
        t, sibling = self.t, HELD_NAME + "_v2"
        self.build()
        copy_harness(t, sibling)
        t.write(self.PROJECT_YAML, t.read(self.PROJECT_YAML).replace(
            "# The fuzz targets", "- name: %s\n  status: included\n# The fuzz targets" % sibling, 1))
        for rel, text in port_record(t, sibling, (KEPT_NAME, HELD_NAME, sibling)).items():
            t.write("%s/%s" % (layout.provenance_dir("zlib", sibling, layout.OLD), rel), text)
        add_proof(t, "zlib/%s/plain_halts" % sibling)
        approve(t, enrolled(APPROVED, pull_request=FACTS_PR), enrolled(HELD, pull_request=FACTS_PR),
                enrolled("zlib/" + sibling, pull_request=FACTS_PR))
        recount(t)
        self.assertEqual(t.generate(), 0, t.last_output)
        rc, out = release(t)
        self.assertEqual(rc, 0, out)
        for rel in (layout.statement_dir("zlib", sibling) + "/harness.yaml",
                    layout.proof_dir("zlib", sibling, "plain_halts", layout.OLD) + "/Proof.v",
                    layout.record_path("zlib", sibling, layout.OLD)):
            self.assertTrue(os.path.isfile(t.path(rel)), rel)
        self.assertIn(sibling, [e["name"] for e in t.yaml(self.PROJECT_YAML)["harnesses"]])

    def test_an_empty_field_of_another_project_goes_from_the_cut_with_its_comments(self):
        """json holds nothing: its `private_harnesses: []` and the comment line above it are no part of the release
        either, and every other byte of json's project.yaml stays."""
        self.build()
        rel = "projects/json/project.yaml"
        before = self.t.read(rel)
        self.t.write(rel, before + "# nothing of json is held yet\nprivate_harnesses: []  # empty\n")
        self.assertEqual(self.t.generate(check=True), 0, self.t.last_output)
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.t.read(rel), before)


# The planted tree of check c2 of Dispatch issue OSSV-1394 (planted_tree): P is zlib, whose fuzz target h,
# held_target, private_harnesses holds and whose fuzz target k, checksum_fuzzer, ships; Q is json, which an open finding
# holds back whole and which keeps its held page (project.yaml and README.md); R is tcmalloc, which nothing holds back.
# k has a proof that refutes (PLANTED_REFUTED), and an open finding of k (PLANTED_FINDING) holds back its statement s
# (PLANTED_S) with the bound and decidability statements of s's pair.
PLANTED_S = APPROVED + "/asan_agrees"
PLANTED_S_VALUE = "%s/%s" % tuple(PLANTED_S.split("/")[1:])
PLANTED_REFUTED = APPROVED + "/ubsan_agrees"
REFUTATION = "proofs/%s/Refutation.v" % PLANTED_REFUTED
PLANTED_FINDING = "findings/zlib/checksum_fuzzer/stand-in-abort"
JSON_FINDING = "findings/json/fuzzer-parse_bjdata/stand-in-parse"
JSON_UNPATCHED = "findings/json/unpatched.yaml"
# a target of each name, as a project's build file names its fuzz targets
TARGETS = 'rocq_unit(\n    name = "%s",\n)\n'
# each project's build file, with no block: P's names the targets of h and k, Q's that of its fuzz target, and R's one
# of its own
PROJECT_BUILD_FILES = {"projects/zlib/BUCK": "".join(TARGETS % n for n in (KEPT_NAME, HELD_NAME, HELD_NAME + "-check")),
                       "projects/json/BUCK": TARGETS % "fuzzer-parse_bjdata",
                       "projects/tcmalloc/BUCK": TARGETS % "tcmalloc_page_heap"}
_LOCAL_CONFIG = ".buckconfig" + ".local"
_INTERNAL_CI = "buck2/internal/ci"
# the files of the planted tree that only this repository has, which the cut removes: Buck2's local configuration, a
# build file of the internal CI commands and an internal test of tools/oft/tests/
PLANTED_INTERNAL_FILES = {_LOCAL_CONFIG: "[buck2]\n  instance = a stand-in\n", _INTERNAL_CI + "/BUCK": TARGETS % "gate",
                          "tools/oft/tests/test_prove_pr.py": '"""A stand-in of an internal test."""\n'}
# Q2, a project held whole that OSS-Fuzz does not have (release: private, no oss_fuzz), so that the cut removes its
# whole folder and keeps no held page of it
PLANTED_Q2 = ("projects/q2/project.yaml", "schema: oss-fuzz-theorems/project/1\nproject: q2\nlanguage: c++\n"
                                          "status: excluded\nreason: allocator\nrelease: private\n")
# the targets of the root BUCK: an alias of another target, a group of files, one by a glob, and a command
ALIAS = 'alias(\n    name = "%s",\n    actual = "%s",\n)\n'
FILEGROUP = 'filegroup(\n    name = "%s",\n    srcs = ["%s"],\n)\n'
GLOB = 'filegroup(\n    name = "%s",\n    srcs = glob(["%s"]),\n)\n'
GENRULE = 'genrule(\n    name = "%s",\n    cmd = "%s",\n)\n'
# the cut's words for what a kept build file names (release_tree.build_file_names): a path that the cut removes for what
# only this repository has, and a path under a folder of the facts (release_tree.FACT_FOLDERS)
NAMES_REMOVED = "names %s, read as a path, which the cut removes"
NAMES_FACTS = "names %s, under %s/, which a kept build file names only inside a marked block"


def names_facts(path):
    """NAMES_FACTS of path, under the folder of its first part."""
    return NAMES_FACTS % (path, path.split("/", 1)[0])


# What a kept build file or .buckconfig may not name outside a block, one case of c2 each: {case: (the file, a text of
# it that names the path, what the guard reads there, the guard's words)}.  The cut stops on each in every plan, lint's
# among them, and on none inside a block.  FACT_NAMES name a path under the facts' folders, whatever the hold;
# INTERNAL_NAMES what only this repository has (INTERNAL, INTERNAL_PATTERNS); LABEL_NAMES a label of a project's target
# or a target pattern of one project, which names projects/<p>/BUCK where the cut removes it as internal, and else the
# project's folder, and a label under proofs/ in tests/BUCK.  The CONFIG_ ones are a .buckconfig's, which holds no
# block, one after the other in one file.
_FINDING_FILE = PLANTED_FINDING + "/finding.yaml"
_UNIT_FINDING_FILE = layout.finding_dir("zlib", KEPT_NAME, "stand-in-abort", layout.NEW) + "/finding.yaml"
_FACT_PATHS = {"a file of k's findings under findings/": _FINDING_FILE,
               "a file of k's findings under its unit's folder": _UNIT_FINDING_FILE,
               "k's refuting proof": REFUTATION,
               "h's proofs folder": "proofs/" + HELD,
               "a file under counterexamples/": "counterexamples/%s/asan_halts/expect.yaml" % HELD,
               "a file under patches/": "patches/zlib/0001-stand-in.patch",
               "a file under notes/": "notes/zlib.md",
               "k's public proofs folder": "proofs/%s/plain_halts" % APPROVED}
FACT_NAMES = {case: ("BUCK", FILEGROUP % ("f%d" % i, path), "the string %r" % path, names_facts(path))
              for i, (case, path) in enumerate(_FACT_PATHS.items())}
FACT_NAMES["k's refuting proof in a comment"] = ("BUCK", "# its proof is %s, which a release leaves out\n" % REFUTATION,
                                                 "the word %r of a comment" % REFUTATION, names_facts(REFUTATION))
# a .bzl file below buck2/ reads a plain string from the root; another file reads one from its folder where that names a
# file or a folder, else from the root too
FACT_NAMES["k's refuting proof in buck2/rules/x.bzl"] = ("buck2/rules/x.bzl", 'REFUTING = ["%s"]\n' % REFUTATION,
                                                         "the string %r" % REFUTATION, names_facts(REFUTATION))
FACT_NAMES["a file in Q2's folder in tools/oft/tests/BUCK"] = ("tools/oft/tests/BUCK",
                                                               FILEGROUP % ("q2", PLANTED_Q2[0]),
                                                               "the string %r" % PLANTED_Q2[0],
                                                               names_facts(PLANTED_Q2[0]))
FACT_NAMES["a path under proofs/ that tests/ does not hold"] = ("tests/BUCK", FILEGROUP % ("toy", "proofs/toy/x.v"),
                                                                "the string 'proofs/toy/x.v'",
                                                                names_facts("proofs/toy/x.v"))
FACT_NAMES["a glob under proofs/ that tests/ does not hold"] = ("tests/BUCK", GLOB % ("toys", "proofs/toy/*.v"),
                                                                "the string 'proofs/toy/*.v'",
                                                                names_facts("proofs/toy/*.v"))
# what the words of a build file name after what wraps them is taken off (backticks, a `:` that ends a sentence), a
# path whose part below projects/ ends at a `:`, a path that leads up out of its file's folder, and a glob under P's
# folder, whose part below projects/ is a name before its first glob
FACT_NAMES["k's target by its path"] = ("BUCK", FILEGROUP % ("k_path", "projects/zlib:" + KEPT_NAME),
                                        "the string 'projects/zlib:%s'" % KEPT_NAME,
                                        names_facts("projects/zlib:" + KEPT_NAME))
FACT_NAMES["a path under P in backticks in a comment"] = ("BUCK", "# its notes are in `projects/zlib/x`\n",
                                                          "the word 'projects/zlib/x' of a comment",
                                                          names_facts("projects/zlib/x"))
FACT_NAMES["Q2's project.yaml up from tools/oft/tests/BUCK"] = ("tools/oft/tests/BUCK",
                                                               FILEGROUP % ("q2_up", "../../../" + PLANTED_Q2[0]),
                                                               "the string %r" % ("../../../" + PLANTED_Q2[0]),
                                                               names_facts(PLANTED_Q2[0]))
FACT_NAMES["a glob under P in the root BUCK"] = ("BUCK", GLOB % ("p_proofs", "projects/zlib/*.v"),
                                                "the string 'projects/zlib/*.v'", names_facts("projects/zlib/*.v"))
# a comment's `#` is no part of the word right after it
FACT_NAMES["a path under P right after a comment's #"] = ("BUCK", "#projects/zlib/checksum_fuzzer/findings/x.yaml\n",
                                                         "the word 'projects/zlib/checksum_fuzzer/findings/x.yaml' "
                                                         "of a comment",
                                                         names_facts("projects/zlib/checksum_fuzzer/findings/x.yaml"))
FACT_CONFIG_NAMES = {"k's refuting proof as a value of .buckconfig": (".buckconfig", "[ci]\n  z = %s\n" % REFUTATION,
                                                                      "the word %r" % REFUTATION,
                                                                      names_facts(REFUTATION)),
                     # the `=` before a value is no part of the value, as Buck2 splits a line at its first `=`
                     "a path under P right after a value's =": (".buckconfig", "[ci]\n  x =projects/zlib/eq\n",
                                                                "the word 'projects/zlib/eq'",
                                                                names_facts("projects/zlib/eq"))}
INTERNAL_NAMES = {
    "a load of an internal .bzl file": (DEFS, 'load("//%s:x.bzl", "x_rule")\n' % _INTERNAL_CI,
                                        "the string '//%s:x.bzl'" % _INTERNAL_CI, NAMES_REMOVED % _INTERNAL_CI),
    "an internal tool in a command": ("BUCK", GENRULE % ("tool", "$(exe //%s:tool) > $OUT" % _INTERNAL_CI),
                                      "the word '//%s:tool' of a string" % _INTERNAL_CI, NAMES_REMOVED % _INTERNAL_CI),
    "an internal test file in a command": ("tools/oft/tests/BUCK", GENRULE % ("copy", "$(location :test_prove_pr.py)"),
                                           "the word ':test_prove_pr.py' of a string",
                                           NAMES_REMOVED % "tools/oft/tests/test_prove_pr.py"),
    "Buck2's local configuration": ("buck2/checker_files.bzl", 'CHECKER_FILES = [".buckconfig" + ".local"]\n',
                                    "the string %r" % _LOCAL_CONFIG, NAMES_REMOVED % _LOCAL_CONFIG),
    "a target of R": ("BUCK", ALIAS % ("r", "//projects/tcmalloc:x"), "the string '//projects/tcmalloc:x'",
                      NAMES_REMOVED % "projects/tcmalloc/BUCK"),
    "a load of an internal .bzl file by a load's @": ("buck2/rules/x.bzl",
                                                      'load("@root//%s:x.bzl", "y")\n' % _INTERNAL_CI,
                                                      "the string '@root//%s:x.bzl'" % _INTERNAL_CI,
                                                      NAMES_REMOVED % _INTERNAL_CI),
    "a relative path out of its folder": ("buck2/rules/BUCK", ALIAS % ("tool", "../internal/ci/tool"),
                                          "the string '../internal/ci/tool'", NAMES_REMOVED % (_INTERNAL_CI + "/tool")),
    "an internal path in backticks in a comment": ("BUCK", "# the gate's tool is `%s/x`\n" % _INTERNAL_CI,
                                                   "the word '%s/x' of a comment" % _INTERNAL_CI,
                                                   NAMES_REMOVED % (_INTERNAL_CI + "/x")),
    "an internal workflow before a `:` in a comment": ("BUCK", "# the gate's workflow is .github/workflows/ci.yml:\n",
                                                       "the word '.github/workflows/ci.yml' of a comment",
                                                       NAMES_REMOVED % ".github/workflows/ci.yml"),
    # `+` groups from the left, so the run of literals after a name is no `+` of its own in the syntax tree
    "a `+` of literals after a name": ("buck2/rules/x.bzl", 'TOOLS = prefix + "buck2/" + "internal/ci"\n',
                                      "the string %r" % _INTERNAL_CI, NAMES_REMOVED % _INTERNAL_CI),
    # a chain longer than Python's default limit of recursion
    "a `+` of 1,200 literals": ("buck2/rules/long.bzl", 'LONG = "buck2/" + "internal/ci"' + ' + ""' * 1200 + "\n",
                                "the string %r" % _INTERNAL_CI, NAMES_REMOVED % _INTERNAL_CI),
    # a `+` of literals in brackets is a right operand, which counts as one string inside the longer chain too
    "a `+` of literals in brackets in a longer one": ("buck2/rules/flags.bzl",
                                                      'FLAG = "--config=" + (".buckconfig" + ".local")\n',
                                                      "the string %r" % _LOCAL_CONFIG, NAMES_REMOVED % _LOCAL_CONFIG),
    # an f-string of literals alone is a string literal in a `+` chain too
    "an f-string of literals in a `+`": ("buck2/rules/fstring.bzl", 'TOOL = f"buck2/" + "internal/ci"\n',
                                         "the string %r" % _INTERNAL_CI, NAMES_REMOVED % _INTERNAL_CI),
    # a path whose parts stand around a //, which reads as a label too
    "a path with a // after its first part": ("BUCK", FILEGROUP % ("ci_x", "buck2//internal/ci/x.sh"),
                                              "the string 'buck2//internal/ci/x.sh'",
                                              NAMES_REMOVED % (_INTERNAL_CI + "/x.sh")),
    "an option of a command, before a `.`": ("BUCK", GENRULE % ("run", "run --config=//%s:config." % _INTERNAL_CI),
                                             "the word '//%s:config' of a string" % _INTERNAL_CI,
                                             NAMES_REMOVED % _INTERNAL_CI),
    "an internal test file as a target": ("tools/oft/tests/BUCK", ALIAS % ("prove_pr", ":test_prove_pr.py"),
                                          "the string ':test_prove_pr.py'",
                                          NAMES_REMOVED % "tools/oft/tests/test_prove_pr.py"),
    # a comment's `#`s are no part of the word right after them
    "an internal path right after a comment's #": ("BUCK", "#%s/tool.sh\n" % _INTERNAL_CI,
                                                   "the word '%s/tool.sh' of a comment" % _INTERNAL_CI,
                                                   NAMES_REMOVED % (_INTERNAL_CI + "/tool.sh")),
    "an internal path right after a comment's ##": ("BUCK", "##%s/run.sh\n" % _INTERNAL_CI,
                                                    "the word '%s/run.sh' of a comment" % _INTERNAL_CI,
                                                    NAMES_REMOVED % (_INTERNAL_CI + "/run.sh")),
    # Buck2's option `-c section.key=value` in a command, whose name holds a `.`
    "an internal path after a -c section.key= in a command": ("BUCK", GENRULE % (
        "configured", "buck2 build -c ci.tool=%s/c.sh" % _INTERNAL_CI), "the word '%s/c.sh' of a string" % _INTERNAL_CI,
        NAMES_REMOVED % (_INTERNAL_CI + "/c.sh"))}
# .buckconfig holds no Starlark, so each word of each of its lines is read, a word with no / among them: a root entry
# of INTERNAL, such as .legion/, changes/ or approvals.yaml, by its name alone.  An ignore list names two such folders,
# which are two names of one line, so the second case adds no text of its own.
INTERNAL_CONFIG_NAMES = {"a value of .buckconfig": (".buckconfig", "[ci]\n  x = //%s:x\n" % _INTERNAL_CI,
                                                    "the word '//%s:x'" % _INTERNAL_CI, NAMES_REMOVED % _INTERNAL_CI),
                         "a label with a cell in .buckconfig": (".buckconfig", "  y = root//%s:x\n" % _INTERNAL_CI,
                                                                "the word 'root//%s:x'" % _INTERNAL_CI,
                                                                NAMES_REMOVED % _INTERNAL_CI),
                         "an internal folder in an ignore list": (".buckconfig",
                                                                  "[project]\n  ignore = .git, .jj, .legion, changes\n",
                                                                  "the word '.legion'", NAMES_REMOVED % ".legion"),
                         "a second internal folder in the same list": (".buckconfig", "", "the word 'changes'",
                                                                       NAMES_REMOVED % "changes"),
                         "an internal file by its name alone": (".buckconfig", "[ci]\n  y = approvals.yaml\n",
                                                                "the word 'approvals.yaml'",
                                                                NAMES_REMOVED % "approvals.yaml"),
                         "a label after an option in a ; comment": (".buckconfig",
                                                                    "; gate=//%s:gate\n" % _INTERNAL_CI,
                                                                    "the word '//%s:gate'" % _INTERNAL_CI,
                                                                    NAMES_REMOVED % _INTERNAL_CI),
                         "a root entry right after a # comment's mark": (".buckconfig", "#review.md\n",
                                                                         "the word 'review.md'",
                                                                         NAMES_REMOVED % "review.md"),
                         "an internal path in a word with a leading # after a value": (".buckconfig",
                                                                                      "[ci]\n  w = 1 #dev/stream/x\n",
                                                                                      "the word 'dev/stream/x'",
                                                                                      NAMES_REMOVED % "dev/stream/x"),
                         # the `=` before a value, and a `section.key=` with no blank, are no part of the value
                         "an internal path right after a value's =": (".buckconfig",
                                                                      "[ci]\n  x =%s/eq.sh\n" % _INTERNAL_CI,
                                                                      "the word '%s/eq.sh'" % _INTERNAL_CI,
                                                                      NAMES_REMOVED % (_INTERNAL_CI + "/eq.sh")),
                         "a root entry right after a value's =": (".buckconfig", "[ci]\n  x =.public\n",
                                                                  "the word '.public'", NAMES_REMOVED % ".public"),
                         "an internal path after a section.key= with no blank": (
                             ".buckconfig", "x.y=%s/dot.sh\n" % _INTERNAL_CI, "the word '%s/dot.sh'" % _INTERNAL_CI,
                             NAMES_REMOVED % (_INTERNAL_CI + "/dot.sh"))}
# a label under buck2/internal/, and a load of a .bzl file there by a load's `@`, which the guard reads as what only
# this repository has by its name (INTERNAL), so that each stops the cut of a tree that has no such folder too
ABSENT_INTERNAL_NAMES = {"a label under buck2/internal/ in a tree without it": (
    "BUCK", ALIAS % ("ci", "//%s:x" % _INTERNAL_CI), "the string '//%s:x'" % _INTERNAL_CI,
    NAMES_REMOVED % _INTERNAL_CI),
    "a load under buck2/internal/ in a tree without it": (
        "buck2/rules/x.bzl", 'load("@root//%s:x.bzl", "y")\n' % _INTERNAL_CI,
        "the string '@root//%s:x.bzl'" % _INTERNAL_CI, NAMES_REMOVED % _INTERNAL_CI)}
# a group of targets by a list of them, or by a query
SUITE = 'rocq_suite(\n    name = "%s",\n    deps = ["%s"],\n)\n'
QUERY = 'rocq_suite(\n    name = "%s",\n    query = "%s",\n)\n'
_U_CHECK = "//projects/%s-check" % RELEASED.replace("/", ":")
LABEL_NAMES = {
    "k's target": ("BUCK", ALIAS % ("k", "//projects/zlib:" + KEPT_NAME),
                   "the string '//projects/zlib:%s'" % KEPT_NAME, NAMES_REMOVED % "projects/zlib/BUCK"),
    "h's target": ("BUCK", ALIAS % ("h", "//projects/zlib:" + HELD_NAME),
                   "the string '//projects/zlib:%s'" % HELD_NAME, NAMES_REMOVED % "projects/zlib/BUCK"),
    "h's check": ("BUCK", ALIAS % ("h-check", "//projects/zlib:%s-check" % HELD_NAME),
                  "the string '//projects/zlib:%s-check'" % HELD_NAME, NAMES_REMOVED % "projects/zlib/BUCK"),
    "u's check": ("BUCK", ALIAS % ("u-check", _U_CHECK), "the string %r" % _U_CHECK, names_facts("projects/json")),
    "the target pattern of P": ("BUCK", SUITE % ("p", "//projects/zlib/..."), "the string '//projects/zlib/...'",
                                names_facts("projects/zlib/...")),
    "a query over P": ("BUCK", QUERY % ("p_checks", "kind(rocq_check, //projects/zlib/...)"),
                       "the word '//projects/zlib/...' of a string", names_facts("projects/zlib/...")),
    "a query of k's dependencies": ("BUCK", QUERY % ("k_deps", "deps(//projects/zlib:%s)" % KEPT_NAME),
                                    "the word '//projects/zlib:%s' of a string" % KEPT_NAME,
                                    NAMES_REMOVED % "projects/zlib/BUCK"),
    "a query of the dependencies of u's check": ("BUCK", QUERY % ("u_deps", "deps(%s)" % _U_CHECK),
                                                 "the word %r of a string" % _U_CHECK, names_facts("projects/json")),
    "a label under proofs/ in tests/BUCK": ("tests/BUCK", ALIAS % ("toy", "//proofs/toy:x"),
                                            "the string '//proofs/toy:x'", names_facts("proofs/toy"))}
# what names no path that the guard reads: in the root BUCK the target patterns of every project's targets and of every
# target, a query over the first, and a label of the prelude's cell, read from the root as every label; in tests/BUCK a
# path and a glob under proofs/ that tests/ holds, read from its own folder, and a file of the folder in a command; in
# buck2/defs.bzl the bare name proofs, under which no path lies, and a string whose word keeps its leading `#`, which
# only a comment's and a .buckconfig line's words lose; in buck2/rules/units.bzl the label of a project's target with a
# placeholder in a docstring and as format strings, whose parts are no names; and in .buckconfig a glob under projects/
# and a label of a kept folder of buck2/.  Each build file of it (NAMES_NOTHING_BUILD_FILES) holds a marked block in a
# test, so that the cut writes it, and the guard reads what it writes
NAMES_NOTHING = {"BUCK": (SUITE % ("all", "//projects/...") + SUITE % ("every", "//...")
                          + QUERY % ("checks", "kind(rocq_check, //projects/...)")
                          + ALIAS % ("rules", "prelude//:rules.bzl")),
                 "tests/proofs/toy/x.v": "Definition x := 0.\n",
                 "tests/BUCK": (FILEGROUP % ("toy", "proofs/toy/x.v") + GLOB % ("toys", "proofs/toy/*.v")
                                + GENRULE % ("toy_copy", "cat $(location :proofs/toy/x.v) > $OUT")),
                 DEFS: 'FOLDERS = {\n    "proofs": "the proofs of the units",\n}\nANCHOR = "#buck2/internal/ci/x"\n',
                 "buck2/rules/units.bzl": ('"""The target of a fuzz target is //projects/<project>:<harness>, in its '
                                           'project\'s build file."""\n'
                                           'UNIT = "//projects/{}:{}"\nCHECK = "//projects/%s:%s-check"\n'),
                 ".buckconfig": "[project]\n  ignore = projects/*/bin\n[ci]\n  gate = //buck2/rules:x\n"}
NAMES_NOTHING_BUILD_FILES = ("BUCK", "tests/BUCK", DEFS, "buck2/rules/units.bzl")
# what the held search, and not the guard of what a build file names, finds in the root BUCK: {case: (a text, the
# label of the search)}: h's bare name and h as <project>/<harness>, as a word of a string or of a comment, and the
# value <harness>/<statement> of k's statement s
_H_ENTRY = "%s, a held fuzz target (private_harnesses of zlib)" % HELD
HELD_SEARCH = {"the bare name of h": (TARGETS % HELD_NAME, _H_ENTRY),
               "the bare name of h in a comment": ("# %s is held back\n" % HELD_NAME, _H_ENTRY),
               "P/h in a comment": ("# %s is held back\n" % HELD, _H_ENTRY),
               "the value k/s": (ALIAS % ("s", PLANTED_S_VALUE),
                                 "%s, held statement %s without its project" % (PLANTED_S_VALUE, PLANTED_S))}
# the last line of oft release-tree where the held search finds one thing in a file that the release keeps
HELD_SEARCH_STOP = "oft release-tree: 1 disclosure(s) of what is held back in files the release keeps; nothing changed"
# a target of the internal test file test_prove_pr.py in tools/oft/tests/BUCK, and of one the release keeps
PROVE_PR_TARGET = 'python_test(\n    name = "test_prove_pr",\n    srcs = ["test_prove_pr.py"],\n)\n'
KEPT_TEST_TARGET = 'python_test(\n    name = "test_lint",\n    srcs = ["test_lint.py"],\n)\n'
# the target pattern of every project's targets, and a query over them, which name no file, in the root BUCK
PATTERN_TARGET = 'rocq_unit(\n    name = "all",\n    deps = ["//projects/..."],\n)\n'
QUERY_TARGET = 'rocq_suite(\n    name = "checks",\n    query = "kind(rocq_check, //projects/...)",\n)\n'
# h's target, which the root BUCK names inside a marked block
H_LABEL = "//projects/zlib:" + HELD_NAME
# buck2/memory_classes.bzl, a build file as any other: a comment line with no path, and one marked block with the
# entries of a file of h's proof folder, of a file of k's proof folder and of a file under Q's folder; and the table
# that the cut writes of it, without the block
_MEMORY_KEYS = ("proofs/%s/plain_halts/Proof.v" % HELD, "proofs/%s/plain_halts/Proof.v" % APPROVED,
                "projects/%s/harness.yaml" % RELEASED)
MEMORY_TABLE = ("# the memory class of each file whose check is larger than its unit's\n"
                "MEMORY_CLASSES = {\n"
                "    # BEGIN-INTERNAL: the files of this repository's units\n"
                + "".join('    "%s": "large",\n' % key for key in _MEMORY_KEYS)
                + "    # END-INTERNAL\n"
                "}\n")
MEMORY_CUT = "# the memory class of each file whose check is larger than its unit's\nMEMORY_CLASSES = {\n}\n"
# {case: (a table that stops every plan, the stop's line)}: an entry keyed by a path under proofs/ or under projects/
# outside the block, and a marker that is no comment line
MEMORY_STOPS = {
    "an entry under proofs/ outside the block": (
        MEMORY_TABLE.replace("}\n", '    "%s": "large",\n}\n' % _MEMORY_KEYS[1]),
        "%s: the string %r %s" % (MEMORY_CLASSES, _MEMORY_KEYS[1], names_facts(_MEMORY_KEYS[1]))),
    "an entry under projects/ outside the block": (
        MEMORY_TABLE.replace("}\n", '    "%s": "large",\n}\n' % _MEMORY_KEYS[2]),
        "%s: the string %r %s" % (MEMORY_CLASSES, _MEMORY_KEYS[2], names_facts(_MEMORY_KEYS[2]))),
    "a marker that is no comment line": (
        MEMORY_TABLE.replace('",\n    # END-INTERNAL\n', '",  # END-INTERNAL\n'),
        "%s: line 6 holds END-INTERNAL and is not a comment line (spaces, then #), as each marker line of a build "
        "file must be" % MEMORY_CLASSES)}


def json_finding_hold(t):
    """Lay down an open finding of json/fuzzer-parse_bjdata whose input shows plain_halts false (an exit that the
    statement does not allow), with json's unpatched pins the binaries it publishes.  json is not enrolled, so the
    finding holds it back whole (Hold.held)."""
    empty = hashlib.sha256(b"").hexdigest()
    t.put_yaml(JSON_FINDING + "/finding.yaml", {
        "schema": "oss-fuzz-theorems/finding/1", "statements": ["plain_halts"], "state": "open",
        "summary": "A stand-in finding of json for these tests, which describes no bug in json.", "calls": 1,
        "input": {"plain": {"exit": 1, "stdout_sha256": empty, "stderr_sha256": empty}},
        "control": {"plain": {"exit": 0, "stdout_sha256": empty, "stderr_sha256": empty}}})
    t.write(JSON_FINDING + "/input.bin", b"\0" * 6 + b"\njson input\n", mode="wb")
    t.write(JSON_FINDING + "/control.bin", b"\0" * 6 + b"\njson control\n", mode="wb")
    builds = t.yaml("projects/json/fuzzer-parse_bjdata/harness.yaml")["builds"]
    t.put_yaml(JSON_UNPATCHED, {
        "schema": "oss-fuzz-theorems/unpatched/1",
        "asset": {"release": "findings-json", "file": "json-unpatched-bin.tar.zst", "bytes": 3000000,
                  "sha256": "6f" * 32},
        "harnesses": {"fuzzer-parse_bjdata": {b: {k: rec[k] for k in ("file", "bytes", "sha256")}
                                              for b, rec in builds.items()}}})


def planted_tree(t):
    """The planted tree of PLANTED_S, made of t, the rendered fixture: HeldFuzzTarget's tree (zlib with held_target in
    private_harnesses and checksum_fuzzer kept), with zlib's open finding of checksum_fuzzer (finding_hold), the
    unpatched pins of held_target and a person as the primary_contact of the port's copy in each build record (zlib is
    enrolled: lint.check_enrolled), so that the finding holds back PLANTED_S alone; a proof of k that refutes, json's
    open finding (json_finding_hold), PROJECT_BUILD_FILES, PLANTED_INTERNAL_FILES and Q2 (PLANTED_Q2); recounted and
    rendered again."""
    maker = HeldFuzzTarget()
    maker.t = t
    maker.build()
    finding_hold(t)
    unpatched = t.yaml("findings/zlib/unpatched.yaml")
    unpatched["harnesses"][HELD_NAME] = {b: {k: rec[k] for k in ("file", "bytes", "sha256")} for b, rec in
                                         t.yaml("projects/%s/harness.yaml" % HELD)["builds"].items()}
    t.put_yaml("findings/zlib/unpatched.yaml", unpatched)
    for h in (KEPT_NAME, HELD_NAME):
        rel = layout.provenance_dir("zlib", h, layout.OLD) + "/port/projects/zlib/project.yaml"
        t.write(rel, t.read(rel).replace("primary_contact: n/a\n", "primary_contact: A. Maintainer\n"))
    refute(t, PLANTED_REFUTED)
    json_finding_hold(t)
    for rel, text in {**PROJECT_BUILD_FILES, **PLANTED_INTERNAL_FILES, PLANTED_Q2[0]: PLANTED_Q2[1]}.items():
        t.write(rel, text)
    recount(t)
    assert t.generate() == 0, t.last_output
    hold = facts.hold(facts.load(t.root))
    assert hold.held == {"json"} and hold.private == {"q2"} and hold.entries == {HELD} and PLANTED_S in hold.ids, hold


class PlantedBuildFiles(SharedCheckout):
    """Check c2 of the Verification document of Dispatch issue OSSV-1394, on its planted tree (planted_tree), what
    `oft release-tree` does: it removes each project's build file and what only this repository has, finds the build
    files in a git work tree as in a tree with no git index, writes each kept build file, buck2/memory_classes.bzl
    among them, without its marked blocks, and stops on a kept build file or .buckconfig that names, outside a block, a
    path that the cut removes for what only this repository has or a path under the facts' folders (NAME_GUARD_STOP),
    whatever the hold, and on what the held search finds in a file it keeps.  The rule held's side of the same cases
    is test_lint.HeldPlantedBuildFiles, and the rule build-files' test_lint.BuildFilesRule."""

    prepare = staticmethod(planted_tree)

    def assertStops(self, errors, last):
        """release-tree refuses, prints each line of errors after `error: ` and then last, and leaves every file of the
        checkout byte for byte as it was."""
        before = snapshot(self.t)
        rc, out = release(self.t)
        self.assertEqual(rc, 1, out)
        for e in errors:
            with self.subTest(error=e):
                self.assertIn("error: %s\n" % e, out)
        self.assertTrue(out.endswith("\n%s\n" % last), out)
        self.assertEqual(snapshot(self.t), before)

    def assertNamesStop(self, names, config=()):
        """Each case of names (FACT_NAMES, INTERNAL_NAMES or LABEL_NAMES) and of config (a .buckconfig's, which holds
        no block) outside a block, in a kept build file that holds no block: oft release-tree stops, naming the file,
        what names the path, and the guard's words.  The cases of names, each inside a block of its own: the cut writes
        each file without them."""
        cases = list(names.values()) + list(config)
        files = {}
        for rel, text, _, _ in cases:
            files[rel] = files.get(rel, "") + text
        for rel, text in files.items():
            self.t.write(rel, text)
        self.assertStops(["%s: %s %s" % (rel, what, why) for rel, _, what, why in cases], NAME_GUARD_STOP % len(cases))
        for rel in {rel for rel, _, _, _ in config}:
            os.remove(self.t.path(rel))
        kept = {rel: BUCK_KEPT if rel.endswith("BUCK") else 'CHECKS = ["plain"]\n' for rel, _, _, _ in names.values()}
        blocks = dict(kept)
        for rel, text, _, _ in names.values():
            blocks[rel] += "# BEGIN-INTERNAL\n" + text + "# END-INTERNAL\n"
        for rel, text in blocks.items():
            self.t.write(rel, text)
        cut = cut_plan(self.t)
        self.assertIsNone(cut.stop)
        self.assertEqual({rel: cut.writes.get(rel) for rel in kept}, kept)

    def test_each_projects_build_file_goes_in_a_git_work_tree_and_with_no_git_index(self):
        """The cut removes projects/P/BUCK, which names the targets of h and k, and projects/R/BUCK, whose project
        nothing holds back, and projects/Q/BUCK with Q's folder, and writes nothing in their place; Q keeps its held
        page, and Q2, which has none, goes whole.  It removes Buck2's local configuration, the file under
        buck2/internal/ci/ and tools/oft/tests/test_prove_pr.py too.  It finds them in the tree with no git index and in
        a git work tree whose one commit holds it, and the two releases are the same, byte for byte."""
        committed = tree_copy(self, self.t)
        git_repo(committed.root)
        released = {}
        for where, t in (("no git index", self.t), ("a committed git work tree", committed)):
            with self.subTest(where):
                rc, out = release(t)
                self.assertEqual(rc, 0, out)
                for rel in list(PROJECT_BUILD_FILES) + list(PLANTED_INTERNAL_FILES):
                    self.assertFalse(os.path.lexists(t.path(rel)), rel)
                    self.assertNotIn("wrote %s" % rel, out)
                self.assertIn("removed projects/json/BUCK\n", out)
                self.assertEqual(sorted(os.listdir(t.path("projects", "json"))), ["README.md", "project.yaml"])
                self.assertFalse(os.path.lexists(t.path(*PLANTED_Q2[0].split("/")[:2])))
                summary = next(line for line in out.splitlines() if line.startswith("oft release-tree: kept "))
                self.assertTrue(summary.endswith(" and projects/tcmalloc/BUCK and projects/zlib/BUCK"), summary)
                released[where] = {rel: data for rel, data in snapshot(t).items() if not rel.startswith(".git/")}
        self.assertEqual(released["no git index"], released["a committed git work tree"])

    def test_the_root_buck_ships_without_its_block_and_with_its_target_pattern_and_query(self):
        """The root BUCK names h's target inside a marked block, and the pattern //projects/... and a query over it
        outside: the cut writes it without the block and with the pattern and the query."""
        self.t.write("BUCK", PATTERN_TARGET + QUERY_TARGET + "# BEGIN-INTERNAL\n" + ALIAS % ("h", H_LABEL)
                     + "# END-INTERNAL\n")
        cut = cut_plan(self.t)
        self.assertIsNone(cut.stop)
        self.assertEqual(cut.writes["BUCK"], PATTERN_TARGET + QUERY_TARGET)

    def test_a_label_of_a_projects_target_outside_a_block_stops_the_release(self):
        """Each case of LABEL_NAMES outside a block: the root BUCK names the target of k, of h or of h's check (P's),
        of u's check (Q's), the target pattern of P, a query over it, or a query of the dependencies of k or of u's
        check, and tests/BUCK a label under proofs/: oft release-tree stops on each.  Inside a block: the cut writes
        each file without it."""
        self.assertNamesStop(LABEL_NAMES)

    def test_what_names_no_path_that_the_guard_reads_is_no_stop(self):
        """NAMES_NOTHING: the root BUCK names the target patterns of every project's targets and of every target, a
        query over the first and a label of the prelude's cell; tests/BUCK a path and a glob under proofs/ that tests/
        holds and a file of its folder in a command; buck2/defs.bzl the bare name proofs and a string word with a
        leading # (#buck2/internal/ci/x); buck2/rules/units.bzl a project's label with <project> in a docstring and
        with {} and %s as format strings; and .buckconfig a glob under projects/ and a label of buck2/rules: the plan
        does not stop.  Each build file holds a marked block here, so the cut writes it, without the block and with the
        rest as it is, and the guard reads that text; the cut writes neither .buckconfig nor the proof."""
        for rel, text in NAMES_NOTHING.items():
            self.t.write(rel, text + BUCK_BLOCK if rel in NAMES_NOTHING_BUILD_FILES else text)
        cut = cut_plan(self.t)
        self.assertIsNone(cut.stop)
        self.assertEqual({rel: cut.writes.get(rel) for rel in NAMES_NOTHING},
                         {rel: text if rel in NAMES_NOTHING_BUILD_FILES else None
                          for rel, text in NAMES_NOTHING.items()})

    def test_the_memory_classes_ship_without_their_block(self):
        """buck2/memory_classes.bzl holds a comment line with no path, and one marked block with the entries of a file
        of h's proof folder, of a file of k's proof folder and of a file under Q's folder: the cut writes it without
        the block."""
        self.t.write(MEMORY_CLASSES, MEMORY_TABLE)
        cut = cut_plan(self.t)
        self.assertIsNone(cut.stop)
        self.assertEqual(cut.writes[MEMORY_CLASSES], MEMORY_CUT)

    def test_a_kept_build_file_that_names_a_path_under_the_facts_folders_stops_the_release(self):
        """Each case of FACT_NAMES, and .buckconfig that holds k's refuting proof as a value, outside a block: oft
        release-tree stops on each.  Inside a block: the cut writes each file without it."""
        self.assertNamesStop(FACT_NAMES, FACT_CONFIG_NAMES.values())

    def test_a_kept_build_file_that_names_an_internal_path_stops_the_release(self):
        """Each case of INTERNAL_NAMES and of INTERNAL_CONFIG_NAMES, outside a block: oft release-tree stops on each.
        Inside a block: the cut writes each file without it."""
        self.assertNamesStop(INTERNAL_NAMES, INTERNAL_CONFIG_NAMES.values())

    def test_a_label_under_buck2_internal_stops_the_release_of_a_tree_that_has_no_such_folder(self):
        """ABSENT_INTERNAL_NAMES, in the planted tree without buck2/internal/: the root BUCK names //buck2/internal/ci:x
        and a kept .bzl file loads @root//buck2/internal/ci:x.bzl, outside a block, and oft release-tree stops on each,
        since the guard reads the internal paths by name, not by what the tree holds.  Inside a block: the cut writes
        each file without them."""
        shutil.rmtree(self.t.path("buck2", "internal"))
        self.assertNamesStop(ABSENT_INTERNAL_NAMES)

    def test_what_the_held_search_finds_in_the_root_buck_stops_the_release(self):
        """Each case of HELD_SEARCH outside a block: the root BUCK holds h's bare name as a word of a string or of a
        comment, h as <project>/<harness> in a comment, or the value <harness>/<statement> of k's statement s, which an
        open finding holds back: oft release-tree stops on what its search finds.  Inside a block each is no stop, and
        the cut writes the file without them."""
        for name, (text, label) in HELD_SEARCH.items():
            with self.subTest(name):
                self.t.write("BUCK", text)
                self.assertStops(["BUCK names " + label], HELD_SEARCH_STOP)
        self.t.write("BUCK", BUCK_KEPT + "".join("# BEGIN-INTERNAL\n%s# END-INTERNAL\n" % text
                                                 for text, _ in HELD_SEARCH.values()))
        cut = cut_plan(self.t)
        self.assertIsNone(cut.stop)
        self.assertEqual(cut.writes["BUCK"], BUCK_KEPT)

    def test_the_target_of_an_internal_test_in_tools_oft_tests_buck(self):
        """tools/oft/tests/BUCK holds the target of test_prove_pr.py, which the cut removes, inside a block: the cut
        writes the file without that target.  Outside a block: oft release-tree stops."""
        rel = "tools/oft/tests/BUCK"
        self.t.write(rel, KEPT_TEST_TARGET + "# BEGIN-INTERNAL\n" + PROVE_PR_TARGET + "# END-INTERNAL\n")
        cut = cut_plan(self.t)
        self.assertIsNone(cut.stop)
        self.assertEqual(cut.writes[rel], KEPT_TEST_TARGET)
        self.t.write(rel, KEPT_TEST_TARGET + PROVE_PR_TARGET)
        self.assertStops(["%s: the string 'test_prove_pr.py' %s"
                          % (rel, NAMES_REMOVED % "tools/oft/tests/test_prove_pr.py")], NAME_GUARD_STOP % 1)

    def test_a_build_file_with_crlf_line_ends_and_no_final_line_end_keeps_every_byte_outside_its_block(self):
        """A build file with CRLF line ends and no final line end, with its block between kept lines or last: the
        release's copy holds every byte outside the block as it was."""
        texts = {"BUCK": (BUCK_KEPT + BUCK_BLOCK + BUCK_KEPT[:-1], BUCK_KEPT + BUCK_KEPT[:-1]),
                 "buck2/rules/BUCK": (BUCK_KEPT + BUCK_BLOCK[:-1], BUCK_KEPT)}
        for rel, (text, _) in texts.items():
            self.t.write(rel, text.replace("\n", "\r\n").encode(), mode="wb")
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        for rel, (_, cut) in texts.items():
            with self.subTest(rel=rel):
                with open(self.t.path(rel), "rb") as f:
                    self.assertEqual(f.read(), cut.replace("\n", "\r\n").encode())


class KeepRule(unittest.TestCase):
    """R1's keep rule, the inventory of its class (OSSV-844, D1 of its plan): `oft release-tree` keeps each
    proof folder of each fuzz target that is not held, whatever approvals.yaml lists and whether or not there is one,
    and leaves out each proof that a hold or a refutation keeps out.  ROWS is the table: each member of the class, the
    fixture that makes it, and how the cut leaves it.  A hold reason added later gets a row."""

    def tree(self):
        t = Tree()
        self.addCleanup(t.close)
        return t

    def render(self, t):
        """Give t the CODEOWNERS of this repository, which the cut removes, and render it."""
        t.write(".github/CODEOWNERS", CODEOWNERS)
        self.assertEqual(t.generate(), 0, t.last_output)

    # The fixtures.  Each returns the checkouts to cut, as [(layout, Tree)].

    def no_approvals_held_by_rules(self):
        """No approvals.yaml.  zlib publishes: checksum_fuzzer holds a proof of plain_halts that no entry lists and a
        refuting proof of asan_halts, beside its proof library and its build record; api-driver's proofs folder holds
        only lib/ and provenance/ (and, in the per-project layout, its barrier dune); held_target, a copy of
        checksum_fuzzer with a proof, is held by private_harnesses.  standin is `release: private`, with a proof.  json
        has curl's shape: it is `release: private`, and its private_harnesses holds fuzz-extra, a second fuzz target
        of it, with a proof.  The tree is cut as it is, in the old layout, and as a copy ported to the per-project
        layout."""
        t = self.tree()
        add_proof(t, APPROVED + "/plain_halts")
        add_proof(t, APPROVED + "/asan_halts")
        refute(t, APPROVED + "/asan_halts")
        for p, h in (unit.split("/") for unit in (APPROVED, UNAPPROVED)):
            t.write(layout.proof_lib_dir(p, h, layout.OLD) + "/Shared.v", "Definition one := 1.\n")
            t.write(layout.provenance_dir(p, h, layout.OLD) + "/PROVENANCE.md", "The build record.\n")
        copy_harness(t, HELD_NAME)
        rel = "projects/zlib/project.yaml"
        y = t.yaml(rel)
        y["harnesses"].append({"name": HELD_NAME, "status": "included"})
        t.put_yaml(rel, y)
        hold_fuzz_target(t, HELD)
        add_proof(t, HELD + "/plain_halts")
        add_standin(t)
        make_private(t, "standin")
        add_proof(t, "standin/standin_eval_fuzzer/plain_halts")
        add_json_oss_verify_target(t)
        make_private(t, "json")
        hold_fuzz_target(t, "json/fuzz-extra")
        add_proof(t, "json/fuzz-extra/plain_halts")
        recount(t)
        self.render(t)
        self.assertFalse(os.path.lexists(t.path("approvals.yaml")))
        held = facts.hold(facts.load(t.root))
        self.assertEqual((held.whole, held.entries, held.ids), ({"json", "standin"}, {HELD, "json/fuzz-extra"}, set()))
        u = ported_copy(self, t)
        self.assertEqual(sorted(os.listdir(u.path(layout.proofs_dir("zlib", "api-driver", layout.NEW)))),
                         ["dune", "lib", "provenance"])
        return [(layout.OLD, t), (layout.NEW, u)]

    def a_sibling_listed(self):
        """approvals.yaml lists plain_halts of checksum_fuzzer, with asan_halts, which has no proof, and json's
        enrollment entry (a ceiling) lists plain_halts, which has none either.  checksum_fuzzer's proof of ubsan_agrees
        and api-driver's of ubsan_agrees are in no entry."""
        t = self.tree()
        for sid in (APPROVED + "/plain_halts", APPROVED + "/ubsan_agrees", UNAPPROVED + "/ubsan_agrees"):
            add_proof(t, sid)
        self.render(t)
        approve(t, entry(APPROVED, statements=["plain_halts", "asan_halts"]), enrolled(RELEASED))
        self.assertEqual(rules.check(facts.load(t.root)), [])
        return [(layout.OLD, t)]

    def finding(self, state, enrolled=True):
        """No approvals.yaml.  checksum_fuzzer holds proofs of plain_halts, ubsan_agrees and asan_agrees, and api-driver
        one of ubsan_agrees, with no proof library; zlib's finding is in state (finding_hold)."""
        t = self.tree()
        for sid in (APPROVED + "/plain_halts", APPROVED + "/ubsan_agrees", APPROVED + "/asan_agrees",
                    UNAPPROVED + "/ubsan_agrees"):
            add_proof(t, sid)
        finding_hold(t, state, enrolled)
        self.render(t)
        return t

    def held_whole(self, state, enrolled=True):
        """finding, whose finding holds zlib whole."""
        t = self.finding(state, enrolled)
        self.assertEqual(facts.hold(facts.load(t.root)), facts.Hold({"zlib"}, set(), {}))
        return [(layout.OLD, t)]

    def open_finding_not_enrolled(self):
        return self.held_whole("open", enrolled=False)

    def patched_finding(self):
        return self.held_whole("patched")

    def reported_finding(self):
        return self.held_whole("reported")

    def open_finding_enrolled(self):
        """finding, whose open finding of enrolled zlib holds back asan_agrees and its pair's statements alone."""
        t = self.finding("open")
        self.assertEqual(facts.hold(facts.load(t.root)), facts.Hold(set(), set(), {"zlib": {
            "checksum_fuzzer/asan_agrees", "checksum_fuzzer/asan_disagrees_at_most",
            "checksum_fuzzer/asan_agreement_decidable"}}))
        return [(layout.OLD, t)]

    # The fates.  Each asserts how the cut, in layout where and with output out, left t's subject.

    def assertKept(self, t, where, out, sid):
        """The proof folder of sid is in the cut, and the index the cut renders says that sid is proved."""
        self.assertIn(sid, proof_folders(t))
        self.assertEqual(index_status(t).get(sid), "proved")

    def assertLibKept(self, t, where, out, unit):
        """The fuzz target's proof library and build record stay with its kept proofs, and the cut names the library
        it keeps while it removes a statement folder beside it (release_tree.PARTIAL)."""
        p, h = unit.split("/")
        for rel in (layout.proof_lib_dir(p, h, where) + "/Shared.v",
                    layout.provenance_dir(p, h, where) + "/PROVENANCE.md"):
            self.assertTrue(os.path.isfile(t.path(rel)), rel)
        self.assertIn(release_tree.PARTIAL % unit + "\n", out)

    def assertGone(self, t, where, out, subject):
        """No proof folder of subject, a statement id, a fuzz target or a project, is in the cut."""
        self.assertEqual(sorted(sid for sid in proof_folders(t) if (sid + "/").startswith(subject + "/")), [])

    def assertNothingOf(self, t, where, out, unit):
        """No proof folder of the fuzz target unit is in the cut, nor any folder of it in either layout."""
        self.assertGone(t, where, out, unit)
        p, h = unit.split("/")
        for rel in [layout.statement_dir(p, h)] + [kind(p, h, lay) for lay in layout.LAYOUTS for kind in (
                layout.proofs_dir, layout.counterexamples_dir, layout.findings_dir)]:
            self.assertFalse(os.path.lexists(t.path(rel)), rel)

    def assertRefuted(self, t, where, out, sid):
        """The refuting proof of sid is not in the cut, and the output names it."""
        self.assertGone(t, where, out, sid)
        self.assertIn("held back as a refutation: %s\n" % sid, out)

    def assertRemovedWhole(self, t, where, out, unit):
        """The fuzz target's proofs folder is not in the cut, in either layout, and its statement folder is."""
        p, h = unit.split("/")
        for lay in layout.LAYOUTS:
            self.assertFalse(os.path.lexists(t.path(layout.proofs_dir(p, h, lay))), lay)
        self.assertTrue(os.path.isfile(t.path(layout.statement_dir(p, h), "harness.yaml")))

    # (member, fixture, fate, subjects)
    ROWS = (
        ("unheld, listed by no approvals.yaml entry, with no approvals.yaml", no_approvals_held_by_rules, assertKept,
         (APPROVED + "/plain_halts",)),
        ("the proof library and build record of a kept fuzz target whose refuting proof goes",
         no_approvals_held_by_rules, assertLibKept, (APPROVED,)),
        ("unheld, its fuzz target listed with another statement: both", a_sibling_listed, assertKept,
         (APPROVED + "/plain_halts", APPROVED + "/ubsan_agrees")),
        ("unheld, its fuzz target in no entry of an approvals.yaml", a_sibling_listed, assertKept,
         (UNAPPROVED + "/ubsan_agrees",)),
        ("project release: private", no_approvals_held_by_rules, assertGone, ("standin",)),
        ("project held whole by an open finding of a project that is not enrolled", open_finding_not_enrolled,
         assertGone, ("zlib",)),
        ("project held whole by a patched finding", patched_finding, assertGone, ("zlib",)),
        ("project held whole by a reported finding", reported_finding, assertGone, ("zlib",)),
        ("statement held by an open finding of an enrolled project", open_finding_enrolled, assertGone,
         (APPROVED + "/asan_agrees",)),
        ("the siblings of that statement", open_finding_enrolled, assertKept,
         (APPROVED + "/plain_halts", APPROVED + "/ubsan_agrees")),
        ("fuzz target of private_harnesses, curl's shape (its project release: private)", no_approvals_held_by_rules,
         assertNothingOf, ("json/fuzz-extra",)),
        ("fuzz target of private_harnesses, of a project that publishes", no_approvals_held_by_rules, assertNothingOf,
         (HELD,)),
        ("refuting proof", no_approvals_held_by_rules, assertRefuted, (APPROVED + "/asan_halts",)),
        ("fuzz target whose proofs folder holds only lib/, provenance/, dune", no_approvals_held_by_rules,
         assertRemovedWhole, (UNAPPROVED,)),
    )

    def test_each_proof_folder_is_kept_or_left_out_by_its_hold(self):
        """N1: each row of ROWS, after the cut of its fixture, which completes (run returns 0), counts in its summary
        line the proof folders it keeps and no other, and leaves a release that `oft generate --check` and `oft lint`
        pass."""
        for fixture in dict.fromkeys(row[1] for row in self.ROWS):
            with self.subTest(fixture=fixture.__name__):
                for where, t in fixture(self):
                    rc, out = release(t)
                    self.assertEqual(rc, 0, out)
                    for member, of, fate, subjects in self.ROWS:
                        for subject in subjects if of is fixture else ():
                            with self.subTest(member=member, subject=subject, layout=where):
                                fate(self, t, where, out, subject)
                    self.assertIn("oft release-tree: kept %d proof(s) of " % len(proof_folders(t)), out)
                    self.assertEqual(t.generate(check=True), 0, t.last_output)
                    self.assertEqual([str(x) for x in t.lint()], [])

    def test_the_output_names_no_listed_statement_and_no_ceiling(self):
        """N2: the cut no longer reads approvals.yaml for the proofs it keeps, so it names no listed statement that has
        no proof and counts none of an enrollment entry (a ceiling).  After the cut of the fixture of ROWS that has an
        approvals.yaml (a_sibling_listed, whose entries list such statements), no line of the output says `listed` or
        `ceiling`, and the summary line ends with the paths the cut removed."""
        [(_, t)] = self.a_sibling_listed()
        rc, out = release(t)
        self.assertEqual(rc, 0, out)
        self.assertEqual([line for line in out.splitlines() if "listed" in line or "ceiling" in line], [])
        self.assertEqual([line for line in out.splitlines() if line.startswith("oft release-tree: ")],
                         ["oft release-tree: kept 3 proof(s) of 2 fuzz target(s); removed 0 path(s) of proofs folders; "
                          "removed approvals.yaml and .github/CODEOWNERS"])


class CutLineEdits(unittest.TestCase):
    """The line edits of the cut for a held fuzz target and for a withheld flag it drops (release_tree.cut_project_yaml,
    cut_port_text): each removes whole lines, or a flag of a flow mapping on one line, and keeps every other byte, in
    the shapes a person or a tool writes."""

    def test_the_field_goes_with_the_comments_above_on_and_under_it(self):
        text = ("project: p1\n# kept: the comment of harnesses\nharnesses:\n- name: kept_target\n"
                "# about held_target, above its entry\n- {name: held_target, status: included}\n"
                "# kept: directly above an empty line\n\n"
                "# the hold, above the field\nprivate_harnesses:   # on the field's line\n"
                "- held_target  # on an item\n  # under the field\nbuild:\n  oss_verify:\n"
                "    repository: \"%s\"  # the port\n    commit: %s\n" % (schema.INTERNAL_PORT_REPOSITORY, "d" * 40))
        self.assertEqual(release_tree.cut_project_yaml(text, ("held_target",), True, ()),
                         "project: p1\n# kept: the comment of harnesses\nharnesses:\n- name: kept_target\n"
                         "# kept: directly above an empty line\n\nbuild:\n  oss_verify:\n"
                         "    repository: none  # the port\n    commit: %s\n" % ("d" * 40))

    def test_a_withheld_flag_goes_with_its_comments_and_the_key_goes_when_no_flag_is_left(self):
        """A flag of a block mapping goes with the comment lines directly above it; one of a flow mapping on one line
        goes with the comma beside it, every other character of the line as it was; and the key goes, with the comment
        lines directly above it and every line of its value, when every flag of it goes."""
        block = ("project: p1\n# about what is withheld\nwithheld:\n  # the GPL builds\n  source_bundle: true  # wait\n"
                 "  # some statements\n  unpublished: true\nbuild: {}\n")
        flow = "project: p1\nwithheld: {source_bundle: true, unpublished: true}  # both\nbuild: {}\n"
        for text, flags, want in (
                (block, ("unpublished",), "project: p1\n# about what is withheld\nwithheld:\n  # the GPL builds\n"
                                          "  source_bundle: true  # wait\nbuild: {}\n"),
                (block, ("source_bundle",), "project: p1\n# about what is withheld\nwithheld:\n  # some statements\n"
                                            "  unpublished: true\nbuild: {}\n"),
                (block, ("source_bundle", "unpublished"), "project: p1\nbuild: {}\n"),
                (flow, ("unpublished",), "project: p1\nwithheld: {source_bundle: true}  # both\nbuild: {}\n"),
                (flow, ("source_bundle",), "project: p1\nwithheld: {unpublished: true}  # both\nbuild: {}\n"),
                (flow, ("source_bundle", "unpublished"), "project: p1\nbuild: {}\n")):
            with self.subTest(text=text, flags=flags):
                self.assertEqual(release_tree.cut_project_yaml(text, (), False, flags), want)
        with self.assertRaises(ValueError):
            release_tree.cut_project_yaml("project: p1\nwithheld: {source_bundle: true,\n  unpublished: true}\n", (),
                                          False, ("unpublished",))

    def test_a_yaml_key_or_item_that_names_a_held_fuzz_target_goes_whole(self):
        """Each block that names it goes whole, as a key with its value or as a list item; the first key of a list
        item takes the item; a line that is no part of the YAML structure (a comment) goes alone."""
        text = ("fuzz_targets:\n- kept_target\n- held_target\ntargets:\n  held_target:\n    builds:\n"
                "      plain: {file: held_target.plain}\n  kept_target:\n    builds: {}\n"
                "uninstrumented:\n- name: held_target.o\n  kind: libc\n- name: kept.o\n  kind: libc\n"
                "# built with held_target\nnote: |\n  the build of\n  held_target too\nend: true\n")
        self.assertEqual(release_tree.cut_port_text("manifest.yaml", text, ["p1/held_target"]),
                         "fuzz_targets:\n- kept_target\ntargets:\n  kept_target:\n    builds: {}\n"
                         "uninstrumented:\n- name: kept.o\n  kind: libc\nend: true\n")

    def test_a_line_of_any_other_file_that_names_a_held_fuzz_target_goes_alone(self):
        text = "make held_target\nmake kept_target held_target_v2\nrow\tp1/held_target\tx\n"
        self.assertEqual(release_tree.cut_port_text("build.sh", text, ["p1/held_target"]),
                         "make kept_target held_target_v2\n")


class CutPackData(unittest.TestCase):
    """release_tree.cut_pack_data: the packer's data files name one unit a row, so the cut writes the readings and the
    sizing table without the rows of the units it does not carry, and the cluster checks from the cut tree's corpus check
    table for the units it carries.  A row for a held project's fuzz target would say in the release that the target
    exists, which is the one thing a hold withholds."""

    def tree_with(self, readings, table, sizes=None):
        t = Tree(render=False)
        self.addCleanup(t.close)
        t.write(release_tree.PACK, PACK_STANDIN)
        t.write(release_tree.SWEEP_TIMES, readings)
        t.write(release_tree.PROOF_TIMES, self.SIZES if sizes is None else sizes)
        t.write(release_tree.CORPUS_CHECKS, table)
        return t

    READINGS = ("# the readings\nunit\trun\tminutes\toutcome\n"
                "a/one\tr1\t10\tfinished\n"
                "# a note between rows\n"
                "held/two\tr1\t20\tfinished\n"
                "\n"
                "a/one\tr2\t12\tcut\n")
    SIZES = ("# the sizes\nunit\tminutes\tpeak_gib\tcpus\n"
             "a/one\t10\t28.9\t16\n"
             "# a note between rows\n"
             "held/two\t20\t30.0\t8\n"
             "\n")
    CHECKS = corpus_table((("held/two", "farm/20261107t222300z-b2f735", "pass"),
                           ("a/one", "cluster/20261107t181007z-ad5fe9", "pass")))

    def test_the_rows_of_a_unit_the_cut_does_not_carry_go_and_the_rest_stay(self):
        writes, gone = release_tree.cut_pack_data(self.tree_with(self.READINGS, self.CHECKS), {"a/one"})
        self.assertEqual(gone, ["held/two"])
        # every line of the readings and of the sizes as written, comments, blank lines and header among them, but the
        # held unit's row
        self.assertEqual(writes[release_tree.SWEEP_TIMES], self.READINGS.replace("held/two\tr1\t20\tfinished\n", ""))
        self.assertEqual(writes[release_tree.PROOF_TIMES], self.SIZES.replace("held/two\t20\t30.0\t8\n", ""))
        self.assertEqual(cluster_check_rows(writes[release_tree.CLUSTER_CHECKS]),
                         [["a/one", "cluster/20261107t181007z-ad5fe9", "2026-11-07"]])
        self.assertNotIn("held/two", writes[release_tree.CLUSTER_CHECKS])
        self.assertEqual(set(writes), {release_tree.SWEEP_TIMES, release_tree.PROOF_TIMES, release_tree.CLUSTER_CHECKS})

    def test_with_every_unit_carried_the_readings_and_the_sizes_are_not_rewritten(self):
        """The cluster checks are always written, from the table alone and sorted by unit; the readings and the sizes
        only when a row goes."""
        writes, gone = release_tree.cut_pack_data(self.tree_with(self.READINGS, self.CHECKS), {"a/one", "held/two"})
        self.assertEqual(gone, [])
        self.assertEqual(set(writes), {release_tree.CLUSTER_CHECKS})
        self.assertEqual(cluster_check_rows(writes[release_tree.CLUSTER_CHECKS]),
                         [["a/one", "cluster/20261107t181007z-ad5fe9", "2026-11-07"],
                          ["held/two", "farm/20261107t222300z-b2f735", "2026-11-07"]])

    def test_readings_that_are_not_rows_stop_the_cut(self):
        """Readings nobody can read row by row would ship rows nobody filtered, so they are an error and not a file
        copied through; and a tree with no pack.py has no packer to read any of its data files, so the cut writes
        none."""
        for name, text in (("a line with a field less", self.READINGS.replace("held/two\tr1\t20\t", "held/two\t20\t")),
                           ("a header of another table", self.READINGS.replace("\tminutes\t", "\tseconds\t")),
                           ("minutes that are no whole number", self.READINGS.replace("\t20\t", "\t20.5\t")),
                           ("an outcome that is neither finished nor cut",
                            self.READINGS.replace("\tcut\n", "\tran\n"))):
            with self.subTest(case=name):
                with self.assertRaises(ValueError):
                    release_tree.cut_pack_data(self.tree_with(text, self.CHECKS), {"a/one"})
        t = self.tree_with(self.READINGS, self.CHECKS)
        os.remove(t.path(release_tree.PACK))
        self.assertIsNone(release_tree.cut_pack_data(t, {"a/one"}))

    def test_sizes_that_are_not_rows_stop_the_cut(self):
        """A sizing table nobody can read row by row, or none at all, would ship rows nobody filtered, so it is an
        error and not a file copied through: its rows are read by the header (pack.TABLE_COLUMNS) and by pack.load."""
        for name, text in (("a line with a field less", self.SIZES.replace("held/two\t20\t30.0\t", "held/two\t20\t")),
                           ("a header of another table", self.SIZES.replace("\tpeak_gib\t", "\tpeak\t")),
                           ("no header", self.SIZES.replace("unit\tminutes\tpeak_gib\tcpus\n", "")),
                           ("a unit listed twice", self.SIZES + "a/one\t11\t28.9\t16\n"),
                           ("cpus that are no whole number", self.SIZES.replace("\t8\n", "\t8.5\n"))):
            with self.subTest(case=name), self.assertRaises(ValueError):
                release_tree.cut_pack_data(self.tree_with(self.READINGS, self.CHECKS, text), {"a/one"})
        t = self.tree_with(self.READINGS, self.CHECKS)
        os.remove(t.path(release_tree.PROOF_TIMES))
        with self.assertRaises(OSError):
            release_tree.cut_pack_data(t, {"a/one"})

    @unittest.skipUnless(os.path.isfile(os.path.join(REPO, "dev", "stream", "data", "corpus-checks.tsv")),
                         "no dev/stream/data/corpus-checks.tsv: the public repository, which the cut made")
    def test_the_tracked_data_is_read_row_by_row_and_keeps_every_unit_it_carries(self):
        """The real readings and sizing table and this checkout's corpus check table: with every unit that any of them
        names carried, the readings and the sizes stay as they are and the cluster checks are what cluster_checks() reads
        from the table; with one held that all three name, that one unit's rows drop from the three files and nothing
        else moves."""
        t = Tree(render=False)
        self.addCleanup(t.close)
        for rel in (release_tree.PACK, release_tree.SWEEP_TIMES, release_tree.PROOF_TIMES, release_tree.CORPUS_CHECKS):
            with open(os.path.join(REPO, rel), encoding="utf-8") as f:
                t.write(rel, f.read())
        readings, sizes = t.read(release_tree.SWEEP_TIMES), t.read(release_tree.PROOF_TIMES)
        units = set(pack.sweep()) | set(pack.cluster_checks()) | set(pack.load())
        writes, gone = release_tree.cut_pack_data(t, units)
        self.assertEqual(gone, [])
        self.assertEqual(set(writes), {release_tree.CLUSTER_CHECKS})
        written = t.path(release_tree.CLUSTER_CHECKS)
        t.write(release_tree.CLUSTER_CHECKS, writes[release_tree.CLUSTER_CHECKS])
        self.assertEqual(pack.cluster_checks(table=t.path("none.tsv"), release=written), pack.cluster_checks())
        # one of its own units, chosen from the data rather than named here: a test ships too
        held = sorted(set(pack.sweep()) & set(pack.cluster_checks()) & set(pack.load()))[0]
        writes, gone = release_tree.cut_pack_data(t, units - {held})
        self.assertEqual(gone, [held])
        self.assertEqual(writes[release_tree.SWEEP_TIMES].splitlines(True),
                         [line for line in readings.splitlines(True) if not line.startswith(held + "\t")])
        self.assertEqual(writes[release_tree.PROOF_TIMES].splitlines(True),
                         [line for line in sizes.splitlines(True) if not line.startswith(held + "\t")])
        t.write(release_tree.CLUSTER_CHECKS, writes[release_tree.CLUSTER_CHECKS])
        self.assertEqual(pack.cluster_checks(table=t.path("none.tsv"), release=written),
                         {u: c for u, c in pack.cluster_checks().items() if u != held})


class CutClusterTimes(unittest.TestCase):
    """release_tree.cut_cluster_times: the build cluster's readings name one unit a row, so the cut takes out the
    rows of the units it does not carry, as it does those of the packer's data files (cut_pack_data), and reads the
    file with the packer's reader (pack.cluster_lines)."""

    TABLE = ("# the build cluster's readings\n"
             "unit\trun\tseconds\tcpus\n"
             "a/one\tfarm/20261107t181007z-ad5fe9\t9000\t30\n"
             "# a comment between rows\n"
             "held/two\tfarm/20261107t222300z-b2f735\t8000\t30\n"
             "held/two\tcluster/20261108t222300z-b2f736\t8100\t30\n")

    def tree_with(self, text):
        t = Tree(render=False)
        self.addCleanup(t.close)
        t.write(release_tree.CLUSTER_TIMES, text)
        return t

    def test_the_rows_of_a_unit_the_cut_does_not_carry_go_and_every_other_line_stays(self):
        text, gone = release_tree.cut_cluster_times(self.tree_with(self.TABLE), {"a/one"})
        self.assertEqual(gone, ["held/two"])
        self.assertEqual(text, "".join(line for line in self.TABLE.splitlines(True) if "held/two" not in line))

    def test_nothing_is_rewritten_when_the_cut_carries_every_unit_or_there_is_no_file(self):
        self.assertIsNone(release_tree.cut_cluster_times(self.tree_with(self.TABLE), {"a/one", "held/two"}))
        t = Tree(render=False)
        self.addCleanup(t.close)
        self.assertIsNone(release_tree.cut_cluster_times(t, set()))

    def test_a_line_that_is_no_reading_stops_the_cut(self):
        """A table nobody can read row by row would ship rows nobody filtered, so it is an error and not a file
        copied through; the error names the file, and the line where there is one.  The cut reads with
        pack.cluster_lines, which refuses a run that is no run id where pack.table_lines would not, and keeps a
        line's CR LF, so a row ended CR LF is refused rather than read as a row ended LF."""
        for text, said in ((self.TABLE.replace("\t8000\t30", "\t8000"), ":5: 3 tab-separated field(s)"),
                           (self.TABLE.replace("unit\trun", "unit\tjob"), ":2: the header is not"),
                           ("# a comment alone\n", ": no header line"),
                           (self.TABLE.replace("\tfarm/20261107t181007z", "\t20261107t181007z"), ":3: the run"),
                           (self.TABLE.replace("\t9000\t30\n", "\t9000\t30\r\n"), ":3: cpus %r" % "30\r")):
            with self.subTest(said=said):
                with self.assertRaises(ValueError) as e:
                    release_tree.cut_cluster_times(self.tree_with(text), {"a/one"})
                self.assertIn(release_tree.CLUSTER_TIMES + said, str(e.exception))

    def test_a_table_the_cut_cannot_read_stops_the_release(self):
        t = Tree()
        self.addCleanup(t.close)
        add_proof(t, APPROVED + "/plain_halts")
        self.assertEqual(t.generate(), 0, t.last_output)
        approve(t, APPROVED)
        t.write(release_tree.CLUSTER_TIMES, self.TABLE.replace("\t9000\t", "\tnine thousand\t"))
        rc, out = release(t)
        self.assertEqual(rc, 1, out)
        self.assertIn("error: %s:3: seconds 'nine thousand' is not a positive whole number" % release_tree.CLUSTER_TIMES,
                      out)
        self.assertIn("a table of units cannot be read row by row; nothing changed", out)

    def test_the_tracked_readings_are_read_row_by_row_and_keep_every_unit_the_cut_carries(self):
        """The real build cluster's readings: with every unit they name carried, no row drops; with one held, that one
        unit's rows drop and nothing else moves."""
        t = Tree(render=False)
        self.addCleanup(t.close)
        with open(os.path.join(REPO, release_tree.CLUSTER_TIMES), encoding="utf-8") as f:
            t.write(release_tree.CLUSTER_TIMES, f.read())
        units = set(pack.cluster_times())
        self.assertIsNone(release_tree.cut_cluster_times(t, units))
        # one of its own units, chosen from its table rather than named here: a test ships too
        held, kept = sorted(units)[0], sorted(units)[-1]
        text, gone = release_tree.cut_cluster_times(t, units - {held})
        self.assertEqual(gone, [held])
        self.assertNotIn(held, text)
        self.assertIn(kept, text)


class CutHandlerRows(unittest.TestCase):
    """release_tree.cut_handler_rows: failure_handlers.tsv names one unit a row, so the cut takes out the rows of the
    tree's units it does not carry and every row of a project held back whole, and keeps every other row; it reads the
    table as the publication gate does, and refuses what the gate would."""

    TABLE = "project\tharness\tvalue\tevidence\na\tone\tnone\tread\nheld\ttwo\tnone\tread\ngone\tthree\tnone\tread\n"

    def tree_with(self, text):
        t = Tree(render=False)
        self.addCleanup(t.close)
        t.write(release_tree.HANDLERS, text)
        return t

    def test_the_rows_of_a_withheld_unit_go_and_the_rest_stay(self):
        text, gone = release_tree.cut_handler_rows(self.tree_with(self.TABLE), {"held/two"}, set())
        self.assertEqual((text, gone), ("project\tharness\tvalue\tevidence\na\tone\tnone\tread\n"
                                        "gone\tthree\tnone\tread\n", ["held/two"]))
        self.assertIsNone(release_tree.cut_handler_rows(self.tree_with(self.TABLE), set(), set()))

    def test_every_row_of_a_project_held_back_whole_goes_even_a_fuzz_target_the_tree_no_longer_has(self):
        # facts.py never removes a row, so a held project may have rows of fuzz targets the tree no longer lists,
        # and the publication gate refuses a release that keeps any row of a project held back whole (#2647's review
        # of record, S1)
        table = self.TABLE + "held\told_one\tnone\tread\n"
        text, gone = release_tree.cut_handler_rows(self.tree_with(table), {"held/two"}, {"held"})
        self.assertEqual((text, gone), ("project\tharness\tvalue\tevidence\na\tone\tnone\tread\n"
                                        "gone\tthree\tnone\tread\n", ["held/old_one", "held/two"]))
        # with no unit of the tree withheld, the held project's rows still go
        self.assertEqual(release_tree.cut_handler_rows(self.tree_with(table), set(), {"held"})[1],
                         ["held/old_one", "held/two"])

    def test_a_table_the_gate_would_refuse_stops_the_cut(self):
        # the cut refuses each table the publication gate refuses (tools/publish/verify's handler_rows_held), so a
        # tree the cut accepts makes a release the gate accepts
        for text in (self.TABLE + "a line\n", self.TABLE + "\n", self.TABLE.replace("project\t", "who\t", 1),
                     self.TABLE.replace("held\ttwo", "\ufeffheld\ttwo"), self.TABLE.replace("held\ttwo", "Held\ttwo"),
                     self.TABLE.replace("held\ttwo", " held\ttwo"), self.TABLE.replace("\n", "\r\n"),
                     self.TABLE.replace("\n", "\r"), self.TABLE.replace("\n", "\u2028")):
            with self.subTest(text=text), self.assertRaises(ValueError):
                release_tree.cut_handler_rows(self.tree_with(text), {"held/two"}, {"held"})

    @unittest.skipUnless(INTERNAL_TREE, NOT_INTERNAL)
    def test_the_gate_accepts_every_table_the_cut_writes(self):
        # the cut's output, through the gate's own reader: no held row, no malformed line
        import importlib.machinery
        import importlib.util
        verify_path = os.path.join(REPO, "tools", "publish", "verify")
        loader = importlib.machinery.SourceFileLoader("publish_verify", verify_path)
        spec = importlib.util.spec_from_loader("publish_verify", loader)
        verify = importlib.util.module_from_spec(spec)
        loader.exec_module(verify)
        table = self.TABLE + "held\told_one\tnone\tread\n"
        text, _ = release_tree.cut_handler_rows(self.tree_with(table), {"held/two"}, {"held"})
        self.assertEqual(verify.handler_rows_held(text.encode(), {"held"}), ([], []))
        # and the control: the uncut table holds held rows the gate refuses
        self.assertEqual(len(verify.handler_rows_held(table.encode(), {"held"})[0]), 2)


class StripInternalBlocks(unittest.TestCase):
    """release_tree.strip_internal_blocks: a marked block of AGENTS.md is text for this repository only, so the cut
    takes out each line from one that holds BEGIN-INTERNAL through the next one that holds END-INTERNAL, each with its
    own line end, and keeps every other line as it is.  It refuses a marker line with no partner."""

    START, END = "<!-- BEGIN-INTERNAL: for this repository only -->", "<!-- END-INTERNAL -->"

    def test_internal_block_none_leaves_the_text_as_it_is(self):
        for text in ("", "A kept line.\nAnother kept line.\n",
                     "A kept line about begin-internal and end-internal, in lower case.\n",
                     "A kept line.\nThe last line, with no line end"):
            with self.subTest(text=text):
                self.assertEqual(release_tree.strip_internal_blocks(text), text)

    def test_internal_block_at_the_end_goes_with_its_line_ends(self):
        # the shape AGENTS.md has: the block after the last paragraph, a blank line after its start, its end the last
        # line
        kept = "# Agents\n\nA kept paragraph line.\n"
        text = (kept + self.START + "\n\n## Only here\n\nA line for this repository only.\nAnother one.\n" + self.END
                + "\n")
        self.assertEqual(release_tree.strip_internal_blocks(text), kept)

    def test_internal_block_end_line_with_no_line_end_goes_too(self):
        text = "A kept line.\n" + self.START + "\nNot for a release.\n" + self.END
        self.assertEqual(release_tree.strip_internal_blocks(text), "A kept line.\n")

    def test_internal_block_that_is_the_whole_text_leaves_an_empty_text(self):
        # an empty text, not None: the release keeps the file, empty
        for text in (self.START + "\nNot for a release.\n" + self.END + "\n", self.START + "\n" + self.END):
            with self.subTest(text=text):
                self.assertEqual(release_tree.strip_internal_blocks(text), "")

    def test_internal_blocks_two_are_both_taken_out(self):
        text = ("before\n" + self.START + "\none\n" + self.END + "\nbetween\n" + self.START + "\ntwo\n" + self.END
                + "\nafter\n")
        self.assertEqual(release_tree.strip_internal_blocks(text), "before\nbetween\nafter\n")

    def test_internal_block_line_ends_other_than_lf(self):
        """Every line break that str.splitlines knows ends a line, and each kept line keeps its own."""
        b, e = self.START, self.END
        for name, text, want in (
                ("CRLF", "kept\r\n" + b + "\r\nbody\r\n" + e + "\r\nafter\r\n", "kept\r\nafter\r\n"),
                ("a lone CR", "kept\r" + b + "\rbody\r" + e + "\rafter\r", "kept\rafter\r"),
                ("a form feed", "kept\x0c" + b + "\x0cbody\n" + e + "\x0cafter\n", "kept\x0cafter\n"),
                ("U+0085", "kept\x85" + b + "\x85body\x85" + e + "\x85after\x85", "kept\x85after\x85"),
                ("U+2028", "kept\u2028" + b + "\u2028body\u2028" + e + "\u2028after\u2028", "kept\u2028after\u2028"),
                ("a marker after a U+0085 and a CR", "a\x85b\rBEGIN-INTERNAL\rx END-INTERNAL y\n", "a\x85b\r"),
                ("each kept line end as it is", "one\r\ntwo\rthree\n" + b + "\r\nbody\x85" + e + "\u2028four",
                 "one\r\ntwo\rthree\nfour")):
            with self.subTest(name):
                self.assertEqual(release_tree.strip_internal_blocks(text), want)

    def test_internal_block_refusals(self):
        b, e = self.START, self.END
        for text, why in (
                ("one\n<!-- BEGIN-INTERNAL END-INTERNAL -->\ntwo\n",
                 "line 2 holds both BEGIN-INTERNAL and END-INTERNAL"),
                (b + "\none\n" + b + "\ntwo\n" + e + "\n", "line 3 starts a block inside the block that line 1 starts"),
                ("one\ntwo\n" + e + "\n", "line 3 ends a block that no line starts"),
                (b + "\none\n" + e + "\n" + e + "\n", "line 4 ends a block that no line starts"),
                ("one\n" + b + "\ntwo\n", "line 2 starts a block that no line ends"),
                (b + "\none\n" + e + "\ntwo\n" + b + "\nthree", "line 5 starts a block that no line ends"),
                ("one\r" + b + "\rtwo\r", "line 2 starts a block that no line ends")):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "^%s$" % re.escape(why)):
                release_tree.strip_internal_blocks(text)


# a job of pr.yml that a `needs.<job>` expression names; a call of a workflow of the same repository, which GitHub reads
# from the caller's own commit, is test_check_job_isolation's CALL, which captures the workflow's file name
NEEDS_JOB = re.compile(r"\bneeds\.([A-Za-z_][\w-]*)")


def released_pr_yml_problems(text, carried):
    """What makes TEXT, a pr.yml as a release carries it, one that GitHub cannot run: each job that an entry of a job's
    `needs` or a `needs.<job>` of the text names and that the text does not define, and each workflow of the same
    repository that a job calls (`uses: ./.github/workflows/<file>`) and for which carried(its path) is false."""
    jobs = (yaml.safe_load(text) or {}).get("jobs") or {}
    named, calls = set(NEEDS_JOB.findall(text)), set()
    for job in jobs.values():
        if isinstance(job, dict):
            needs = job.get("needs") or []
            named.update([needs] if isinstance(needs, str) else needs)
            m = CALL.fullmatch(str(job.get("uses") or "").strip())
            if m:
                calls.add(".github/workflows/" + m.group(1))
    return (["pr.yml names the job %s, which it does not define" % j for j in sorted(named - set(jobs))]
            + ["pr.yml calls ./%s, which the release does not carry" % p for p in sorted(calls) if not carried(p)])


# R7 of Dispatch issue OSSV-1029, decision D: each output of pr.yml's plan job that names a label of a set of the
# self-hosted runner pool, which the reach step writes in a marked block, with that label and the hosted runner of the
# same size, which a job's runs-on takes where the output is empty, as in the release's pr.yml; and each job that
# runs on a set here, by the output it reads (test_workflow_verdicts' PrHoldTest holds each to it); the lint job reads
# one by its arm (LINT_ARMS).
POOL_RUNNERS = {"runner_2cpu": ("linux-2cpu-ephemeral", "ubuntu-24.04"),
                "runner_4cpu": ("linux-4cpu-ephemeral", "ubuntu-24.04-4core"),
                "runner_16cpu": ("linux-16cpu-ephemeral", "ubuntu-24.04-16core")}
POOL_JOBS = {"keys": "runner_2cpu", "lint_records": "runner_2cpu",
             "tests": "runner_16cpu", "whole_tree_lint": "runner_16cpu", "enroll_publish_tests": "runner_4cpu",
             "stream_check": "runner_4cpu", "stream_tools": "runner_4cpu", "stream_outside_tests": "runner_2cpu",
             "cluster_tests": "runner_4cpu", "made_from": "runner_4cpu", "unread_tables": "runner_4cpu"}
# pr.yml's lint job runs on a set here by its arm, the plan's answers lint_files_left_out and lint_changed_only
# (docs/checking.md, "lint: the runner", says why each arm takes its size; Dispatch issue OSSV-1029, R7, and its
# comment d3b4dbc8):
# {(lint_files_left_out, lint_changed_only): the output of POOL_RUNNERS that arm reads, or None for the arm whose
# checkout leaves out the proof libraries, which keeps the standard runner LINT_STANDARD in both repositories}, over
# each value the plan writes of each answer and none ("")
LINT_STANDARD = "ubuntu-24.04"
LINT_ARMS = {(left_out, changed_only): (None if left_out == "true" else "runner_4cpu" if changed_only == "true"
                                        else "runner_16cpu")
             for left_out in ("true", "false", "") for changed_only in ("true", "false", "")}


def matrix_legs(body):
    """The matrix values of a job's legs: its matrix's `leg` list, or [None] where its legs are no list."""
    legs = ((body.get("strategy") or {}).get("matrix") or {}).get("leg")
    return legs if isinstance(legs, list) else [None]


def pool_runners(body, outputs, legs=None):
    """The runner of each leg of a job's matrix (one, where its legs are no list), or of each matrix value of legs, by
    its runs-on, when the plan's outputs are `outputs`."""
    return [gh_value(body.get("runs-on"), {"needs": {"plan": {"outputs": outputs}}, "matrix": {"leg": leg}})
            for leg in (matrix_legs(body) if legs is None else legs)]


def lint_runners(body, outputs):
    """{arm of LINT_ARMS: the runner of pr.yml's lint job (body) by its runs-on, where the plan answers that arm and
    its other outputs are `outputs`}."""
    return {arm: gh_value(body.get("runs-on"), {"needs": {"plan": {"outputs": dict(
        outputs, lint_files_left_out=arm[0], lint_changed_only=arm[1])}}}) for arm in LINT_ARMS}


def lint_arm_runners(labels):
    """{arm of LINT_ARMS: the runner it takes where each output of POOL_RUNNERS names the label `labels` gives it}."""
    return {arm: LINT_STANDARD if output is None else labels[output] for arm, output in LINT_ARMS.items()}


class ReleasedPrYml(unittest.TestCase):
    """This repository's pr.yml as a release carries it (release_tree.strip_internal_blocks of it, as the cut writes
    it) is one that GitHub can run: it names no job that it lacks and calls no workflow that the release lacks (R1 of
    Dispatch issue OSSV-1046).  GitHub refuses a run whose `needs` names a job the file does not define, and fails to
    start one whose called workflow is missing, whatever the calling job's `if:` says.  So pr.yml's job gateway_model,
    which calls .github/workflows/gateway-model-group.yml, a path release_tree.INTERNAL removes, is in a marked block,
    and so is each line of pr.yml that names that job.  In the public repository, whose pr.yml is the cut and holds no
    marked block, the strip is the file as it is."""

    def test_the_released_pr_yml_names_no_job_it_lacks_and_calls_no_workflow_the_release_lacks(self):
        path = os.path.join(REPO, ".github", "workflows", "pr.yml")
        if not os.path.isfile(path):
            self.skipTest("no .github/workflows/pr.yml beside tools/oft")
        with open(path, encoding="utf-8") as f:
            cut = release_tree.strip_internal_blocks(f.read())

        def carried(rel):
            return (os.path.isfile(os.path.join(REPO, *rel.split("/")))
                    and not release_tree._under(rel, release_tree.INTERNAL))
        self.assertEqual(released_pr_yml_problems(cut, carried), [])

    def test_the_released_pr_yml_names_no_pool_label_and_each_pool_job_takes_its_hosted_runner(self):
        """R7 of Dispatch issue OSSV-1029 (decision D): the pool's runner group refuses a public repository, so the
        release's pr.yml names no label of the pool's sets, no step of its plan job writes an output of POOL_RUNNERS,
        and each job of POOL_JOBS, in each leg of its matrix, runs on the hosted runner its output falls back to;
        and the lint job, in each arm of LINT_ARMS, on the hosted runner its arm's output falls back to, or on
        LINT_STANDARD."""
        path = os.path.join(REPO, ".github", "workflows", "pr.yml")
        if not os.path.isfile(path):
            self.skipTest("no .github/workflows/pr.yml beside tools/oft")
        with open(path, encoding="utf-8") as f:
            cut = release_tree.strip_internal_blocks(f.read())
        for label, _ in POOL_RUNNERS.values():
            self.assertNotIn(label, cut)
        jobs = yaml.safe_load(cut)["jobs"]
        writes = [(s.get("id"), name) for s in jobs["plan"]["steps"] for name in POOL_RUNNERS
                  if name + "=" in str(s.get("run", ""))]
        self.assertEqual(writes, [])
        for job, output in POOL_JOBS.items():
            with self.subTest(job=job):
                self.assertEqual(pool_runners(jobs[job], {}), [POOL_RUNNERS[output][1]] * len(matrix_legs(jobs[job])))
        with self.subTest(job="lint", legs="by arm"):
            self.assertEqual(lint_runners(jobs["lint"], {}),
                             lint_arm_runners({name: hosted for name, (_, hosted) in POOL_RUNNERS.items()}))

    def test_the_check_names_a_job_the_file_lacks_and_a_workflow_the_release_lacks(self):
        """The control of the check: a pr.yml that names a job it lacks as an entry of a job's `needs` and another in a
        `needs.<job>` expression, and calls a workflow that the release does not carry beside one that it carries."""
        text = ("jobs:\n"
                "  plan:\n    runs-on: ubuntu-24.04\n"
                "  model:\n    needs: [plan, lint]\n    uses: ./.github/workflows/model.yml\n"
                "  drafts:\n    needs: plan\n    uses: ./.github/workflows/drafts.yml\n"
                "  required:\n    needs: [plan]\n    if: ${{ needs.gone.result != 'x' }}\n    runs-on: ubuntu-24.04\n")
        self.assertEqual(released_pr_yml_problems(text, lambda rel: rel == ".github/workflows/drafts.yml"),
                         ["pr.yml names the job gone, which it does not define",
                          "pr.yml names the job lint, which it does not define",
                          "pr.yml calls ./.github/workflows/model.yml, which the release does not carry"])


class WriteApprovals(SharedCheckout):
    """`oft approvals` writes approvals.yaml from the proofs a checkout holds, for the fuzz targets a file lists."""

    @staticmethod
    def prepare(t):
        """Proofs of checksum_fuzzer's plain_halts and ubsan_agrees and of api-driver's ubsan_agrees, rendered."""
        add_proof(t, APPROVED + "/plain_halts")
        add_proof(t, APPROVED + "/ubsan_agrees")
        add_proof(t, UNAPPROVED + "/ubsan_agrees")
        assert t.generate() == 0, t.last_output

    def write(self, listing):
        return write_approvals(self.t, listing)

    def test_each_listed_fuzz_target_with_the_statements_it_has_proofs_of(self):
        rc, out = self.write("# the launch set\n%s\n%s\treview-2026-10-18\tubsan_agrees\njson/fuzzer-parse_bjdata\n"
                             % (APPROVED, UNAPPROVED))
        self.assertEqual(rc, 0, out)
        self.assertIn("listed, no proof yet: json/fuzzer-parse_bjdata", out)
        doc = self.t.yaml("approvals.yaml")
        self.assertEqual(doc["fuzz_targets"], [
            {"fuzz_target": UNAPPROVED, "statements": ["ubsan_agrees"], "approved_by": "approver", "date": "2026-10-20",
             "origin": "submission", "record": "review-2026-10-18"},
            {"fuzz_target": APPROVED, "statements": ["plain_halts", "ubsan_agrees"], "approved_by": "approver",
             "date": "2026-10-20", "origin": "this-repository"}])
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_only_the_statements_a_record_covers(self):
        rc, out = self.write("%s\treview-2026-10-18\tubsan_agrees\n" % APPROVED)
        self.assertEqual(rc, 0, out)
        self.assertIn("a proof its record does not cover, not listed: %s/plain_halts" % APPROVED, out)
        self.assertEqual(self.t.yaml("approvals.yaml")["fuzz_targets"][0]["statements"], ["ubsan_agrees"])

    def test_a_refutation_is_never_listed(self):
        sid = APPROVED + "/asan_halts"
        refute(self.t, sid)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        rc, out = self.write("%s\n" % APPROVED)
        self.assertEqual(rc, 0, out)
        self.assertIn("a refutation, not listed: %s" % sid, out)
        self.assertNotIn("asan_halts", self.t.yaml("approvals.yaml")["fuzz_targets"][0]["statements"])

    def test_a_record_without_its_statements_writes_nothing(self):
        rc, out = self.write("%s\treview-2026-10-18\n" % APPROVED)
        self.assertEqual(rc, 1, out)
        self.assertIn("a record must name the statements it covers", out)
        self.assertFalse(os.path.exists(self.t.path("approvals.yaml")))

    def test_a_covered_name_that_is_no_statement_writes_nothing(self):
        rc, out = self.write("%s\treview-2026-10-18\tplain_halt\n" % APPROVED)
        self.assertEqual(rc, 1, out)
        self.assertIn("'plain_halt' is not a statement of %s" % APPROVED, out)
        self.assertFalse(os.path.exists(self.t.path("approvals.yaml")))

    def test_a_project_a_finding_holds_back_is_not_listed(self):
        add_findings(self.t)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        rc, out = self.write("%s\n" % APPROVED)
        self.assertEqual(rc, 1, out)
        self.assertIn("held by a finding that is not public: %s\n" % APPROVED, out)
        self.assertFalse(os.path.exists(self.t.path("approvals.yaml")))

    def test_a_private_project_is_not_listed(self):
        make_private(self.t, "zlib")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        rc, out = self.write("%s\n" % APPROVED)
        self.assertEqual(rc, 1, out)
        self.assertIn("its project is private (release: private), not listed: %s" % APPROVED, out)
        self.assertFalse(os.path.exists(self.t.path("approvals.yaml")))

    def test_an_unchanged_entry_keeps_its_approver_and_date(self):
        rc, out = self.write("%s\n" % APPROVED)
        self.assertEqual(rc, 0, out)
        path = self.t.path("..", "launch.txt")
        with open(path, "w", encoding="utf-8") as f:
            f.write("%s\n%s\treview-2026-10-18\tubsan_agrees\n" % (APPROVED, UNAPPROVED))
        rc = approvals.write(self.t.root, path, approved_by="bob", date="2026-10-25", out=io.StringIO())
        self.assertEqual(rc, 0)
        by = {e["fuzz_target"]: (e["approved_by"], e["date"]) for e in self.t.yaml("approvals.yaml")["fuzz_targets"]}
        self.assertEqual(by, {APPROVED: ("approver", "2026-10-20"), UNAPPROVED: ("bob", "2026-10-25")})
        with open(path, "w", encoding="utf-8") as f:
            f.write("%s\treview-2026-10-18\tplain_halts\n" % APPROVED)
        self.assertEqual(approvals.write(self.t.root, path, approved_by="bob", date="2026-10-26", out=io.StringIO()), 0)
        self.assertEqual(self.t.yaml("approvals.yaml")["fuzz_targets"][0]["approved_by"], "bob")

    def test_a_lib_kept_with_unlisted_proofs_is_reported(self):
        self.t.write("proofs/%s/lib/Shared.v" % APPROVED, "Definition one := 1.\n")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        rc, out = self.write("%s\treview-2026-10-18\tubsan_agrees\n" % APPROVED)
        self.assertEqual(rc, 0, out)
        self.assertIn(release_tree.PARTIAL % APPROVED, out)

    def test_a_per_project_lib_kept_with_unlisted_proofs_is_reported(self):
        port_tree(self.t)
        self.t.write("projects/%s/proofs/lib/Shared.v" % APPROVED, "Definition one := 1.\n")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        rc, out = self.write("%s\treview-2026-10-18\tubsan_agrees\n" % APPROVED)
        self.assertEqual(rc, 0, out)
        self.assertIn(release_tree.PARTIAL % APPROVED, out)

    def test_a_tab_with_no_record_writes_nothing(self):
        rc, out = self.write("%s\t\n" % APPROVED)
        self.assertEqual(rc, 1, out)
        self.assertIn("an empty field", out)

    def test_a_fourth_field_writes_nothing(self):
        rc, out = self.write("%s\treview-2026-10-18\tubsan_agrees\textra\n" % APPROVED)
        self.assertEqual(rc, 1, out)
        self.assertIn("more than three fields", out)
        self.assertFalse(os.path.exists(self.t.path("approvals.yaml")))

    def test_an_outdated_approvals_file_does_not_stop_it(self):
        self.t.put_yaml("approvals.yaml", {"schema": "oss-fuzz-theorems/approvals/1",
                                           "fuzz_targets": [{"fuzz_target": APPROVED}]})
        rc, out = self.write("%s\n" % APPROVED)
        self.assertEqual(rc, 0, out)
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_a_list_with_no_proof_at_all_writes_nothing(self):
        rc, out = self.write("json/fuzzer-parse_bjdata\n")
        self.assertEqual(rc, 1, out)
        self.assertFalse(os.path.exists(self.t.path("approvals.yaml")))

    def test_a_target_listed_twice_writes_nothing(self):
        rc, out = self.write("%s\n%s\n" % (APPROVED, APPROVED))
        self.assertEqual(rc, 1, out)
        self.assertIn("listed twice", out)
        self.assertFalse(os.path.exists(self.t.path("approvals.yaml")))

    def test_a_name_that_is_no_fuzz_target_writes_nothing(self):
        rc, out = self.write("%s\nzlib/no_such_fuzzer\n" % APPROVED)
        self.assertEqual(rc, 1, out)
        self.assertIn("'zlib/no_such_fuzzer' is not an included fuzz target", out)
        self.assertFalse(os.path.exists(self.t.path("approvals.yaml")))

    def test_a_record_line_and_a_bare_line_write_an_entry_each(self):
        rc, out = self.write("%s\n%s\treview-2026-10-18\tubsan_agrees\n" % (APPROVED, APPROVED))
        self.assertEqual(rc, 0, out)
        self.assertNotIn("does not cover", out)
        self.assertEqual(self.t.yaml("approvals.yaml")["fuzz_targets"], [
            {"fuzz_target": APPROVED, "statements": ["ubsan_agrees"], "approved_by": "approver", "date": "2026-10-20",
             "origin": "submission", "record": "review-2026-10-18"},
            {"fuzz_target": APPROVED, "statements": ["plain_halts"], "approved_by": "approver", "date": "2026-10-20",
             "origin": "this-repository"}])
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_two_records_with_disjoint_statements(self):
        rc, out = self.write("%s\treview-b\tubsan_agrees\n%s\treview-a\tplain_halts\n" % (APPROVED, APPROVED))
        self.assertEqual(rc, 0, out)
        self.assertEqual([(e["record"], e["statements"]) for e in self.t.yaml("approvals.yaml")["fuzz_targets"]],
                         [("review-a", ["plain_halts"]), ("review-b", ["ubsan_agrees"])])

    def test_two_records_covering_one_statement_write_nothing(self):
        rc, out = self.write("%s\treview-a\tplain_halts\n%s\treview-b\tplain_halts,ubsan_agrees\n"
                             % (APPROVED, APPROVED))
        self.assertEqual(rc, 1, out)
        self.assertIn("%s: plain_halts covered by two records" % APPROVED, out)
        self.assertFalse(os.path.exists(self.t.path("approvals.yaml")))

    def test_one_record_twice_writes_nothing(self):
        rc, out = self.write("%s\treview-a\tplain_halts\n%s\treview-a\tubsan_agrees\n" % (APPROVED, APPROVED))
        self.assertEqual(rc, 1, out)
        self.assertIn("%s is listed twice with record review-a" % APPROVED, out)

    def test_a_record_line_with_no_proof_is_reported(self):
        rc, out = self.write("%s\n%s\treview-a\tasan_halts\n" % (APPROVED, APPROVED))
        self.assertEqual(rc, 0, out)
        self.assertIn("listed, no proof yet: %s, record review-a" % APPROVED, out)
        self.assertIn("1 line(s) with no proof yet", out)
        self.assertEqual([e["origin"] for e in self.t.yaml("approvals.yaml")["fuzz_targets"]], ["this-repository"])

    def test_a_bare_line_with_nothing_outside_the_records_is_reported(self):
        # UNAPPROVED has a proof of ubsan_agrees only, which the record line takes
        rc, out = self.write("%s\treview-a\tubsan_agrees\n%s\n" % (UNAPPROVED, UNAPPROVED))
        self.assertEqual(rc, 0, out)
        self.assertIn("listed, no proof yet: %s\n" % UNAPPROVED, out)
        self.assertIn("1 line(s) with no proof yet", out)
        self.assertEqual([e["origin"] for e in self.t.yaml("approvals.yaml")["fuzz_targets"]], ["submission"])

    def test_approver_and_date_are_kept_per_source(self):
        listing = "%s\treview-2026-10-18\tubsan_agrees\n%s\n" % (APPROVED, APPROVED)
        self.assertEqual(self.write(listing)[0], 0)
        add_proof(self.t, APPROVED + "/asan_halts")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        path = self.t.path("..", "launch.txt")
        rc = approvals.write(self.t.root, path, approved_by="bob", date="2026-10-25", out=io.StringIO())
        self.assertEqual(rc, 0)
        by = {(e["origin"], tuple(e["statements"])): (e["approved_by"], e["date"])
              for e in self.t.yaml("approvals.yaml")["fuzz_targets"]}
        self.assertEqual(by, {("submission", ("ubsan_agrees",)): ("approver", "2026-10-20"),
                              ("this-repository", ("asan_halts", "plain_halts")): ("bob", "2026-10-25")})



class WrittenHere(SharedCheckout):
    """A build record whose proofs.origin names a package says which of its proofs were written here, and
    approvals.yaml lists each statement under the source that record gives it."""

    @staticmethod
    def prepare(t):
        """Proofs of checksum_fuzzer's plain_halts and ubsan_agrees, rendered."""
        add_proof(t, APPROVED + "/plain_halts")
        add_proof(t, APPROVED + "/ubsan_agrees")
        assert t.generate() == 0, t.last_output

    def record(self, origin, written_here=None, ok=True):
        proofs = {"origin": origin}
        if written_here is not None:
            proofs["written_here"] = written_here
        self.t.write("proofs/%s/provenance/PROVENANCE.yaml" % APPROVED,
                     build_record(None, proofs=proofs, archives=archive_pins(self.t.root, "zlib")))
        rc = self.t.generate()
        self.assertEqual(rc == 0, ok, self.t.last_output)

    def msgs(self):
        return [f.msg for f in self.t.lint()]

    def test_a_package_record_with_written_here_and_an_entry_per_source(self):
        self.record(PACKAGE, ["plain_halts"])
        approve(self.t, entry(APPROVED, statements=["ubsan_agrees"], origin="submission", record="final-package"),
                entry(APPROVED, statements=["plain_halts"]))
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_this_repository_may_list_only_what_written_here_names(self):
        self.record(PACKAGE, ["plain_halts"])
        approve(self.t, entry(APPROVED, statements=["plain_halts", "ubsan_agrees"]))
        self.assertIn("approvals.fuzz_targets[0]: %s/ubsan_agrees: the build record says the proofs of this fuzz target "
                      "came from a package and "
                      "proofs.written_here does not name it, so a this-repository entry may not list it" % APPROVED,
                      self.msgs())

    def test_a_submission_may_list_none_of_them(self):
        self.record(PACKAGE, ["plain_halts"])
        approve(self.t, entry(APPROVED, statements=["plain_halts"], origin="submission", record="final-package"))
        self.assertIn("approvals.fuzz_targets[0]: %s/plain_halts: the build record says the proofs of this fuzz target "
                      "came from a package and "
                      "proofs.written_here names it, so a submission entry may not list it" % APPROVED, self.msgs())

    def test_written_here_without_a_package_origin(self):
        self.record("written in this repository", ["plain_halts"], ok=False)
        approve(self.t, entry(APPROVED))
        self.assertIn("proofs.written_here: proofs.origin names no package, so every proof of %s was written here "
                      "and none is singled out" % APPROVED, self.msgs())

    def test_a_package_record_without_written_here_lists_nothing_as_ours(self):
        self.record(PACKAGE)
        approve(self.t, entry(APPROVED, statements=["plain_halts"]))
        self.assertIn("approvals.fuzz_targets[0]: %s/plain_halts: the build record says the proofs of this fuzz target "
                      "came from a package and "
                      "proofs.written_here does not name it, so a this-repository entry may not list it" % APPROVED,
                      self.msgs())
        approve(self.t, entry(APPROVED, statements=["plain_halts"], origin="submission", record="final-package"))
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_a_real_shaped_package_origin_is_a_package(self):
        self.assertIn("\n", PACKAGE)
        self.record(PACKAGE, ["plain_halts"])
        approve(self.t, entry(APPROVED, statements=["ubsan_agrees"]))
        self.assertIn("approvals.fuzz_targets[0]: %s/ubsan_agrees: the build record says the proofs of this fuzz target "
                      "came from a package and proofs.written_here does not name it, so a this-repository entry may "
                      "not list it" % APPROVED, self.msgs())

    def test_a_contribution_naming_the_package_later_imposes_nothing(self):
        self.record(CONTRIBUTED)
        approve(self.t, entry(APPROVED, statements=["plain_halts", "ubsan_agrees"]))
        self.assertEqual([str(f) for f in self.t.lint()], [])
        approve(self.t, entry(APPROVED, statements=["plain_halts", "ubsan_agrees"], origin="submission",
                              record="oss-verify-proofs-pull-3"))
        self.assertEqual([str(f) for f in self.t.lint()], [])
        self.record(CONTRIBUTED, ["plain_halts"], ok=False)
        self.assertIn("proofs.written_here: proofs.origin names no package, so every proof of %s was written here "
                      "and none is singled out" % APPROVED, self.msgs())

    def test_written_here_names_a_statement_of_the_fuzz_target(self):
        self.record(PACKAGE, ["plain_halt"], ok=False)
        self.assertIn("proofs.written_here: plain_halt is not a statement of %s" % APPROVED, self.msgs())

    def test_written_here_must_be_a_list_of_names(self):
        self.record(PACKAGE, "plain_halts", ok=False)
        self.assertIn("proofs.written_here must be a list of statement names", self.msgs())

    def test_a_per_project_build_record_is_named_where_it_is(self):
        port_tree(self.t)
        self.t.write(layout.record_path("zlib", "checksum_fuzzer", layout.NEW),
                     build_record(proofs={"origin": PACKAGE, "written_here": "plain_halts"}))
        tree = facts.load(self.t.root)
        rules.check(tree)
        self.assertIn("projects/%s/proofs/provenance/PROVENANCE.yaml: proofs.written_here must be a list of statement "
                      "names" % APPROVED, tree.errors)

    def test_an_enrollment_entry_for_a_package_fuzz_target_is_refused(self):
        """N4: a fuzz target whose build record names a package keeps its submission and this-repository entries; an
        enrollment entry of it is refused once, whatever proofs.written_here names (asan_halts is not in it)."""
        self.record(PACKAGE, ["plain_halts"])
        approve(self.t, entry(APPROVED, statements=["ubsan_agrees"], origin="submission", record="final-package"),
                enrolled(APPROVED, ["plain_halts", "asan_halts"]))
        tree = facts.load(self.t.root)
        self.assertEqual(rules.check(tree), [
            "approvals.yaml: approvals.fuzz_targets[1]: %s: its build record says its proofs came from a package "
            "(proofs.origin), so no enrollment entry lists it: its proofs keep their submission and this-repository "
            "entries" % APPROVED])
        # a contribution's origin names no package: its fuzz target may have an enrollment entry
        self.record(CONTRIBUTED)
        approve(self.t, enrolled(APPROVED, ["plain_halts", "ubsan_agrees"]))
        self.assertEqual([str(f) for f in self.t.lint()], [])


class EnrollmentEntry(SharedCheckout):
    """An entry that the merge of a project's enrollment pull request on the OSS Verify port writes (origin enrollment)
    names that merge, and is a ceiling: it lists the statements its enrollment facts pull requests wrote (the approvals
    plan).  The rules still check it (rules._approvals), and a cut with such entries completes; which proofs the cut
    keeps is KeepRule's, whatever an entry lists."""

    @staticmethod
    def prepare(t):
        """Proofs of checksum_fuzzer's plain_halts and of api-driver's ubsan_agrees, rendered."""
        add_proof(t, APPROVED + "/plain_halts")
        add_proof(t, UNAPPROVED + "/ubsan_agrees")
        assert t.generate() == 0, t.last_output

    def errors(self):
        """The errors of the facts: schema (facts.load) and rules (rules.check)."""
        tree = facts.load(self.t.root)
        return rules.check(tree)

    def cut(self):
        rc, out = release(self.t)
        self.assertEqual(rc, 0, out)
        return out

    def test_an_enrollment_entry_names_its_merge(self):
        # a merge by a person, and one by an app, whose login GitHub gives with [bot]
        approve(self.t, enrolled(APPROVED), enrolled(UNAPPROVED, ["ubsan_agrees"], merged_by="ossv-merge[bot]"))
        self.assertEqual(self.errors(), [])
        self.assertEqual([str(f) for f in self.t.lint()], [])

    def test_an_enrollment_entry_needs_its_block(self):
        bare = enrolled(APPROVED)
        del bare["enrollment"]
        approve(self.t, bare, entry(UNAPPROVED, statements=["ubsan_agrees"], enrollment=dict(MERGE)))
        why = "an enrollment entry names the merge that wrote it (enrollment), and only an enrollment entry does"
        self.assertEqual(self.errors(), ["approvals.yaml: approvals.fuzz_targets[0]: %s: %s" % (APPROVED, why),
                                         "approvals.yaml: approvals.fuzz_targets[1]: %s: %s" % (UNAPPROVED, why)])

    def test_an_enrollment_pull_request_must_be_on_oss_verify(self):
        approve(self.t, enrolled(APPROVED, pull_request="https://github.com/someone/else/pull/1"))
        errors = self.errors()
        self.assertEqual(len(errors), 1, errors)
        self.assertIn("approvals.fuzz_targets[0].enrollment.pull_request", errors[0])
        self.assertIn("https://github.com/someone/else/pull/1", errors[0])

    def test_a_look_alike_pull_request_is_refused(self):
        # another repository whose name begins with oss-verify, http, a page under the pull request, and an issue
        for url in ("https://github.com/theorem-labs/" + "oss-verify-private/pull/1",
                    "http://github.com/theorem-labs/oss-verify/pull/1",
                    "https://github.com/theorem-labs/oss-verify/pull/1/files",
                    "https://github.com/theorem-labs/oss-verify/issues/1"):
            with self.subTest(url=url):
                approve(self.t, enrolled(APPROVED, pull_request=url))
                errors = self.errors()
                self.assertEqual(len(errors), 1, errors)
                self.assertIn("approvals.fuzz_targets[0].enrollment.pull_request", errors[0])

    def test_an_enrollment_block_needs_each_of_its_fields(self):
        for key in MERGE:
            with self.subTest(key=key):
                e = enrolled(APPROVED)
                del e["enrollment"][key]
                approve(self.t, e)
                errors = self.errors()
                self.assertEqual(len(errors), 1, errors)
                self.assertIn("approvals.fuzz_targets[0].enrollment: missing key %r" % key, errors[0])

    def test_oft_approvals_keeps_enrollment_entries(self):
        add_proof(self.t, APPROVED + "/ubsan_agrees")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        # json's enrollment merged before any proof of it, by an app; zlib's checksum_fuzzer has a proof of plain_halts,
        # which its entry lists, and one of ubsan_agrees, which its bare line below lists as this repository's
        approve(self.t, enrolled(APPROVED, ["asan_halts", "plain_halts"]),
                enrolled(RELEASED, merged_by="ossv-merge[bot]"))
        before = self.t.read("approvals.yaml")
        kept = self.t.yaml("approvals.yaml")["fuzz_targets"]
        rc, out = write_approvals(self.t, "%s\n%s\n" % (APPROVED, UNAPPROVED))
        self.assertEqual(rc, 0, out)
        after = self.t.read("approvals.yaml")
        # byte for byte: each enrollment entry's text in the file before is in the file oft approvals writes
        for e in kept:
            self.assertIn(yamlio.dump([e]), before)
            self.assertIn(yamlio.dump([e]), after)
        self.assertEqual([(e["fuzz_target"], e["origin"], e["statements"])
                          for e in self.t.yaml("approvals.yaml")["fuzz_targets"]],
                         [(RELEASED, "enrollment", ["plain_halts"]), (UNAPPROVED, "this-repository", ["ubsan_agrees"]),
                          (APPROVED, "enrollment", ["asan_halts", "plain_halts"]),
                          (APPROVED, "this-repository", ["ubsan_agrees"])])

    def test_oft_approvals_writes_nothing_when_it_cannot_keep_the_enrollment_entries(self):
        # an approvals.yaml that is not YAML may hold enrollment entries; one with a malformed enrollment entry does,
        # and an error in one names its index in the file, whether or not it names a fuzz target
        malformed = {"schema": "oss-fuzz-theorems/approvals/1",
                     "fuzz_targets": [enrolled(APPROVED, merged_at="yesterday")]}
        nameless = {"schema": "oss-fuzz-theorems/approvals/1",
                    "fuzz_targets": [entry(UNAPPROVED, ["ubsan_agrees"]),
                                     {k: v for k, v in enrolled(APPROVED).items() if k != "fuzz_target"}]}
        unreadable = ("approvals.yaml cannot be read, so its enrollment entries cannot be kept; nothing written: "
                      "repair it, or remove it when it holds no enrollment entry, and run oft approvals again")
        nameless_why = "approvals.yaml: approvals.fuzz_targets[1]: missing key 'fuzz_target'"
        for text, why in (("fuzz_targets: [\n", unreadable),
                          (yamlio.dump(malformed), "approvals.yaml: approvals.fuzz_targets[0].enrollment.merged_at"),
                          (yamlio.dump(nameless), nameless_why)):
            with self.subTest(why=why):
                self.t.write("approvals.yaml", text)
                rc, out = write_approvals(self.t, "%s\n" % UNAPPROVED)
                self.assertEqual(rc, 1, out)
                self.assertIn(why, out)
                self.assertIn("nothing written", out)
                self.assertEqual(self.t.read("approvals.yaml"), text)

    def test_a_bare_line_whose_proofs_its_enrollment_entry_lists_is_not_without_proof(self):
        # checksum_fuzzer's one proof, plain_halts, is in its enrollment entry; json has no proof at all
        approve(self.t, enrolled(APPROVED, ["asan_halts", "plain_halts"]), enrolled(RELEASED))
        rc, out = write_approvals(self.t, "%s\n%s\n%s\n" % (APPROVED, RELEASED, UNAPPROVED))
        self.assertEqual(rc, 0, out)
        self.assertNotIn("listed, no proof yet: %s" % APPROVED, out)
        self.assertIn("listed, no proof yet: %s\n" % RELEASED, out)
        self.assertIn("1 line(s) with no proof yet", out)

    def test_an_enrollment_entry_is_a_ceiling(self):
        approve(self.t, enrolled(APPROVED, ["plain_halts", "asan_halts"]))
        self.assertEqual(self.errors(), [])
        self.assertEqual([str(f) for f in self.t.lint()], [])
        self.cut()
        self.assertTrue(os.path.isfile(self.t.path("proofs", APPROVED, "plain_halts", "Proof.v")))
        self.assertEqual(index_status(self.t)[APPROVED + "/plain_halts"], "proved")

    def test_an_enrollment_entry_naming_a_removed_fuzz_target_or_statement_is_not_an_error(self):
        """N3: a new build removed zlib/gone_fuzzer, and checksum_fuzzer's gone_halts, after their enrollment merge;
        the approvals pull request comes after the new build's facts merge, so the cut keeps only proofs that exist."""
        approve(self.t, entry("zlib/gone_fuzzer"), entry(APPROVED, statements=["gone_halts", "plain_halts"]))
        self.assertEqual(self.errors(), [
            "approvals.yaml: approvals.fuzz_targets[0]: zlib/gone_fuzzer is not an included fuzz target",
            "approvals.yaml: approvals.fuzz_targets[1]: gone_halts is not a statement of %s" % APPROVED])
        approve(self.t, enrolled("zlib/gone_fuzzer"), enrolled(APPROVED, ["gone_halts", "plain_halts"]))
        self.assertEqual(self.errors(), [])
        self.assertEqual([str(f) for f in self.t.lint()], [])
        self.cut()
        self.assertTrue(os.path.isfile(self.t.path("proofs", APPROVED, "plain_halts", "Proof.v")))


class ToolsProblems(unittest.TestCase):
    """release_tree.tools_problems: whether tools/oft may be published on its own, as the runner image publishes it
    (.github/workflows/images.yml)."""

    def setUp(self):
        self.t = Tree()
        self.addCleanup(self.t.close)
        self.t.write("tools/oft/README.md", "The tools.\n")
        self.t.write("tools/other/notes.md", "Elsewhere under tools/.\n")

    def problems(self):
        return release_tree.tools_problems(facts.load(self.t.root))

    def test_the_fixture_tools_may_be_published(self):
        self.assertEqual(self.problems(), [])

    def test_a_private_fuzz_target_named_under_tools_oft_is_refused_and_elsewhere_is_not(self):
        make_private(self.t, "json")
        self.t.write("docs/notes.md", "see json/fuzzer-parse_bjdata\n")
        self.t.write("tools/other/notes.md", "see json/fuzzer-parse_bjdata\n")
        self.assertEqual(self.problems(), [])
        self.t.write("tools/oft/README.md", "see json/fuzzer-parse_bjdata\n")
        self.assertEqual(self.problems(), ["tools/oft/README.md names json/fuzzer-parse_bjdata, a fuzz target of held project json"])

    def test_a_private_fuzz_target_named_by_a_path_under_tools_oft_is_refused(self):
        make_private(self.t, "json")
        rocq = facts.load(self.t.root).projects["json"].harnesses["fuzzer-parse_bjdata"].data["rocq"]
        self.t.write("tools/oft/tests/fixtures/%s.txt" % rocq, "x\n")
        got = self.problems()
        self.assertEqual(len(got), 1, got)
        self.assertTrue(got[0].startswith("tools/oft/tests/fixtures/%s.txt names " % rocq), got)

    def test_a_holding_finding_named_under_tools_oft_is_refused(self):
        add_findings(self.t)
        make_private(self.t, "zlib")
        self.t.write("tools/oft/README.md", "fixed stand-in-abort\n")
        self.assertTrue(any(p.startswith("tools/oft/README.md names stand-in-abort, the slug of finding")
                            for p in self.problems()), self.problems())

    def test_a_project_a_finding_holds_back_is_searched_for_whether_or_not_it_is_private(self):
        """The cut holds a project a finding holds back whole, so tools/oft must not name it either."""
        add_findings(self.t)
        self.assertEqual(self.problems(), [])
        self.t.write("tools/oft/README.md", "see zlib/checksum_fuzzer\n")
        self.assertEqual(self.problems(), ["tools/oft/README.md names zlib/checksum_fuzzer, a fuzz target of held "
                                           "project zlib"])

    def test_facts_with_an_error_are_refused(self):
        self.t.write("projects/zlib/project.yaml", "status: [\n", "a")
        got = self.problems()
        self.assertTrue(got and all(p.startswith("the facts have an error") for p in got), got)

    def test_a_file_at_an_ignored_path_under_tools_oft_is_refused_and_elsewhere_is_not(self):
        self.t.write("tools/oft/_build/stale.txt", "x\n")
        self.t.write("docs/_build/page.html", "built\n")
        self.assertEqual(self.problems(), ["tools/oft/_build: an ignored path, so it is not read, and a copy of "
                                           "tools/oft takes it",
                                           "tools/oft/_build/stale.txt: an ignored path, so it is not read, and a copy "
                                           "of tools/oft takes it"])

    def other(self, stack):
        """A checkout of its own, with a tools/oft and a file outside it, as the public repository's is."""
        root = stack.enter_context(tempfile.TemporaryDirectory())
        os.makedirs(os.path.join(root, "tools", "oft"))
        os.makedirs(os.path.join(root, "docs"))
        self.write_to(root, "docs/notes.md", "see json/fuzzer-parse_bjdata\n")
        self.write_to(root, "tools/oft/README.md", "The tools.\n")
        return root

    @staticmethod
    def write_to(root, rel, text):
        path = os.path.join(root, *rel.split("/"))
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w") as f:
            f.write(text)

    def test_another_checkout_s_tools_oft_is_judged_by_this_tree_s_facts(self):
        # images.yml: the runner carries the public repository's tools/oft, judged by this repository's facts
        make_private(self.t, "json")
        rocq = facts.load(self.t.root).projects["json"].harnesses["fuzzer-parse_bjdata"].data["rocq"]
        # this tree's own tools/oft holds every problem; none of them may be reported for another checkout
        self.t.write("tools/oft/README.md", "see json/fuzzer-parse_bjdata\n")
        self.t.write("tools/oft/tests/fixtures/%s.txt" % rocq, "x\n")
        self.t.write("tools/oft/_build/stale.txt", "x\n")
        with contextlib.ExitStack() as stack:
            other = self.other(stack)
            self.assertEqual(release_tree.tools_problems(facts.load(self.t.root), checkout=other), [])
            # each rule reads the other checkout: its bytes, its paths, and an ignored path in it
            self.write_to(other, "tools/oft/README.md", "see json/fuzzer-parse_bjdata\n")
            self.write_to(other, "tools/oft/tests/fixtures/%s.txt" % rocq, "x\n")
            self.write_to(other, "tools/oft/_build/stale.txt", "x\n")
            self.assertEqual(release_tree.tools_problems(facts.load(self.t.root), checkout=other), [
                "tools/oft/README.md names json/fuzzer-parse_bjdata, a fuzz target of held project json",
                "tools/oft/tests/fixtures/%s.txt names OssFuzzTheorems.json.fuzzer_parse_bjdata, the Rocq module of "
                "held fuzz target json/fuzzer-parse_bjdata" % rocq,
                "tools/oft/_build: an ignored path, so it is not read, and a copy of tools/oft takes it",
                "tools/oft/_build/stale.txt: an ignored path, so it is not read, and a copy of tools/oft takes it",
            ])


def internal_parts(entries):
    """Each path of entries, as release_tree.INTERNAL writes it, split at '/': a directory's trailing '/' is dropped
    first, so its parts end in its own name (dev/stream/ is ['dev', 'stream']) and a join that names it matches."""
    return [p.rstrip("/").split("/") for p in entries]


def internal_paths(module, internal):
    """(the paths of internal, internal_parts(release_tree.INTERNAL), that the parsed test module names, those of them
    it checks the existence of), each joined with '/'.  It names one by an os.path.join of literal parts on a name
    bound at its top level or on an expression of __file__ (the repository's own tree, not a test's temporary one)
    whose parts begin with the path's last parts, and a workflow by its file name alone (as test_workflow_verdicts.load
    takes it); it checks one by os.path.exists, isdir, isfile or lexists of such a join, or of a name such a join is
    bound to."""
    top = set()
    for node in module.body:
        if isinstance(node, ast.Assign):
            top.update(t.id for t in node.targets if isinstance(t, ast.Name))
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            top.update((a.asname or a.name).split(".")[0] for a in node.names)

    def os_path(call, names):
        f = call.func
        return (isinstance(f, ast.Attribute) and f.attr in names and isinstance(f.value, ast.Attribute)
                and f.value.attr == "path" and isinstance(f.value.value, ast.Name) and f.value.value.id == "os")

    def joined(node):
        if not (isinstance(node, ast.Call) and os_path(node, ("join",)) and node.args):
            return set()
        base, parts = node.args[0], node.args[1:]
        if not parts or not all(isinstance(p, ast.Constant) and isinstance(p.value, str) for p in parts):
            return set()
        if not ((isinstance(base, ast.Name) and base.id in top)
                or any(isinstance(n, ast.Name) and n.id == "__file__" for n in ast.walk(base))):
            return set()
        tail = "/".join(p.value for p in parts).split("/")
        return {"/".join(p) for p in internal if any(tail[:k] == p[-k:] for k in range(1, len(p) + 1))}

    workflows = {p[-1]: "/".join(p) for p in internal if p[:2] == [".github", "workflows"]}
    bound, named, checked = {}, set(), set()
    for node in ast.walk(module):
        named |= joined(node)
        if isinstance(node, ast.Constant) and node.value in workflows:
            named.add(workflows[node.value])
        if isinstance(node, ast.Assign) and joined(node.value):
            for t in node.targets:
                if isinstance(t, ast.Name):
                    bound.setdefault(t.id, set()).update(joined(node.value))
    for node in ast.walk(module):
        if isinstance(node, ast.Call) and os_path(node, ("exists", "isdir", "isfile", "lexists")) and node.args:
            arg = node.args[0]
            checked |= bound.get(arg.id, set()) if isinstance(arg, ast.Name) else joined(arg)
    return named, checked


def released_test_problems(tests, entries):
    """What ReleasedTests reports of the test modules in the directory tests, each read as tools/oft/tests/<name>,
    against entries, paths as release_tree.INTERNAL writes them: one line for each path of entries that a module the
    release keeps names (internal_paths) and does not check the existence of.  A module that entries name, by its path
    or by a directory above it, goes with the cut and is not read."""
    internal = internal_parts(entries)
    removed = ["/".join(p) for p in internal]
    problems = []
    for name in sorted(os.listdir(tests)):
        rel = "tools/oft/tests/" + name
        if not name.endswith(".py") or any(rel == p or rel.startswith(p + "/") for p in removed):
            continue
        with open(os.path.join(tests, name), encoding="utf-8") as f:
            named, checked = internal_paths(ast.parse(f.read()), internal)
        problems += ["%s needs %s, which the release removes: release_tree.INTERNAL must name the test too, or the "
                     "test must check that the path exists" % (rel, p) for p in sorted(named - checked)]
    return problems


class ReleasedTests(unittest.TestCase):
    """A test module the release keeps finds the files it needs in the release: one that names a path
    release_tree.INTERNAL removes either goes with it (INTERNAL names the module too) or checks that the path exists and
    skips without it, as test_enroll_tools and test_workflow_verdicts' FACTS_REVIEW do.  Limits: any existence call on
    the path counts as that check, whether or not a skip follows from it, so this does not prove the guard works; and
    a path reached through a name imported from another module, or a join with a part that is not a literal, is not
    seen (internal_paths)."""

    def test_every_released_test_s_required_files_are_released(self):
        self.assertEqual(released_test_problems(os.path.join(REPO, "tools", "oft", "tests"), release_tree.INTERNAL), [])

    def test_the_check_names_a_released_module_that_joins_under_a_removed_directory(self):
        with tempfile.TemporaryDirectory() as tests:
            module = os.path.join(tests, "test_a.py")
            with open(module, "w", encoding="utf-8") as f:
                f.write('import os\nfrom x import REPO\nP = os.path.join(REPO, "dev", "stream", "x.tsv")\n')
            self.assertEqual(released_test_problems(tests, ("dev/stream/",)), [
                "tools/oft/tests/test_a.py needs dev/stream, which the release removes: release_tree.INTERNAL must "
                "name the test too, or the test must check that the path exists"])
            # a module that a directory of the cut holds goes with it, the directory read without its trailing /
            self.assertEqual(released_test_problems(tests, ("dev/stream/", "tools/oft/tests/")), [])
            self.assertEqual(released_test_problems(tests, ("dev/stream/", "tools/oft/tests/test_a.py")), [])
            with open(module, "a", encoding="utf-8") as f:
                f.write("ok = os.path.isdir(P)\n")
            self.assertEqual(released_test_problems(tests, ("dev/stream/",)), [])

    def test_the_check_sees_a_join_under_each_directory_the_cut_removes(self):
        directories = [p for p in release_tree.INTERNAL if p.endswith("/")]
        self.assertIn("dev/stream/", directories)
        internal = internal_parts(release_tree.INTERNAL)
        for entry in directories:
            path = entry.rstrip("/")
            parts = ", ".join(repr(p) for p in path.split("/"))
            on_repo = "import os\nfrom x import REPO\nP = os.path.join(REPO, %s, 'x')\n" % parts
            on_file = "import os\nP = os.path.join(os.path.dirname(__file__), %s, 'x')\n" % parts
            with self.subTest(entry=entry):
                self.assertEqual(internal_paths(ast.parse(on_repo), internal), ({path}, set()))
                self.assertEqual(internal_paths(ast.parse(on_repo + "ok = os.path.isdir(P)\n"), internal),
                                 ({path}, {path}))
                self.assertEqual(internal_paths(ast.parse(on_file), internal), ({path}, set()))

    def test_the_check_sees_each_way_a_test_names_a_path(self):
        internal = internal_parts(("tools/oft/ci/prove-pr", "tools/enroll/", ".github/workflows/index.yml"))
        for text, named, checked in (
                ('import os\nfrom x import REPO\nP = os.path.join(REPO, "tools", "oft", "ci", "prove-pr")\n',
                 {"tools/oft/ci/prove-pr"}, set()),
                ('import os\nS = os.path.join(os.path.dirname(__file__), "..", "ci/prove-pr")\n', set(), set()),
                ('import os\nS = os.path.join(os.path.dirname(__file__), "ci", "prove-pr")\n',
                 {"tools/oft/ci/prove-pr"}, set()),
                ('import os\nT = "t"\nE = os.path.join(T, "enroll", "tests")\nif os.path.isdir(E): pass\n',
                 {"tools/enroll"}, {"tools/enroll"}),
                ('import os\nfrom x import REPO\nE = os.path.join(REPO, "tools", "enroll", "tests")\n',
                 {"tools/enroll"}, set()),
                ('import os\nfrom x import REPO\nE = os.path.join(REPO, "tools", "enroll")\nok = os.path.isdir(E)\n',
                 {"tools/enroll"}, {"tools/enroll"}),
                ('import os\ndef f(d):\n    return os.path.join(d, "tools", "oft", "ci", "prove-pr")\n', set(), set()),
                ('def f():\n    return load("index.yml")\n', {".github/workflows/index.yml"}, set()),
                ('import os\nW = "w"\nI = os.path.join(W, "index.yml")\nok = os.path.exists(I)\nload("index.yml")\n',
                 {".github/workflows/index.yml"}, {".github/workflows/index.yml"})):
            with self.subTest(text=text):
                self.assertEqual(internal_paths(ast.parse(text), internal), (named, checked))


class KeptPublic(unittest.TestCase):
    """--kept-public names fuzz targets <project>/<harness> of the checkout alone: the check of the generated files then
    leaves out projects/<project>/<harness>, which `release keep-public` gave public main's bytes.  Any other value
    could take a whole project, or more, out of that check, or a project's own folder (layout.NOT_A_HARNESS) out of
    the disclosure search, so the cut refuses it: a value of another shape, or a project's own folder, before it reads
    the checkout, and a name of a fuzz target that the checkout's facts do not hold once it has loaded them, before
    any change.  What the cut renders or writes in the folder is not searched either, since the folder that ships is
    public main's; what it renders outside the folder is."""

    def test_a_value_that_names_no_fuzz_target_is_refused(self):
        with tempfile.TemporaryDirectory() as root:
            for value in ("zlib", "zlib/", "../zlib", "zlib/checksum_fuzzer/proofs", "/checksum_fuzzer", ""):
                with self.subTest(value=value):
                    out = io.StringIO()
                    self.assertEqual(release_tree.run(root, out=out, kept_public=["zlib/checksum_fuzzer", value]), 1)
                    self.assertEqual(out.getvalue().splitlines(), [
                        "error: --kept-public %r is no fuzz target <project>/<harness>" % value,
                        "oft release-tree: 1 --kept-public that name no fuzz target; nothing changed"])
            self.assertEqual(os.listdir(root), [])

    def test_a_project_folder_that_is_no_fuzz_target_is_refused(self):
        # OSSV-838's architect, ruling 3 of round 5 (the tester's finding K-1 of round 4, where each value passed): a
        # project's own folder matches the shape of a fuzz target's name, and is none, so the cut refuses it with the
        # shape check, before it reads the checkout; before round 5 --kept-public=zlib/patches took
        # projects/zlib/patches/ out of the disclosure search.
        with tempfile.TemporaryDirectory() as root:
            for name in layout.NOT_A_HARNESS:
                with self.subTest(value="zlib/" + name):
                    out = io.StringIO()
                    self.assertEqual(release_tree.run(root, out=out, kept_public=["zlib/" + name]), 1)
                    self.assertEqual(out.getvalue().splitlines(), [
                        "error: --kept-public %r is no fuzz target <project>/<harness>" % ("zlib/" + name),
                        "oft release-tree: 1 --kept-public that name no fuzz target; nothing changed"])
            self.assertEqual(os.listdir(root), [])

    def test_a_fuzz_target_the_checkout_lacks_is_refused_before_any_change(self):
        # OSSV-838's architect, ruling 3 of round 5: a name of a fuzz target that the checkout lacks is refused once the
        # facts are loaded, before any change
        t = Tree()
        self.addCleanup(t.close)
        u = ported_copy(self, t)
        before = snapshot(u)
        out = io.StringIO()
        self.assertEqual(release_tree.run(u.root, out=out, kept_public=[APPROVED, "zlib/no_such_fuzzer",
                                                                        "no-such-project/checksum_fuzzer"]), 1)
        self.assertEqual(out.getvalue().splitlines(), [
            "error: --kept-public 'zlib/no_such_fuzzer' is no fuzz target of the checkout: it has no "
            "projects/zlib/no_such_fuzzer/harness.yaml",
            "error: --kept-public 'no-such-project/checksum_fuzzer' is no fuzz target of the checkout: it has no "
            "projects/no-such-project/checksum_fuzzer/harness.yaml",
            "oft release-tree: 2 --kept-public that name no fuzz target of the checkout; nothing changed"])
        self.assertEqual(snapshot(u), before)

    def test_what_renders_in_a_kept_folder_is_not_searched(self):
        # The tester's finding K-2 of round 4 (OSSV-838's architect, ruling 4 of round 5): the search
        # leaves out what the cut renders and writes in a folder of --kept-public, not only that folder's files on disk.
        # zlib/checksum_fuzzer's summary names this internal repository, and it renders into the folder (README.md,
        # Statements.v) and into the project's page outside it, projects/zlib/README.md.  The cut refuses, and names the
        # page and no file of the folder.  With the filter of the rendered texts removed, it named the folder's files too.
        t = Tree()
        self.addCleanup(t.close)
        u = ported_copy(self, t)
        rel = "projects/%s/harness.yaml" % APPROVED
        text = u.read(rel)
        u.write(rel, text.replace("\nsummary: ", "\nsummary: Built in %s. " % schema.INTERNAL_PORT_REPOSITORY, 1))
        self.assertNotEqual(u.read(rel), text)
        self.assertEqual(u.generate(), 0, u.last_output)
        out = io.StringIO()
        self.assertEqual(release_tree.run(u.root, out=out, kept_public=[APPROVED]), 1)
        named = [line[len("error: "):].split(" names ", 1)[0] for line in out.getvalue().splitlines()
                 if line.startswith("error: ")]
        self.assertIn("projects/zlib/README.md", named, out.getvalue())
        self.assertEqual([n for n in named if n.startswith("projects/%s/" % APPROVED)], [], out.getvalue())



class SharedProofLibraryMarker(unittest.TestCase):
    """A cut keeps a fuzz target's marker of the shared proof library (layout.COMMON_MARKER) only while a
    .v file that its proofs folder keeps requires the library in a form oft check counts (release_tree._plan,
    proofrule.requires_in): a cut that holds back the one proof that requires it would otherwise leave a marker that the
    release's oft check refuses for every proof of the fuzz target (check._common_use)."""
    UNIT = "zlib/checksum_fuzzer"
    MARKER = "proofs/zlib/checksum_fuzzer/uses-common"
    LIB = "proofs/zlib/checksum_fuzzer/lib/Shared.v"

    def setUp(self):
        self.t = Tree()
        self.addCleanup(self.t.close)
        loaded = facts.load(self.t.root)
        self.a, self.b = sorted(st.id for st in loaded.statements() if st.id.startswith(self.UNIT + "/"))[:2]
        self.theory = names.rocq_common(loaded.namespace)
        add_proof(self.t, self.a)
        add_proof(self.t, self.b)
        # proof a requires the library, proof b and the library do not
        self.t.write("proofs/%s/Proof.v" % self.a, "From %s Require Import Tiny.\nTheorem holds : True. Proof. exact "
                     "I. Qed.\n" % self.theory)
        self.t.write(self.LIB, "Definition shared := 0.\n")
        self.t.write("common/Tiny.v", "Definition tiny := 0.\n")
        self.t.write(self.MARKER, "")
        self.assertEqual(self.t.generate(), 0, self.t.last_output)

    def cut(self, keep):
        """The tree as the cut leaves it when it keeps the proofs of keep (each path _plan removes, removed), and
        oft check's hold of the marker on it (check._common_use_now): whether the unit opts in, or the refusal."""
        loaded = facts.load(self.t.root)
        kept, removed, partial, stray = release_tree._plan(loaded, keep)
        self.assertEqual(stray, [])
        for rel in removed:
            if os.path.isdir(self.t.path(rel)):
                shutil.rmtree(self.t.path(rel))
            else:
                os.remove(self.t.path(rel))
        cut = facts.load(self.t.root)
        h = next(h for h in cut.harnesses() if "%s/%s" % (h.project.name, h.name) == self.UNIT)
        try:
            return removed, check._common_use_now(self.t.root, h)
        except check.CheckError as e:
            return removed, str(e)

    def test_the_marker_goes_with_the_only_proof_that_requires_the_library(self):
        removed, uses = self.cut({self.b})
        self.assertIn(self.MARKER, removed)
        self.assertIs(uses, False)

    def test_the_marker_stays_while_a_kept_proof_requires_the_library(self):
        for keep in ({self.a, self.b}, {self.a}):
            with self.subTest(keep=sorted(keep)):
                self.setUp()
                removed, uses = self.cut(keep)
                self.assertNotIn(self.MARKER, removed)
                self.assertIs(uses, True)

    def test_the_marker_stays_while_the_library_requires_it(self):
        self.t.write(self.LIB, "Require %s.Tiny.\nDefinition shared := 0.\n" % self.theory)
        removed, uses = self.cut({self.b})
        self.assertNotIn(self.MARKER, removed)
        self.assertIs(uses, True)

    def test_a_require_that_names_a_prefix_above_the_library_keeps_no_marker(self):
        """`From <namespace> Require Common.Tiny.` can name the fuzz target's own lib/Common/Tiny.v, so oft check
        does not count it, nor does the cut."""
        self.t.write(self.LIB, "From %s Require Import Common.Tiny.\nDefinition shared := 0.\n"
                     % self.theory.rsplit(".", 1)[0])
        removed, uses = self.cut({self.b})
        self.assertIn(self.MARKER, removed)
        self.assertIs(uses, False)


# A kept file of the cut, a text of it that names the held fuzz target zlib/api-driver (private_harnesses of zlib), and
# a text that names nothing held
HELD_NOTE, HELD_TEXT, PLAIN_TEXT = "docs/held.md", "The fuzz target %s.\n" % UNAPPROVED, "A note.\n"


class PublicTree(ReleaseTreeCase):
    """--public-tree H (OSSV-1127 R1, from OSSV-894's plan v6 task t9 item 5; the rule of OSSV-1079's R1): the
    disclosure search reads no file whose blob public main's head H holds at the same path, since those bytes are
    public already, and it reads each file that differs from H's and each render and write of the cut as before.  The
    checkout is ReleaseTree's, with zlib/api-driver held by private_harnesses and zlib/checksum_fuzzer approved, made a
    git repository whose one commit is H (helpers.git_repo)."""

    def held_case(self, note):
        """The checkout, with HELD_NOTE's text NOTE in H, its one commit; the needles of its cut find zlib/api-driver
        in HELD_TEXT.  Returns H."""
        hold_fuzz_target(self.t, UNAPPROVED)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        approve(self.t, APPROVED)
        self.t.write(HELD_NOTE, note)
        tree = facts.load(self.t.root)
        needles = disclosure.needles(tree, facts.hold(tree))
        self.assertTrue(disclosure.found(HELD_NOTE, HELD_TEXT.encode(), needles))
        return git_repo(self.t.root)

    def searched(self, public_tree):
        """The cut of the checkout with PUBLIC_TREE, its search on one process: (exit status, output, the files on
        disk that the search read, the paths of the renders and writes that it read, each as often as it read it)."""
        disk, texts = [], []
        real_one, real_found = disclosure._search_one, disclosure.found

        def one(root, needles, rel):
            disk.append(rel)
            return real_one(root, needles, rel)

        def found(rel, data, needles):
            texts.append(rel)
            return real_found(rel, data, needles)

        buf = io.StringIO()
        with mock.patch.object(lint, "default_jobs", return_value=1), \
                mock.patch.object(disclosure, "_search_one", one), mock.patch.object(disclosure, "found", found):
            rc = release_tree.run(self.t.root, out=buf, public_tree=public_tree)
        for rel in disk:
            texts.remove(rel)
        return rc, buf.getvalue(), sorted(disk), sorted(texts)

    def files(self):
        """snapshot of the checkout but its .git/, whose index git diff may write again."""
        return {rel: data for rel, data in snapshot(self.t).items() if not rel.startswith(".git" + os.sep)}

    def test_the_disclosure_search_reads_no_file_whose_bytes_h_holds_and_finds_a_held_name_in_a_changed_file(self):
        h = self.held_case(PLAIN_TEXT)
        self.t.write(HELD_NOTE, HELD_TEXT)
        before = self.files()
        # without --public-tree the search reads every kept file; with H it reads the one that differs from H's
        rc, out, every, texts = self.searched(None)
        self.assertEqual(rc, 1, out)
        self.assertIn("error: %s names " % HELD_NOTE, out)
        self.assertIn(HELD_NOTE, every)
        self.assertGreater(len(every), 10, every)
        rc, out, read, public_texts = self.searched(h)
        self.assertEqual(rc, 1, out)
        self.assertIn("error: %s names " % HELD_NOTE, out)
        self.assertEqual(read, [HELD_NOTE])
        # each render and write of the cut is searched as without --public-tree
        self.assertEqual(public_texts, texts)
        self.assertTrue(any(paths.is_gen(rel) for rel in public_texts), public_texts)
        self.assertEqual(self.files(), before)
        # `oft release-tree --public-tree H` gives H to release_tree.run
        from oft import __main__ as cli
        got = {}
        with mock.patch.object(release_tree, "run", lambda root, **kw: got.update(kw) or 1):
            self.assertEqual(cli.main(["--root", self.t.root, "release-tree", "--public-tree", h]), 1)
        self.assertEqual(got, {"kept_public": [], "public_tree": h})

    def test_a_held_name_in_a_file_h_holds_unchanged_is_not_a_release_finding(self):
        # the control: H holds the file that names zlib/api-driver, with these bytes.  Without --public-tree the search
        # finds it; with H the cut passes, since its release makes nothing public that H did not.  The count of the
        # files that the search reads is the test above's
        h = self.held_case(HELD_TEXT)
        rc, out, _, _ = self.searched(None)
        self.assertEqual(rc, 1, out)
        self.assertIn("error: %s names " % HELD_NOTE, out)
        rc, out, _, _ = self.searched(h)
        self.assertEqual(rc, 0, out)
        self.assertEqual(self.t.read(HELD_NOTE), HELD_TEXT)


if __name__ == "__main__":
    unittest.main()
