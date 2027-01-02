"""A whole-program unit (OSSV-980): a unit whose harness.yaml says `whole_program: true`, which has no fuzz driver, one
`plain` build with any file name, and may hold no statement.  The toy of fixtures/program stands for it
(helpers.program_tree), as projects/toy/prog of a copy of the fixture tree."""
import contextlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from oft import __main__ as cli
from oft import facts, generate, keys, layout, lps_impact, schema, yamlio
from oft.tests.helpers import (HERE, NEW_NAMESPACE, NEW_OPAM_STEM, PROGRAM, PROGRAM_DIR, PROGRAM_FACT, PROGRAM_HALTS,
                               PROGRAM_HARNESS, PROGRAM_UNIT, PROGRAM_VARIANTS, Tree, TreeCopy, edit, errors,
                               git_commit, git_repo, program_binary, program_lib, program_tree, ready_for_copies,
                               recount, tree)
from oft.tests.test_symbols import LINES, TOY_FACT, TOY_MAP, toy_files

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/proof-times.tsv",
    "/tools/oft/stackprobe.c",
    "fixtures/elf/two.lines.txt",
    "fixtures/program/NOTICE",
    "fixtures/program/assumptions/closed.out",
    "fixtures/program/dev/gateway-model/theories/Extract.v",
    "fixtures/program/dev/gateway-model/theories/Trace.v",
    "fixtures/program/dev/gateway-model/theories/TraceProps.v",
    "fixtures/program/harness.yaml",
    "fixtures/program/project.yaml",
    "fixtures/program/proofs/lib/Closed.v",
    "fixtures/program/proofs/lib/dependencies.yaml",
    "fixtures/program/proofs/lib/top-lemmas.txt",
    "fixtures/program/shape/Events.v",
    "fixtures/program/shape/Shape.v",
    "fixtures/program/shape/TrustBase.v",
    "fixtures/program/symbols/plain.tsv",
    "fixtures/program/toy.map",
    "fixtures/program/toy.stripped.hex.txt",
    "fixtures/program/toy.unstripped.hex.txt",
)
TEST_FOLDERS = (
    "/tools/oft/schemas",
    "/tools/oft/templates",
    "fixtures/tree",
)
TEST_NAMED = (
    "/.gitignore",
    "/analyses",
    "/oft",
    "/toolchain/allowed-axioms.txt",
    "/tools/oft",
    "/tools/oft/check.py",
    ".",
    "README.md",
    "fixtures",
)
NO_ACTION_SKIP_REASONS = ("zstd is not installed",)

FUZZ = "projects/zlib/checksum_fuzzer/harness.yaml"
TOOLS = os.path.dirname(os.path.dirname(HERE))   # tools/oft/tests -> tools/
# the words of the fuzz driver that no rendered file of a whole program holds (R1)
DRIVER_WORDS = re.compile(r"driver|fuzz|libFuzzer|LLVMFuzzerTestOneInput", re.IGNORECASE)


def of(errs, rel=PROGRAM_HARNESS):
    """The errors of errs that name the file rel."""
    return [e for e in errs if e.startswith(rel + ": ")]


def walk_fields(defs, spec, prefix, seen, out):
    """Every field path of the harness schema below spec, as facts.WHOLE_PROGRAM_FIELDS names them: a field of the
    harness definition by its name, a field of another definition as <definition>.<field>, a field of an object written
    inline as <its field's path>.<field>; the fields of a definition once.  Nothing below a field the table refuses on
    a whole program is walked: a whole program has none of it."""
    t = spec["type"]
    if t == "ref":
        name = spec["name"]
        if name not in seen:
            seen.add(name)
            walk_fields(defs, defs[name], "" if name == "harness" else name + ".", seen, out)
    elif t == "object":
        for field, sub in spec["fields"].items():
            path = prefix + field
            out.append(path)
            if facts.WHOLE_PROGRAM_FIELDS.get(path, (None, None))[1] != facts.REFUSED:
                walk_fields(defs, sub, path + ".", seen, out)
    elif t in ("map",):
        walk_fields(defs, spec["values"], prefix, seen, out)
    elif t == "list":
        walk_fields(defs, spec["items"], prefix, seen, out)
    elif t == "union":
        for alt in spec["of"]:
            walk_fields(defs, alt, prefix, seen, out)


def schema_field(defs, path):
    """Whether path names a field of the harness schema: a field of the harness definition, or <definition>.<field>,
    each followed by the fields of an object written inline.  A field's name may hold a dot (a label key, such as
    checker_build's oss-fuzz-theorems.rocq.commit), so each step takes a field whose name the rest of path begins."""
    head, _, rest = path.partition(".")
    return (_field_at(defs[head], rest) if head in defs and rest else _field_at(defs["harness"], path))


def _field_at(spec, rest):
    """Whether rest names a field of spec, a field of an object below a list or a map of it included."""
    while spec["type"] in ("list", "map"):
        spec = spec["items" if spec["type"] == "list" else "values"]
    return spec["type"] == "object" and any(
        rest == name or (rest.startswith(name + ".") and _field_at(sub, rest[len(name) + 1:]))
        for name, sub in spec["fields"].items())


def oft(root, *argv):
    """The completed process of `python3 -m oft --root ROOT ARGV`, the tools of this checkout, as ./oft runs them: a
    process of its own, since several commands print to the sys.stdout they were defined with."""
    return subprocess.run([sys.executable, "-B", "-m", "oft", "--root", root, *argv], capture_output=True, text=True,
                          env=dict(os.environ, PYTHONPATH=TOOLS))


def toy_tree(variant, history=False):
    """A copy of the fixture tree with the toy of variant (program_tree), which the caller closes: (the tree, None).
    With history, a git repository whose first commit is the tree before the toy, with a stand-in checker
    (tools/oft/check.py, as keys.checker reads one) and no binary (projects/*/bin/ ignored, as in this repository), and
    whose second adds the toy, made ready for copies (ready_for_copies): (the tree, the first commit)."""
    t = Tree()
    try:
        base = None
        if history:
            t.write(".gitignore", "projects/*/bin/\n")
            t.write("tools/oft/check.py", "check\n")
            base = git_repo(t.root)
        program_tree(t, variant)
        if history:
            git_commit(t.root, "the toy, " + variant)
            ready_for_copies(t)
    except BaseException:
        t.close()
        raise
    return t, base


# The commands of oft's parser that take no unit, each with the reason.  Every other command answers on each variant
# of the toy (Inventory.answer_<command>).
NOT_OF_A_UNIT = {
    "port-branch": "it ports a branch onto the commits that moved the tree's layout and renamed its namespace, "
                   "whatever units the branch holds; port-layout and rename-namespace, which make those moves, answer "
                   "on the toy",
    "change-ledger": "it sums what a change, or the work on a fuzz target, cost from its records under changes/ "
                     "(agent sessions, VM time, check logs); it checks no fact of a unit",
}


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.toys = {}

    @contextlib.contextmanager
    def toy(self, variant, history=False):
        """A copy of toy_tree's tree of variant, with history or not, the caller's own (TreeCopy): (the copy, the first
        commit or None).  The class makes each such tree at its first use and keeps it until it ends, since a copy costs
        less than making the tree again for each answer."""
        cls = type(self)
        if (variant, history) not in cls.toys:
            made, base = toy_tree(variant, history)
            cls.addClassCleanup(made.close)
            cls.toys[variant, history] = made.root, base
        root, base = cls.toys[variant, history]
        copy = TreeCopy(root)
        try:
            yield copy, base
        finally:
            copy.close()

    def test_each_field_of_a_harness_has_a_disposition_for_a_whole_program(self):
        """facts.WHOLE_PROGRAM_FIELDS gives each field of harness.yaml, of the harness definition and of each
        definition it names, what a fuzz target and what a whole program do with it (the plan's D2): a field added to
        the schema fails here until the table says.  And the table names no field the schema lacks."""
        defs = schema.load_schema("harness")["defs"]
        paths = []
        walk_fields(defs, {"type": "ref", "name": "harness"}, "", set(), paths)
        self.assertIn("builds", paths)
        self.assertIn("statement.binds_checks", paths)
        self.assertEqual(sorted(p for p in paths if p not in facts.WHOLE_PROGRAM_FIELDS), [])
        self.assertEqual(sorted(p for p in facts.WHOLE_PROGRAM_FIELDS if not schema_field(defs, p)), [])
        for path, dispositions in facts.WHOLE_PROGRAM_FIELDS.items():
            self.assertEqual(len(dispositions), 2, path)
            self.assertLessEqual(set(dispositions), {facts.REQUIRED, facts.OPTIONAL, facts.REFUSED}, path)

    def test_every_oft_command_answers_on_the_toy(self):
        """Each command of oft's parser (the commands its help lists, so a new one fails here until it is placed)
        either answers on each variant of the toy (answer_<command>: it runs, as ./oft runs it, on the unit, and gives
        what the method holds it to) or takes no unit (NOT_OF_A_UNIT, with why), and not both."""
        out = io.StringIO()
        with contextlib.redirect_stdout(out), self.assertRaises(SystemExit):
            cli.main(["--help"])
        commands = re.search(r"\{([a-z,-]+)\}", out.getvalue()).group(1).split(",")
        self.assertIn("release-tree", commands)
        answers = {c: getattr(self, "answer_" + c.replace("-", "_"), None) for c in commands}
        self.assertEqual(sorted(c for c in commands if (answers[c] is None) == (c not in NOT_OF_A_UNIT)), [],
                         "a command with no answer on the toy here and no reason in NOT_OF_A_UNIT, or with both")
        self.assertEqual(sorted(set(NOT_OF_A_UNIT) - set(commands)), [])
        for c in commands:
            for variant in PROGRAM_VARIANTS if answers[c] else ():
                with self.subTest(command=c, variant=variant):
                    answers[c](variant)

    def answer_generate(self, variant):
        with self.toy(variant) as (t, _base):
            r = oft(t.root, "generate", "--check")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def answer_lint(self, variant):
        """The whole lint, and the per-project mode of the toy's project from its input file."""
        with self.toy(variant) as (t, _base), tempfile.TemporaryDirectory() as d:
            r = oft(t.root, "lint")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("oft lint: 0 finding(s)", r.stdout)
            self.assertEqual(oft(t.root, "lint-inputs", "--out", d, "--project", "toy").returncode, 0)
            r = oft(t.root, "lint", "--project", "toy", "--inputs", d)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def answer_lint_inputs(self, variant):
        with self.toy(variant) as (t, _base), tempfile.TemporaryDirectory() as d:
            r = oft(t.root, "lint-inputs", "--out", d, "--project", "toy")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertEqual(os.listdir(d), ["toy.json"])

    def answer_ledger(self, variant):
        with self.toy(variant, history=True) as (t, base):
            r = oft(t.root, "ledger", "--base", base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("oft ledger: 0 finding(s)", r.stdout)

    def answer_fetch(self, variant):
        """The toy's binary from its project's archive, released into a folder (test_fetch_check.program_release)."""
        if not shutil.which("zstd"):
            self.skipTest("zstd is not installed")
        from oft.tests.test_fetch_check import program_release
        with self.toy(variant) as (t, _base), tempfile.TemporaryDirectory() as d:
            program_release(t, d)
            binary = t.path("projects/toy/bin/prog/toy")
            os.remove(binary)
            r = oft(t.root, "fetch", "toy", "--source", d)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            with open(binary, "rb") as f:
                self.assertEqual(f.read(), program_binary("toy.stripped"))

    def answer_verify_sha(self, variant):
        with self.toy(variant) as (t, _base):
            r = oft(t.root, "verify-sha", "toy")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("oft verify-sha: 1 binaries, 0 problem(s)", r.stdout + r.stderr)

    def answer_check(self, variant):
        """With stand-ins of dune and rocq (test_fetch_check.lemma_tools): the statement side, and the top lemmas of a
        variant that lists them."""
        from oft.tests.test_fetch_check import lemma_tools
        from oft.tests.test_lemmas import ALLOWED
        parts = "statements" if variant == "bare" else "statements,lemmas"
        path = os.environ["PATH"]
        with self.toy(variant) as (t, _base), tempfile.TemporaryDirectory() as d:
            t.write("toolchain/allowed-axioms.txt", ALLOWED + "\n")
            try:
                lemma_tools(d)
                r = oft(t.root, "check", PROGRAM_UNIT, "--parts", parts)
            finally:
                os.environ["PATH"] = path
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("oft check: %d step(s) passed, 0 failed" % len(parts.split(",")), r.stdout)

    def answer_plan(self, variant):
        """The pull request that adds the toy plans its build part, with its lemmas where it lists them."""
        with self.toy(variant, history=True) as (t, base):
            r = oft(t.root, "plan", "--base", base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            p = json.loads(r.stdout)
            self.assertEqual((p["units"], p["check_units"]), ([PROGRAM_UNIT], [PROGRAM_UNIT]))
            self.assertEqual([(row["part"], row["check"]) for row in p["parts"] if row["unit"] == PROGRAM_UNIT],
                             [("build", True)])
            self.assertEqual([j["lemma_units"] for j in p["jobs"]], ["" if variant == "bare" else PROGRAM_UNIT])

    def answer_plan_drop(self, variant):
        """The plan of the pull request that adds the toy, with no unit dropped, keeps its job and its lemma_units; with
        the toy dropped, it holds no unit and no job."""
        with self.toy(variant, history=True) as (t, base), tempfile.TemporaryDirectory() as d:
            r = oft(t.root, "plan", "--base", base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            with open(os.path.join(d, "plan.json"), "w", encoding="utf-8") as f:
                f.write(r.stdout)
            for listed, want in (("", json.loads(r.stdout)["jobs"]), (PROGRAM_UNIT + "\n", [])):
                with open(os.path.join(d, "units.txt"), "w", encoding="utf-8") as f:
                    f.write(listed)
                got = oft(t.root, "plan-drop", "--plan", os.path.join(d, "plan.json"), "--units",
                          os.path.join(d, "units.txt"))
                self.assertEqual(got.returncode, 0, got.stdout + got.stderr)
                self.assertEqual(json.loads(got.stdout)["jobs"], want)

    def answer_release_tree(self, variant):
        with self.toy(variant) as (t, _base):
            r = oft(t.root, "release-tree")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("removed projects/toy/\n", r.stdout)

    def answer_port_layout(self, variant):
        """Each file of the toy's proofs folder in the old layout, its library's, moves to its place in the new."""
        with self.toy(variant) as (t, _base):
            r = oft(t.root, "port-layout", "--dry-run")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            ours = sorted(os.path.relpath(os.path.join(dp, f), t.root)
                          for dp, _dns, fs in os.walk(t.path("proofs/toy")) for f in fs)
            self.assertEqual(len(ours), {"bare": 0, "lemmas": 3}.get(variant, 4))
            self.assertEqual([line for line in r.stdout.splitlines() if line.startswith("proofs/toy/")],
                             ["%s -> %s" % (rel, layout.canonical(rel)) for rel in ours])

    def answer_rename_namespace(self, variant):
        """The --check of the rename, which reads the files git lists."""
        with self.toy(variant, history=True) as (t, _base):
            r = oft(t.root, "rename-namespace", "--to", NEW_NAMESPACE, "--opam-stem", NEW_OPAM_STEM, "--check")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("; 0 problem(s); nothing written", r.stdout)

    def answer_approvals(self, variant):
        """A launch list that names the toy and a fuzz target with a proof: the toy's project is private, so it is
        not listed, and says so."""
        with self.toy(variant) as (t, _base), tempfile.TemporaryDirectory() as d:
            sid = "zlib/checksum_fuzzer/plain_halts"
            st = next(s for s in facts.load(t.root).statements() if s.id == sid)
            t.put_yaml("proofs/%s/proof.yaml" % sid, {"schema": "oss-fuzz-theorems/proof/1", "proves": sid,
                                                      "fingerprint": st.fingerprint})
            t.write("proofs/%s/Proof.v" % sid, "Theorem holds : True. Proof. exact I. Qed.\n")
            listing = os.path.join(d, "launch.txt")
            with open(listing, "w") as f:
                f.write("zlib/checksum_fuzzer\n%s\n" % PROGRAM_UNIT)
            r = oft(t.root, "approvals", listing, "--approved-by", "approver", "--date", "2026-11-28")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("its project is private (release: private), not listed: %s" % PROGRAM_UNIT,
                          r.stdout + r.stderr)
            self.assertEqual([e["fuzz_target"] for e in t.yaml("approvals.yaml")["fuzz_targets"]],
                             ["zlib/checksum_fuzzer"])

    def answer_lps_impact(self, variant):
        """Every unit checked in a checker image, through oft's main in this process, each container a stand-in that
        passes (as test_lps_impact's): the toy, which has no proof, on its statements."""
        def passes(image, work, tools, pydeps, cache, unit, parts, timeout, proof_jobs=1, tmp=None):
            return 0, "", 1.0
        with self.toy(variant) as (t, _base), tempfile.TemporaryDirectory() as d, \
                mock.patch.object(lps_impact, "docker_check", passes), \
                mock.patch.object(lps_impact, "_worktree", lambda root, work, n, jobs: root), \
                contextlib.redirect_stdout(io.StringIO()):
            out = os.path.join(d, "out")
            self.assertEqual(cli.main(["--root", t.root, "lps-impact", "--commit", "a" * 40, "--checker-image", "img",
                                       "--out", out, "--work", os.path.join(d, "work")]), 0)
            with open(os.path.join(out, "units.tsv")) as f:
                rows = [line.split("\t")[:3] for line in f.read().splitlines()[2:]]
            self.assertIn([PROGRAM_UNIT, "statements", "pass"], rows)

    def answer_revisions(self, variant):
        """Against the tree before the toy came, as the release before it: each statement of the toy is new."""
        with tree() as t, tempfile.TemporaryDirectory() as d:
            previous = os.path.join(d, "previous")
            shutil.copytree(t.root, previous)
            program_tree(t, variant)
            r = oft(t.root, "revisions", previous)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            ours = [line.split("\t") for line in r.stdout.splitlines() if line.startswith(PROGRAM_UNIT + "/")]
            self.assertEqual([(row[0], row[4]) for row in ours],
                             [("%s/%s" % (PROGRAM_UNIT, name), "new") for name in
                              (sorted(t.yaml(PROGRAM_HARNESS)["statements"]) if variant == "full" else ())])

    def answer_symbols(self, variant):
        """The symbol fact from the toy's two ELF files and its link map is the one the toy has."""
        with self.toy(variant) as (t, _base), toy_files() as (unstripped, stripped):
            os.remove(t.path(PROGRAM_FACT))
            r = oft(t.root, "symbols", "--unstripped", unstripped, "--stripped", stripped, "--map", TOY_MAP,
                    "--harness", PROGRAM_UNIT, "--build", "plain")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertEqual(t.read(PROGRAM_FACT), facts.read(TOY_FACT))

    def answer_lines(self, variant):
        """A line fact names each row of the line table by its copy under source/, and the toy has none, as a whole
        program has no source (facts.WHOLE_PROGRAM_FIELDS): oft lines refuses the toy's plain build and writes no line
        fact, given a line table that has rows (test_symbols.LINES)."""
        p, h = PROGRAM_UNIT.split("/")
        with self.toy(variant) as (t, _base), toy_files() as (unstripped, stripped):
            r = oft(t.root, "lines", "--unstripped", unstripped, "--stripped", stripped, "--lines", LINES,
                    "--harness", PROGRAM_UNIT, "--build", "plain")
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertRegex(r.stdout, r"^FAIL oft lines: .*source/")
            self.assertFalse(os.path.exists(t.path(layout.line_fact(p, h, "plain"))))

    def answer_classify(self, variant):
        with self.toy(variant) as (t, _base):
            fact = t.path(PROGRAM_FACT)
            r = oft(t.root, "classify", fact, fact)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertRegex(r.stdout.splitlines()[-1], r"^(\d+) functions: \1 identical, 0 moved, 0 changed, "
                                                        r"0 added, 0 removed$")

    def answer_prove(self, variant):
        """The pull request that adds the toy: its functions are added, and it has no contract."""
        with self.toy(variant, history=True) as (t, base):
            r = oft(t.root, "prove", PROGRAM_UNIT, "--base", base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("No contract file.", r.stdout)
            self.assertRegex(r.stdout, r"\n\| plain \| 0 \| 0 \| 0 \| [1-9]\d* \| 0 \|\n")


def driver_fields():
    """{the field: an edit of the toy's harness.yaml that gives it that field, with a value its schema takes}: each
    field tied to the fuzz driver (R1), and the fields D2 refuses on a whole program beside them."""
    deviation = {"library_commit": "9c9c9c9c9c9c9c9c9c9c9c9c9c9c9c9c9c9c9c9c", "tls_backend": "none",
                 "enable_debug": False, "unittests": False, "sanitizer": {"plain": "none"},
                 "harness_origin": "upstream", "architecture": "riscv64"}
    check = {"kind": "invariant", "strength": "weak", "stops_with": "exit", "exit_status": 1,
             "exit_reaches_guard": True, "live": "unknown", "where": "source/toy.c:1", "what": "It exits 1."}
    held = {"withheld": "not-yet-published"}

    def statement(**fields):
        return lambda y: y.update(statements={"plain_halts_may_fail": dict(PROGRAM_HALTS, **fields)})
    return {
        "entry": lambda y: y.update(entry="LLVMFuzzerTestOneInput"),
        "rejects": lambda y: y.update(rejects=[{"where": "source/toy.c:1", "what": "It turns an input away."}]),
        "distribution": lambda y: y.update(distribution=yamlio.load_file(
            os.path.join(HERE, "fixtures", "tree", FUZZ))["distribution"]),
        "classifiers": lambda y: y.update(classifiers={"ubsan": {"a": dict(held, file="prog.classifier-a-ubsan")}}),
        "originals": lambda y: y.update(originals={"plain": dict(held, file="prog.original-plain")}),
        "excluded_scenarios": lambda y: y.update(excluded_scenarios=[{"name": "tls", "reason": "No TLS here."}]),
        "debug_additions": lambda y: y.update(debug_additions=[{"function": "f", "source": "src/f.c"}]),
        "deviation.harness_origin": lambda y: y.update(deviation=deviation),
        "check.exit_reaches_guard": lambda y: y.update(checks=[check]),
        "source": lambda y: y.update(source={"files": [], "modified": False, "licence": "MIT", "pending": True}),
        "modifications": lambda y: y.update(modifications=["A change."]),
        "checks": lambda y: y.update(checks=[]),
        "failure_handlers": lambda y: y.update(failure_handlers="none"),
        "statement.instance": statement(instance={"file": "input.bin", "sha256": "ab" * 32, "bytes": 6,
                                                  "path": "reaches-harness"}),
        "statement.binds_checks": statement(binds_checks=False),
    }


# where each field of driver_fields is in the toy's harness.yaml, as a refusal names it
WHERE = {"deviation.harness_origin": "harness.deviation.harness_origin", "check.exit_reaches_guard": "harness.checks",
         "statement.instance": "harness.statements.plain_halts_may_fail.instance",
         "statement.binds_checks": "harness.statements.plain_halts_may_fail.binds_checks"}


class Records(unittest.TestCase):
    def test_the_mark_makes_a_unit_a_whole_program(self):
        with tree() as t:
            program_tree(t)
            self.assertEqual(errors(t), [])
            loaded = facts.load(t.root)
            h = loaded.projects["toy"].harnesses["prog"]
            self.assertTrue(h.whole_program())
            self.assertFalse(loaded.projects["zlib"].harnesses["checksum_fuzzer"].whole_program())
            self.assertEqual(sorted(set(h.data) & {"entry", "source", "modifications", "checks", "statements"}), [])

    def test_a_fuzz_target_that_writes_the_mark_false_is_refused(self):
        """Absent is a fuzz target: `false` is no second way to say it."""
        with tree() as t:
            edit(t, FUZZ, lambda y: y.update(whole_program=False))
            self.assertEqual(of(errors(t), FUZZ), [FUZZ + ": harness.whole_program: must be True, got False"])

    def test_each_driver_field_is_refused_on_a_whole_program(self):
        for field, change in driver_fields().items():
            with self.subTest(field=field), tree() as t:
                program_tree(t)
                edit(t, PROGRAM_HARNESS, change)
                where = WHERE.get(field, "harness." + field)
                got = of(errors(t))
                self.assertIn("%s: %s: a whole program (whole_program: true) has no fuzz driver, so it takes no "
                              "%s" % (PROGRAM_HARNESS, where, where.rpartition(".")[2]), got)

    def test_a_whole_program_keeps_library_and_licence(self):
        """D2: of source, library, modifications, checks and licence, a whole program keeps library and licence."""
        for field in ("library", "licence"):
            with self.subTest(field=field), tree() as t:
                program_tree(t)
                edit(t, PROGRAM_HARNESS, lambda y: y.pop(field))
                self.assertEqual(of(errors(t)), ["%s: harness: missing key %r" % (PROGRAM_HARNESS, field)])

    def test_a_whole_program_is_built_by_oss_verify_and_links_no_driver(self):
        """D2: a whole program's origin is oss-verify, and its build links no fuzz driver (an uninstrumented member of
        kind driver)."""
        driver = [{"name": "driver.o", "kind": "driver"}]
        for name, change, want in (
                ("origin", lambda y: y.update(origin="upstream"),
                 "harness.origin: OSS Verify builds every whole program, so its origin is oss-verify, not upstream"),
                ("driver", lambda y: y["builds"]["plain"].update(uninstrumented=driver),
                 "harness.builds.plain.uninstrumented[0].kind: a whole program has no fuzz driver, so it links none")):
            with self.subTest(name), tree() as t:
                program_tree(t)
                edit(t, PROGRAM_HARNESS, change)
                self.assertIn("%s: %s" % (PROGRAM_HARNESS, want), of(errors(t)))

    def test_a_whole_program_has_one_build_named_plain_with_any_file_name(self):
        for name in ("toy", "my-program", "prog.plain", "a.b+c_d"):
            with self.subTest(file=name), tree() as t:
                program_tree(t)
                edit(t, PROGRAM_HARNESS, lambda y: y["builds"]["plain"].update(file=name))
                self.assertEqual(errors(t), [])
                h = facts.load(t.root).projects["toy"].harnesses["prog"]
                self.assertEqual([(b, rec["file"]) for b, rec in h.builds()], [("plain", name)])

    def test_a_build_file_is_one_segment_neither_dot_nor_dot_dot(self):
        """A whole program's file is the program's own name, one segment of projects/<project>/bin/<harness>/: `.` and
        `..`, which name a folder there, and a name that starts with `.`, are refused by the schema, and the toy with
        such a file does not load."""
        for name in (".", "..", ".toy"):
            with self.subTest(file=name), tree() as t:
                program_tree(t)
                edit(t, PROGRAM_HARNESS, lambda y: y["builds"]["plain"].update(file=name))
                got = of(errors(t))
                self.assertEqual(len(got), 1, got)
                self.assertTrue(got[0].startswith("%s: harness.builds.plain.file: " % PROGRAM_HARNESS), got)
                self.assertNotIn("prog", facts.load(t.root).projects["toy"].harnesses)

    def test_a_second_build_is_refused(self):
        with tree() as t:
            program_tree(t)
            edit(t, PROGRAM_HARNESS, lambda y: y["builds"].update(ubsan=dict(y["builds"]["plain"], file="toy.ubsan")))
            self.assertIn("%s: harness.builds.ubsan: a whole program has one build, plain" % PROGRAM_HARNESS,
                          of(errors(t)))

    def test_no_plain_build_is_refused(self):
        with tree() as t:
            program_tree(t)
            edit(t, PROGRAM_HARNESS, lambda y: y.update(builds={"ubsan": y["builds"]["plain"]}))
            got = of(errors(t))
            self.assertIn("%s: harness.builds: a whole program has one build, plain, and this one has none"
                          % PROGRAM_HARNESS, got)

    def test_the_mark_taken_away_makes_the_file_name_a_finding(self):
        """The negative control of the mark: without it the toy is a fuzz target, whose build file is
        <harness>.<build>, and lint says so."""
        with tree() as t:
            program_tree(t)
            edit(t, PROGRAM_HARNESS, lambda y: y.pop("whole_program"))
            found = [(f.rule, f.where, f.msg) for f in t.lint()]
            self.assertIn(("schema", PROGRAM_HARNESS, "builds.plain.file must be prog.plain"), found)

    def test_a_fuzz_target_build_file_is_still_harness_dot_build(self):
        for name in ("checksum_fuzzer", "checksum_fuzzer.ubsan", "other.plain"):
            with self.subTest(file=name), tree() as t:
                edit(t, FUZZ, lambda y: y["builds"]["plain"].update(file=name))
                self.assertIn(FUZZ + ": builds.plain.file must be checksum_fuzzer.plain", of(errors(t), FUZZ))

    def test_a_fuzz_target_still_needs_entry_source_checks_and_statements(self):
        """The schema takes these as optional, for a whole program, and a fuzz target gets the schema's own finding
        when it lacks one."""
        for field in ("entry", "source", "modifications", "checks", "statements"):
            with self.subTest(field=field), tree() as t:
                edit(t, FUZZ, lambda y: y.pop(field))
                self.assertEqual(of(errors(t), FUZZ), ["%s: harness: missing key %r" % (FUZZ, field)])
        with tree() as t:
            edit(t, FUZZ, lambda y: y.update(deviation={
                "library_commit": y["library"]["commit"], "tls_backend": "none", "enable_debug": False,
                "unittests": False, "sanitizer": {b: "none" for b in y["builds"]}, "architecture": "riscv64"}))
            self.assertEqual(of(errors(t), FUZZ), [FUZZ + ": harness.deviation: missing key 'harness_origin'"])


class Statements(unittest.TestCase):
    def test_a_whole_program_with_no_statement_is_no_error_of_the_facts(self):
        with tree() as t:
            program_tree(t)
            self.assertEqual(errors(t), [])
            loaded = facts.load(t.root)
            self.assertEqual(loaded.projects["toy"].harnesses["prog"].statements, {})
            self.assertIn((PROGRAM_UNIT, "build"), keys.wanted(loaded))

    def test_a_whole_program_with_halting_statements(self):
        with tree() as t:
            program_tree(t, "full")
            self.assertEqual(errors(t), [])
            st = next(s for s in facts.load(t.root).statements() if s.harness.name == "prog")
            self.assertEqual((st.name, st.term()), ("plain_halts_may_fail",
                                                    ("", "halts_may_fail Exits.any Images.plain")))
            self.assertRegex(st.fingerprint, "^[0-9a-f]{64}$")
            self.assertIn("Definition plain_halts_may_fail : Prop :=\n  halts_may_fail Exits.any Images.plain.",
                          t.read(PROGRAM_DIR + "/Statements.v"))
            for exits in ([0, 2], "any"):
                edit(t, PROGRAM_HARNESS, lambda y: y["statements"]["plain_halts_may_fail"].update(exits=exits))
                self.assertEqual(errors(t), [])

    def test_a_whole_program_halts_statement_takes_no_driver_status(self):
        """78 is the status the fuzz driver gives for an input the target turns away (shapes.REJECTED); a whole
        program has no driver, so no finite exit set of it holds 78."""
        with tree() as t:
            program_tree(t, "full")
            edit(t, PROGRAM_HARNESS, lambda y: y["statements"]["plain_halts_may_fail"].update(exits=[0, 2, 78]))
            self.assertEqual(of(errors(t)), [
                "%s: statements.plain_halts_may_fail: exits include 78, the status the fuzz driver gives for an input "
                "the target turns away, and a whole program has no fuzz driver" % PROGRAM_HARNESS])


def rendered_of_the_unit(t):
    """{path: text} of what generate renders of the toy: the files of its folder, its project's page, and of each
    shared index the rows that name it; each with the release's own names (its Rocq namespace and opam stem, which
    every unit's files carry) and the builder image the project names (an image of the release) written <namespace>,
    <opam stem> and <builder>."""
    loaded = facts.load(t.root)
    builder = loaded.projects["toy"].data["build"]["builder"]
    out = {}
    for rel, text in generate.render_all(loaded).items():
        if rel.startswith(("index/", "analyses/")):
            text = "\n".join(line for line in text.splitlines() if re.search(r"\btoy\b.*\bprog\b|\[prog\]", line))
        elif not rel.startswith((PROGRAM_DIR + "/", "projects/toy/README.md")):
            continue
        out[rel] = (text.replace(builder, "<builder>").replace(loaded.namespace, "<namespace>")
                    .replace(loaded.opam_stem, "<opam stem>"))
    return out


def mixed_tree(t):
    """The toy unit as zlib/prog, beside zlib's two fuzz targets: a project of both kinds."""
    h = yamlio.load_file(os.path.join(PROGRAM, "harness.yaml"))
    h.update(project="zlib", rocq="OssFuzzTheorems.zlib.prog")
    t.put_yaml("projects/zlib/prog/harness.yaml", h)
    edit(t, "projects/zlib/project.yaml", lambda y: y["harnesses"].append(
        {"name": "prog", "status": "included", "origin": "oss-verify"}))
    recount(t)
    return t.generate()


class Generate(unittest.TestCase):
    def test_a_whole_program_renders_its_images_symbols_and_dune_files(self):
        for variant in ("bare", "full"):
            with self.subTest(variant=variant), tree() as t:
                program_tree(t, variant)
                self.assertEqual(t.generate(check=True), 0, t.last_output)
                listed = sorted(os.path.relpath(os.path.join(dp, f), t.root)
                                for dp, _, fs in os.walk(t.path(PROGRAM_DIR)) for f in fs)
                want = ["Images.v", "README.md", "Symbols.v", "dune", "harness.yaml", "images/dune",
                        "symbols/plain.tsv"] + (["Statements.v", "shape/Events.v", "shape/Shape.v", "shape/TrustBase.v"]
                                                if variant == "full" else [])
                self.assertEqual(listed, sorted(PROGRAM_DIR + "/" + f for f in want))
                images = t.read(PROGRAM_DIR + "/Images.v")
                self.assertIn("the one image", images)
                self.assertIn("Definition plain : Image := mkImage Plain.M.loaded_segments", images)
                self.assertIn("(:elf %{project_root}/projects/toy/bin/prog/toy)", t.read(PROGRAM_DIR + "/images/dune"))
                self.assertIn("(name OssFuzzTheorems.toy.prog)", t.read(PROGRAM_DIR + "/dune"))
                symbols_v = t.read(PROGRAM_DIR + "/Symbols.v")
                for name in ("c_entry", "b_entry", "_start"):
                    self.assertIn("Definition s_%s : Z := " % name, symbols_v)
                readme = t.read(PROGRAM_DIR + "/README.md")
                self.assertIn("| plain | `toy` | 1,160 | `%s` |" % ("98c116a12f9a5cc7527b346c404d13d118b867b8a03e30bec2"
                                                                     "7681392bc8bf36"), readme)

    def test_no_rendered_file_of_a_whole_program_names_the_fuzz_driver(self):
        for variant in ("bare", "full"):
            with tree() as t:
                program_tree(t, variant)
                rendered = rendered_of_the_unit(t)
                self.assertIn(PROGRAM_DIR + "/Symbols.v", rendered)
                self.assertIn("[prog](prog/)", rendered["projects/toy/README.md"])
                self.assertIn("toy\tprog\toss-verify", rendered["index/harnesses.tsv"])
                for rel, text in sorted(rendered.items()):
                    with self.subTest(variant=variant, file=rel):
                        self.assertEqual(DRIVER_WORDS.findall(text), [])

    def test_a_project_of_both_kinds_says_of_each_what_is_true_of_it(self):
        """A project page of fuzz targets alone is today's (generate's other tests hold it byte for byte); one that
        also has a whole program says of its fuzz targets what it always said, and of the whole program that it runs
        on its own: no line says that each binary has a driver or reads an input file.  Each block such a page takes
        is here: the table of harnesses with their checks, the build lines of both kinds after the harnesses' line, the
        run of both kinds, the coverage of both, and the source of the driver of the fuzz targets alone."""
        with tree() as t:
            before = t.read("projects/zlib/README.md")
            self.assertEqual(mixed_tree(t), 0, t.last_output)
            page = t.read("projects/zlib/README.md")
        self.assertIn("- Everywhere: static riscv64 compiled for RV64G, musl, clang 20.1.8 with `-Os -g`, and a small "
                      "driver that reads the input file", before)
        self.assertNotIn("- Everywhere:", page)
        self.assertIn("- Fuzz targets: static riscv64 compiled for RV64G, musl, clang 20.1.8 with `-Os -g`, and a "
                      "small driver that reads the input file", page)
        self.assertIn("- Whole programs (`prog`): static riscv64, compiled for RV64G with clang 20.1.8, each with one "
                      "build, plain, that runs on its own", page)
        self.assertIn("A fuzz target's binary is run as `<file> <input-file>` under qemu-user 10; a testcase needs the "
                      "six-byte header", page)
        self.assertNotIn("Each binary is run as", page)
        self.assertIn("A whole program (`prog`) runs on its own", page)
        self.assertIn("Of the fuzz targets OSS Verify builds and OSS-Fuzz does not run, statements cover 1 of 1. "
                      "OSS Verify builds 1 whole program of this project.", page)
        self.assertIn("- Harnesses: unmodified\n- Fuzz targets: ", page)
        self.assertIn("\n| [prog](prog/) | %s | none | 0 |\n" % yamlio.load_file(os.path.join(PROGRAM, "harness.yaml"))
                      ["summary"], page)
        self.assertIn("check each file against its SHA-256 in its `harness.yaml`. A fuzz target's binary", page)
        self.assertIn("the build scripts, and the source of the driver linked into the fuzz targets' binaries.", page)

    def test_the_dependency_file_changes_no_file_of_the_statement_folder(self):
        """The statement theory's dune file lists the model's theory by the statement folder alone (the deep review's
        H1): adding, then removing, the dependency file of the toy with a library and neither a shape file nor an
        until-stopped statement (lemmas) leaves each file of its statement folder that a proof pull request's check
        holds to its base (.github/scripts/pr/check-statements.sh: projects/<p>/<h>/{*.v,dune,images/dune}) as it
        was, while its library's dune file takes the model's theory; the toy with shape files (shapes), or with them
        and until-stopped statements (full), lists the theory in its statement theory's dune file."""
        def statement_folder(t):
            return {rel: t.read(rel) for rel in t.files()
                    if re.fullmatch(re.escape(PROGRAM_DIR) + r"/(?:[^/]+\.v|dune|images/dune)", rel)}
        with tree() as t:
            program_tree(t, "lemmas")
            before, lib = statement_folder(t), program_lib(t)
            self.assertIn(PROGRAM_DIR + "/dune", before)
            self.assertNotIn("GatewayModel", t.read(lib + "/dune"))
            with open(os.path.join(PROGRAM, "proofs", "lib", "dependencies.yaml"), encoding="utf-8") as f:
                t.write(lib + "/dependencies.yaml", f.read())
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertIn(" GatewayModel", t.read(lib + "/dune"))
            self.assertEqual(statement_folder(t), before)
            os.remove(t.path(lib, "dependencies.yaml"))
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertNotIn("GatewayModel", t.read(lib + "/dune"))
            self.assertEqual(statement_folder(t), before)
        for variant in ("shapes", "full"):
            with self.subTest(variant=variant), tree() as t:
                program_tree(t, variant)
                self.assertIn(" GatewayModel)", t.read(PROGRAM_DIR + "/dune"))


if __name__ == "__main__":
    unittest.main()
