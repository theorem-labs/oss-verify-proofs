"""oft generate: deterministic, complete, and checked; and the schemas under it."""
import ast
import hashlib
import io
import os
import re
import shutil
import unittest

from oft import (claims, facts, generate, layout, names, paths, port, render, rocq, rules, schema,
                 shapes, symbols, yamlio)
from oft.tests import test_classifier_images as ci
from oft.tests.helpers import (DFLT, NEW_NAMESPACE, OWN, OWN_YAML, PROGRAM_DIR, PROGRAM_FACT, PROGRAM_HARNESS,
                               PROGRAM_MODEL, PROGRAM_MODEL_FILES, PROGRAM_SHAPE, PROGRAM_SHAPE_FILES, SIB,
                               assert_rocq_bound, edit, errors, name_harness_model, name_project_model, program_tree,
                               pub_fixture, put_program_fact, rename_namespace, tree)
from oft.tests.test_fetch_check import name_own_model
from oft.tests.test_layout import old_layout_tree

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/release.yaml",
    "/theories/ClassifierShapes.v",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/stackprobe.c",
    "fixtures/lps-classifier-names-block.v",
    "fixtures/program/NOTICE",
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
    "fixtures/program/toy.stripped.hex.txt",
)
TEST_FOLDERS = (
    "/tools/oft/schemas",
    "/tools/oft/templates",
    "fixtures/findings",
    "fixtures/tree",
)
TEST_NAMED = (
    ".",
    "/.github",
    "/.github/scripts/pr/lint-binscan.sh",
    "/.github/scripts/pr/unread-tables-touched.sh",
    "/analyses",
    "/common",
    "/common/dune",
    "/dev",
    "/docs/statements.md",
    "/dune-project",
    "/projects",
    "/theories/Images.v",
    "/theories/Shapes.v",
    "/toolchain/allowed-axioms.txt",
    "/tools",
    "/tools/oft",
    "/tools/oft/ci/facts-review-gather",
    "/tools/oft/ci/pr-steps.sh",
    "/tools/oft/layout.py",
    "README.md",
    "fixtures",
)


class Rendering(unittest.TestCase):
    def test_deterministic(self):
        with tree() as a, tree() as b:
            ra = generate.render_all(facts.load(a.root))
            rb = generate.render_all(facts.load(b.root))
            self.assertEqual(ra, rb)
            self.assertEqual(generate.render_all(facts.load(a.root)), ra)

    def test_check_passes_on_a_rendered_tree(self):
        with tree() as t:
            self.assertEqual(t.generate(check=True), 0, t.last_output)

    def test_no_project_gets_an_opam_file(self):
        """The release ships no opam files (OSSV-798): render_all writes none, and dune-project still has the package
        of each available project with binaries, the projects that each had an opam file before."""
        with tree() as t:
            loaded = facts.load(t.root)
            out = generate.render_all(loaded)
            packaged = [proj.name for proj in loaded.available() if "assets" in proj.data]
            self.assertTrue(packaged)
            self.assertEqual([rel for rel in out if rel.endswith(".opam")], [])
            self.assertEqual([rel for rel in t.files() if rel.endswith(".opam")], [])
            for p in packaged:
                self.assertIn("(name %s)" % names.opam_package(loaded.opam_stem, p), out["dune-project"])
            self.assertEqual(t.generate(check=True), 0, t.last_output)

    def test_a_hand_edit_fails_the_check(self):
        with tree() as t:
            t.write("projects/zlib/checksum_fuzzer/Statements.v", "(* an edit *)\n", "a")
            self.assertEqual(t.generate(check=True), 1)
            self.assertIn("differs from its rendering", t.last_output)

    def test_a_facts_change_without_its_rendering_fails(self):
        with tree() as t:
            y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
            y["statements"]["asan_agrees"]["budgets"] = "standard"
            t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            self.assertEqual(t.generate(check=True), 1)
            self.assertIn("projects/zlib/checksum_fuzzer/Statements.v: differs", t.last_output)

    def test_a_stale_generated_file_fails(self):
        with tree() as t:
            t.write("projects/json/fuzzer-parse_bjdata/Characterise.v", "(* left over *)\n")
            self.assertEqual(t.generate(check=True), 1)
            self.assertIn("no longer produce", t.last_output)

    def test_a_distribution_header_edit_fails(self):
        with tree() as t:
            p = "projects/zlib/checksum_fuzzer/Distribution.v"
            t.write(p, t.read(p).replace("mean 4,096", "mean 4,097"))
            self.assertEqual(t.generate(check=True), 1)

    def test_bad_facts_render_nothing(self):
        with tree() as t:
            t.write("projects/zlib/project.yaml", "extra: 1\n", "a")
            self.assertEqual(t.generate(), 1)
            self.assertIn("nothing rendered", t.last_output)


class DistributionBody(unittest.TestCase):
    """generate fails a Distribution.v whose body does not define the weights its harness.yaml gives, each above 0.
    Each changed definition here follows a comment holding harness.yaml's, the one rules._distribution reads."""
    DIST = "projects/zlib/checksum_fuzzer/Distribution.v"
    HARNESS = "projects/zlib/checksum_fuzzer/harness.yaml"

    def defining(self, t, **weights):
        text = t.read(self.DIST)
        for name, value in weights.items():
            old = re.search(r"Definition %s : Q := \(\d+ # \d+\)%%Q\." % name, text).group(0)
            text = text.replace(old, "(* %s *)\nDefinition %s : Q := (%s)%%Q." % (old, name, value))
        t.write(self.DIST, text)

    # the record form's fs0 sentence, as claims.sentences gives it
    FS0 = "Definition fs0 := fst (Fs.migrate_image Fs.default_cwd [])"
    # the fixture body's text that the record form (claims.distribution_form, record=True) changes:
    # {name: (the first form's text, how often the body holds it, the record form's text)}
    RECORD = {"fs0": ("Definition fs0 : Fs.Fs := [(path, [])].", 1,
                      FS0 + ".\nDefinition input_key := Fs.legacy_abs Fs.default_cwd path."),
              "payload": ("file_geometric_prefix_argv1 hdr p prog envp0 fs0 path stdin0 ", 1,
                          "file_geometric_prefix hdr p (path_argv prog path) envp0 fs0 input_key stdin0 "),
              "argv_arity": ("envp0 fs0 path stdin0 [], m_argv_arity_each)", 2,
                             "envp0 fs0 input_key stdin0 [], m_argv_arity_each)"),
              "missing_file": ("(mkFinCore (path_argv prog path) envp0 [] stdin0, m_missing_file)", 1,
                               "(mkFinCore (path_argv prog path) envp0 fs0 stdin0, m_missing_file)")}

    def record_form(self, t, but=()):
        """Write the fixture's Distribution.v with its body in the record form but for the sentences but names, and
        return the body."""
        text = t.read(self.DIST)
        for name, (old, n, new) in self.RECORD.items():
            if name not in but:
                self.assertEqual(text.count(old), n, name)
                text = text.replace(old, new)
        t.write(self.DIST, text)
        return facts.split_distribution(text)[1]

    def test_harness_yaml_s_weights_pass(self):
        with tree() as t:
            body = facts.split_distribution(t.read(self.DIST))[1]
            self.assertIsNone(claims.distribution_body_error(body, t.yaml(self.HARNESS)))
            self.assertEqual(t.generate(check=True), 0, t.last_output)
            # a comment in the body changes a bound's fingerprint, which index/statements.tsv lists
            self.defining(t, m_payload="90 # 100")
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(t.generate(check=True), 0, t.last_output)

    def test_a_zero_weight_fails(self):
        with tree() as t:
            self.defining(t, m_payload="0 # 100")
            self.assertEqual(t.generate(check=True), 1)
            self.assertIn(self.DIST + ": its component weights 0, 1/50, 1/50, None, 3/50 are not harness.yaml's "
                          "components, each above 0", t.last_output)
        with tree() as t:
            t.write(self.DIST, t.read(self.DIST).replace("cd_lift cd.", "fun _ => 0%Q."))
            self.assertEqual(t.generate(check=True), 1)
            self.assertIn(self.DIST + ": it is not the form tools/oft/claims.py reads", t.last_output)

    def test_a_changed_weight_fails(self):
        with tree() as t:
            self.defining(t, m_payload="89 # 100", m_base="7 # 100")
            self.assertEqual(t.generate(check=True), 1)
            self.assertIn(self.DIST + ": its component weights 89/100, 1/50, 1/50, None, 7/100 are not harness.yaml's "
                          "components, each above 0", t.last_output)

    def test_the_record_form_s_values_are_checked(self):
        with tree() as t:
            self.record_form(t)
            self.defining(t, m_payload="89 # 100")
            self.assertEqual(t.generate(check=True), 1)
            self.assertIn(self.DIST + ": its component weights 89/100, 1/50, 1/50, None, 3/50 are not harness.yaml's "
                          "components, each above 0", t.last_output)
        with tree(render=False) as t:
            old = "Definition path : Fs.path :=\n  [ Z_to_bv 8 105;"
            body = self.record_form(t)
            self.assertEqual(body.count(old), 1)
            self.assertEqual(claims.distribution_body_error(body.replace(old, old.replace("105", "106")),
                                                            t.yaml(self.HARNESS)),
                             "prog, path or the third argv word is not harness.yaml's")

    def test_a_body_mixing_the_forms_fails(self):
        """A body follows one form whole; the message names where it departs from the form it follows longest."""
        with tree(render=False) as t:
            body = self.record_form(t, but=("payload",))
            self.assertEqual(claims.distribution_body_error(body, t.yaml(self.HARNESS)),
                             "it is not the form tools/oft/claims.py reads, from its sentence 24: %r" % (
                                 "Definition payload : CoreDistribution := file_geometric_prefix_argv1 hdr p prog "
                                 "envp0 fs0 path stdin0 p_nonneg p_le_1"))
        with tree(render=False) as t:
            body = self.record_form(t, but=("fs0",))
            self.assertEqual(claims.distribution_body_error(body, t.yaml(self.HARNESS)),
                             "it is not the form tools/oft/claims.py reads, from its sentence 23: %r" % (
                                 "Definition payload : CoreDistribution := file_geometric_prefix hdr p "
                                 "(path_argv prog path) envp0 fs0 input_key stdin0 p_nonneg p_le_1"))


# OSSV-976's kind doc, section 3(a): the Definition of an until-stopped statement from its harness.yaml entry: the
# unit's Shape.until_stopped applied to the halts budget, the entry's assumes as a Rocq list of cons and nil of
# TrustBase's parts, its property and its build's image; then, for each name of its also in order, a conjunct of that
# Definition of Shape applied to the same arguments but the property.  The rule tests compare with this text.
def by_rule_3a(name, entry):
    parts = "nil"
    for a in reversed(entry.get("assumes", [])):
        parts = "(cons TrustBase.%s %s)" % (a, parts)
    args, img = "Budgets.Standard.lim_source " + parts, "Images." + entry["builds"][0]
    return "\n".join(["Definition %s : Prop :=" % name,
                      "  Shape.until_stopped %s %s %s" % (args, entry["property"], img)]
                     + ["  /\\ Shape.%s %s %s" % (n, args, img) for n in entry.get("also", [])]) + "."


# The one sample of OSSV-976's kind doc the tests compare with: the Definition of section 3(d) at this version of the
# doc (Dispatch issue OSSV-976's artifact until-stopped-kind-md, version 7, lines 188-193), copied byte for byte, so
# that a later change of the sample is an edit of this test
KIND_DOC_VERSION = 7
KIND_DOC_3D = (
    "Definition plain_until_stopped_deadline : Prop :=\n"
    "  Shape.until_stopped Budgets.Standard.lim_source (cons TrustBase.openssl_contract (cons TrustBase.clock_advances "
    "nil)) GatewayModel.TraceProps.P_deadline Images.plain\n"
    "  /\\ Shape.no_crash Budgets.Standard.lim_source (cons TrustBase.openssl_contract (cons TrustBase.clock_advances "
    "nil)) Images.plain\n"
    "  /\\ Shape.own_objects Budgets.Standard.lim_source (cons TrustBase.openssl_contract (cons "
    "TrustBase.clock_advances nil)) Images.plain\n"
    "  /\\ Shape.within_budget Budgets.Standard.lim_source (cons TrustBase.openssl_contract (cons "
    "TrustBase.clock_advances nil)) Images.plain\n"
    "  /\\ Shape.closes_each_connection Budgets.Standard.lim_source (cons TrustBase.openssl_contract (cons "
    "TrustBase.clock_advances nil)) Images.plain.")


class StatementText(unittest.TestCase):
    def test_zlib_checksum_fuzzer(self):
        with tree() as t:
            s = t.read("projects/zlib/checksum_fuzzer/Statements.v")
        self.assertIn("Definition plain_halts : Prop :=\n  halts_within_budget Budgets.Standard.lim_source "
                      "Exits.ok_or_refused Images.plain.", s)
        self.assertIn("Definition plain_halts_may_fail : Prop :=\n  halts_may_fail Exits.any Images.plain.", s)
        self.assertIn("Definition asan_agrees : Prop :=\n  agrees Budgets.Asan.lim_source Budgets.Asan.lim_target "
                      "Images.plain Images.asan.", s)
        self.assertIn("Definition ubsan_agrees : Prop :=\n  agrees Budgets.Standard.lim_source "
                      "Budgets.Standard.lim_target Images.plain Images.ubsan.", s)
        self.assertIn("Definition asan_disagrees_at_most (b : Q) : Prop :=\n  disagrees_at_most Env.may_fail "
                      "Distribution.w Distribution.M Images.plain Images.asan b.", s)
        self.assertIn("From OssFuzzTheorems.zlib.checksum_fuzzer Require Images Distribution.", s)
        self.assertNotIn("Admitted", s)
        self.assertEqual(s.count("(*"), s.count("*)"))

    def test_a_statement_allows_status_78_only_beside_a_line_that_rejects_input(self):
        """The driver gives 78 for an input that the target turns away.  A statement that allowed it with no such line
        would say less than it seems to."""
        path, line = "projects/zlib/checksum_fuzzer/harness.yaml", "source/checksum_fuzzer.c:10-12"
        both = "exits include 78 exactly when the harness lists rejects"
        for exits, where, said in (([0, 2, 78], line, None), ([0, 2, 78], None, both), ([0, 2], line, both),
                                   ([0, 2, 78], "source/nope.c:1", "rejects[0].where names source/nope.c"),
                                   ([0, 2, 78], "source/checksum_fuzzer.c:9000", "rejects[0].where runs past the end")):
            with self.subTest(exits=exits, where=where), tree() as t:
                y = t.yaml(path)
                if where:
                    y["rejects"] = [{"where": where, "what": "A short input is returned 1."}]
                for s in y["statements"].values():
                    if isinstance(s.get("exits"), list):
                        s["exits"] = exits
                t.put_yaml(path, y)
                self.assertEqual(t.generate(), 1 if said else 0, t.last_output)
                self.assertIn(said or "", t.last_output)

    def test_characterise_and_images(self):
        with tree() as t:
            c = t.read("projects/zlib/checksum_fuzzer/Characterise.v")
            i = t.read("projects/zlib/checksum_fuzzer/Images.v")
            d = t.read("projects/zlib/checksum_fuzzer/images/dune")
        self.assertIn("Definition asan_classifies (C : Image) : Prop :=\n  classifies Env.may_fail Images.plain "
                      "Images.asan C.", c)
        self.assertIn("Lemma asan_ubsan_wf : image_wf asan_ubsan.", i)
        self.assertIn("(targets Plain.v Plain_seg_000.hex Plain_seg_001.hex Plain_seg_002.hex Plain_seg_003.hex)", d)

    def test_chunked_segments(self):
        self.assertEqual(claims.hex_targets("Plain", [1, 2]),
                         ["Plain_seg_000.hex", "Plain_seg_001_chunk_000.hex", "Plain_seg_001_chunk_001.hex"])

    def test_a_harness_name_that_is_not_an_identifier(self):
        with tree() as t:
            s = t.read("projects/json/fuzzer-parse_bjdata/Statements.v")
            dune = t.read("projects/json/fuzzer-parse_bjdata/dune")
        self.assertIn("(name OssFuzzTheorems.json.fuzzer_parse_bjdata)", dune)
        self.assertIn("agrees_in_abort_modelled Env.alloc_forced_only Budgets.Asan.lim_source", s)

    def test_a_withheld_statement_is_listed_not_stated(self):
        with tree() as t:
            s = t.read("projects/zlib/api-driver/Statements.v")
            r = t.read("projects/zlib/api-driver/README.md")
        self.assertIn("(* asan_ubsan_agrees: withheld; see README.md. *)", s)
        self.assertNotIn("Definition asan_ubsan_agrees", s)
        self.assertIn("withheld: not in this release yet", r)
        self.assertNotIn("disclosure", r)

    def test_text_is_safe_inside_a_rocq_comment(self):
        with tree() as t:
            y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
            y["summary"] = 'Says "hi" (* and *) leaves.'
            t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            self.assertEqual(t.generate(), 0, t.last_output)
            s = t.read("projects/zlib/checksum_fuzzer/Statements.v")
        self.assertNotIn('"hi"', s)
        self.assertIn("( * and * )", s)

    def test_a_counterexample_that_exits_does_not_refute_agreement(self):
        with tree() as t:
            y = t.yaml("counterexamples/json/fuzzer-parse_bjdata/plain_halts/expect.yaml")
            y["observed"] = {"build": "plain", "exit": 77}
            t.put_yaml("counterexamples/json/fuzzer-parse_bjdata/plain_halts/expect.yaml", y)
            st = {s.id: s.status for s in facts.load(t.root).statements()}
        self.assertEqual(st["json/fuzzer-parse_bjdata/plain_halts"], "counterexample")
        self.assertEqual(st["json/fuzzer-parse_bjdata/asan_agrees"], "suspected-false")

    def test_fingerprints_ignore_docstrings_but_not_bytes(self):
        with tree() as t:
            before = {s.id: s.fingerprint for s in facts.load(t.root).statements()}
            y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
            y["summary"] = "A different summary."
            t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            self.assertEqual(before, {s.id: s.fingerprint for s in facts.load(t.root).statements()})
            y["builds"]["plain"]["sha256"] = "0" * 63 + "a"
            t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            after = {s.id: s.fingerprint for s in facts.load(t.root).statements()}
        changed = sorted(k for k in before if before[k] != after[k])
        self.assertIn("zlib/checksum_fuzzer/plain_halts", changed)
        self.assertNotIn("zlib/checksum_fuzzer/ubsan_halts", changed)

    def toy_statements(self, t, change=None):
        """The toy's Statements.v, the toy (full) with change applied to its harness.yaml's statements first."""
        program_tree(t, "full")
        if change:
            edit(t, PROGRAM_HARNESS, lambda y: change(y["statements"]))
            self.assertEqual(t.generate(), 0, t.last_output)
        return t.read(PROGRAM_DIR + "/Statements.v")

    def test_an_until_stopped_statement_renders_by_the_rule_of_section_3a(self):
        """Each until-stopped entry of the toy's harness.yaml renders as the rule of OSSV-976's kind doc, section
        3(a), gives it from the entry's fields (by_rule_3a), with the name section 3(g) gives: plain_until_stopped_toy,
        with no assumes and no also, and plain_until_stopped_deadline, with both.  The rule's text, not a sample of the
        doc."""
        with tree() as t:
            text = self.toy_statements(t)
            entries = {n: s for n, s in t.yaml(PROGRAM_HARNESS)["statements"].items() if s["kind"] == "until-stopped"}
        self.assertEqual(sorted(entries), ["plain_until_stopped_deadline", "plain_until_stopped_toy"])
        for name, entry in sorted(entries.items()):
            with self.subTest(name=name):
                self.assertEqual(name, "plain_until_stopped_" + entry["property"].rsplit(".", 1)[1][len("P_"):].lower())
                self.assertIn(by_rule_3a(name, entry), definitions(text))

    def test_the_deadline_statement_matches_kind_doc_v7_section_3d(self):
        """The one sample check: the toy's plain_until_stopped_deadline, the entry of section 3(d) of OSSV-976's kind
        doc, renders byte for byte as the Definition of that section at KIND_DOC_VERSION (its lines 188-193), with its
        four also conjuncts in list order and its two assumes as a list of cons and nil."""
        self.assertEqual(KIND_DOC_VERSION, 7)
        with tree() as t:
            text = self.toy_statements(t)
        self.assertIn(KIND_DOC_3D, definitions(text))

    def test_the_requires_lines_of_the_shape_modules_and_the_property(self):
        """Statements.v requires, after Images, the unit's shape modules its until-stopped statements name, Shape, and
        TrustBase while one assumes a part of the trust base, and the modules of the model their properties name, in
        order; with no until-stopped statement, neither line, as a fuzz target's Statements.v has neither."""
        images = "From OssFuzzTheorems.toy.prog Require Images.\n"
        shape = "From OssFuzzTheorems.toy.prog.shape Require "
        cases = (
            (None, shape + "Shape TrustBase.\nFrom GatewayModel Require TraceProps.\n\n"),
            (lambda s: s.pop("plain_until_stopped_deadline"),
             shape + "Shape.\nFrom GatewayModel Require TraceProps.\n\n"),
            (lambda s: s["plain_until_stopped_deadline"].update(property="GatewayModel.Trace.P_deadline"),
             shape + "Shape TrustBase.\nFrom GatewayModel Require Trace TraceProps.\n\n"),
            (lambda s: [s.pop(n) for n in ("plain_until_stopped_toy", "plain_until_stopped_deadline")], "\n"))
        for change, after in cases:
            with self.subTest(after=after), tree() as t:
                text = self.toy_statements(t, change)
                self.assertIn(images + after + "(** ** ", text)
        with tree() as t:
            self.assertIn("From OssFuzzTheorems.zlib.checksum_fuzzer Require Images Distribution.\n\n(** ** ",
                          t.read("projects/zlib/checksum_fuzzer/Statements.v"))


class LiveCode(unittest.TestCase):
    """`live: code`: a trap check that prints no text, found in the binary by its code (docs/facts.md, "A check").
    It counts as confirmed in the binary wherever a `live: true` check counts: its marker, the statements it binds,
    the project page's checks summary and checks.tsv."""

    H = "projects/zlib/checksum_fuzzer/harness.yaml"
    S = "projects/zlib/checksum_fuzzer/Statements.v"
    ALL = (0, 1, 2)   # the fixture's three checks, each stops_with: assert and live: true

    def code(self, t, *which, unknown=()):
        """Make the fixture's checks numbered which trap checks found by their code (stops_with: trap, live: code),
        and those numbered unknown live: unknown, then render the tree."""
        y = t.yaml(self.H)
        for i in which:
            y["checks"][i].update(stops_with="trap", live="code")
        for i in unknown:
            y["checks"][i]["live"] = "unknown"
        t.put_yaml(self.H, y)
        self.assertEqual(t.generate(), 0, t.last_output)

    def test_every_value_of_live_has_a_marker_and_a_column_word(self):
        values = schema.load_schema("harness")["defs"]["check"]["fields"]["live"]["values"]
        self.assertEqual(set(values), set(generate.LIVE_WORDS))
        self.assertEqual(set(values), set(generate.TEXT_IN_BINARY))

    def test_a_code_check_is_marked_as_a_text_check_is(self):
        self.assertEqual(generate.LIVE_WORDS["code"], "confirmed in the binary")
        self.assertEqual(generate.LIVE_WORDS[True], "confirmed in the binary")
        with tree() as t:
            self.code(t, 0)
            readme = t.read("projects/zlib/checksum_fuzzer/README.md")
            s = " ".join(t.read(self.S).split())
        line = next(x for x in readme.splitlines() if x.startswith("- For every full chunk"))
        self.assertTrue(line.endswith("): a trap; confirmed in the binary."), line)
        self.assertIn("(a) For every full chunk the CRC-32 combine law holds. [a trap; confirmed in the binary]", s)

    def test_a_code_check_binds_where_a_true_check_binds(self):
        with tree() as t:
            y = t.yaml(self.H)
            halts = [st for st in y["statements"].values() if st["kind"] == "halts"]
            self.assertTrue(halts)
            for st in halts:
                for c in y["checks"]:
                    code = shapes.binds(dict(c, live="code", stops_with="trap"), st, y)
                    self.assertEqual(code, shapes.binds(dict(c, live=True, stops_with="trap"), st, y), st)
                    self.assertTrue(code, st)
                    self.assertFalse(shapes.binds(dict(c, live="unknown", stops_with="trap"), st, y), st)
            self.code(t, *self.ALL)
            s = t.read(self.S)
        doc = s[:s.index("Definition plain_halts :")]
        doc = " ".join(doc[doc.rindex("(**"):].split())
        self.assertIn("Checks (a), (b) and (c) each end the process when they fail, which this statement excludes, "
                      "so a proof establishes them", doc)

    def test_the_project_page_counts_code_checks_as_confirmed(self):
        for which, unknown, words in ((self.ALL, (), "all confirmed in the binary"),
                                      ((0,), (2,), "2 confirmed in the binary")):
            with self.subTest(code=which, unknown=unknown), tree() as t:
                self.code(t, *which, unknown=unknown)
                row = next(x for x in t.read("projects/zlib/README.md").splitlines()
                           if x.startswith("| [checksum_fuzzer]"))
                self.assertIn("| 3 checks (algebraic, differential; %s) |" % words, row)

    def test_the_checks_analysis_writes_code(self):
        with tree() as t:
            self.code(t, 0)
            lines = t.read("analyses/harness-checks/checks.tsv").splitlines()
        head = lines[0].split("\t")
        rows = [dict(zip(head, x.split("\t"))) for x in lines[1:]]
        mine = [r for r in rows if (r["project"], r["harness"]) == ("zlib", "checksum_fuzzer")]
        self.assertEqual([r["text_in_binary"] for r in mine], ["code", "yes", "yes"])
        self.assertEqual([r["binds"] for r in mine], ["halts"] * 3)


class Shapes(unittest.TestCase):
    def st(self, **kw):
        base = {"kind": "agreement", "builds": ["plain", "asan"], "reading": "may-fail", "budgets": "asan"}
        base.update(kw)
        return base

    def test_the_size_grammar_is_the_project_schema_s(self):
        self.assertEqual(shapes.SIZE.pattern, schema.load_schema("project")["defs"]["size"]["pattern"])

    def test_every_agreement_shape(self):
        want = {("may-fail", "error", "rv64g"): "agrees", ("may-fail", "signal", "rv64g"): "agrees_abort_modelled",
                ("alloc-forced-only", "error", "rv64g"): "agrees_in",
                ("alloc-forced-only", "signal", "rv64g"): "agrees_in_abort_modelled",
                ("may-fail", "error", "rv64gc"): "agrees_rv64gc",
                ("may-fail", "signal", "rv64gc"): "agrees_abort_modelled_rv64gc",
                ("alloc-forced-only", "error", "rv64gc"): "agrees_in_rv64gc"}
        for (reading, abort, machine), name in want.items():
            self.assertEqual(shapes.shape_name(self.st(reading=reading, abort=abort, machine=machine),
                                               distribution=False), name)

    def test_combinations_with_no_shape_are_refused(self):
        for bad in (self.st(reading="alloc-forced-only", abort="signal", machine="rv64gc"),
                    self.st(reading="budget"), self.st(budgets=None),
                    {"kind": "halts", "builds": ["asan"], "reading": "budget", "exits": [0, 1]},
                    {"kind": "halts", "builds": ["asan"], "reading": "alloc-forced-only", "exits": "any"},
                    {"kind": "bound", "builds": ["plain", "asan"], "reading": "may-fail", "abort": "signal"}):
            bad = {k: v for k, v in bad.items() if v is not None}
            with self.assertRaises(shapes.ShapeError):
                shapes.term(bad, distribution=False)

    def test_rv64gc_input_set_shapes(self):
        st = {"kind": "decidability", "builds": ["plain", "asan"], "reading": "may-fail", "machine": "rv64gc"}
        self.assertEqual(shapes.shape_name(st, distribution=False), "agreement_decidable_rv64gc")

    HALTS = {"kind": "halts", "builds": ["plain"], "reading": "budget", "exits": [0, 2]}
    READ = {"failure_handlers": "none"}   # a harness whose linked code was read and installs no failure handler

    def test_binding(self):
        halts = self.HALTS
        check = {"stops_with": "exit", "exit_status": 1, "exit_reaches_guard": True, "live": True}
        self.assertTrue(shapes.binds(check, halts, self.READ))
        # the process ends with 77 whatever argument the source passes, so exit_status does not decide this
        self.assertTrue(shapes.binds(dict(check, exit_status=2), halts, self.READ))
        self.assertTrue(shapes.binds(dict(check, exit_status=-1), halts, self.READ))
        self.assertFalse(shapes.binds(check, dict(halts, exits=[0, 2, 77]), self.READ))
        self.assertFalse(shapes.binds(dict(check, live="unknown"), halts, self.READ))
        self.assertFalse(shapes.binds({"stops_with": "print-only", "live": True}, halts, self.READ))

    def test_an_exit_that_does_not_reach_the_guard_binds_nothing(self):
        """An exit() outside a call of the fuzz target, in LLVMFuzzerInitialize say, is not 77, so the statement
        does not prove the check (docs/running.md, "What status 77 needs")."""
        check = {"stops_with": "exit", "exit_status": 1, "live": True}
        for guard in (False, "unknown"):
            self.assertFalse(shapes.binds(dict(check, exit_reaches_guard=guard), self.HALTS, self.READ), guard)
        self.assertFalse(shapes.binds(check, self.HALTS, self.READ))  # the fact left out binds nothing either

    def test_a_failure_handler_present_or_not_read_binds_nothing(self):
        """A signal handler, a terminate handler, a panic hook or a later exit handler that linked code installs can
        end a failed check with a status the statement allows (docs/facts.md, "Failure handlers"), so every stop
        kind binds only when the harness's failure_handlers is none; absent is unknown."""
        checks = [{"stops_with": s, "live": True} for s in ("abort", "assert", "trap", "throw", "panic", "raise", "fail")]
        checks.append({"stops_with": "exit", "exit_status": 1, "exit_reaches_guard": True, "live": True})
        for check in checks:
            self.assertTrue(shapes.binds(check, self.HALTS, self.READ), check)
            for harness in ({"failure_handlers": "present"}, {"failure_handlers": "unknown"}, {}):
                self.assertFalse(shapes.binds(check, self.HALTS, harness), (check, harness))

    def test_a_rust_panic_is_an_exit_with_status_79(self):
        panic = {"stops_with": "panic", "live": True}
        halts = self.HALTS
        self.assertTrue(shapes.binds(panic, halts, self.READ))
        self.assertFalse(shapes.binds(panic, dict(halts, reading="may-fail", exits="any"), self.READ))
        self.assertFalse(shapes.binds(panic, dict(halts, exits=[0, 2, 79]), self.READ))

    def test_an_uncaught_python_exception_is_an_exit_with_status_79(self):
        raised = {"stops_with": "raise", "live": True}
        halts = self.HALTS
        self.assertTrue(shapes.binds(raised, halts, self.READ))
        self.assertFalse(shapes.binds(raised, dict(halts, reading="may-fail", exits="any"), self.READ))
        self.assertFalse(shapes.binds(raised, dict(halts, exits=[0, 2, 79]), self.READ))
        self.assertFalse(shapes.binds(dict(raised, live="unknown"), halts, self.READ))

    def test_a_failing_go_fuzz_test_is_an_exit_with_status_79(self):
        failed = {"stops_with": "fail", "live": True}
        halts = self.HALTS
        self.assertTrue(shapes.binds(failed, halts, self.READ))
        self.assertFalse(shapes.binds(failed, dict(halts, reading="may-fail", exits="any"), self.READ))
        self.assertFalse(shapes.binds(failed, dict(halts, exits=[0, 2, 79]), self.READ))
        self.assertFalse(shapes.binds(dict(failed, live="unknown"), halts, self.READ))

    UNTIL = {"kind": "until-stopped", "builds": ["plain"], "reading": "may-fail",
             "property": "GatewayModel.TraceProps.P_deadline"}
    ALSO = ["no_crash", "own_objects", "within_budget", "closes_each_connection"]

    def test_each_also_name_is_one_conjunct_in_list_order(self):
        """shapes.term renders an until-stopped entry with zero, one and four also names, and the four in another
        order, as the rule of section 3(a) gives it (by_rule_3a): one conjunct `/\\ Shape.<name>` a name, in the list's
        order, after Shape.until_stopped."""
        for also in ([], self.ALSO[:1], self.ALSO, list(reversed(self.ALSO))):
            with self.subTest(also=also):
                entry = dict(self.UNTIL, also=also) if also else dict(self.UNTIL)
                params, body = shapes.term(entry, distribution=False)
                self.assertEqual(params, "")
                self.assertEqual("Definition s : Prop :=\n  %s." % body, by_rule_3a("s", entry))
                conjuncts = body.split("\n  /\\ ")
                self.assertEqual([c.split()[0] for c in conjuncts],
                                 ["Shape.until_stopped"] + ["Shape." + n for n in also])

    def test_assumes_renders_as_nil_or_cons_in_list_order(self):
        """Statements.v opens no list_scope, so assumes renders as nil or as cons cells of TrustBase's parts, in the
        list's order, in Shape.until_stopped and in each conjunct alike: zero, one and two names, and the two in the
        other order, each with zero, one and four also names."""
        want = {(): "nil", ("openssl_contract",): "(cons TrustBase.openssl_contract nil)",
                ("openssl_contract", "clock_advances"):
                    "(cons TrustBase.openssl_contract (cons TrustBase.clock_advances nil))",
                ("clock_advances", "openssl_contract"):
                    "(cons TrustBase.clock_advances (cons TrustBase.openssl_contract nil))"}
        for assumes, parts in want.items():
            for also in ([], self.ALSO[:1], self.ALSO):
                with self.subTest(assumes=assumes, also=also):
                    entry = dict(self.UNTIL, assumes=list(assumes), also=also)
                    body = shapes.term(entry, distribution=False)[1]
                    self.assertEqual("Definition s : Prop :=\n  %s." % body, by_rule_3a("s", entry))
                    conjuncts = body.split("\n  /\\ ")
                    self.assertEqual(len(conjuncts), 1 + len(also))
                    for c in conjuncts:
                        self.assertIn(" Budgets.Standard.lim_source %s " % parts, c)

    def test_every_field_a_halts_statement_has_is_refused_on_until_stopped(self):
        """The fields of the other kinds that choose their text have no meaning for an until-stopped statement, so
        each is refused, naming it (OSSV-976's kind doc, section 3(a)); and its own fields are refused on the other
        kinds."""
        values = {"exits": "any", "budgets": "standard", "abort": "error", "machine": "rv64g", "twin": "any-exit",
                  "classifier": "a", "originals": "published", "binds_checks": False,
                  "instance": {"file": "input.bin", "sha256": "ab" * 32, "bytes": 6, "path": "reaches-harness"}}
        self.assertEqual(sorted(values), sorted(shapes.UNTIL_STOPPED_REFUSED))
        for field, value in values.items():
            with self.subTest(field=field):
                with self.assertRaisesRegex(shapes.ShapeError, "^an until-stopped statement takes no %s$" % field):
                    shapes.term(dict(self.UNTIL, **{field: value}), distribution=False)
        halts = {"kind": "halts", "builds": ["plain"], "reading": "may-fail", "exits": "any"}
        for field, value in (("property", self.UNTIL["property"]), ("assumes", []), ("also", self.ALSO)):
            with self.subTest(field=field):
                with self.assertRaisesRegex(shapes.ShapeError, "^%s applies to until-stopped statements only$" % field):
                    shapes.term(dict(halts, **{field: value}), distribution=False)
        for bad, why in ((dict(self.UNTIL, builds=["plain", "plain"]), "builds names 2 builds"),
                         (dict(self.UNTIL, reading="budget"), "^reading: an until-stopped statement is read may-fail"),
                         ({k: v for k, v in self.UNTIL.items() if k != "property"}, "names its property")):
            with self.subTest(why=why):
                with self.assertRaisesRegex(shapes.ShapeError, why):
                    shapes.term(bad, distribution=False)


class Names(unittest.TestCase):
    def test_the_until_stopped_names(self):
        """The name of an until-stopped statement is <build>_until_stopped_<p>, <p> the last segment of its property
        less a leading P_, in lower case: the eight names of the table of OSSV-976's kind doc, section 3(g).  Like any
        name but an agreement's or a halts statement's, it gives no builds (names.statement_builds)."""
        table = {"P_schema": "plain_until_stopped_schema", "P_items": "plain_until_stopped_items",
                 "P_request_monitor": "plain_until_stopped_request_monitor",
                 "P_reply_monitor": "plain_until_stopped_reply_monitor",
                 "P_credential": "plain_until_stopped_credential", "P_deadline": "plain_until_stopped_deadline",
                 "P_policy": "plain_until_stopped_policy", "P_failover": "plain_until_stopped_failover"}
        for prop, name in table.items():
            with self.subTest(prop=prop):
                got = names.statement_name("until-stopped", ["plain"], "may-fail",
                                           property="GatewayModel.TraceProps." + prop)
                self.assertEqual(got, name)
                self.assertIsNone(names.statement_builds(got))
        self.assertEqual(names.statement_name("until-stopped", ["plain"], "may-fail", property="M.N.Ok_Schema"),
                         "plain_until_stopped_ok_schema")
        with self.assertRaises(ValueError):
            names.statement_name("until-stopped", ["plain"], "may-fail")



class Kinds(unittest.TestCase):
    """R10's "the statement kind" as a class (OSSV-980, plan section 7): each kind of the schema's enum has its entry in
    each registry a statement kind needs, so a kind the schema gains fails here until every registry has it."""
    maxDiff = None

    # a statement of each kind, with the fields its kind needs; the inventory holds this table to the schema's enum
    SAMPLES = {
        "halts": {"kind": "halts", "builds": ["plain"], "reading": "budget", "exits": [0, 2]},
        "agreement": {"kind": "agreement", "builds": ["plain", "asan"], "reading": "may-fail", "budgets": "asan"},
        "bound": {"kind": "bound", "builds": ["plain", "asan"], "reading": "may-fail"},
        "decidability": {"kind": "decidability", "builds": ["plain", "asan"], "reading": "may-fail"},
        "classifier-total": {"kind": "classifier-total", "builds": ["plain", "asan"], "classifier": "a"},
        "classifier-sound": {"kind": "classifier-sound", "builds": ["plain", "asan"], "reading": "may-fail",
                             "classifier": "a", "originals": "published"},
        "classifier-maybe": {"kind": "classifier-maybe", "builds": ["plain", "asan"], "classifier": "a"},
        "classifier-bound": {"kind": "classifier-bound", "builds": ["plain", "asan"], "classifier": "a"},
        "until-stopped": {"kind": "until-stopped", "builds": ["plain"], "reading": "may-fail",
                          "property": "GatewayModel.TraceProps.P_toy"},
    }
    # a run of the plain build that aborts on one byte, nothing refused: what a witness records
    WITNESS = {"build": "plain", "input_hex": "00", "outcome": "abort", "runner": "qemu-riscv64 10.0.11"}

    @staticmethod
    def blocks(template, prefix, kind):
        """The blocks of template for kind: prefix + the kind, alone or with a variant after an underscore, the kind
        written with its hyphens or with underscores."""
        heads = {prefix + kind, prefix + kind.replace("-", "_")}
        return sorted(b for b in render.blocks(template) if b in heads or any(b.startswith(x + "_") for x in heads))

    def test_every_kind_has_every_registry_entry(self):
        """For each kind of schemas/harness.yaml's statement kind enum: its place in the order of a harness's statements
        (generate.KIND_ORDER), its name (names.statement_name), its Rocq text (shapes.term), its blocks of
        Statements.v.tmpl (the section title, the doc comment), of harness-README.md.tmpl (the row's line) and of
        project-README.md.tmpl (the family), its sentence of a harness with no check (generate.NO_CHECK_CLAIMS),
        whether one run refutes it (rules.WITNESS_KINDS, else witness_problems says it takes no witness) and its
        instance form (shapes.instance_type, or a refusal that says it has none).  Each missing entry is listed."""
        enum = schema.load_schema("harness")["defs"]["statement"]["fields"]["kind"]["values"]
        self.assertEqual(sorted(enum), sorted(self.SAMPLES))
        no_check = {k for k, _ in generate.NO_CHECK_CLAIMS}
        harness = {"builds": {b: {"file": "h." + b} for b in ("plain", "asan")}}
        missing = []
        for kind, st in sorted(self.SAMPLES.items()):
            if kind not in generate.KIND_ORDER:
                missing.append((kind, "generate.KIND_ORDER"))
            try:
                names.statement_name(kind, st["builds"], st.get("reading"), st.get("classifier"),
                                     property=st.get("property"))
            except (KeyError, ValueError, TypeError):
                missing.append((kind, "names.statement_name"))
            try:
                for distribution in (False, True):
                    shapes.term(st, distribution=distribution)
            except (shapes.ShapeError, KeyError):
                missing.append((kind, "shapes.term"))
            for template, prefix in (("Statements.v.tmpl", "title_"), ("Statements.v.tmpl", "doc_"),
                                     ("harness-README.md.tmpl", "line_"), ("project-README.md.tmpl", "family_")):
                if not self.blocks(template, prefix, kind):
                    missing.append((kind, "%s %s" % (template, prefix)))
            if ("classifier" if kind in shapes.CLASSIFIER_KINDS else kind) not in no_check:
                missing.append((kind, "generate.NO_CHECK_CLAIMS"))
            problems = rules.witness_problems(dict(st, status="witnessed-false", witness=self.WITNESS), harness)
            if not (kind in rules.WITNESS_KINDS and not problems) and not any(kind in p for p in problems):
                missing.append((kind, "the witness decision"))
            try:
                shapes.instance_type(st)
            except shapes.ShapeError as e:
                if "has no instance form" not in str(e):
                    missing.append((kind, "shapes.instance_type"))
        self.assertEqual(missing, [])


class Code(unittest.TestCase):
    """rocq.code: what a fingerprint hashes of theories/Shapes.v and theories/Images.v."""

    def test_comments_and_blanks(self):
        self.assertEqual(rocq.code("(** doc (* nested *) *)\nDefinition  a :=\n\t0. (* end *)\n"), "Definition a := 0.")
        self.assertEqual(rocq.code("a (*c*) b\r\n(*d*)(*e*)c"), "a b c")
        self.assertNotEqual(rocq.code("a (*c*) b"), rocq.code("ab"))

    def test_a_comment_bracket_inside_a_token_is_code(self):
        """Rocq takes a declared token such as `tok(*` whole, so `tok(* 0 *)` and `tok(* 1 *)` are different code."""
        self.assertNotEqual(rocq.code("Definition t := tok(* 0 *)."), rocq.code("Definition t := tok(* 1 *)."))
        self.assertEqual(rocq.code('x."(*" "y"(* z *)'), 'x."(*" "y"(* z *)')
        self.assertEqual(rocq.code("x (* 0 *)."), rocq.code("x (* 1 *)."))

    def test_only_rocqs_blanks_are_layout(self):
        self.assertNotEqual(rocq.code("a\fb"), rocq.code("a b"))
        self.assertEqual(rocq.code("a \t\r\n b"), "a b")

    def test_a_carriage_return_in_a_string_is_code(self):
        def code(t, rel):
            return facts.code_sha256(t.path(rel), names.NAMESPACE_DEFAULT)

        with tree(render=False) as t:
            t.write("lf.v", 'Definition s := "a\nb".\n')
            t.write("crlf.v", 'Definition s := "a\r\nb".\r\n')
            self.assertNotEqual(code(t, "lf.v"), code(t, "crlf.v"))
            t.write("crlf.v", 'Definition s := "a\nb".\r\n')
            self.assertEqual(code(t, "lf.v"), code(t, "crlf.v"))

    def test_strings_are_code(self):
        self.assertEqual(rocq.code('Definition s := "(*  ""x""  *)".'), 'Definition s := "(*  ""x""  *)".')
        self.assertEqual(rocq.code('(* "*)" *) a'), "a")
        self.assertNotEqual(rocq.code('Definition s := "a  b".'), rocq.code('Definition s := "a b".'))

    def test_edges(self):
        """`(*)` opens a comment, a stray `*)` is code, an unterminated comment runs to the end (Rocq rejects the
        file), and an unterminated string stays as it is."""
        self.assertEqual(rocq.code("a (*) b *) c"), "a c")
        self.assertEqual(rocq.code("a *) b"), "a *) b")
        self.assertEqual(rocq.code("a (* b"), "a")
        self.assertEqual(rocq.code('a "b c'), 'a "b c')

    def test_a_crlf_distribution_header_splits_like_an_lf_one(self):
        self.assertEqual(facts.split_distribution("(** h *)\r\nDefinition a := 0.\r\n")[1], "Definition a := 0.\r\n")
        self.assertEqual(facts.split_distribution("(** h *)\nDefinition a := 0.\n")[1], "Definition a := 0.\n")


class Fingerprints(unittest.TestCase):
    """A statement's fingerprint hashes the code of theories/Shapes.v and theories/Images.v, not their bytes."""
    SHAPES = ('(** * The shapes\n\n    Prose (* nested *) about them. *)\nDefinition tag : string := "(* not a comment".\n'
              "Definition halts (x : nat) : Prop :=\n  x = 0.\n")

    def edited(self, rel, edit):
        """Every statement's fingerprint, before and after rel goes from SHAPES to edit(SHAPES)."""
        with tree() as t:
            t.write(rel, self.SHAPES)
            before = {s.id: s.fingerprint for s in facts.load(t.root).statements() if s.fingerprint}
            t.write(rel, edit(self.SHAPES))
            after = {s.id: s.fingerprint for s in facts.load(t.root).statements() if s.fingerprint}
        self.assertTrue(before)
        self.assertEqual(sorted(before), sorted(after))
        return before, after

    def test_a_comment_edit_changes_none(self):
        for rel in ("theories/Shapes.v", "theories/Images.v"):
            before, after = self.edited(rel, lambda s: s.replace("about them", "about (* the *) shapes") + "(* end *)\n")
            self.assertEqual(before, after, rel)

    def test_a_layout_edit_changes_none(self):
        before, after = self.edited("theories/Shapes.v", lambda s: s.replace(":=\n  x = 0.", ":=   x\t= 0.\n\n"))
        self.assertEqual(before, after)

    def test_a_comment_bracket_in_a_string_opens_no_comment(self):
        before, after = self.edited("theories/Shapes.v", lambda s: s.replace("x = 0", "x = 1"))
        self.assertTrue(all(before[k] != after[k] for k in before))

    def test_a_string_literal_is_code(self):
        before, after = self.edited("theories/Shapes.v", lambda s: s.replace("not a comment", "not  a comment"))
        self.assertTrue(all(before[k] != after[k] for k in before))

    def test_a_carriage_return_in_a_distribution_string_is_hashed(self):
        bound, dist = "zlib/checksum_fuzzer/asan_disagrees_at_most", "projects/zlib/checksum_fuzzer/Distribution.v"
        with tree() as t:
            text = t.read(dist)
            seen = set()
            for literal in ('"a\nb"', '"a\r\nb"'):
                t.write(dist, text + "Definition s := %s.\n" % literal)
                seen.add(next(s.fingerprint for s in facts.load(t.root).statements() if s.id == bound))
        self.assertEqual(len(seen), 2)

    def test_a_carriage_return_in_distribution_v_s_body_survives_generate_then_check(self):
        dist = "projects/zlib/checksum_fuzzer/Distribution.v"
        with tree() as t:
            t.write(dist, t.read(dist) + '(* a\rb *)\n')
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(t.generate(check=True), 0, t.last_output)

    def test_a_statement_hashes_the_version_of_its_project_s_model(self):
        """OSSV-769: a statement is stated in its project's model.  The fingerprint's `semantics` line holds the
        version of the model json's project.yaml names, `x`, and release.yaml's for zlib, which names none.  A model
        of release.yaml's version at another commit, as curl's (`unreleased` both), moves no fingerprint: oft
        revisions says that the model changed (model-changed)."""
        with tree() as t:
            before = fingerprints(t)
            name_own_model(t, "json")
            self.assertEqual(fingerprints(t), before)
            name_own_model(t, "json", version="x")
            loaded = facts.load(t.root)
            self.assertEqual(loaded.errors, [])
            digests = {f: facts.code_sha256(t.path(f), loaded.namespace) for f in facts.THEORIES}
            release = t.yaml("release.yaml")["semantics"]["version"]
            self.assertNotEqual(release, "x")
            stated = [st for st in loaded.statements() if st.fingerprint]
            self.assertEqual({st.harness.project.name for st in stated}, {"json", "zlib"})
            for st in stated:
                version = "x" if st.harness.project.name == "json" else release
                self.assertEqual(st.fingerprint, facts.fingerprint(st, digests, version), st.id)
                self.assertEqual(st.fingerprint == before[st.id], version == release, st.id)

    def test_a_project_that_names_one_block_alone_gives_no_fingerprint(self):
        """unitmodel.resolve fails closed: a project.yaml with semantics and no images is an error of the facts, once,
        naming the file, and its statements get no fingerprint built on release.yaml's version in its place; other
        projects' keep theirs."""
        with tree() as t:
            before = fingerprints(t)
            name_own_model(t, "json", blocks=("semantics",), version="x")
            loaded = facts.load(t.root)
            self.assertEqual(len(loaded.errors), 1, loaded.errors)
            self.assertTrue(loaded.errors[0].startswith("projects/json/project.yaml: names semantics and no images: "),
                            loaded.errors)
            after = {s.id: s.fingerprint for s in loaded.statements()}
            self.assertTrue(any(before[k] for k in before if k.startswith("json/")))
            self.assertEqual({k: v for k, v in after.items() if k.startswith("json/")},
                             {k: None for k in before if k.startswith("json/")})
            self.assertEqual({k: v for k, v in after.items() if not k.startswith("json/")},
                             {k: v for k, v in before.items() if not k.startswith("json/")})

    def test_a_statement_hashes_the_version_of_its_harness_s_model(self):
        """OSSV-775, on the shared fixture: a statement is stated in its unit's model (facts.Harness.own_model).  The
        fingerprint's `semantics` line holds the version of the model pub/own's harness.yaml names, `y`, over pub's;
        pub/sib's statements hash pub's, `x`; and dflt's release.yaml's, since its project names none.  Models at
        release.yaml's version, at other commits, move no fingerprint (oft revisions says that the model changed)."""
        with tree() as t:
            before = fingerprints(t)
            pub_fixture(t)
            self.assertEqual(fingerprints(t), before)
            name_project_model(t, version="x")
            name_harness_model(t, version="y")
            loaded = facts.load(t.root)
            self.assertEqual(loaded.errors, [])
            digests = {f: facts.code_sha256(t.path(f), loaded.namespace) for f in facts.THEORIES}
            release = t.yaml("release.yaml")["semantics"]["version"]
            self.assertNotIn(release, ("x", "y"))
            stated = [st for st in loaded.statements() if st.fingerprint]
            want = {OWN: "y", SIB: "x"}
            self.assertLessEqual({OWN, SIB, DFLT}, {"%s/%s" % (st.harness.project.name, st.harness.name)
                                                    for st in stated})
            for st in stated:
                version = want.get("%s/%s" % (st.harness.project.name, st.harness.name), release)
                self.assertEqual(st.fingerprint, facts.fingerprint(st, digests, version), st.id)
                self.assertEqual(st.fingerprint == before[st.id], version == release, st.id)

    def test_a_harness_that_names_one_block_alone_gives_no_fingerprint(self):
        """unitmodel.resolve fails closed on a harness.yaml too: with semantics and no images, or images and no
        semantics, it is an error of the facts, once, naming that file, and its statements get no fingerprint built on
        its project's model in its place; its sibling's and every other unit's keep theirs."""
        for block, other in (("semantics", "images"), ("images", "semantics")):
            with self.subTest(block=block), tree() as t:
                before = fingerprints(t)
                name_project_model(t)
                name_harness_model(t, blocks=(block,), version="y")
                loaded = facts.load(t.root)
                self.assertEqual(len(loaded.errors), 1, loaded.errors)
                self.assertTrue(loaded.errors[0].startswith("%s: names %s and no %s: " % (OWN_YAML, block, other)),
                                loaded.errors)
                after = {s.id: s.fingerprint for s in loaded.statements()}
                own = [k for k in before if k.startswith(OWN + "/")]
                self.assertTrue(any(before[k] for k in own))
                self.assertEqual({k: after[k] for k in own}, {k: None for k in own})
                self.assertEqual({k: v for k, v in after.items() if k not in own},
                                 {k: v for k, v in before.items() if k not in own})

    TOY_UNTIL = ("toy/prog/plain_until_stopped_deadline", "toy/prog/plain_until_stopped_toy")

    def moved(self, edit_tree, variant="full"):
        """The ids of the statements whose fingerprint edit_tree(t) moves in the fixture tree with the toy."""
        with tree() as t:
            program_tree(t, variant)
            before = fingerprints(t)
            edit_tree(t)
            after = fingerprints(t)
        self.assertEqual(sorted(before), sorted(after))
        self.assertTrue(all(before[k] for k in self.TOY_UNTIL + ("toy/prog/plain_halts_may_fail",)))
        return sorted(k for k in before if before[k] != after[k])

    def test_until_stopped_holds_the_shape_and_model_digests(self):
        """An until-stopped statement's fingerprint hashes what every statement's does, then the code of each of its
        unit's shape files (unit-shape) and of each .v of the model's theories (model), each by its path (OSSV-976's
        kind doc, section 3(i) item 5); the unit's halting statement hashes neither."""
        with tree() as t:
            program_tree(t, "full")
            loaded = facts.load(t.root)
            self.assertEqual(loaded.errors, [])
            ns = loaded.namespace
            head = ["shapes %s" % facts.code_sha256(t.path("theories/Shapes.v"), ns),
                    "images %s" % facts.code_sha256(t.path("theories/Images.v"), ns),
                    "semantics %s" % t.yaml("release.yaml")["semantics"]["version"]]
            tail = (["unit-shape shape/%s %s" % (f, facts.code_sha256(t.path(PROGRAM_SHAPE, f), ns))
                     for f in sorted(PROGRAM_SHAPE_FILES)]
                    + ["model %s %s" % (f, facts.code_sha256(t.path(PROGRAM_MODEL, f), ns))
                       for f in sorted(PROGRAM_MODEL_FILES)])
            build = "build plain %s" % t.yaml(PROGRAM_HARNESS)["builds"]["plain"]["sha256"]
            stated = [st for st in loaded.statements() if st.harness.name == "prog"]
        self.assertEqual(sorted(st.kind for st in stated), ["halts", "until-stopped", "until-stopped"])
        for st in stated:
            with self.subTest(statement=st.id):
                params, body = st.term()
                lines = ([facts.FINGERPRINT_TAG, st.id, "Definition %s%s : Prop := %s." % (st.name, params, body),
                          build] + head + (tail if st.kind == "until-stopped" else []))
                self.assertEqual(st.fingerprint, hashlib.sha256(("\n".join(lines) + "\n").encode()).hexdigest())

    def test_a_shape_edit_moves_the_fingerprint(self):
        """A code edit of any shape file of the unit moves each of its until-stopped statements' fingerprints and no
        other; a comment edit moves none."""
        def edit_code(name, old, new):
            def edit_tree(t):
                rel = "%s/%s" % (PROGRAM_SHAPE, name)
                self.assertIn(old, t.read(rel))
                t.write(rel, t.read(rel).replace(old, new))
            return edit_tree
        self.assertEqual(self.moved(edit_code("Shape.v", "Image) : Prop := True.", "Image) : Prop := False.")),
                         list(self.TOY_UNTIL))
        for name in PROGRAM_SHAPE_FILES:
            with self.subTest(name=name):
                self.assertEqual(self.moved(edit_code(name, "\nDefinition ", "\nDefinition extra := 0.\nDefinition ")),
                                 list(self.TOY_UNTIL))
                self.assertEqual(self.moved(edit_code(name, "\nDefinition ", "\n(* a note *)\nDefinition ")), [])

    def test_a_model_definition_edit_moves_it_and_a_model_tests_edit_does_not(self):
        """An edit of a definition of the model's theories moves each until-stopped statement's fingerprint and no
        other; an edit of the model's tests, outside its theories, moves none."""
        def model(t):
            rel = PROGRAM_MODEL + "/TraceProps.v"
            t.write(rel, t.read(rel).replace("Prop := True.", "Prop := t = t."))

        def tests(t):
            t.write("dev/gateway-model/tests/Check.v", "Definition t := 1.\n")
            t.write("dev/gateway-model/tests/run.sh", "# changed\n")
        self.assertEqual(self.moved(model), list(self.TOY_UNTIL))
        with tree() as t:
            program_tree(t, "full")
            t.write("dev/gateway-model/tests/Check.v", "Definition t := 0.\n")
            t.write("dev/gateway-model/tests/run.sh", "# as the model has it\n")
            before = fingerprints(t)
            tests(t)
            self.assertEqual(fingerprints(t), before)

    def test_a_missing_model_is_an_error_that_names_the_path(self):
        """A tree without the model's theories (one cut without dev/), or a unit without its shape files, cannot
        state an until-stopped statement: an error of the facts for each, naming the path, and no fingerprint, never
        another one; every other statement keeps its fingerprint."""
        for gone, why in ((PROGRAM_MODEL, "dev/gateway-model/theories is missing"),
                          (PROGRAM_SHAPE, "projects/toy/prog/shape holds no shape file")):
            with self.subTest(gone=gone), tree() as t:
                program_tree(t, "full")
                before = fingerprints(t)
                shutil.rmtree(t.path(gone))
                loaded = facts.load(t.root)
                self.assertEqual(sorted(loaded.errors), [
                    "%s: cannot be stated: %s, which an until-stopped statement's fingerprint reads" % (sid, why)
                    for sid in self.TOY_UNTIL])
                after = {s.id: s.fingerprint for s in loaded.statements()}
                self.assertEqual({k: after[k] for k in self.TOY_UNTIL}, {k: None for k in self.TOY_UNTIL})
                self.assertEqual({k: v for k, v in after.items() if k not in self.TOY_UNTIL},
                                 {k: v for k, v in before.items() if k not in self.TOY_UNTIL})

    # Each statement's fingerprint as main's tools before the whole-program change give it (`git archive` of main's
    # tools, run on 2026-11-28 over the fixture tree helpers.tree() writes, with test_classifier_images.with_images):
    # one of each kind of main.  A withheld statement has none.
    GOLDEN = {
        "json/fuzzer-parse_bjdata/asan_agrees": "b8ba449c10cb82d872d90c541456110d3536dad4ebdee6f6b813426186eb0386",
        "json/fuzzer-parse_bjdata/plain_halts": "6b34a3e6ee550fdd7443eddd336c7ccddeb25681bab7cd06b816725d80f8cca5",
        "zlib/api-driver/asan_agrees": "5da966fd2ddacb04b1c94d27a30d5e667b9fd47e0df96cc7fb83311f53886c29",
        "zlib/api-driver/asan_ubsan_agrees": None,
        "zlib/api-driver/ubsan_agrees": "2c956a07aa552608b69fba994bc3d1201717b3df3917e628a3c1c4a2317c4a1f",
        "zlib/checksum_fuzzer/asan_agreement_decidable":
            "ffdb97441a47e52a429310e06d9f4a8e95311efdc1746430433bab61205f9a4c",
        "zlib/checksum_fuzzer/asan_agrees": "cd09ecf7f0be32d93ecca2a6ae713cdaa1eaf8fe422c1dd9c374f1419308ca98",
        "zlib/checksum_fuzzer/asan_bound_diff": "e61df7af3a2cbfc8675222e3cc3b8c182e56829f0cd62eb3e1d6f8643830ccb6",
        "zlib/checksum_fuzzer/asan_bound_good": "d9b2947fc04c02afa39e8747ec2bf517fb8e2f48dab3fbccde070b54b3dfde56",
        "zlib/checksum_fuzzer/asan_ca_sound": "80ac8155eb7d51c676b89ae6934828c81695c2c14577eea6d61c061f5d94b742",
        "zlib/checksum_fuzzer/asan_ca_total": "4260bbd872b1f6e1a6fe62e5d46fa0bc8c7665f3fe98237c5a4e4492bb57147a",
        "zlib/checksum_fuzzer/asan_cb_sound": "137bdd338aa834bd7738fd7e984f652f048edd726da566b9f9db01c72fdb7878",
        "zlib/checksum_fuzzer/asan_cb_total": "20fa9b580b8c6f2aa48d3e89ade56456fd6b250da28d6bfd03b1a73eddefd706",
        "zlib/checksum_fuzzer/asan_disagrees_at_most":
            "16ca5dabaddc61b61152d0f82c39bf52f7dd7c18268313fb2322f5a83b725d94",
        "zlib/checksum_fuzzer/asan_halts": "758eb9cb95f255cea48da4f224ea0b4e410e585c82d3002731f07552667d8e29",
        "zlib/checksum_fuzzer/asan_maybe_diff": "6010068a2f3f42bdf0b2f924135a72b488f74e21bf872d7485ec7351cb190dc6",
        "zlib/checksum_fuzzer/asan_maybe_good": "6b6b5b56807344a8dee9998cc4fd64b2baa27dd751b35ebd6789bb8a8f5116f8",
        "zlib/checksum_fuzzer/asan_ubsan_agrees": "d471bc517f58f3872739500747a34e1e901f1b1d428a345ca07755c7aefea7ec",
        "zlib/checksum_fuzzer/asan_ubsan_halts": "a6dfe035ee2fac1348bc54473684b2aa38c500dcd62130eb1ecc060a541f67db",
        "zlib/checksum_fuzzer/plain_halts": "104ced7f979164794fae1792cc3f46f2dc825c2de6b57e96713b83255d5742f7",
        "zlib/checksum_fuzzer/plain_halts_may_fail": "b9a9451d599a357d655e869b642c20d980fa5dde556d3a82e3d5444e0bb6062a",
        "zlib/checksum_fuzzer/ubsan_agrees": "f3aee1874377494273480e052760aa5282495c7fa211fd1041b5d91646a9e870",
        "zlib/checksum_fuzzer/ubsan_halts": "285923d2ca09715efbb437026d1e4be9c9874f4915e6e197c46eb065716a69c8",
        "zlib/checksum_fuzzer/ubsan_halts_may_fail": "7601584add92cea071556077bdc289f2071e59ca7c435541b723319f56d4aced",
    }

    def test_no_other_kind_fingerprint_moves(self):
        """R8: each statement of each kind of main keeps the fingerprint main's tools give it (GOLDEN): the fixture
        tree's, then with the eight classifier statements, then with the toy and its until-stopped statements too."""
        with tree() as t:
            got = fingerprints(t)
            self.assertEqual(got, {k: self.GOLDEN[k] for k in got})
            ci.with_images(t)
            self.assertEqual(fingerprints(t), self.GOLDEN)
            program_tree(t, "full")
            loaded = facts.load(t.root)
            self.assertEqual(loaded.errors, [])
            self.assertEqual({s.id: s.fingerprint for s in loaded.statements() if s.harness.name != "prog"},
                             self.GOLDEN)
            kinds = {s.kind for s in loaded.statements() if s.id in self.GOLDEN}
        self.assertEqual(kinds, set(generate.KIND_ORDER) - {"until-stopped"})


class Namespace(unittest.TestCase):
    """release.yaml's `namespace` and `opam_stem` name the theories and the opam packages (OSSV-162).  A fingerprint
    reads the namespace as facts.FINGERPRINT_NAMESPACE, so a release that renames it states the same statements."""

    # a theory that names the namespace, as theories/Shapes.v does (`From <namespace>.Core Require Import Images.`)
    THEORY = "(** * The core *)\nFrom %s.Core Require Import Images.\nDefinition halts (x : nat) : Prop := x = 0.\n"
    # what a generated file holds when it names the old namespace or an old package
    OLD = ("OssFuzzTheorems", "rocq-oss-fuzz-theorems")

    def test_a_release_naming_a_namespace_renders_it_everywhere(self):
        with tree(render=False) as t:
            rename_namespace(t)
            out = generate.render_all(facts.load(t.root))
            gen = {p: text for p, text in out.items()
                   if p == "dune-project" or p.endswith(("Statements.v", "Images.v", "Characterise.v", "/dune"))}
            self.assertTrue(gen)
            self.assertEqual([p for p, text in gen.items() if any(o in text for o in self.OLD)], [])
            self.assertIn("From OSSVerify.Core Require Import Shapes.", out["projects/zlib/checksum_fuzzer/Statements.v"])
            self.assertIn("(see Vocabulary in OSSVerify.Core.Shapes)",
                          " ".join(out["projects/zlib/checksum_fuzzer/Statements.v"].split()))
            self.assertIn("From OSSVerify.Core Require Import Images.", out["projects/zlib/checksum_fuzzer/Images.v"])
            self.assertIn("(theories Stdlib stdpp ReadFile Flocq LinuxProcessSemantics OSSVerify.Core)",
                          out["projects/zlib/checksum_fuzzer/dune"])
            for line in ("(name oss-verify)", "(name rocq-oss-verify-core)", "(name rocq-oss-verify)",
                         "(depends rocq-oss-verify-core)", "(name rocq-oss-verify-zlib)",
                         "(name rocq-oss-verify-zlib-proofs)"):
                self.assertIn(line, out["dune-project"])
            # the tree renders, checks against its rendering and lints clean under its new names
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(t.generate(check=True), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            # a proof and a proof library: their dune files name the theories and the package in the new names
            st = next(s for s in facts.load(t.root).statements() if s.id == "zlib/checksum_fuzzer/plain_halts")
            t.write("proofs/zlib/checksum_fuzzer/lib/Base.v", "Definition one := 1.\n")
            t.put_yaml("proofs/zlib/checksum_fuzzer/plain_halts/proof.yaml", {
                "schema": "oss-fuzz-theorems/proof/1", "proves": st.id, "fingerprint": st.fingerprint})
            t.write("proofs/zlib/checksum_fuzzer/plain_halts/Proof.v", "Theorem plain_halts_holds : True. Proof. exact I. Qed.\n")
            out = generate.render_all(facts.load(t.root))
            proof, lib = (out["proofs/zlib/checksum_fuzzer/%s/dune" % d] for d in ("plain_halts", "lib"))
            for line in ("(name OSSVerify.Proofs.zlib.checksum_fuzzer.plain_halts)", "(package rocq-oss-verify-zlib-proofs)",
                         "OSSVerify.Core", " OSSVerify.zlib.checksum_fuzzer ", "OSSVerify.Proofs.zlib.checksum_fuzzer.lib"):
                self.assertIn(line, proof + " ")
            for line in ("(name OSSVerify.Proofs.zlib.checksum_fuzzer.lib)", "(package rocq-oss-verify-zlib-proofs)",
                         "OSSVerify.Core"):
                self.assertIn(line, lib)
            self.assertEqual([p for p, text in out.items() if p.endswith("/dune") and any(o in text for o in self.OLD)],
                             [])

    def test_no_namespace_renders_as_before(self):
        """A release.yaml that names neither (every tree up to v2026.10.2) renders today's names, and one that names
        the defaults renders every file byte for byte as one that names none."""
        with tree() as t:
            self.assertEqual(t.generate(check=True), 0, t.last_output)
            before = generate.render_all(facts.load(t.root))
            self.assertIn("From OssFuzzTheorems.Core Require Import Shapes.",
                          before["projects/zlib/checksum_fuzzer/Statements.v"])
            for line in ("(name oss-fuzz-theorems)", "(name rocq-oss-fuzz-theorems-core)",
                         "(depends rocq-oss-fuzz-theorems-core)", "(name rocq-oss-fuzz-theorems-zlib)"):
                self.assertIn(line, before["dune-project"])
            rename_namespace(t, names.NAMESPACE_DEFAULT, names.OPAM_STEM_DEFAULT)
            self.assertEqual(generate.render_all(facts.load(t.root)), before)
            self.assertEqual(t.generate(check=True), 0, t.last_output)

    def fingerprints(self, t):
        """The fingerprint of every statement that has one (a withheld statement has none)."""
        return {s.id: s.fingerprint for s in facts.load(t.root).statements() if s.fingerprint}

    def theories(self, t, namespace):
        for rel in facts.THEORIES:
            t.write(rel, self.THEORY % namespace)

    def test_a_renamed_release_keeps_every_fingerprint(self):
        with tree(render=False) as a, tree(render=False) as b:
            self.theories(a, names.NAMESPACE_DEFAULT)
            self.theories(b, NEW_NAMESPACE)
            rename_namespace(b)
            self.assertNotEqual(a.read("theories/Shapes.v"), b.read("theories/Shapes.v"))
            want = self.fingerprints(a)
            self.assertTrue(want)
            self.assertEqual(self.fingerprints(b), want)
            # a theory edit that is not the namespace still moves every one
            b.write("theories/Shapes.v", b.read("theories/Shapes.v").replace("x = 0", "x = 1"))
            got = self.fingerprints(b)
            self.assertEqual(sorted(got), sorted(want))
            self.assertTrue(all(got[k] != want[k] for k in want))

    def test_only_a_dotted_prefix_is_read_as_the_fingerprint_namespace(self):
        f = facts.in_fingerprint_namespace
        self.assertEqual(f("From OSSVerify.Core Require Images.", NEW_NAMESPACE),
                         "From OssFuzzTheorems.Core Require Images.")
        for text in ("OSSVerify", "x.OSSVerify.y", "NotOSSVerify.Core", "OSSVerify_core.x", "OSSVerify'.x"):
            self.assertEqual(f(text, NEW_NAMESPACE), text)
        self.assertEqual(f("OssFuzzTheorems.Core", names.NAMESPACE_DEFAULT), "OssFuzzTheorems.Core")


class Schemas(unittest.TestCase):
    def test_the_fixture_validates(self):
        with tree(render=False) as t:
            for rel, kind in (("release.yaml", "release"), ("projects/zlib/project.yaml", "project"),
                              ("projects/zlib/checksum_fuzzer/harness.yaml", "harness")):
                self.assertEqual(schema.validate(kind, t.yaml(rel)), [], rel)

    def test_closed(self):
        with tree(render=False) as t:
            y = t.yaml("projects/zlib/project.yaml")
            y["colour"] = {"shade": "blue"}
            self.assertTrue(any("unknown key" in e for e in schema.validate("project", y)))

    def test_a_distribution_weight_or_mass_of_zero_is_refused(self):
        rel = "projects/zlib/checksum_fuzzer/harness.yaml"
        with tree(render=False) as t:
            for key in ("payload", "wrong_argc", "missing_file", "envp", "full_support", "mass"):
                for zero in ("0", "0/5"):
                    with self.subTest(key=key, zero=zero):
                        y = t.yaml(rel)
                        d = y["distribution"]
                        (d if key == "mass" else d["components"])[key] = zero
                        if key == "envp":
                            d["envp"] = ["A=1"]
                        self.assertTrue(any("distribution" in e for e in schema.validate("harness", y)), key)

    def test_the_statement_files_rocq_is_written_by_claims_alone(self):
        def calls(path, function):
            tree_ = ast.parse(open(os.path.join(os.path.dirname(generate.__file__), path)).read())
            node = next(n for n in tree_.body if isinstance(n, ast.FunctionDef) and n.name == function)
            return {(n.value.id, n.attr) for n in ast.walk(node)
                    if isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name)}
        self.assertNotIn(("shapes", "term"), calls("generate.py", "statements_v"))
        self.assertIn(("claims", "statements_v"), calls("generate.py", "statements_v"))
        self.assertIn(("shapes", "term"), calls("claims.py", "statements_v"))
        text = open(generate.__file__).read()
        for template in ("Images.v.tmpl", "images-dune.tmpl", "Distribution-header.v.tmpl"):
            self.assertNotIn(template, text)

    def test_yaml_is_strict(self):
        self.assertEqual(yamlio.load("d: 2026-11-02\nb: yes\n"), {"d": "2026-11-02", "b": "yes"})
        with self.assertRaises(yamlio.YamlError):
            yamlio.load("a: 1\na: 2\n")

    def test_every_template_placeholder_has_a_value(self):
        """A missing value raises; rendering the fixture exercises every block used."""
        with tree() as t:
            self.assertTrue(os.path.isfile(t.path("projects/zlib/checksum_fuzzer/Characterise.v")))


CHECKSUM = "projects/zlib/checksum_fuzzer/"
# two scenarios of the upstream fuzz target and two functions of a debug build: stand-ins, not facts of zlib
SCENARIOS = [{"name": "gzip-stream", "reason": "The recipe builds zlib without its gzip file functions."},
             {"name": "large-window", "reason": "The driver caps the window at 15 bits."}]
DEBUG_ADDITIONS = [{"function": "z_debug_dump", "source": "zutil.c"},
                   {"function": "inflate_table_check", "source": "contrib/debug/inftrees_check.c"}]
SANITIZERS = {"plain": "none", "ubsan": "undefined", "asan": "address", "asan-ubsan": "address+undefined"}


def definitions(text):
    """The Definitions of a rendered Statements.v, without their doc comments."""
    return re.findall(r"^Definition .*?\.$", text, re.M | re.S)


def with_fields(t, rel=CHECKSUM, scenarios=SCENARIOS, enable_debug=False, unittests=False, additions=None, **extra):
    """Give the harness at rel a deviation record (with enable_debug and unittests as given), excluded_scenarios and,
    with additions, debug_additions; extra sets other harness.yaml keys."""
    y = t.yaml(rel + "harness.yaml")
    y["deviation"] = {"library_commit": y["library"]["commit"], "tls_backend": "none", "enable_debug": enable_debug,
                      "unittests": unittests, "sanitizer": {b: SANITIZERS[b] for b in y["builds"]},
                      "harness_origin": "patched", "architecture": "riscv64"}
    if scenarios:
        y["excluded_scenarios"] = scenarios
    if additions:
        y["debug_additions"] = additions
    y.update(extra)
    t.put_yaml(rel + "harness.yaml", y)


class ExcludedScenariosAndDebugBuild(unittest.TestCase):
    """harness.yaml excluded_scenarios, deviation and debug_additions: comment text in every rendered statement's doc
    and in the harness README, which `oft generate --check` holds to the facts (spec R3, check C3)."""

    def test_the_fields_change_no_definition_no_fingerprint_and_no_other_file(self):
        with tree() as t:
            before = generate.render_all(facts.load(t.root))
            prints, tsv = fingerprints(t), t.read("index/statements.tsv")
            with_fields(t, enable_debug=True, unittests=True, additions=DEBUG_ADDITIONS)
            self.assertEqual(t.generate(), 0, t.last_output)
            after = generate.render_all(facts.load(t.root))
            self.assertEqual(sorted(k for k in before if before[k] != after.get(k)),
                             [CHECKSUM + "README.md", CHECKSUM + "Statements.v"])
            self.assertEqual(sorted(after), sorted(before))
            self.assertEqual(definitions(after[CHECKSUM + "Statements.v"]),
                             definitions(before[CHECKSUM + "Statements.v"]))
            self.assertEqual(len(definitions(before[CHECKSUM + "Statements.v"])), 11)
            self.assertEqual(fingerprints(t), prints)
            self.assertEqual(t.read("index/statements.tsv"), tsv)

    def test_a_definition_edited_by_hand_fails_the_check(self):
        with tree() as t:
            with_fields(t, enable_debug=True, unittests=True, additions=DEBUG_ADDITIONS)
            self.assertEqual(t.generate(), 0, t.last_output)
            p = CHECKSUM + "Statements.v"
            s = t.read(p)
            edited = s.replace("halts_may_fail Exits.any Images.plain.", "halts_may_fail Exits.ok Images.plain.")
            self.assertNotEqual(edited, s)
            t.write(p, edited)
            self.assertEqual(t.generate(check=True), 1)
            self.assertIn(p + ": differs from its rendering", t.last_output)


ZLIB_UBSAN_AGREES = ("projects/zlib/checksum_fuzzer/harness.yaml", "projects/zlib/api-driver/harness.yaml")


def set_project_budgets(t, budgets, drop=("ubsan_agrees",)):
    """Give zlib project.yaml `budgets` and drop the harness.yaml `budgets` field of the statements in `drop`."""
    y = t.yaml("projects/zlib/project.yaml")
    y["budgets"] = budgets
    t.put_yaml("projects/zlib/project.yaml", y)
    for rel in ZLIB_UBSAN_AGREES:
        h = t.yaml(rel)
        for name in drop:
            h["statements"][name].pop("budgets", None)
        t.put_yaml(rel, h)


def fingerprints(t):
    return {s.id: s.fingerprint for s in facts.load(t.root).statements()}


class ProjectBudgets(unittest.TestCase):
    """project.yaml `budgets.agrees`: a project's own budget pair for the agreement statements of one sanitizer."""

    PAIR = {"agrees": {"undefined": ["2GiB", "5TiB"]}}

    def test_a_pair_changes_the_ubsan_agrees_fingerprints_and_no_other(self):
        with tree() as t:
            before = fingerprints(t)
            set_project_budgets(t, self.PAIR)
            after = fingerprints(t)
            self.assertEqual(sorted(k for k in before if before[k] != after[k]),
                             ["zlib/api-driver/ubsan_agrees", "zlib/checksum_fuzzer/ubsan_agrees"])
            self.assertTrue(after["zlib/checksum_fuzzer/ubsan_agrees"] and after["zlib/api-driver/ubsan_agrees"])
            y = t.yaml("projects/zlib/project.yaml")
            y["budgets"]["agrees"]["undefined"] = ["2GiB", "3TiB"]
            t.put_yaml("projects/zlib/project.yaml", y)
            again = fingerprints(t)
            self.assertEqual(sorted(k for k in after if after[k] != again[k]),
                             ["zlib/api-driver/ubsan_agrees", "zlib/checksum_fuzzer/ubsan_agrees"])

    def test_bad_pairs_are_refused(self):
        st = {"kind": "agreement", "builds": ["plain", "ubsan"], "reading": "may-fail"}
        for pair, words in ((["2GiB"], "is [plain, sanitizer]"), (["2GiB", "5TiB", "6TiB"], "is [plain, sanitizer]"),
                            (["4095", "5TiB"], "at least 4096 bytes"), (["5TiB", "2GiB"], "at least the plain one"),
                            (["2 GiB", "5TiB"], "not a size"), ([2, "5TiB"], "not a size")):
            with self.assertRaises(shapes.ShapeError) as e:
                shapes.term(st, {"budgets": {"agrees": {"undefined": pair}}}, distribution=False)
            self.assertIn(words, str(e.exception))
        with self.assertRaises(shapes.ShapeError) as e:
            shapes.term(st, {"budgets": {"agrees": {"address": ["1GiB", "1TiB"]}}},   # no pair for ubsan and no enum
                        distribution=False)
        self.assertIn("an agreement statement names its budgets", str(e.exception))
        with self.assertRaises(shapes.ShapeError) as e:
            shapes.term(dict(st, budgets="standard"), {"budgets": {"agrees": {"undefined": ["2GiB", "5TiB"]}}},
                        distribution=False)
        self.assertIn("sets this statement's budgets, so it names none", str(e.exception))

    def test_a_pair_equal_to_the_default_is_the_enum(self):
        st = {"kind": "agreement", "builds": ["plain", "ubsan"], "reading": "alloc-forced-only"}
        enum = shapes.term(dict(st, budgets="standard"), distribution=False)
        for pb in ({"budgets": {"agrees": {"undefined": ["16GiB", "512GiB"]}}},
                   {"budgets": {"agrees": {"undefined": ["16384MiB", "512GiB"]}}}):
            self.assertEqual(shapes.term(st, pb, distribution=False), enum)
            self.assertIsNone(shapes.own_budgets(st, pb))
        with tree() as t:
            before = fingerprints(t)
            set_project_budgets(t, {"agrees": {"undefined": ["16GiB", "512GiB"]}})
            self.assertEqual(fingerprints(t), before)
            s = t.read("projects/zlib/checksum_fuzzer/Statements.v")
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(t.read("projects/zlib/checksum_fuzzer/Statements.v"), s)

    def test_a_bad_pair_is_reported_once(self):
        with tree() as t:
            set_project_budgets(t, {"agrees": {"undefined": ["4095", "5TiB"]}})
            self.assertEqual(facts.load(t.root).errors,
                             ["projects/zlib/project.yaml: budgets.agrees.undefined: the plain budget is at least "
                              "4096 bytes"])
            self.assertEqual(t.generate(), 1)
            self.assertEqual(t.last_output.count("budgets.agrees.undefined: the plain budget is at least 4096 bytes"),
                             1, t.last_output)


if __name__ == "__main__":
    unittest.main()


class HeldAndExitWitness(unittest.TestCase):
    """A project or a fuzz target held from the release says only that, with no reason; a witness may end in an
    exit with a status the halts statement does not allow."""

    def test_a_held_project_page_says_only_that_it_is_held(self):
        with tree() as t:
            y = t.yaml("projects/imagemagick/project.yaml")
            y.update(status="held", reason="held")
            y.pop("reason_args")
            t.put_yaml("projects/imagemagick/project.yaml", y)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            page = t.read("projects/imagemagick/README.md")
            status = t.read("index/STATUS.md")
        self.assertIn("**Status: held.** Held from this release. [What the statuses mean]", page)
        self.assertNotIn("Ghostscript", page)
        self.assertIn("| [imagemagick](../projects/imagemagick/) | c++ | held |", status)

    def test_a_held_project_takes_no_reason_text(self):
        with tree() as t:
            y = t.yaml("projects/imagemagick/project.yaml")
            y.update(status="held", reason="dependency")
            t.put_yaml("projects/imagemagick/project.yaml", y)
            t.generate()
            self.assertTrue(any("is not a held reason" in f.msg for f in t.lint()))

    def test_a_held_fuzz_target_is_listed_as_held(self):
        with tree() as t:
            y = t.yaml("projects/zlib/project.yaml")
            for e in y["harnesses"]:
                if e["name"] == "minigzip_fuzzer":
                    e["reason"] = "held"
            t.put_yaml("projects/zlib/project.yaml", y)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            page = t.read("projects/zlib/README.md")
        self.assertIn("**minigzip_fuzzer** (held from this release)", page)

    def hold_zlib_api_driver(self, t, origin=True):
        """zlib's API driver held: listed as not included with reason held, its directory moved out of the tree (not
        deleted), and release.yaml's counts without its harness and builds."""
        y = t.yaml("projects/zlib/project.yaml")
        for e in y["harnesses"]:
            if e["name"] == "api-driver":
                # the held placeholder, as every project on main has it
                e.update(status="not-included", reason="held", origin="this-repository")
                if not origin:
                    e.pop("origin")
        y.pop("withheld")           # the fixture's only withheld statement is the API driver's
        t.put_yaml("projects/zlib/project.yaml", y)
        n_builds = len(t.yaml("projects/zlib/api-driver/harness.yaml")["builds"])
        os.rename(t.path("projects/zlib/api-driver"), t.path("..", "api-driver-aside"))
        r = t.yaml("release.yaml")
        r["counts"]["harnesses"] -= 1
        r["counts"]["binaries"] -= n_builds
        t.put_yaml("release.yaml", r)

    def test_a_held_api_driver_is_listed_as_held_and_counted_nowhere(self):
        with tree() as t:
            self.hold_zlib_api_driver(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            page = t.read("projects/zlib/README.md")
            status = t.read("index/STATUS.md")
            row = [r for r in t.read("index/projects.tsv").splitlines() if r.startswith("zlib\t")]
        self.assertIn("**api-driver** (held from this release)", page)
        self.assertNotIn("plus an API driver", page)
        self.assertIn("| [zlib](../projects/zlib/) | c++ | available | 1 of 2 |", status)
        self.assertEqual(row[0].split("\t")[6], "no")
        # control: the included API driver, the DSL fuzz target OSS Verify builds, is counted with the fuzz
        # targets OSS Verify builds, and index/projects.tsv's api_driver column says yes
        with tree() as t:
            self.assertIn("| [zlib](../projects/zlib/) | c++ | available | 2 of 3 |", t.read("index/STATUS.md"))
            self.assertNotIn("API driver", t.read("index/STATUS.md"))
            row = [r for r in t.read("index/projects.tsv").splitlines() if r.startswith("zlib\t")]
            self.assertEqual(row[0].split("\t")[6], "yes")

    def test_a_held_api_driver_still_has_origin_this_repository(self):
        with tree() as t:
            self.hold_zlib_api_driver(t, origin=False)
            t.generate()
            self.assertTrue(any("api-driver: the API driver has origin oss-verify (this-repository only on its "
                                "held placeholder), not oss-fuzz" in f.msg for f in t.lint()))

    def exit_witness(self, t, **w):
        y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
        wit = {"build": "plain", "input_hex": "01000000000000", "outcome": "exit", "exit": 78,
               "runner": "qemu-riscv64 10.0.11"}
        wit.update(w)
        y["statements"]["plain_halts"].update(status="witnessed-false", witness={k: v for k, v in wit.items()
                                                                                if v is not None})
        y["statements"]["plain_halts"].pop("binds_checks", None)
        t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)

    def test_a_witness_that_ends_in_an_exit(self):
        with tree() as t:
            self.exit_witness(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            r = t.read("projects/zlib/checksum_fuzzer/README.md")
        self.assertIn("false (witnessed): with the input file `01 00 00 00 00 00 00` and nothing refused, the plain "
                      "build ends in exit status 78 (run under qemu-riscv64 10.0.11)", r)

    def test_an_exit_witness_must_be_one_the_statement_forbids(self):
        for w, msg in (({"exit": 2}, "which the statement allows"),
                       ({"exit": None}, "exactly when it ends in an exit"),
                       ({"after": "failed-assertion"}, "`after` is for a witness that ends in a signal")):
            with tree() as t:
                self.exit_witness(t, **w)
                t.generate()
                self.assertTrue(any(msg in f.msg for f in t.lint()), (w, [str(f) for f in t.lint()]))
        with tree() as t:
            # an abort with an exit status is refused too: the status is the exit's
            self.exit_witness(t, outcome="abort")
            t.generate()
            self.assertTrue(any("exactly when it ends in an exit" in f.msg for f in t.lint()))


class ProofLibrary(unittest.TestCase):
    def test_a_harness_library_gets_a_dune_and_its_proofs_depend_on_it(self):
        with tree() as t:
            st = next(s for s in facts.load(t.root).statements() if s.id == "zlib/checksum_fuzzer/plain_halts")
            t.put_yaml("proofs/zlib/checksum_fuzzer/plain_halts/proof.yaml", {
                "schema": "oss-fuzz-theorems/proof/1", "proves": st.id, "fingerprint": st.fingerprint})
            t.write("proofs/zlib/checksum_fuzzer/plain_halts/Proof.v", "Theorem plain_halts_holds : True. Proof. exact I. Qed.\n")
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertNotIn("OssFuzzTheorems.Proofs.zlib.checksum_fuzzer.lib",
                             t.read("proofs/zlib/checksum_fuzzer/plain_halts/dune"))
            t.write("proofs/zlib/checksum_fuzzer/lib/Sub/Deep.v", "Definition two := 2.\n")
            self.assertEqual(t.generate(), 0, t.last_output)
            lib = t.read("proofs/zlib/checksum_fuzzer/lib/dune")
            self.assertIn("(include_subdirs qualified)", lib)
            self.assertIn("(name OssFuzzTheorems.Proofs.zlib.checksum_fuzzer.lib)", lib)
            self.assertIn("(package rocq-oss-fuzz-theorems-zlib-proofs)", lib)
            self.assertIn(" OssFuzzTheorems.zlib.checksum_fuzzer OssFuzzTheorems.Proofs.zlib.checksum_fuzzer.lib)",
                          t.read("proofs/zlib/checksum_fuzzer/plain_halts/dune"))
            self.assertEqual(t.generate(check=True), 0, t.last_output)


SYMBOL_FACT = "projects/zlib/checksum_fuzzer/symbols/plain.tsv"
SYMBOLS_V = "projects/zlib/checksum_fuzzer/Symbols.v"
# Symbols.v of the fixture's stand-in symbol fact: zlib/checksum_fuzzer's plain build, three functions (_start of size
# 0), a data object and two sections
FIXTURE_SYMBOLS_V = (
    "(** * zlib / checksum_fuzzer: the functions, data objects and sections of one build\n"
    "\n"
    "    Each module below names the functions and data objects of one build of this\n"
    "    fuzz target, as the build's symbol fact [symbols/<build>.tsv] lists them:\n"
    "    [s_<name>] is the address of the function or object <name> and\n"
    "    [Size.s_<name>] its size in bytes, with each character of <name> other than\n"
    "    a letter, a digit or [_] written [_].  Its module [Sec] names each allocated\n"
    "    section of the build in the same way, less the leading [.] of the section's\n"
    "    name: [Sec.s_got] is the address of .got and [Sec.Size.s_got] its size, so\n"
    "    that data no symbol names, such as a GOT slot, is a section's address and an\n"
    "    offset.  [oft symbols] reads the fact from the build's unstripped twin and\n"
    "    from the binary that harness.yaml pins by SHA-256, and refuses any other\n"
    "    binary.  A contract names a function, an object or a section as\n"
    "    [Symbols.<Build>.s_<name>] or [Symbols.<Build>.Sec.s_<name>], never by its\n"
    "    address, so that a rebuild that moves it changes this file and not the\n"
    "    contract.  A name that two or more functions or objects, or two or more\n"
    "    sections, of a build share has no identifier in that build's module. *)\n"
    "From Stdlib Require Import ZArith.\n"
    "\n"
    "Module Plain.\n"
    "Definition s__start : Z := 0x11260.\n"
    "Definition s_LLVMFuzzerTestOneInput : Z := 0x11270.\n"
    "Definition s_crc32_z_llvm_42 : Z := 0x112dc.\n"
    "Definition s_crc_table : Z := 0x13000.\n"
    "\n"
    "Module Size.\n"
    "Definition s__start : Z := 0.\n"
    "Definition s_LLVMFuzzerTestOneInput : Z := 108.\n"
    "Definition s_crc32_z_llvm_42 : Z := 40.\n"
    "Definition s_crc_table : Z := 1024.\n"
    "End Size.\n"
    "\n"
    "Module Sec.\n"
    "Definition s_got : Z := 0x14000.\n"
    "Definition s_bss : Z := 0x15000.\n"
    "\n"
    "Module Size.\n"
    "Definition s_got : Z := 16.\n"
    "Definition s_bss : Z := 64.\n"
    "End Size.\n"
    "End Sec.\n"
    "End Plain.\n")


def put_symbol_fact(t, build, rows):
    """Write zlib/checksum_fuzzer's symbol fact of build, of the binary harness.yaml pins, with rows (name, kind,
    address, size), stand-in hashes (masked bytes - but for a function) and no source lines."""
    pin = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")["builds"][build]["sha256"]
    symbols.write(t.path(layout.symbol_fact("zlib", "checksum_fuzzer", build)),
                  [symbols.Sym(n, k, a, s, "1f" * 32, "2e" * 32 if k == "func" else "-", "-", "-")
                   for n, k, a, s in rows],
                  pin)


# the toy whole program's Symbols.v (its symbol fact, revision 4, is helpers.PROGRAM_FACT)
TOY_SYMBOLS_V = PROGRAM_DIR + "/Symbols.v"
# the identifier of each function of the toy, (name, object file): a name other functions share takes its object, with
# each character of either outside [A-Za-z0-9_] written _, and a name one function alone has keeps s_<name>
TOY_IDENTS = {("_start", "start.o"): "s__start", ("dup", "a.o"): "s_dup__a_o", ("shared", "a.o"): "s_shared__a_o",
              ("b_entry", "b.o"): "s_b_entry", ("dup", "b.o"): "s_dup__b_o", ("shared", "b.o"): "s_shared__b_o",
              ("c_entry", "libtoy.a(c.o)"): "s_c_entry", ("shared", "libtoy.a(c.o)"): "s_shared__libtoy_a_c_o_"}
# the toy's module Sec: its one section, .text
TOY_SEC = ("\nModule Sec.\nDefinition s_text : Z := 0x11160.\n\nModule Size.\nDefinition s_text : Z := 260.\nEnd Size.\n"
           "End Sec.\n")


def plain_module(text):
    """The module Plain of a Symbols.v, to its end."""
    return text[text.index("Module Plain."):]


def generate_errors(t):
    """The lines of the last `oft generate` of t that report an error."""
    return [line for line in t.last_output.splitlines() if line.startswith("error: ")]


class SymbolsModule(unittest.TestCase):
    """Symbols.v: the functions and data objects of a fuzz target by name, a module for each build with a symbol fact,
    so that a contract names them and not their addresses."""

    def test_a_harness_with_a_symbol_fact_gets_symbols_v(self):
        with tree() as t:
            self.assertEqual(t.read(SYMBOLS_V), FIXTURE_SYMBOLS_V)
            h = facts.load(t.root).projects["zlib"].harnesses["checksum_fuzzer"]
            self.assertEqual(generate.symbols_v(h), FIXTURE_SYMBOLS_V)
            self.assertTrue(paths.is_gen(SYMBOLS_V))
            # and no placeholder takes it as a harness's name
            self.assertEqual(paths.classify("projects/zlib/Symbols.v/README.md"), [])

    def test_a_name_two_functions_or_objects_share_is_left_out(self):
        """One identifier cannot name two functions or objects (musl's static dummy, which several of its files
        define; a static function and a static object of two files): such a name gets none in that build's module,
        which says so; a build where one function alone has it keeps it."""
        with tree() as t:
            put_symbol_fact(t, "plain", [("LLVMFuzzerTestOneInput", "func", 0x11270, 108),
                                         ("dummy", "func", 0x112dc, 4), ("dummy", "object", 0x13000, 4)])
            put_symbol_fact(t, "asan", [("dummy", "func", 0x20000, 4), ("x.y", "func", 0x20004, 8),
                                        ("z", "func", 0x2000c, 8), ("x.y", "func", 0x20014, 8),
                                        ("z", "func", 0x2001c, 8)])
            self.assertEqual(t.generate(), 0, t.last_output)
            text = t.read(SYMBOLS_V)
            self.assertTrue(text.startswith(
                "(** * zlib / checksum_fuzzer: the functions, data objects and sections of two builds\n"), text)
            self.assertEqual(text[text.index("Module Plain."):text.index("End Plain.")], (
                "Module Plain.\n"
                "(** Two or more functions or objects of this build are named [dummy], so this\n"
                "    module defines no identifier for it. *)\n"
                "Definition s_LLVMFuzzerTestOneInput : Z := 0x11270.\n"
                "\n"
                "Module Size.\n"
                "Definition s_LLVMFuzzerTestOneInput : Z := 108.\n"
                "End Size.\n"))
            self.assertEqual(text[text.index("Module Asan."):], (
                "Module Asan.\n"
                "(** Two or more functions or objects of this build have each of the names [x.y]\n"
                "    and [z], so this module defines no identifier for them. *)\n"
                "Definition s_dummy : Z := 0x20000.\n"
                "\n"
                "Module Size.\n"
                "Definition s_dummy : Z := 4.\n"
                "End Size.\n"
                "End Asan.\n"))
        # the identifier names.symbol_idents gives each row, None for each of a name two rows share, functions or not
        rows = [symbols.Sym(n, k, 0x11270 + 8 * i, 8, "-", "-", "-", "-")
                for i, (n, k) in enumerate((("a", "func"), ("dummy", "func"), ("b.c", "object"), ("dummy", "object")))]
        self.assertEqual(names.symbol_idents(rows), ["s_a", None, "s_b_c", None])

    def test_two_names_one_identifier_is_refused(self):
        """Two names that give one identifier of Symbols.v are an error of the facts, which names both, whether they
        are functions or objects, or two sections: no rendering could define the identifier twice."""
        for rows, clash in (([("crc32.z", "func", 0x11270, 8), ("crc32_z", "func", 0x11278, 8)],
                             "'crc32.z' and 'crc32_z' both give s_crc32_z"),
                            ([("crc32.z", "func", 0x11270, 8), ("crc32_z", "object", 0x13000, 8)],
                             "'crc32.z' and 'crc32_z' both give s_crc32_z"),
                            ([(".got", "section", 0x14000, 8), ("got", "section", 0x14008, 8)],
                             "'.got' and 'got' both give s_got")):
            with self.subTest(rows=rows), tree() as t:
                put_symbol_fact(t, "plain", rows)
                self.assertEqual(t.generate(), 1, t.last_output)
                errors = [line for line in t.last_output.splitlines() if line.startswith("error: ")]
                self.assertEqual(len(errors), 1, t.last_output)
                self.assertTrue(errors[0].startswith("error: %s: " % SYMBOL_FACT), errors)
                self.assertIn(clash, errors[0])
                self.assertIn("nothing rendered", t.last_output)
                self.assertRaisesRegex(ValueError, re.escape(clash), names.symbol_idents,
                                       [symbols.Sym(n, k, a, s, "-", "-", "-", "-") for n, k, a, s in rows])

    def test_generate_check_reports_a_stale_symbols_v(self):
        with tree() as t:
            t.write(SYMBOL_FACT, t.read(SYMBOL_FACT).replace("0x11270", "0x11274"))
            self.assertEqual(t.generate(check=True), 1)
            self.assertIn("%s: differs from its rendering" % SYMBOLS_V, t.last_output)
            os.remove(t.path(SYMBOL_FACT))
            self.assertEqual(t.generate(check=True), 1)
            self.assertIn("%s: generated file that the facts no longer produce; remove it" % SYMBOLS_V, t.last_output)

    def test_a_shared_name_gets_an_identifier_per_object_for_a_whole_program(self):
        """A whole program's Symbols.v names every function of its fact, the three `shared` (of two plain objects and an
        archive member) and the global and the local `dup` too: a name other functions share by the name and the
        object file, s_<name>__<object>, a name one function alone has by itself; so no comment leaves a name out."""
        with tree() as t:
            program_tree(t)
            _pin, rows = symbols.load(t.path(PROGRAM_FACT))
            functions = [r for r in rows if r.kind == "func"]
            self.assertEqual(sorted((r.name, r.object) for r in functions), sorted(TOY_IDENTS))
            text = t.read(TOY_SYMBOLS_V)
        defs = "".join("Definition %s : Z := 0x%x.\n" % (TOY_IDENTS[r.name, r.object], r.address) for r in functions)
        sizes = "".join("Definition %s : Z := %d.\n" % (TOY_IDENTS[r.name, r.object], r.size) for r in functions)
        self.assertEqual(plain_module(text),
                         "Module Plain.\n" + defs + "\nModule Size.\n" + sizes + "End Size.\n" + TOY_SEC + "End Plain.\n")
        self.assertIn("[s_<name>__<object>]", text)

    def test_a_shared_name_with_no_object_is_refused_and_named(self):
        """The object file of one of the two dup taken out of the fact (`-`): Symbols.v could not tell the two apart,
        so oft generate refuses the fact, names the functions of that name, and renders nothing."""
        with tree() as t:
            program_tree(t)
            put_program_fact(t, lambda rows: [r._replace(object="-") if (r.name, r.object) == ("dup", "a.o") else r
                                              for r in rows])
            self.assertEqual(t.generate(), 1, t.last_output)
            self.assertEqual(generate_errors(t), [
                "error: %s: 2 functions are named 'dup', so each names its object file, which tells them apart in "
                "Symbols.v, but the one at 0x11174 names none (-): 'dup' at 0x11174 (-) and at 0x111c4 (b.o)"
                % PROGRAM_FACT])
            self.assertIn("nothing rendered", t.last_output)


class SharedFiles(unittest.TestCase):
    """The shared generated files (paths.SHARED): the ones `oft generate` renders from the whole tree.  main holds
    none of them and no pull request carries one; `oft generate --shared-only` renders them in a checkout."""

    def run_generate(self, root, **kw):
        buf = io.StringIO()
        rc = generate.run(root, out=buf, **kw)
        return rc, buf.getvalue()

    def test_is_shared(self):
        for rel in ("README.md", "index/STATUS.md", "index/PROOFS.md", "index/statements.tsv", "index/binaries.tsv",
                    "analyses/known-issues.md", "analyses/harness-checks/checks.tsv", "projects/zlib/README.md"):
            self.assertTrue(paths.is_shared(rel), rel)
        for rel in ("dune-project", "projects/zlib/checksum_fuzzer/README.md",
                    "proofs/zlib/checksum_fuzzer/plain_halts/dune", "proofs/zlib/checksum_fuzzer/lib/dune",
                    "index/x/statements.tsv", "docs/statements.md", "tools/publish/private-harnesses.txt"):
            self.assertFalse(paths.is_shared(rel), rel)

    def test_skip_shared_still_checks_a_target_file(self):
        with tree() as t:
            t.write("projects/zlib/checksum_fuzzer/README.md", "stale\n")
            rc, out = self.run_generate(t.root, check=True, shared=False)
            self.assertEqual(rc, 1, out)
            self.assertIn("projects/zlib/checksum_fuzzer/README.md", out)


class PrivateHarnessesFile(unittest.TestCase):
    """tools/publish/private-harnesses.txt (generate.PRIVATE_HARNESSES; K10 of Dispatch issue OSSV-424): each name of
    each project's private_harnesses as one `<project>/<harness>` line, the lines sorted, each ended by a newline, and
    no byte when nothing is held.  Only a tree that has tools/publish/ gets the file.  `--check`, with --skip-shared
    too, refuses a tree whose file is missing or gives another list."""

    FILE = generate.PRIVATE_HARNESSES

    def hold(self, t, **fields):
        """Give each project of FIELDS its private_harnesses."""
        for project, field in fields.items():
            rel = "projects/%s/project.yaml" % project
            t.put_yaml(rel, dict(t.yaml(rel), private_harnesses=field))

    def check(self, t, shared=None):
        buf = io.StringIO()
        rc = generate.run(t.root, check=True, out=buf, shared=shared)
        return rc, buf.getvalue()

    def rendered(self, t):
        self.assertEqual(t.generate(), 0, t.last_output)
        with open(t.path(self.FILE), "rb") as f:
            return f.read()

    def test_a_tree_without_tools_publish_gets_no_file(self):
        with tree() as t:
            self.hold(t, zlib=["held_target"])
            self.assertNotIn(self.FILE, generate.render_all(facts.load(t.root)))
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertFalse(os.path.lexists(t.path("tools")))
            self.assertEqual(t.generate(check=True), 0, t.last_output)

    def test_the_file_is_empty_when_nothing_is_held(self):
        with tree() as t:
            os.makedirs(t.path("tools", "publish"))
            self.assertEqual(self.rendered(t), b"")
            self.assertEqual(self.check(t, shared=False)[0], 0)
            t.write(self.FILE, "zlib/held_target\n")
            rc, out = self.check(t, shared=False)
            self.assertEqual(rc, 1, out)
            self.assertIn(self.FILE + ": differs from its rendering", out)

    def test_two_held_harnesses_of_two_projects_render_two_sorted_lines(self):
        with tree() as t:
            os.makedirs(t.path("tools", "publish"))
            self.hold(t, zlib=["minigzip_fuzzer"], json=["fuzzer-parse_bjdata"])
            self.assertEqual(self.rendered(t), b"json/fuzzer-parse_bjdata\nzlib/minigzip_fuzzer\n")
            # the negative control: a file that matches its fields passes --check, with --skip-shared too
            for shared in (None, False):
                rc, out = self.check(t, shared)
                self.assertEqual(rc, 0, out)
            # each project's names are sorted too, whatever the order of its field
            self.hold(t, zlib=["minigzip_fuzzer", "held_target"])
            self.assertEqual(self.rendered(t),
                             b"json/fuzzer-parse_bjdata\nzlib/held_target\nzlib/minigzip_fuzzer\n")

    def test_check_refuses_a_file_that_lacks_a_line_has_one_more_or_is_missing(self):
        with tree() as t:
            os.makedirs(t.path("tools", "publish"))
            self.hold(t, zlib=["minigzip_fuzzer"], json=["fuzzer-parse_bjdata"])
            good = self.rendered(t).decode()
            for case, text in (("lacks a line", "json/fuzzer-parse_bjdata\n"),
                               ("has one more", good + "zlib/held_target\n"), ("is missing", None)):
                with self.subTest(case=case):
                    if text is None:
                        os.remove(t.path(self.FILE))
                    else:
                        t.write(self.FILE, text)
                    said = "missing" if text is None else "differs from its rendering"
                    for shared in (None, False):
                        rc, out = self.check(t, shared)
                        self.assertEqual(rc, 1, out)
                        self.assertIn("%s: %s" % (self.FILE, said), out)
                    # no shared file: --shared-only renders the shared files alone, in a checkout, and a pull request,
                    # which carries no shared generated file, carries this one
                    rc, out = self.check(t, shared=True)
                    self.assertEqual(rc, 0, out)
                    t.write(self.FILE, good)

    def test_the_port_form_none_reads_as_the_internal_copy(self):
        """The cut writes `none` as the port of a project with a held fuzz target whose port is the internal copy, so
        the release's page says what the internal page says.  The public port keeps its name."""
        words = generate._port_repository_words
        self.assertEqual(words({"repository": "none"}), "the internal copy of the OSS Verify port")
        self.assertEqual(words({"repository": schema.INTERNAL_PORT_REPOSITORY}), words({"repository": "none"}))
        self.assertEqual(words({"repository": schema.OSS_VERIFY_REPOSITORY}), "`theorem-labs/oss-verify`")


class DuneProject(unittest.TestCase):
    """dune-project depends on the facts alone: a project's first proof no longer adds its proofs package, so two
    programs' first proof pull requests do not conflict in it."""

    def packages(self, text):
        return re.findall(r"\(name (rocq-oss-fuzz-theorems[\w-]*)\)", text)

    def test_every_statements_package_has_a_proofs_package(self):
        with tree() as t:
            text = t.read("dune-project")
            # the meta package, the core's and the shared proof library's are no project's
            names_ = [n for n in self.packages(text)
                      if n not in ("rocq-oss-fuzz-theorems", "rocq-oss-fuzz-theorems-core",
                                   "rocq-oss-fuzz-theorems-common")
                      and not n.endswith("-proofs")]
            self.assertTrue(names_)
            stanzas = {}
            for block in text.split("\n\n"):
                m = re.search(r"\(name (rocq-oss-fuzz-theorems[\w-]*)\)", block)
                if m:
                    stanzas[m.group(1)] = block
            for n in names_:
                self.assertIn(n + "-proofs", stanzas, n)
                self.assertIn("(allow_empty)", stanzas[n + "-proofs"], n)

    def test_a_first_proof_changes_no_byte_of_dune_project(self):
        with tree() as t:
            before = t.read("dune-project")
            st = next(s for s in facts.load(t.root).statements() if s.id == "zlib/checksum_fuzzer/plain_halts")
            t.put_yaml("proofs/zlib/checksum_fuzzer/plain_halts/proof.yaml", {
                "schema": "oss-fuzz-theorems/proof/1", "proves": st.id, "fingerprint": st.fingerprint})
            t.write("proofs/zlib/checksum_fuzzer/plain_halts/Proof.v",
                    "Theorem plain_halts_holds : True. Proof. exact I. Qed.\n")
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(t.read("dune-project"), before)

    def test_the_rocq_core_bound_is_the_minor_release_of_the_version(self):
        # every 9.2 build of rocq-core, and no 9.3 one: >= 9.2 and < 9.3, from the major and minor numbers of
        # release.yaml's rocq.version, in dune-project, the one file that bounds it (the release ships no opam files,
        # OSSV-798)
        for version, low, high in (("9.2.0", "9.2", "9.3"), ("9.10.1", "9.10", "9.11"), ("10.0", "10.0", "10.1")):
            with self.subTest(version=version), tree() as t:
                edit(t, "release.yaml", lambda y: y["rocq"].update(version=version))
                self.assertEqual(t.generate(), 0, t.last_output)
                assert_rocq_bound(self, t, low, high)

    @staticmethod
    def stanzas(text):
        return {re.search(r"\(name ([^\s()]+)\)", b).group(1): b for b in text.split("\n\n")
                if re.search(r"\(name rocq-[^\s()]+\)", b)}

    COMMON = "rocq-oss-fuzz-theorems-common"
    HEADER = "; Per available project one package for its statements and one for its proofs, the\n; %s.\n"

    def test_the_shared_proof_library_has_its_own_package_that_only_an_opted_in_project_depends_on(self):
        """common/dune names the package rocq-<stem>-common, which dune refuses unless dune-project
        declares it, so dune-project declares it, and its header names the library, while common/ holds a .v file
        (facts.Tree.has_common), as common/dune is rendered; it depends on the core (allow_empty, as every package
        here).  Before the library's first file, and after its last, dune-project is byte for byte the text it was
        before the library, the marker of a fuzz target notwithstanding.  A project's proofs package depends on it
        only while the library has a file and one of the project's fuzz targets opts in (layout.COMMON_MARKER); no
        statements package does, and no other project's proofs package."""
        with tree() as t:
            text = t.read("dune-project")
            before = self.stanzas(text)
            self.assertNotIn(self.COMMON, text)
            self.assertIn(self.HEADER % "core and a meta package", text)
            self.assertTrue([n for n in before if n.endswith("-proofs")])
            # the marker alone, with no library: nothing changes
            t.write("proofs/zlib/checksum_fuzzer/uses-common", "")
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(t.read("dune-project"), text)
            os.remove(t.path("proofs/zlib/checksum_fuzzer/uses-common"))
            # the library's first file: its stanza after the core's, and the header names it
            t.write("common/Tiny.v", "Definition tiny := 0.\n")
            self.assertEqual(t.generate(), 0, t.last_output)
            library_text = t.read("dune-project")
            library = self.stanzas(library_text)
            self.assertIn(self.HEADER % "core, the shared proof library and a meta package", library_text)
            self.assertEqual(library[self.COMMON],
                             "(package\n (name %s)\n (synopsis \"The shared proof library of oss-fuzz-theorems, in "
                             "Rocq\")\n (license MIT)\n (depends rocq-oss-fuzz-theorems-core)\n (allow_empty))"
                             % self.COMMON)
            self.assertEqual(list(library), [list(before)[0], self.COMMON] + list(before)[1:])
            self.assertEqual({n: b for n, b in library.items() if n != self.COMMON}, before)
            # the text is the old one with the header line and the stanza, a blank line on each side
            self.assertEqual(library_text.replace("\n\n" + library[self.COMMON], "").replace(
                "core, the shared proof library and a meta package", "core and a meta package"), text)
            # a marker: the depend of its project's proofs package alone
            t.write("proofs/zlib/checksum_fuzzer/uses-common", "")
            self.assertEqual(t.generate(), 0, t.last_output)
            after = self.stanzas(t.read("dune-project"))
            self.assertIn("(depends rocq-oss-fuzz-theorems-core %s)" % self.COMMON,
                          after["rocq-oss-fuzz-theorems-zlib-proofs"])
            for n in after:
                with self.subTest(package=n):
                    self.assertEqual(self.COMMON in after[n],
                                     n in (self.COMMON, "rocq-oss-fuzz-theorems-zlib-proofs"), after[n])
            self.assertEqual({n: b for n, b in after.items() if n != "rocq-oss-fuzz-theorems-zlib-proofs"},
                             {n: b for n, b in library.items() if n != "rocq-oss-fuzz-theorems-zlib-proofs"})
            os.remove(t.path("proofs/zlib/checksum_fuzzer/uses-common"))
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(t.read("dune-project"), library_text)
            # the library's last file gone (and its stale common/dune with it): the text before the library
            os.remove(t.path("common/Tiny.v"))
            os.remove(t.path("common/dune"))
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(t.read("dune-project"), text)


class SharedProofLibrary(unittest.TestCase):
    """common/ (layout.COMMON_DIR), the theory <namespace>.Common: oft generate renders common/dune, and
    the proof theories and the proof library of a fuzz target that opts in (layout.COMMON_MARKER) depend on the
    theory; no other theory does, a statement's never."""

    COMMON_DUNE = ("; generated by oft generate; do not edit.\n"
                   "; The shared proof library: every .v file below, at any depth.  The proofs of a fuzz target whose "
                   "proofs\n; folder holds a file uses-common may use it; no statement does.  It has a package of its "
                   "own.  This file is\n; written while common/ holds a .v file.\n"
                   "(include_subdirs qualified)\n(rocq.theory\n (name OSSVerify.Common)\n"
                   " (package rocq-oss-verify-common)\n"
                   " (theories Stdlib stdpp ReadFile Flocq LinuxProcessSemantics OSSVerify.Core Ltac2))\n")

    def test_common_dune_is_rendered_with_the_tree_s_names(self):
        self.assertEqual(generate.common_dune("OSSVerify", "oss-verify"), self.COMMON_DUNE)
        with tree() as t:
            t.write("common/A/Deep.v", "Definition deep := 0.\n")
            self.assertEqual(t.generate(), 0, t.last_output)
            tr = facts.load(t.root)
            self.assertEqual(generate.render_all(tr)["common/dune"], generate.common_dune(tr.namespace, tr.opam_stem))
            self.assertEqual(t.read("common/dune"), generate.common_dune(tr.namespace, tr.opam_stem))
            self.assertIn("(name %s.Common)" % tr.namespace, t.read("common/dune"))
        self.assertEqual(names.rocq_common("X.Y"), "X.Y.Common")

    def test_common_dune_is_rendered_only_while_common_holds_a_v_file(self):
        """The two-step merge: the tools that know common/ merge with no file of it, so their tree has no
        common/dune (and dune-project no stanza of its package, DuneProject); the first .v file, at any depth, brings
        both, and a common/dune with no .v file left is stale, as any generated file the facts no longer produce."""
        with tree() as t:
            self.assertFalse(os.path.lexists(t.path("common")))
            self.assertFalse(facts.load(t.root).has_common())
            self.assertNotIn("common/dune", generate.render_all(facts.load(t.root)))
            self.assertEqual(t.generate(check=True), 0, t.last_output)
            # a folder with no .v file, or a file whose name only holds .v, is no library
            t.write("common/notes.txt", "x\n")
            t.write("common/A/x.vo", "x\n")
            self.assertFalse(facts.load(t.root).has_common())
            self.assertEqual(t.generate(check=True), 0, t.last_output)
            t.write("common/A/B/Deep.v", "Definition deep := 0.\n")
            self.assertTrue(facts.load(t.root).has_common())
            self.assertEqual(t.generate(check=True), 1, t.last_output)
            self.assertIn("common/dune: missing", t.last_output)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(t.generate(check=True), 0, t.last_output)
            os.remove(t.path("common/A/B/Deep.v"))
            self.assertEqual(t.generate(check=True), 1, t.last_output)
            self.assertIn("common/dune: generated file that the facts no longer produce; remove it", t.last_output)

    def test_a_symbolic_link_is_no_library(self):
        """common/ as a link to a folder of .v files, or a .v file only under a linked folder, renders nothing of the
        library (oft check refuses a link there, check._guard_common)."""
        with tree() as t:
            t.write("elsewhere/Lemmas.v", "Definition one := 1.\n")
            os.symlink("elsewhere", t.path("common"))
            self.assertFalse(facts.load(t.root).has_common())
            os.remove(t.path("common"))
            os.makedirs(t.path("common"))
            os.symlink("../elsewhere", t.path("common", "linked"))
            self.assertFalse(facts.load(t.root).has_common())

    DUNE_FILES = ("projects/zlib/checksum_fuzzer/dune", "proofs/zlib/checksum_fuzzer/lib/dune",
                  "proofs/zlib/checksum_fuzzer/plain_halts/dune")

    def _proofs(self, t):
        """A proof library and one proof for zlib/checksum_fuzzer, in the old layout, as the fixture holds it."""
        t.write("proofs/zlib/checksum_fuzzer/lib/A.v", "Definition a := 0.\n")
        st = next(s for s in facts.load(t.root).statements() if s.id == "zlib/checksum_fuzzer/plain_halts")
        t.put_yaml("proofs/zlib/checksum_fuzzer/plain_halts/proof.yaml", {
            "schema": "oss-fuzz-theorems/proof/1", "proves": st.id, "fingerprint": st.fingerprint})
        t.write("proofs/zlib/checksum_fuzzer/plain_halts/Proof.v",
                "Theorem plain_halts_holds : True. Proof. exact I. Qed.\n")

    def _theories(self, t):
        return {rel: re.search(r"\(theories ([^()]*)\)", t.read(rel)).group(1).split() for rel in self.DUNE_FILES}

    def test_a_proof_and_a_proof_library_that_opt_in_depend_on_it_and_a_statement_does_not(self):
        with tree() as t:
            self._proofs(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            before = {rel: t.read(rel) for rel in self.DUNE_FILES}
            ns = facts.load(t.root).namespace
            common = names.rocq_common(ns)
            for rel, deps in self._theories(t).items():
                with self.subTest(rel=rel, marker=False):
                    self.assertNotIn(common, deps)
            t.write("proofs/zlib/checksum_fuzzer/uses-common", "")
            self.assertTrue(facts.load(t.root).uses_common("zlib/checksum_fuzzer"))
            self.assertEqual(t.generate(), 0, t.last_output)
            theories = self._theories(t)
            self.assertEqual(t.read(self.DUNE_FILES[0]), before[self.DUNE_FILES[0]])
            for rel in self.DUNE_FILES[1:]:
                with self.subTest(rel=rel, marker=True):
                    self.assertIn(common, theories[rel])
                    # after the core and Ltac2, before the harness's theory
                    self.assertLess(theories[rel].index("Ltac2"), theories[rel].index(common))
                    # the one change: the theory, listed
                    self.assertEqual(t.read(rel).replace(" " + common, ""), before[rel])
            # what check.py and check-units.sh render (the keyword says it) is oft generate's
            self.assertEqual(generate.proof_lib_dune(ns, facts.load(t.root).opam_stem, "zlib", "checksum_fuzzer",
                                                     common=True), t.read(self.DUNE_FILES[1]))
            self.assertEqual(generate.proof_lib_dune(ns, facts.load(t.root).opam_stem, "zlib", "checksum_fuzzer"),
                             before[self.DUNE_FILES[1]])
        self.assertEqual(generate.theory_deps(ns), "Stdlib stdpp ReadFile Flocq LinuxProcessSemantics %s.Core" % ns)
        self.assertEqual(generate.theory_deps(ns, proof=True), generate.theory_deps(ns) + " Ltac2")
        self.assertEqual(generate.theory_deps(ns, proof=True, common=True), generate.theory_deps(ns) + " Ltac2 " + common)
        self.assertEqual(generate.theory_deps(ns, common=True), generate.theory_deps(ns))
        # a whole program's library that names a dependency and opts in lists the theory of each
        self.assertEqual(generate.theory_deps(ns, proof=True, deps=("dev/gateway-model",), common=True),
                         generate.theory_deps(ns) + " GatewayModel Ltac2 " + common)

    def test_a_marker_in_one_fuzz_target_lists_it_for_that_one_alone(self):
        """A sibling of the same project, and another project, keep their dune files byte for byte."""
        with tree() as t:
            self._proofs(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            before = {rel: t.read(rel) for rel in t.files() if rel.endswith("/dune") or rel.endswith("/dune-file")}
            t.write("proofs/zlib/checksum_fuzzer/uses-common", "")
            self.assertEqual(t.generate(), 0, t.last_output)
            after = {rel: t.read(rel) for rel in before}
        self.assertEqual(sorted(rel for rel in before if before[rel] != after[rel]), list(self.DUNE_FILES[1:]))

    def test_a_project_may_not_be_called_common(self):
        """Its statements package would be rocq-<stem>-common, the shared proof library's
        (names.RESERVED_PROJECT_NAMES)."""
        with tree() as t:
            y = t.yaml("projects/abseil-py/project.yaml")
            y["project"] = "common"
            if "oss_fuzz" in y:
                y["oss_fuzz"]["path"] = "projects/common"
            t.put_yaml("projects/common/project.yaml", y)
            found = errors(t)
        self.assertEqual([e for e in found if "reserved name" in e],
                         ["projects/common/project.yaml: 'common' is a reserved name: its opam package would be the "
                          "shared proof library's, rocq-oss-fuzz-theorems-common"])


# The barrier: generated in each per-project proofs and counterexamples folder, byte for byte the text
# measured in the checker image (dune 3.23, Rocq 9.2) on the ported ossv/recipes tree.
BARRIER = ("; generated by oft generate; do not edit.\n"
           "; The statement theory of the folder above takes every subfolder (include_subdirs qualified).  What this "
           "folder\n; holds is not part of it: each proof and the proof library have their own dune file, and dune "
           "3.23 fails on a\n; theory nested in another's subfolders.\n(include_subdirs no)\n")


def ported_pair(a, b):
    """a and b the same old-layout tree, rendered; b then ported to the per-project layout and rendered again."""
    for t in (a, b):
        old_layout_tree(t)
        assert t.generate() == 0, t.last_output
    assert port.port_worktree(b.root, out=io.StringIO()) == 0
    assert b.generate() == 0, b.last_output


class Layout(unittest.TestCase):
    def test_a_ported_tree_renders_every_file_of_a_statement_folder_as_before(self):
        """D4: Statements.v, Images.v, Characterise.v, Distribution.v, dune and images/dune of every harness are
        byte-equal before and after the move; only README.md and files outside projects/<p>/<h>/ may differ."""
        with tree() as a, tree() as b:
            ported_pair(a, b)
            for h in facts.load(a.root).harnesses():
                for f in ("Statements.v", "Images.v", "Characterise.v", "Distribution.v", "dune", "images/dune"):
                    rel = os.path.join(h.dir, f)
                    self.assertEqual(os.path.isfile(a.path(rel)), os.path.isfile(b.path(rel)), rel)
                    if os.path.isfile(a.path(rel)):
                        self.assertEqual(a.read(rel), b.read(rel), rel)

    def test_a_ported_tree_renders_a_barrier_in_each_proofs_and_counterexamples_folder(self):
        self.assertEqual(generate.barrier_dune(), BARRIER)
        with tree() as a, tree() as b:
            ported_pair(a, b)
            for d in ("projects/zlib/checksum_fuzzer/proofs", "projects/zlib/api-driver/proofs",
                      "projects/json/fuzzer-parse_bjdata/counterexamples"):
                self.assertEqual(b.read(d + "/dune"), BARRIER, d)
            self.assertFalse(os.path.exists(b.path("projects/zlib/checksum_fuzzer/findings/dune")))
            self.assertEqual(b.read("projects/zlib/checksum_fuzzer/proofs/lib/dune"),
                             a.read("proofs/zlib/checksum_fuzzer/lib/dune"))
            self.assertEqual(b.read("projects/zlib/checksum_fuzzer/proofs/plain_halts/dune"),
                             a.read("proofs/zlib/checksum_fuzzer/plain_halts/dune"))
            self.assertFalse([f for f in b.files() if f.split("/")[0] in layout.OLD_TOPS])
            self.assertEqual(b.generate(check=True), 0, b.last_output)
            self.assertFalse([f for f in a.files() if f.endswith("/dune") and f.startswith("projects/")
                              and f.split("/")[3:4] in (["proofs"], ["counterexamples"])])

    def test_the_old_layout_renders_its_own_folders(self):
        with tree() as t:
            old_layout_tree(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            readme = t.read("README.md")
            self.assertIn("Each proof has a build record in `proofs/<project>/<harness>/provenance/`.", readme)
            self.assertIn("| `proofs/<project>/<harness>/<statement>/` | the proof of one statement", readme)
            self.assertIn("| `counterexamples/` | inputs that make a binary break a statement", readme)
            self.assertIn("generated by oft generate from project.yaml, */harness.yaml, proofs/, counterexamples/ and "
                          "notes/zlib.md;",
                          t.read("projects/zlib/README.md"))

    def test_the_new_layout_renders_its_own_folders(self):
        with tree() as a, tree() as b:
            ported_pair(a, b)
            readme = b.read("README.md")
            self.assertIn("Each proof has a build record in `projects/<project>/<harness>/proofs/provenance/`.", readme)
            self.assertIn("| `projects/<project>/<harness>/proofs/<statement>/` | the proof of one statement", readme)
            self.assertIn("| `projects/<project>/<harness>/counterexamples/` | inputs that make a binary break a "
                          "statement", readme)
            self.assertNotIn("`proofs/<project>", readme)
            self.assertIn("generated by oft generate from project.yaml, */harness.yaml, */proofs/, */counterexamples/ "
                          "and notes/zlib.md;",
                          b.read("projects/zlib/README.md"))

    def test_the_proving_paragraph_names_no_folder(self):
        with tree() as t:
            text = t.read("projects/zlib/checksum_fuzzer/Statements.v")
            self.assertIn("A proof is a directory named after the statement, in this fuzz target's\n    proofs folder "
                          "(docs/proving.md says where it is), whose Proof.v ends, for\n    example, in\n", text)
            self.assertNotIn("proofs/zlib", text)

    def test_harness_page_links_its_proofs_relatively(self):
        with tree() as a, tree() as b:
            ported_pair(a, b)
            self.assertIn("[proved](../../../proofs/zlib/checksum_fuzzer/plain_halts/)",
                          a.read("projects/zlib/checksum_fuzzer/README.md"))
            self.assertIn("[proved](proofs/plain_halts/)", b.read("projects/zlib/checksum_fuzzer/README.md"))
            self.assertIn("(../../proofs/zlib/checksum_fuzzer/plain_halts)", a.read("projects/zlib/README.md"))
            self.assertIn("(checksum_fuzzer/proofs/plain_halts)", b.read("projects/zlib/README.md"))

    def test_index_rows_name_the_proofs_folder_of_each_layout(self):
        with tree() as a, tree() as b:
            ported_pair(a, b)
            self.assertIn("[build record](../proofs/zlib/checksum_fuzzer/provenance/PROVENANCE.md) | "
                          "[proofs/zlib/checksum_fuzzer/](../proofs/zlib/checksum_fuzzer/)", a.read("index/PROOFS.md"))
            self.assertIn("[build record](../projects/zlib/checksum_fuzzer/proofs/provenance/PROVENANCE.md) | "
                          "[projects/zlib/checksum_fuzzer/proofs/](../projects/zlib/checksum_fuzzer/proofs/)",
                          b.read("index/PROOFS.md"))
            self.assertIn("\tprojects/zlib/checksum_fuzzer/proofs/plain_halts\t"
                          "projects/zlib/checksum_fuzzer/proofs/provenance/PROVENANCE.md", b.read("index/proofs.tsv"))
