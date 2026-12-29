"""oft generate: deterministic, complete, and checked; and the schemas under it."""
import ast
import glob
import hashlib
import io
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import types
import unittest
from unittest import mock

from oft import (check, claims, facts, fetch, generate, layout, names, paths, port, render, rocq, rules, schema,
                 shapes, symbols, unitmodel, yamlio)
from oft.tests import test_classifier_images as ci
from oft.tests.helpers import (A_CHECKER, A_COMMIT, B_CHECKER, B_COMMIT, DFLT, HERE, NEW_NAMESPACE, OWN, OWN_YAML,
                               PROGRAM_DIR, PROGRAM_FACT, PROGRAM_HARNESS, PROGRAM_MODEL, PROGRAM_MODEL_FILES,
                               PROGRAM_SHAPE, PROGRAM_SHAPE_FILES, PUB_YAML, REPO, SIB, assert_rocq_bound, edit,
                               errors, git, git_repo, load_whole, name_harness_model, name_project_model,
                               program_tree, pub_fixture, put_program_fact, recipe_built_zlib, rename_namespace, tree)
from oft.tests.test_fetch_check import (HAVE_ZSTD, OWN_CHECKER, OWN_COMMIT, Tools, make_release, name_own_model,
                                        run as run_oft)
from oft.tests.test_layout import old_layout_tree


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

    def test_a_zero_weight_harness_yaml_gives_too_fails(self):
        with tree() as t:
            self.defining(t, m_payload="0 # 100")
            data = t.yaml(self.HARNESS)
            data["distribution"]["components"]["payload"] = "0"
            self.assertIn("each above 0", claims.distribution_body_error(
                facts.split_distribution(t.read(self.DIST))[1], data))

    def test_a_changed_weight_fails(self):
        with tree() as t:
            self.defining(t, m_payload="89 # 100", m_base="7 # 100")
            self.assertEqual(t.generate(check=True), 1)
            self.assertIn(self.DIST + ": its component weights 89/100, 1/50, 1/50, None, 7/100 are not harness.yaml's "
                          "components, each above 0", t.last_output)

    def test_the_record_form_passes(self):
        """The second form claims.py reads, for a model whose Fs.Fs is a record."""
        with tree(render=False) as t:
            self.assertIsNone(claims.distribution_body_error(self.record_form(t), t.yaml(self.HARNESS)))
            # a tree(render=False), so this render is its first, with the body in the record form
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(t.generate(check=True), 0, t.last_output)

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

    def test_another_fs0_in_the_record_form_fails(self):
        """A negative control: an fs0 that the model may accept but neither form writes."""
        with tree(render=False) as t:
            other = "Definition fs0 : Fs.Fs := Fs.fs_create_file Fs.fs_empty path []"
            body = self.record_form(t).replace(self.RECORD["fs0"][2], other + ".")
            self.assertIn(other, body)
            self.assertEqual(claims.distribution_body_error(body, t.yaml(self.HARNESS)),
                             "it is not the form tools/oft/claims.py reads, from its sentence 9: %r" % other)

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

    def test_the_record_form_with_an_envp_component_fails(self):
        """The record form is for the plain bytes payload with no envp component alone: with an envp component, a body
        that passes in the first form is refused in the record form."""
        def with_envp(body, key):
            missing, components = "missing_file_entries missing_file_nonneg.\n", "missing_file; cd_scale"
            self.assertEqual((body.count(missing), body.count(components)), (1, 1))
            return body.replace(missing, missing + (
                "Definition m_envp_each : Q := (2 # 100)%Q.\n"
                "Definition envp_entries : list (FinCore * Q) :=\n"
                "  [ (file_core (path_argv prog path) [" + shapes.bytes_term(b"A=1") + "] fs0 " + key
                + " stdin0 [], m_envp_each) ].\n"
                "Lemma envp_nonneg : forall e, List.In e envp_entries -> (0 <= snd e)%Q.\n"
                "Proof. apply entries_nonneg_of_forallb. reflexivity. Qed.\n"
                "Definition envp : CoreDistribution := finite_support envp_entries envp_nonneg.\n")).replace(
                components, "missing_file; envp; cd_scale")
        with tree(render=False) as t:
            data = t.yaml(self.HARNESS)
            data["distribution"]["envp"] = ["A=1"]
            data["distribution"]["components"]["envp"] = "1/50"
            first = with_envp(facts.split_distribution(t.read(self.DIST))[1], "path")
            self.assertIsNone(claims.distribution_body_error(first, data))
            self.assertEqual(claims.distribution_body_error(with_envp(self.record_form(t), "input_key"), data),
                             "it is not the form tools/oft/claims.py reads, from its sentence 9: %r" % self.FS0)
        with self.assertRaises(ValueError):
            claims.distribution_form(False, 1, 0, record=True)

    def test_the_record_form_with_an_alphabet_fails(self):
        """As with an envp component: a body that passes in the first form with an alphabet is refused in the record
        form."""
        alpha = ("Definition alpha : list byte :=\n  List.nodup (fun x y => decide (x = y)) %s.\n"
                 "Lemma alpha_nodup : List.NoDup alpha.\nProof. apply List.NoDup_nodup. Qed.\n"
                 "Lemma alpha_ne : alpha <> [].\nProof. intros H. vm_compute in H. discriminate H. Qed.\n"
                 % shapes.bytes_term(claims.ALPHABETS["digits"]))

        def with_alpha(body, payload, over):
            p, call = "Definition p : Q :=", payload + " hdr p "
            self.assertEqual((body.count(p), body.count(call)), (1, 1))
            return body.replace(p, alpha + p).replace(call, over + " alpha alpha_nodup alpha_ne hdr p ")
        with tree(render=False) as t:
            data = t.yaml(self.HARNESS)
            data["distribution"]["payload"].update(alphabet="digits", alphabet_size=10)
            first = with_alpha(facts.split_distribution(t.read(self.DIST))[1], "file_geometric_prefix_argv1",
                               "file_geometric_prefix_over_argv1")
            self.assertIsNone(claims.distribution_body_error(first, data))
            # with an alphabet, the first form is the one form compared, and a record-form body leaves it at its fs0,
            # sentence 9: the 8 sentences before it (the three Requires, Import ListNotations, Open Scope, prog, path,
            # envp0) are in both forms
            self.assertEqual(claims.distribution_body_error(
                with_alpha(self.record_form(t), "file_geometric_prefix", "file_geometric_prefix_over"), data),
                "it is not the form tools/oft/claims.py reads, from its sentence 9: %r" % self.FS0)
        with self.assertRaises(ValueError):
            claims.distribution_form(True, None, 0, record=True)

    def test_the_record_form_files_pass(self):
        """The record-form Distribution.v files of openssl/client, zlib/compress_roundtrip_full_fuzzer and
        zlib/minigzip_fuzzer, which the record form was made for, each with its harness.yaml's distribution block
        (fixtures/record-form/README.md says how each relates to main's)."""
        fixtures = os.path.join(HERE, "fixtures", "record-form")
        for unit in ("openssl/client", "zlib/compress_roundtrip_full_fuzzer", "zlib/minigzip_fuzzer"):
            with self.subTest(unit=unit):
                body = facts.split_distribution(facts.read_raw(os.path.join(fixtures, unit, "Distribution.v")))[1]
                self.assertIn(self.FS0 + ".", body)
                data = yamlio.load_file(os.path.join(fixtures, unit, "distribution.yaml"))
                self.assertIsNone(claims.distribution_body_error(body, data))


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

    def test_a_may_fail_halts_statement_is_not_called_stronger_than_the_budget_one(self):
        """halts_may_fail with Exits.any does not imply halts_within_budget with exits 0 and 2: an exit with
        status 77 or 78 satisfies the first and falsifies the second."""
        with tree() as t:
            s = " ".join(t.read("projects/zlib/checksum_fuzzer/Statements.v").split())
        self.assertIn("It covers every input and any refusal, unlike [plain_halts], but allows any exit status.", s)
        self.assertIn("It covers every input and any refusal, unlike [ubsan_halts], but allows any exit status.", s)
        self.assertNotIn("stronger than", s)

    def test_no_asan_entry_names_the_driver_among_the_instrumented_code(self):
        """The driver is compiled without a sanitizer in every build (theorem-labs/oss-verify,
        infra/base-builder/toolchain.sh, line 103), so an ASan statement that lists it among the code the build
        instruments says more than its proof shows (OSSV-537, R9). The literal check catches a library name with a
        dot, such as llama.cpp, which the regular expression's [^.)]* stops at."""
        for block in ("agree_asan", "agree_asan-ubsan", "agree_asan_python", "agree_asan-ubsan_python",
                      "agree_asan-ubsan_rust"):
            for library_name in ("zlib", "llama.cpp"):
                with self.subTest(block=block, library_name=library_name):
                    text = " ".join(render.fill("Statements.v.tmpl", block, library_name=library_name).split())
                    self.assertIn("instrument", text)
                    self.assertNotRegex(text, r"instruments?\b[^.)]*\bdriver")
                    self.assertNotIn("the driver, less", text)

    HALTS_BUDGET = ("plain_halts", "ubsan_halts", "asan_halts", "asan_ubsan_halts")

    def rejecting(self, t, exits=(0, 2, 78), rejects=True):
        p = "projects/zlib/checksum_fuzzer/harness.yaml"
        y = t.yaml(p)
        if rejects:
            y["rejects"] = [{"where": "source/checksum_fuzzer.c:10-12", "what": "A short input is returned 1."}]
        for n in self.HALTS_BUDGET:
            y["statements"][n]["exits"] = list(exits)
        t.put_yaml(p, y)

    def test_a_harness_that_rejects_allows_78(self):
        with tree() as t:
            self.rejecting(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            s = t.read("projects/zlib/checksum_fuzzer/Statements.v")
            r = t.read("projects/zlib/checksum_fuzzer/README.md")
        self.assertIn("Definition plain_halts : Prop :=\n  halts_within_budget Budgets.Standard.lim_source "
                      "(cons (stdpp.bitvector.definitions.Z_to_bv _ 78%Z) Exits.ok_or_refused) Images.plain.", s)
        self.assertIn("Status 78 is", s)
        self.assertIn("Definition plain_halts_may_fail : Prop :=\n  halts_may_fail Exits.any Images.plain.", s)
        self.assertIn("returning a value other than 0 or -1", r)
        self.assertIn("([lines 10-12](source/checksum_fuzzer.c#L10-L12))", r)

    def test_78_goes_with_rejects_both_ways(self):
        for exits, rejects in (((0, 2), True), ((0, 2, 78), False)):
            with tree() as t:
                self.rejecting(t, exits, rejects)
                self.assertEqual(t.generate(), 1)
                self.assertIn("exits include 78 exactly when the harness lists rejects", t.last_output)

    def test_a_rejecting_project_page_names_78(self):
        with tree() as t:
            self.rejecting(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertIn("0, 2 or 78", t.read("projects/zlib/README.md"))

    def test_mixed_exit_sets_keep_apart(self):
        """A statement is written "As [first]" only after one with the same exit
        set, and the project page names an exit set other than the commonest, with
        the builds it holds for when the harness's statements differ."""
        p = "projects/zlib/checksum_fuzzer/harness.yaml"
        with tree() as t:
            self.rejecting(t)
            y = t.yaml(p)
            y["statements"]["asan_halts"]["exits"] = "any"
            t.put_yaml(p, y)
            self.assertEqual(t.generate(), 0, t.last_output)
            s = t.read("projects/zlib/checksum_fuzzer/Statements.v")
            page = t.read("projects/zlib/README.md")
        ubsan = s[s.index("Definition plain_halts :"):s.index("Definition ubsan_halts :")]
        asan = s[s.index("Definition ubsan_halts :"):s.index("Definition asan_halts :")]
        self.assertNotIn("As [plain_halts]", asan)
        self.assertIn("As [plain_halts]", ubsan)
        self.assertIn("any status (status 0, 2 or 78 for checksum_fuzzer's plain, UBSan and ASan+UBSan builds)", page)

    def test_a_finite_may_fail_statement_does_not_say_any_status(self):
        """A may-fail statement with a finite exit set allows no more statuses than
        its budget twin, so its text names its set and does not say it allows any."""
        p = "projects/zlib/checksum_fuzzer/harness.yaml"
        with tree() as t:
            y = t.yaml(p)
            y["statements"]["plain_halts_may_fail"]["exits"] = [0, 2]
            t.put_yaml(p, y)
            self.assertEqual(t.generate(), 0, t.last_output)
            s = t.read("projects/zlib/checksum_fuzzer/Statements.v")
        doc = " ".join(s[s.index("Definition plain_halts :"):s.index("Definition plain_halts_may_fail :")].split())
        self.assertIn("Every execution of the plain build exits, with status 0 or 2, on every input", doc)
        self.assertIn("unlike [plain_halts].", doc)
        self.assertNotIn("allows any exit status", doc)
        self.assertIn("halts_may_fail Exits.ok_or_refused Images.plain.", s)

    def test_the_may_fail_family_names_each_exit_set_with_its_statements(self):
        """Where a project's may-fail statements differ in exit set, the project page gives each set with the
        statements it holds for, not "any status or status 0 or 2" for the whole family."""
        p = "projects/zlib/checksum_fuzzer/harness.yaml"
        with tree() as t:
            y = t.yaml(p)
            y["statements"]["plain_halts_may_fail"]["exits"] = [0, 2]
            t.put_yaml(p, y)
            self.assertEqual(t.generate(), 0, t.last_output)
            page = t.read("projects/zlib/README.md")
        line = next(x for x in page.splitlines() if x.startswith("- **`<build>_halts_may_fail`**"))
        self.assertIn("every execution exits, with any status (status 0 or 2 for checksum_fuzzer's plain build).",
                      line)
        self.assertNotIn("any status or status 0 or 2", page)

    def test_a_return_only_check_beside_rejects_is_named(self):
        """78 does not say which line returned, so a check that reports a failure by
        returning is allowed too; the page says so."""
        p = "projects/zlib/checksum_fuzzer/harness.yaml"
        with tree() as t:
            self.rejecting(t)
            y = t.yaml(p)
            y["checks"] = [{"kind": "invariant", "strength": "weak", "stops_with": "return-only", "live": "unknown",
                            "where": "source/checksum_fuzzer.c:10-11", "what": "A failed round trip returns 1."}]
            for s in y["statements"].values():
                if "binds_checks" in s:
                    s["binds_checks"] = False
            t.put_yaml(p, y)
            self.assertEqual(t.generate(), 0, t.last_output)
            r = t.read("projects/zlib/checksum_fuzzer/README.md")
        self.assertIn("a failure of a check above that reports it by returning (checksum_fuzzer.c:10-11) also "
                      "exits with status 78", r)

    def test_a_rejects_entry_must_point_into_the_source(self):
        p = "projects/zlib/checksum_fuzzer/harness.yaml"
        for where, msg in (("source/nope.c:1-2", "rejects[0].where names source/nope.c, which is not a source file"),
                           ("source/checksum_fuzzer.c:9000-9001", "rejects[0].where runs past the end of"),
                           ("source/checksum_fuzzer.c:0-2", "rejects[0].where's range 0-2 starts at line 0 or after "
                                                            "its last line, so it names no line"),
                           ("source/checksum_fuzzer.c:0", "rejects[0].where's range 0 starts at line 0"),
                           ("source/checksum_fuzzer.c:3-2", "rejects[0].where's range 3-2 starts at line 0 or after")):
            with tree() as t:
                self.rejecting(t)
                y = t.yaml(p)
                y["rejects"][0]["where"] = where
                t.put_yaml(p, y)
                self.assertEqual(t.generate(), 1)
                self.assertIn(msg, t.last_output)

    def test_a_pending_source_lists_no_rejects(self):
        p = "projects/zlib/checksum_fuzzer/harness.yaml"
        with tree() as t:
            self.rejecting(t)
            y = t.yaml(p)
            y["source"]["pending"] = True
            y["source"]["files"] = []
            y["checks"] = []
            for s in y["statements"].values():
                s.pop("binds_checks", None)
            t.put_yaml(p, y)
            self.assertEqual(t.generate(), 1)
            self.assertIn("checks and rejects name lines of a source that is not published", t.last_output)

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

    def test_derived_statuses(self):
        with tree() as t:
            st = {s.id: s.status for s in facts.load(t.root).statements()}
            tsv = t.read("index/statements.tsv")
        self.assertEqual(st["json/fuzzer-parse_bjdata/plain_halts"], "counterexample")
        # the same run (the plain build aborts) refutes the agreement statement that names the plain build
        self.assertEqual(st["json/fuzzer-parse_bjdata/asan_agrees"], "counterexample")
        self.assertIn("json/fuzzer-parse_bjdata/plain_halts\thalts\tplain\tbudget\t0,2\tcounterexample\t"
                      "counterexamples/json/fuzzer-parse_bjdata/plain_halts\t1\t", tsv)

    def test_a_counterexample_that_exits_does_not_refute_agreement(self):
        with tree() as t:
            y = t.yaml("counterexamples/json/fuzzer-parse_bjdata/plain_halts/expect.yaml")
            y["observed"] = {"build": "plain", "exit": 77}
            t.put_yaml("counterexamples/json/fuzzer-parse_bjdata/plain_halts/expect.yaml", y)
            st = {s.id: s.status for s in facts.load(t.root).statements()}
        self.assertEqual(st["json/fuzzer-parse_bjdata/plain_halts"], "counterexample")
        self.assertEqual(st["json/fuzzer-parse_bjdata/asan_agrees"], "suspected-false")

    def test_a_witness_is_described_from_its_fields(self):
        """The page says which requests the position counts, so a reader who counts system calls is not misled."""
        with tree() as t:
            r = t.read("projects/zlib/checksum_fuzzer/README.md")
            k = t.read("analyses/known-issues.md")
        want = ("false (witnessed): with the input file `01 00 00 00 00 00 00`, refusing the 3rd memory request that "
                "backs an allocation (an mmap of 4,096 bytes; counted are each brk that asks for new pages, each "
                "anonymous mmap without MAP_FIXED and each mremap) makes the UBSan build end in an abort (SIGABRT) on "
                "an uncaught std::bad_alloc (run under qemu-riscv64 10.0.11)")
        self.assertIn(want, r)
        self.assertIn("zlib/checksum_fuzzer/ubsan_halts_may_fail", k)

    def test_a_statement_level_model_gap(self):
        with tree() as t:
            y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
            y["statements"]["plain_halts"].update(status="model-gap", gap=["vector-instructions"])
            t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            r = t.read("projects/zlib/checksum_fuzzer/README.md")
        self.assertIn("blocked by the model: the binary runs RISC-V vector instructions", r)
        self.assertIn("Some statements are blocked by the model", r)

    def test_the_identity_and_descriptor_range_features(self):
        """close_range, getresuid and getresgid, setgroups as root, capget, getppid and getsid each have a feature name
        of their own, narrower than process-control (prctl) and fd-flags (F_GETFD, F_SETFD); each renders its own words."""
        for name, words in (("descriptor-ranges", "closes ranges of descriptors"),
                            ("credentials", "calls getresuid or getresgid, or setgroups as root"),
                            ("capabilities", "calls capget"),
                            ("process-relations", "asks for its parent process or its session")):
            with self.subTest(name=name), tree() as t:
                y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
                y["statements"]["plain_halts"].update(status="model-gap", gap=[name])
                t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
                self.assertEqual(t.generate(), 0, t.last_output)
                self.assertEqual([str(f) for f in t.lint()], [])
                r = t.read("projects/zlib/checksum_fuzzer/README.md")
                self.assertIn("blocked by the model: the binary %s |" % words, r)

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

    def test_the_project_pages(self):
        with tree() as t:
            z = t.read("projects/zlib/README.md")
            im = t.read("projects/imagemagick/README.md")
            top = t.read("README.md")
            status = t.read("index/STATUS.md")
        self.assertIn("1 of OSS-Fuzz's 2 fuzz targets has statements. Of the fuzz targets OSS Verify builds and "
                      "OSS-Fuzz does not run, statements cover 1 of 1.", z)
        self.assertNotIn("plus an API driver", z)
        self.assertIn("**minigzip_fuzzer** (not built yet)", z)
        self.assertIn("Some builds are not in this release yet.", z)
        for word in ("disclosure", "finding", "withheld patch"):
            self.assertNotIn(word, z)
        self.assertIn("**Status: not yet built.** Needs Ghostscript in the build image. [What the statuses mean]", im)
        self.assertIn("[`zlib/checksum_fuzzer/plain_halts`]", top)
        self.assertIn("0 proved", top)
        self.assertIn("| [zlib](../projects/zlib/) | c++ | available | 2 of 3 | 8 |", status)

    def test_a_rebuild_is_invited_only_beside_a_source_bundle(self):
        """A rebuild needs the build scripts, which come with the source bundle:
        a real builder digest alone must not make the page invite one."""
        digest = "ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:" + "3" * 64
        invite = "A binary whose SHA-256 differs after a rebuild with it is a bug"
        with tree() as t:
            recipe_built_zlib(t, regenerate=True)
            z = t.read("projects/zlib/README.md")       # has a source bundle
            j = t.read("projects/json/README.md")       # has none
            self.assertIn("Builder image: `%s`. %s" % (digest, invite), z)
            self.assertIn("Builder image: `%s`. These binaries cannot yet be rebuilt from this release" % digest, j)
            self.assertNotIn(invite, j)
            zero = digest.split("@")[0] + "@sha256:" + "0" * 64
            r = t.yaml("release.yaml")
            r["images"]["builder"].append(zero)
            t.put_yaml("release.yaml", r)
            y = t.yaml("projects/json/project.yaml")
            y["build"]["builder"] = zero
            t.put_yaml("projects/json/project.yaml", y)
            self.assertEqual(t.generate(), 0, t.last_output)
            j = t.read("projects/json/README.md")
            self.assertIn("Builder image: not published yet", j)
            self.assertNotIn(invite, j)

    def test_counts_agree_everywhere(self):
        """The README's counts, STATUS.md's rows and index/statements.tsv are one set of numbers."""
        with tree() as t:
            tree_ = facts.load(t.root)
            n, by, held = generate.statement_counts(tree_)
            top = t.read("README.md")
            rows = [l.split("\t") for l in t.read("index/statements.tsv").splitlines()[1:]]
            prow = [l.split("\t") for l in t.read("index/projects.tsv").splitlines()[1:]]
        self.assertEqual(len(rows), n)
        for status, k in by.items():
            self.assertEqual(sum(1 for r in rows if r[5] == status), k, status)
        self.assertIn(generate.counts_sentence(tree_), top)
        self.assertEqual(sum(int(r[9]) for r in prow), n)
        self.assertEqual(sum(int(r[15]) for r in prow), by["withheld"])

    def test_project_page_links_resolve(self):
        with tree() as t:
            for rel in ("projects/json/README.md", "projects/json/fuzzer-parse_bjdata/README.md", "README.md",
                        "analyses/known-issues.md", "index/STATUS.md"):
                import re
                base = os.path.dirname(t.path(rel))
                for target in re.findall(r"\]\(([^)#:]+)(?:#[^)]*)?\)", t.read(rel)):
                    if not any(x in target for x in ("counterexamples/", "projects/", "index/", "analyses/")):
                        continue          # docs/ and the hand-written files are not in the fixture
                    self.assertTrue(os.path.exists(os.path.normpath(os.path.join(base, target))),
                                    "%s links to %s" % (rel, target))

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

    def test_the_docstring_names_each_also_conjunct(self):
        """The doc comment of an until-stopped statement names its property, each part of the trust base it assumes
        and each of its also conjuncts, by name and in order; one with none of them names none, and says that it
        assumes nothing."""
        with tree() as t:
            text = self.toy_statements(t)
        doc = {name: flat(text.split("\nDefinition %s :" % name)[0].rsplit("(** ", 1)[1])
               for name in ("plain_until_stopped_toy", "plain_until_stopped_deadline")}
        deadline = doc["plain_until_stopped_deadline"]
        self.assertIn("meet [GatewayModel.TraceProps.P_deadline].", deadline)
        self.assertIn("Assumed: [TrustBase.openssl_contract] and [TrustBase.clock_advances].", deadline)
        self.assertIn("It also states four conjuncts, each a definition of the unit's shape: [Shape.no_crash], "
                      "[Shape.own_objects], [Shape.within_budget] and [Shape.closes_each_connection].", deadline)
        toy = doc["plain_until_stopped_toy"]
        self.assertIn("meet [GatewayModel.TraceProps.P_toy]. It assumes no part of the trust base.", toy)
        self.assertNotIn("[Shape.", toy)
        self.assertNotIn("[TrustBase.", toy)
        for d in doc.values():
            self.assertTrue(d.endswith("Not claimed: that a run ends, or that it ever writes a byte. *)"), d)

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


class LiveNote(unittest.TestCase):
    """WHAT THE HARNESS CHECKS ends with how the checks confirmed in the binary were confirmed, and that sentence
    comes from each check's `live` alone: `true`, its assertion text or message found in the binary's bytes, or
    `code`, a trap check that prints no text, found by its code.  Each kind has a sentence of its own, since one true
    of both because it says less would be a weaker statement, and a harness with checks of both kinds gets one that
    names which checks are which."""

    H = "projects/zlib/checksum_fuzzer/harness.yaml"
    S = "projects/zlib/checksum_fuzzer/Statements.v"
    T = "Statements.v.tmpl"
    # what was found for a code check: the template's block code_found and the full stop that each sentence puts
    # after it; ''...'' is how a Rocq comment writes "..."
    FOUND = ("a failed check prints no text, its macro calls a trap instruction in every build, and a branch from the "
             "check's lines to a trap instruction was found in the code of each build without UBSan.")
    TEXT = "Each check was confirmed in the binary: its assertion text or message is in the binary's bytes."
    CODE = "Each check was confirmed in the binary by its code: " + FOUND
    MIXED = ("Each check was confirmed in the binary. %s: the assertion text or message is in the binary's bytes. "
             "%s: " + FOUND)
    SOME_CODE = ("Only the checks marked ''confirmed in the binary'' were confirmed in the binary, by their code: "
                 + FOUND + " For the others nothing was found, which does not mean that they are compiled out, and "
                 "no statement below relies on them.")
    SOME_MIXED = ("Only the checks marked ''confirmed in the binary'' were confirmed in the binary; for the others "
                  "nothing was found, which does not mean that they are compiled out, and no statement below relies "
                  "on them. %s: the assertion text or message is in the binary's bytes. %s: " + FOUND)

    def note(self, edit):
        """The sentence, whitespace collapsed, in the Statements.v of the fixture harness with `edit` applied to its
        checks: what WHAT THE HARNESS CHECKS says after the last check's marker."""
        with tree() as t:
            y = t.yaml(self.H)
            edit(y["checks"])
            t.put_yaml(self.H, y)
            self.assertEqual(t.generate(), 0, t.last_output)
            s = t.read(self.S)
        para = next(p for p in s.split("\n\n") if "WHAT THE HARNESS CHECKS." in p)
        return " ".join(para[para.rindex("]") + 1:].split())

    @staticmethod
    def trap(c, by):
        """Make c a trap check found in the binary by its code (live: code) or, by == "text", by its text."""
        c["stops_with"] = "trap"
        c["live"] = "code" if by == "code" else True

    # the harnesses of the cases: edits of the fixture's checks (a), (b) and (c), each stops_with: assert, live: true
    @classmethod
    def all_code(cls, cs):
        for c in cs:
            cls.trap(c, "code")

    @classmethod
    def last_code(cls, cs):
        cls.trap(cs[2], "code")

    @classmethod
    def some_code(cls, cs):
        cls.trap(cs[0], "code")
        cls.trap(cs[1], "code")
        cs[2]["live"] = "unknown"

    @classmethod
    def some_mixed(cls, cs):
        cls.trap(cs[2], "code")
        cs.append(dict(cs[0], live="unknown"))

    def test_a_harness_with_only_text_checks_keeps_the_text_sentence(self):
        self.assertEqual(self.note(lambda cs: None), self.TEXT)

    def test_a_trap_check_found_by_its_code_says_what_was_found(self):
        """It prints no text: the sentence says what was found in its place, and neither that its text is in the
        bytes nor that each part of its condition is tested."""
        self.assertEqual(self.note(self.all_code), self.CODE)
        for claim in ("assertion text or message is in the binary's bytes", "is tested"):
            self.assertNotIn(claim, self.CODE)

    def test_a_trap_check_with_text_keeps_the_text_sentence(self):
        """A trap check that prints a line before the trap has its text in the bytes (live: true): a sentence chosen
        by stops_with would tell this reader that no text was found."""
        self.assertEqual(self.note(lambda cs: [self.trap(c, "text") for c in cs]), self.TEXT)

    def test_the_sentence_differs_for_true_and_code_alone(self):
        """Two harnesses alike in every fact but `live` -- the same checks, each stops_with: trap -- say different
        things."""
        text = self.note(lambda cs: [self.trap(c, "text") for c in cs])
        self.assertNotEqual(self.note(self.all_code), text)

    def test_a_harness_with_both_kinds_names_which_checks_are_which(self):
        def first_code(cs):
            self.trap(cs[0], "code")
        for edit, text, code in ((self.last_code, "Checks (a) and (b)", "Check (c)"),
                                 (first_code, "Checks (b) and (c)", "Check (a)")):
            with self.subTest(code=code):
                self.assertEqual(self.note(edit), self.MIXED % (text, code))

    def test_only_some_checks_confirmed_all_of_them_by_code(self):
        self.assertEqual(self.note(self.some_code), self.SOME_CODE)

    def test_only_some_checks_confirmed_some_of_each(self):
        """(a) and (b) live: true, (c) live: code, and a fourth check (d) live: unknown."""
        self.assertEqual(self.note(self.some_mixed), self.SOME_MIXED % ("Checks (a) and (b)", "Check (c)"))

    def test_every_sentence_block_is_reached(self):
        """Each live_ block of the template is the sentence of one of the harnesses above, or of one whose check (c)
        is live: unknown, and the template has no other: a block no harness reaches is a sentence no test reads."""
        def last_unknown(cs):
            cs[2]["live"] = "unknown"
        mixed = {"text": "Checks (a) and (b)", "code": "Check (c)"}
        cases = {"live_all": (lambda cs: None, {}), "live_all_code": (self.all_code, {}),
                 "live_all_mixed": (self.last_code, mixed), "live_some": (last_unknown, {}),
                 "live_some_code": (self.some_code, {}), "live_some_mixed": (self.some_mixed, mixed)}
        self.assertEqual({b for b in render.blocks(self.T) if b.startswith("live_")}, set(cases))
        found = render.fill(self.T, "code_found")
        for block, (edit, values) in cases.items():
            with self.subTest(block=block):
                want = " ".join(render.rocq_comment_text(render.fill(self.T, block, found=found, **values)).split())
                self.assertEqual(self.note(edit), want)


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



class UninstrumentedWords(unittest.TestCase):
    def test_the_readme_names_what_each_build_links_uninstrumented(self):
        with tree() as t:
            h = "projects/zlib/checksum_fuzzer/harness.yaml"
            y = t.yaml(h)
            y["builds"]["asan"]["uninstrumented"] = [
                {"name": "libclang_rt.asan.a", "kind": "sanitizer-runtime"},
                {"name": "crc32_x86.S.o", "kind": "assembly", "source": "contrib/crc32_x86.S"}]
            t.put_yaml(h, y)
            self.assertEqual(t.generate(), 0)
            readme = t.read("projects/zlib/checksum_fuzzer/README.md")
            self.assertIn("- asan: `libclang_rt.asan.a` (the sanitizer runtime), `crc32_x86.S.o` from "
                          "`contrib/crc32_x86.S` (assembly)", readme)
            self.assertNotIn("is not recorded in this release", readme)

    def test_with_no_list_the_readme_says_it_is_not_recorded(self):
        with tree() as t:
            readme = t.read("projects/zlib/checksum_fuzzer/README.md")
            self.assertIn("Which other code each build links uninstrumented is not recorded in this release.", readme)
            st = t.read("projects/zlib/checksum_fuzzer/Statements.v")
            self.assertIn("in the code it instruments", st)

    def test_the_rust_allocator_shim_is_a_kind(self):
        """oss-verify's link check lists the allocator shim of a Rust ASan build as kind rust-allocator-shim."""
        shim = {"name": "client.allocator_shim.rcgu.o", "sha256": "5e" * 32}
        with tree(render=False) as t:
            y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
            y["builds"]["asan"]["uninstrumented"] = [dict(shim, kind="rust-allocator-shim")]
            self.assertEqual(schema.validate("harness", y), [])
            y["builds"]["asan"]["uninstrumented"] = [dict(shim, kind="not-a-kind")]
            errors = schema.validate("harness", y)
            self.assertEqual(len(errors), 1, errors)
            self.assertIn("uninstrumented[0].kind: 'not-a-kind' is not one of", errors[0])
        with tree() as t:
            h = "projects/zlib/checksum_fuzzer/harness.yaml"
            y = t.yaml(h)
            y["builds"]["asan"]["uninstrumented"] = [dict(shim, kind="rust-allocator-shim")]
            t.put_yaml(h, y)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertIn("- asan: `client.allocator_shim.rcgu.o` (Rust's allocator shim)",
                          t.read("projects/zlib/checksum_fuzzer/README.md"))


class PublishedModel(unittest.TestCase):
    def test_publishing_the_model_changes_the_readme_and_no_fingerprint(self):
        """semantics.published: the model is public at its commit while its version is still unreleased."""
        with tree() as t:
            r = t.yaml("release.yaml")
            r["semantics"]["version"] = "unreleased"
            t.put_yaml("release.yaml", r)
            for p in ("proofs", "counterexamples"):         # fingerprints move with the version: no evidence here
                shutil.rmtree(t.path(p), ignore_errors=True)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertIn("Nothing here can be checked from outside yet", t.read("README.md"))
            before = t.read("index/statements.tsv")
            r["semantics"]["published"] = True
            t.put_yaml("release.yaml", r)
            self.assertEqual(t.generate(), 0, t.last_output)
            readme = t.read("README.md")
            self.assertNotIn("Nothing here can be checked from outside yet", readme)
            c = r["semantics"]["commit"]
            self.assertIn("commit [`%s`](%s/commit/%s)" % (c[:12], r["semantics"]["repository"], c), readme)
            self.assertEqual(t.read("index/statements.tsv"), before)


class OwnModel(unittest.TestCase):
    """OSSV-769 and OSSV-775: a project may name its own model and checker in its project.yaml, and one harness in its
    harness.yaml, over its project's.  Its harness pages, the README and index/PROOFS.md then name each with its model
    commit, its checker and the file that names them, and keep release.yaml's words for the rest.  While no project or
    harness names one, every page reads as before, byte for byte: the exact text below is what the tools rendered
    before OSSV-769."""

    RELEASE_CHECK = ("\n\nChecking needs the checker image that release.yaml names "
                     "([docs/checking.md](../../../docs/checking.md)).\n")
    RELEASE_PROOFS = ("gives each form. Every proof uses the LPS version and the checker image that "
                      "[release.yaml](../release.yaml) names.\n\n| library |")
    RELEASE_README = (
        "statements under `projects/`. All of them use one LPS version and one static AddressSanitizer "
        "([Versions](#versions)). [docs/origin.md]",
        " version 1.0.0, for every statement and every proof ([docs/semantics.md](docs/semantics.md)) |\n"
        "| static AddressSanitizer |",
        "\n- LPS, at the commit that [release.yaml](release.yaml) names ([docs/semantics.md](docs/semantics.md)).\n")
    # what name_own_model and name_project_model give a project: release.yaml's semantics (version 1.0.0, released) at
    # OWN_COMMIT, model A of the shared fixture; and what name_harness_model gives a harness, model B
    OWN_LPS = ("version 1.0.0, commit [`%s`](https://github.com/theorem-labs/rocq-linux-process-semantics/commit/%s)"
               % (OWN_COMMIT[:12], OWN_COMMIT))
    B_LPS = ("version 1.0.0, commit [`%s`](https://github.com/theorem-labs/rocq-linux-process-semantics/commit/%s)"
             % (B_COMMIT[:12], B_COMMIT))

    @staticmethod
    def fixture(t):
        """t with a proof of zlib/checksum_fuzzer/plain_halts (a row of PROOFS.md, and the fuzz target the README
        checks), a statement of it blocked by the model, and zlib's api-driver blocked by the model, rendered."""
        st = next(s for s in facts.load(t.root).statements() if s.id == "zlib/checksum_fuzzer/plain_halts")
        t.put_yaml("proofs/zlib/checksum_fuzzer/plain_halts/proof.yaml", {
            "schema": "oss-fuzz-theorems/proof/1", "proves": st.id, "fingerprint": st.fingerprint})
        t.write("proofs/zlib/checksum_fuzzer/plain_halts/Proof.v",
                "Theorem plain_halts_holds : True. Proof. exact I. Qed.\n")
        y = t.yaml(CHECKSUM + "harness.yaml")
        y["statements"]["asan_agrees"].update(status="model-gap", gap=["vector-instructions"])
        t.put_yaml(CHECKSUM + "harness.yaml", y)
        y = t.yaml(API_DRIVER + "harness.yaml")
        y["model_gap"] = ["vector-instructions"]
        for d in y["statements"].values():
            if d["status"] == "open":
                d["status"] = "model-gap"
        t.put_yaml(API_DRIVER + "harness.yaml", y)
        assert t.generate() == 0, t.last_output

    def test_with_no_project_or_harness_at_its_own_model_the_text_is_as_before(self):
        """The text before OSSV-769, byte for byte."""
        with tree() as t:
            self.fixture(t)
            checker = t.yaml("release.yaml")["images"]["checker"]
            readme, proofs = t.read("README.md"), t.read("index/PROOFS.md")
            pages = {p: t.read(p + "README.md") for p in (CHECKSUM, API_DRIVER, "projects/json/fuzzer-parse_bjdata/")}
        for text in self.RELEASE_README:
            self.assertIn(text, readme)
        self.assertIn("-w /work %s \\\n      ./oft check zlib/checksum_fuzzer --parts" % checker, readme)
        self.assertIn(self.RELEASE_PROOFS, proofs)
        for page in pages.values():
            self.assertIn(self.RELEASE_CHECK, page)
        self.assertIn("advertises the vector extension, which this release's model does not decode, so the statements",
                      pages[CHECKSUM])
        self.assertIn("advertises the vector extension, which this release's model treats as an error, so every",
                      pages[API_DRIVER])
        for text in [readme, proofs, *pages.values()]:
            self.assertNotIn(OWN_COMMIT[:12], text)
            self.assertNotIn("project.yaml` names", text)
            self.assertNotIn("harness.yaml` names", text)
            self.assertNotIn("this project's model", text)
            self.assertNotIn("this harness's model", text)
            self.assertNotIn("this project's [project.yaml]", text)
            self.assertNotIn("this harness's [harness.yaml]", text)

    def test_a_public_project_at_its_own_model_is_named(self):
        """OSSV-775 (R1): a public project, one with no `release: private`, may name its own model too, and the pages
        name it as they name a private one's: each harness page of it, the README and PROOFS.md, with its
        project.yaml."""
        with tree() as t:
            self.fixture(t)
            name_project_model(t)
            self.assertNotIn("release", t.yaml(PUB_YAML))
            self.assertEqual(t.generate(), 0, t.last_output)
            readme, proofs = t.read("README.md"), t.read("index/PROOFS.md")
            for page in (t.read(CHECKSUM + "README.md"), t.read(API_DRIVER + "README.md")):
                self.assertIn("\n\nChecking needs the checker image that this project's "
                              "[project.yaml](../project.yaml) names, `%s`, and not the one that release.yaml names. "
                              "This image holds LPS at %s, the model of this project's statements and proofs"
                              % (A_CHECKER, self.OWN_LPS), page)
            self.assertIn("The proofs of `zlib` use the LPS commit and the checker image that their own `project.yaml` "
                          "names, and all other proofs use one LPS version", readme)
            self.assertIn("| LPS of `zlib` | %s, in the checker image `%s`, for every statement and every proof of "
                          "`zlib`: [projects/zlib/project.yaml](projects/zlib/project.yaml) names them |"
                          % (self.OWN_LPS, A_CHECKER), readme)
            self.assertIn("-w /work %s \\\n      ./oft check zlib/checksum_fuzzer --parts" % A_CHECKER, readme)
            self.assertIn("\n\n- `zlib`: LPS %s, in the checker image `%s` "
                          "([project.yaml](../projects/zlib/project.yaml))\n\n| library |" % (self.OWN_LPS, A_CHECKER),
                          proofs)

    def test_a_harness_at_its_own_model_is_named_on_its_page_and_in_the_readme_and_proofs_md(self):
        """OSSV-775, on the shared fixture: pub/own's page names the checker and the model its harness.yaml names,
        and that file, over pub's; pub/sib's page names pub's, with its project.yaml; dflt's page is as before, and
        only these four files change.  The README names both files with their models (pub's row says which fuzz
        target of pub is at a model of its own), and checks the proved pub/own in B's checker; PROOFS.md lists
        pub/own with its harness.yaml, and not pub, whose model no proved fuzz target is at.  With neither file
        naming one again, every file is what it was."""
        with tree() as t:
            self.fixture(t)
            release = t.yaml("release.yaml")["images"]["checker"]
            before = generate.render_all(facts.load(t.root))
            kept = {rel: t.read(rel) for rel in (PUB_YAML, OWN_YAML)}
            pub_fixture(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            after = generate.render_all(facts.load(t.root))
            self.assertEqual(sorted(k for k in before if after[k] != before[k]),
                             ["README.md", "index/PROOFS.md", "index/harnesses.tsv", API_DRIVER + "README.md",
                              CHECKSUM + "README.md"])
            page = after[CHECKSUM + "README.md"]
            self.assertIn("\n\nChecking needs the checker image that this harness's [harness.yaml](harness.yaml) "
                          "names, `%s`, and not the one that release.yaml names. This image holds LPS at %s, the model "
                          "of this harness's statements and proofs ([docs/checking.md](../../../docs/checking.md"
                          "#a-project-or-a-harness-at-its-own-model)).\n" % (B_CHECKER, self.B_LPS), page)
            self.assertIn("advertises the vector extension, which this harness's model does not decode, so the", page)
            sib = after[API_DRIVER + "README.md"]
            self.assertIn("\n\nChecking needs the checker image that this project's [project.yaml](../project.yaml) "
                          "names, `%s`, and not the one that release.yaml names. This image holds LPS at %s, the "
                          "model of this project's statements and proofs" % (A_CHECKER, self.OWN_LPS), sib)
            self.assertIn("advertises the vector extension, which this project's model treats as an error, so every",
                          sib)
            readme = after["README.md"]
            self.assertIn("statements under `projects/`. All of them use one static AddressSanitizer. The proofs of "
                          "the fuzz target `zlib/checksum_fuzzer` use the LPS commit and the checker image that their "
                          "own `harness.yaml` names, the other proofs of `zlib` the ones that their own `project.yaml` "
                          "names, and all other proofs use one LPS version ([Versions](#versions)). [docs/origin.md]",
                          readme)
            self.assertIn("| checker image | `%s`. It holds Rocq" % release, readme)
            self.assertIn(" version 1.0.0, for every statement and every proof of every fuzz target whose own "
                          "`harness.yaml` and whose project's `project.yaml` name no model of their own "
                          "([docs/semantics.md](docs/semantics.md)) |\n| LPS of `zlib` | %s, in the checker image "
                          "`%s`, for every statement and every proof of `zlib` but those of `zlib/checksum_fuzzer`: "
                          "[projects/zlib/project.yaml](projects/zlib/project.yaml) names them |\n| LPS of "
                          "`zlib/checksum_fuzzer` | %s, in the checker image `%s`, for every statement and every proof "
                          "of the fuzz target `zlib/checksum_fuzzer`: [projects/zlib/checksum_fuzzer/harness.yaml]"
                          "(projects/zlib/checksum_fuzzer/harness.yaml) names them |\n| static AddressSanitizer |"
                          % (self.OWN_LPS, A_CHECKER, self.B_LPS, B_CHECKER), readme)
            # "Check a proof" checks zlib/checksum_fuzzer, in the checker its own harness.yaml names
            self.assertIn("-w /work %s \\\n      ./oft check zlib/checksum_fuzzer --parts" % B_CHECKER, readme)
            self.assertIn("\n- LPS, at the commit that [release.yaml](release.yaml) names, and for "
                          "`zlib/checksum_fuzzer` at the commit that the fuzz target's own `harness.yaml` names, and "
                          "for the other fuzz targets of `zlib` at the commit that the project's own `project.yaml` "
                          "names ([docs/semantics.md](docs/semantics.md)).\n", readme)
            self.assertIn("gives each form. Every proof uses the LPS version and the checker image that "
                          "[release.yaml](../release.yaml) names, except the proofs of these fuzz targets, which use "
                          "the LPS commit and the checker image that their own `harness.yaml` names:\n\n"
                          "- `zlib/checksum_fuzzer`: LPS %s, in the checker image `%s` "
                          "([harness.yaml](../projects/zlib/checksum_fuzzer/harness.yaml))\n\n| library |"
                          % (self.B_LPS, B_CHECKER), after["index/PROOFS.md"])
            self.assertNotIn("project.yaml", after["index/PROOFS.md"])
            for rel, text in kept.items():
                t.write(rel, text)
            self.assertEqual(generate.render_all(facts.load(t.root)), before)

    def test_the_readme_s_noun_agrees_with_the_number_of_harnesses_at_their_own_model(self):
        """The README names one harness at its own model as "the fuzz target" and two as "the fuzz targets", whether
        its project names a model (the shared fixture) or not."""
        with tree() as t:
            self.fixture(t)
            name_harness_model(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertIn("The proofs of the fuzz target `zlib/checksum_fuzzer` use the LPS commit and the checker "
                          "image that their own `harness.yaml` names, and all other proofs", t.read("README.md"))
            name_harness_model(t, unit=SIB)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertIn("The proofs of the fuzz targets `zlib/api-driver` and `zlib/checksum_fuzzer` use the LPS "
                          "commit and the checker image that their own `harness.yaml` names, and all other proofs",
                          t.read("README.md"))
            name_project_model(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertIn("The proofs of the fuzz targets `zlib/api-driver` and `zlib/checksum_fuzzer` use the LPS "
                          "commit and the checker image that their own `harness.yaml` names, the other proofs of "
                          "`zlib` the ones", t.read("README.md"))

    def test_a_project_at_its_own_model_is_named_with_its_commit_and_checker(self):
        with tree() as t:
            self.fixture(t)
            release = t.yaml("release.yaml")["images"]["checker"]
            before = generate.render_all(facts.load(t.root))
            kept = {p: t.read("projects/%s/project.yaml" % p) for p in ("json", "zlib")}
            name_own_model(t, "zlib")
            self.assertEqual(t.generate(), 0, t.last_output)
            after = generate.render_all(facts.load(t.root))
            self.assertEqual(sorted(k for k in before if after[k] != before[k]),
                             ["README.md", "index/PROOFS.md", "index/harnesses.tsv", API_DRIVER + "README.md",
                              CHECKSUM + "README.md"])
            page = after[CHECKSUM + "README.md"]
            self.assertIn("\n\nChecking needs the checker image that this project's [project.yaml](../project.yaml) "
                          "names, `%s`, and not the one that release.yaml names. This image holds LPS at %s, the "
                          "model of this project's statements and proofs ([docs/checking.md]"
                          "(../../../docs/checking.md#a-project-or-a-harness-at-its-own-model)).\n"
                          % (OWN_CHECKER, self.OWN_LPS),
                          page)
            self.assertIn("advertises the vector extension, which this project's model does not decode, so the",
                          page)
            self.assertIn("names, `%s`, and not the one" % OWN_CHECKER, after[API_DRIVER + "README.md"])
            self.assertIn("advertises the vector extension, which this project's model treats as an error, so every",
                          after[API_DRIVER + "README.md"])
            readme = after["README.md"]
            self.assertIn("statements under `projects/`. All of them use one static AddressSanitizer. The proofs of "
                          "`zlib` use the LPS commit and the checker image that their own `project.yaml` names, and "
                          "all other proofs use one LPS version ([Versions](#versions)). [docs/origin.md]", readme)
            self.assertIn("| checker image | `%s`. It holds Rocq" % release, readme)
            self.assertIn(" version 1.0.0, for every statement and every proof of every project that names no model "
                          "of its own ([docs/semantics.md](docs/semantics.md)) |\n| LPS of `zlib` | %s, in the "
                          "checker image `%s`, for every statement and every proof of `zlib`: "
                          "[projects/zlib/project.yaml](projects/zlib/project.yaml) names them |\n"
                          "| static AddressSanitizer |" % (self.OWN_LPS, OWN_CHECKER), readme)
            # "Check a proof" checks zlib/checksum_fuzzer, in zlib's own checker
            self.assertIn("-w /work %s \\\n      ./oft check zlib/checksum_fuzzer --parts" % OWN_CHECKER, readme)
            self.assertIn("\n- LPS, at the commit that [release.yaml](release.yaml) names, and for `zlib` at the "
                          "commit that the project's own `project.yaml` names ([docs/semantics.md](docs/semantics.md))."
                          "\n", readme)
            self.assertIn("gives each form. Every proof uses the LPS version and the checker image that "
                          "[release.yaml](../release.yaml) names, except the proofs of these projects, which use the "
                          "LPS commit and the checker image that their own `project.yaml` names:\n\n- `zlib`: LPS %s, "
                          "in the checker image `%s` ([project.yaml](../projects/zlib/project.yaml))\n\n| library |"
                          % (self.OWN_LPS, OWN_CHECKER), after["index/PROOFS.md"])
            # a second project at its own model, unreleased and unpublished, with no proof: the README names both and
            # links no commit of json's, and PROOFS.md names zlib alone
            name_own_model(t, "json", version="unreleased")
            self.assertEqual(t.generate(), 0, t.last_output)
            readme, proofs = t.read("README.md"), t.read("index/PROOFS.md")
            json_page = t.read("projects/json/fuzzer-parse_bjdata/README.md")
            self.assertIn("The proofs of `json` and `zlib` use the LPS commit", readme)
            self.assertIn("names, and for `json` and `zlib` at the commit that the project's own", readme)
            self.assertIn("| LPS of `json` | commit `%s`, in the checker image `%s`, for every statement and every "
                          "proof of `json`:" % (OWN_COMMIT[:12], OWN_CHECKER), readme)
            self.assertEqual(proofs.count("\n- `"), 1, proofs)
            self.assertIn("names, `%s`, and not the one that release.yaml names. This image holds LPS at commit `%s`, "
                          "the model of this project's" % (OWN_CHECKER, OWN_COMMIT[:12]), json_page)
            # neither names one again: every page is what it was
            for p, text in kept.items():
                t.write("projects/%s/project.yaml" % p, text)
            self.assertEqual(generate.render_all(facts.load(t.root)), before)

    def test_a_fuzz_target_or_a_project_that_names_release_yaml_s_blocks_is_named_at_release_yaml_s_model(self):
        """A harness.yaml, or a project.yaml, that names release.yaml's model and checker puts its units at a model of
        their own (facts.Harness.own_model) that is no other model (facts.Harness.at_another_model): release.yaml's.  So
        the public text names them at release.yaml's model: the README's Versions table names no model of theirs and
        no sentence after "Check a proof" points to a page's command (check_own_model), PROOFS.md has release.yaml's
        lead alone, and the model-gap line of each page says "this release's model".  Every page is what it is while
        their files name no model, byte for byte.  Each case is laid over a fresh tree: zlib/checksum_fuzzer's
        harness.yaml (its proof is a row of PROOFS.md, and a statement of it is blocked by the model), and zlib's
        project.yaml (zlib/api-driver is blocked by the model too)."""
        for name in ("harness", "project"):
            with self.subTest(name=name), tree() as t:
                self.fixture(t)
                before = generate.render_all(facts.load(t.root))
                release = t.yaml("release.yaml")
                (name_harness_model if name == "harness" else name_project_model)(
                    t, commit=release["semantics"]["commit"], checker=release["images"]["checker"])
                self.assertEqual(t.generate(), 0, t.last_output)
                loaded = facts.load(t.root)
                unit = loaded.projects["zlib"].harnesses["checksum_fuzzer"]
                self.assertIsNotNone(unit.own_model())
                self.assertFalse(unit.at_another_model())
                after = generate.render_all(loaded)
                readme = after["README.md"]
                for text in self.RELEASE_README:
                    self.assertIn(text, readme)
                self.assertNotIn("| LPS of `zlib", readme)
                self.assertNotIn(CHECK_OWN_README, readme)
                self.assertIn(self.RELEASE_PROOFS, after["index/PROOFS.md"])
                self.assertIn("which this release's model does not decode", after[CHECKSUM + "README.md"])
                self.assertIn("which this release's model treats as an error", after[API_DRIVER + "README.md"])
                self.assertEqual(after, before)


def docker_command(checker, unit, parts="statements,proofs"):
    """The `docker run` command of the README's "Check a proof" (README.md.tmpl docker_check) in checker for unit,
    written out here so that a change to it fails, with the newline that ends it."""
    return ('    docker run --rm --network none --ulimit stack=-1:-1 -u "$(id -u):$(id -g)" -e HOME=/tmp '
            '-e PYTHONPATH=/pydeps \\\n      -v "$HOME/oft-pydeps:/pydeps:ro" -v "$PWD:/work" -w /work %s \\\n'
            '      ./oft check %s --parts %s\n' % (checker, unit, parts))


# The sentence the README's "Check a proof" gives while a fuzz target is at a model of its own
CHECK_OWN_README = ("The page of a fuzz target at a model of its own ([Versions](#versions)) that has a published "
                    "build gives its checker image and the command that checks it in that image, in the section "
                    "\"Check it\".")
CHECK_OWN_PAGE = ("\n\nThe command below checks the statements and the proofs of this fuzz target in that image. The "
                  "part `proofs` needs a unit with a proof: `oft check` refuses it for a fuzz target that has none. To "
                  "check a fuzz target with no proof, end the command with `--parts statements` in place of `--parts "
                  "statements,proofs`; that checks its statements. Run the command in the top folder of the "
                  "repository, after `./oft fetch zlib` and the `pip install` command of [Check a proof]"
                  "(../../../README.md#check-a-proof):\n\n")


class MovedUnitCommand(unittest.TestCase):
    """OSSV-798 (its plan, D1 and t3): the page of a fuzz target at a model of its own gives, in its section "Check it",
    its model commit, its checker, the file that names them (harness.yaml or project.yaml) and then the complete command
    for checking its statements and, when the target has a proof, its proofs.  A fuzz target at
    release.yaml's model keeps today's sentence.  The README's "Check a proof" says that such a page gives the command,
    and index/harnesses.tsv gives each fuzz target's model commit and checker in its last two columns."""

    @staticmethod
    def check_it(t, rel):
        """The section "Check it" of the page of the fuzz target folder rel, to the end of the page."""
        page = t.read(rel + "README.md")
        return page[page.index("\n## Check it\n"):]

    @staticmethod
    def assert_release_page(test, page, unit):
        """The assert of test (a TestCase) that page, the page of the fuzz target unit, keeps release.yaml's section
        "Check it", from its heading to the end of the page, byte for byte: the one home of this check, which
        assert_release_check and MovedUnitPages call."""
        test.assertEqual(page[page.index("\n## Check it\n"):], "\n## Check it\n    ./oft fetch %s && ./oft check %s%s"
                         % (unit.split("/")[0], unit, OwnModel.RELEASE_CHECK))

    def assert_release_check(self, t, rel, unit):
        """The page of unit, at rel, keeps release.yaml's section "Check it", byte for byte (assert_release_page)."""
        self.assert_release_page(self, t.read(rel + "README.md"), unit)

    def test_a_harness_at_its_own_model_gives_its_command_in_its_checker(self):
        with tree() as t:
            OwnModel.fixture(t)
            release_checker = t.yaml("release.yaml")["images"]["checker"]
            name_harness_model(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            own = self.check_it(t, CHECKSUM)
            self.assertIn("Checking needs the checker image that this harness's [harness.yaml](harness.yaml) names, "
                          "`%s`, and not the one that release.yaml names." % B_CHECKER, own)
            self.assertIn("/commit/%s)" % B_COMMIT, own)
            command = docker_command(B_CHECKER, OWN)
            self.assertTrue(own.endswith("#a-project-or-a-harness-at-its-own-model))." + CHECK_OWN_PAGE + command), own)
            self.assertNotIn(release_checker, own)
            self.assertNotIn("project.yaml", own)
            # the README checks the same fuzz target in the same checker: the same command, byte for byte
            self.assertIn("\n" + command + "\n" + CHECK_OWN_README + "\n\n`oft check` does these steps.",
                          t.read("README.md"))
            # its sibling and json's fuzz target are at release.yaml's model
            self.assert_release_check(t, API_DRIVER, SIB)
            self.assert_release_check(t, DFLT_PAGE, DFLT)

    def test_a_project_at_its_own_model_gives_each_of_its_fuzz_targets_its_command(self):
        with tree() as t:
            OwnModel.fixture(t)
            name_project_model(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            for rel, unit in ((CHECKSUM, OWN), (API_DRIVER, SIB)):
                with self.subTest(unit=unit):
                    text = self.check_it(t, rel)
                    self.assertIn("Checking needs the checker image that this project's [project.yaml](../project.yaml)"
                                  " names, `%s`, and not the one that release.yaml names." % A_CHECKER, text)
                    self.assertIn("/commit/%s)" % A_COMMIT, text)
                    parts = "statements,proofs" if unit == OWN else "statements"
                    self.assertTrue(text.endswith(docker_command(A_CHECKER, unit, parts)), text)
                    self.assertNotIn("harness.yaml", text)
            self.assert_release_check(t, DFLT_PAGE, DFLT)

    def test_a_fuzz_target_whose_file_names_release_yaml_s_model_and_checker_gets_release_yaml_s_text(self):
        """A harness.yaml, or a project.yaml, may name the blocks of release.yaml's model and checker.  Its unit is then
        at a model of its own (facts.Harness.own_model) and not at another model (facts.Harness.at_another_model): it is
        checked in release.yaml's checker.  So its page says what the page of a fuzz target at release.yaml's model says
        (needs_release), and gives no checker of its own, no file that names one and no command (finding 5 of review
        6095967685 of #3257).  Each case is laid over a fresh tree."""
        for name, named in (("harness", (OWN,)), ("project", (OWN, SIB))):
            with self.subTest(name=name), tree() as t:
                OwnModel.fixture(t)
                release = t.yaml("release.yaml")
                (name_harness_model if name == "harness" else name_project_model)(
                    t, commit=release["semantics"]["commit"], checker=release["images"]["checker"])
                self.assertEqual(t.generate(), 0, t.last_output)
                loaded = facts.load(t.root)
                for unit in named:
                    p, n = unit.split("/")
                    self.assertIsNotNone(loaded.projects[p].harnesses[n].own_model(), unit)
                    self.assertFalse(loaded.projects[p].harnesses[n].at_another_model(), unit)
                for rel, unit in ((CHECKSUM, OWN), (API_DRIVER, SIB), (DFLT_PAGE, DFLT)):
                    self.assert_release_check(t, rel, unit)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_moved_fuzz_target_with_no_proof_is_told_the_command_that_checks_it(self):
        """Run both published commands through oft check. The fixture's checksum_fuzzer has a proof and
        api-driver has only statements."""
        with tree() as t, tempfile.TemporaryDirectory() as d:
            assets = os.path.join(d, "assets")
            os.mkdir(assets)
            make_release(t, assets)
            self.assertEqual(run_oft(fetch.fetch, t.root, ["zlib"], source=assets)[0], 0)
            t.write("toolchain/allowed-axioms.txt", "Corelib.Init.Something.prim\n")
            OwnModel.fixture(t)
            name_project_model(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            pages = {unit: self.check_it(t, rel) for rel, unit in ((CHECKSUM, OWN), (API_DRIVER, SIB))}
            (proved_parts,) = re.findall(r"\./oft check %s --parts (\S+)\n" % OWN, pages[OWN])
            (statement_parts,) = re.findall(r"\./oft check %s --parts (\S+)\n" % SIB, pages[SIB])
            self.assertEqual(proved_parts, "statements,proofs")
            self.assertEqual(statement_parts, "statements")
            stand_ins = Tools(d)
            with mock.patch.dict(os.environ, {"PATH": stand_ins.bin + os.pathsep + os.environ["PATH"]}):
                rc, out = run_oft(check.run, t.root, [OWN], parts=proved_parts)
                self.assertEqual(rc, 0, out)
                self.assertIn("proves zlib/checksum_fuzzer/plain_halts", out)
                self.assertIn("2 step(s) passed, 0 failed", out)
                rc, out = run_oft(check.run, t.root, [SIB], parts=statement_parts)
                self.assertEqual(rc, 0, out)
                self.assertIn("1 step(s) passed, 0 failed", out)
                self.assertNotIn("nothing to check for part proofs", out)

    def test_the_readme_says_where_a_moved_fuzz_target_s_command_is_and_names_both_kinds(self):
        """The sentence comes after the README's command while a harness or a project is at a model of its own, and
        the README names both; with neither, the README is as before, byte for byte."""
        with tree() as t:
            OwnModel.fixture(t)
            before = t.read("README.md")
            self.assertIn(docker_command(t.yaml("release.yaml")["images"]["checker"], OWN)
                          + "\n`oft check` does these steps.", before)
            self.assertNotIn(CHECK_OWN_README, before)
            kept = {rel: t.read(rel) for rel in (PUB_YAML, OWN_YAML)}
            for name in ("harness", "project", "both"):
                with self.subTest(name=name):
                    if name in ("harness", "both"):
                        name_harness_model(t)
                    if name in ("project", "both"):
                        name_project_model(t)
                    self.assertEqual(t.generate(), 0, t.last_output)
                    readme = t.read("README.md")
                    checker = B_CHECKER if name != "project" else A_CHECKER
                    self.assertIn(docker_command(checker, OWN) + "\n" + CHECK_OWN_README
                                  + "\n\n`oft check` does these steps.", readme)
                    self.assertEqual(readme.count(CHECK_OWN_README), 1)
                    if name in ("harness", "both"):
                        self.assertIn("| LPS of `zlib/checksum_fuzzer` | %s, in the checker image `%s`" % (
                            OwnModel.B_LPS, B_CHECKER), readme)
                        self.assertIn("[projects/zlib/checksum_fuzzer/harness.yaml]", readme)
                    if name in ("project", "both"):
                        self.assertIn("| LPS of `zlib` | %s, in the checker image `%s`" % (OwnModel.OWN_LPS, A_CHECKER),
                                      readme)
                        self.assertIn("[projects/zlib/project.yaml](projects/zlib/project.yaml) names them", readme)
                    for rel, text in kept.items():
                        t.write(rel, text)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(t.read("README.md"), before)

    def test_index_harnesses_tsv_gives_each_fuzz_target_s_model_and_checker(self):
        """Its header ends `model` and `checker`, and each row gives its fuzz target's model commit and checker, its
        harness.yaml's, else its project.yaml's, else release.yaml's: the default ones too."""
        with tree() as t:
            release = t.yaml("release.yaml")
            default = [release["semantics"]["commit"], release["images"]["checker"]]
            units = sorted("%s/%s" % (h.project.name, h.name) for h in facts.load(t.root).harnesses())
            for moved, want in ((None, {}),
                                (pub_fixture, {OWN: [B_COMMIT, B_CHECKER], SIB: [A_COMMIT, A_CHECKER]})):
                with self.subTest(moved=sorted(want)):
                    if moved:
                        moved(t)
                        self.assertEqual(t.generate(), 0, t.last_output)
                    lines = t.read("index/harnesses.tsv").splitlines()
                    header = lines[0].split("\t")
                    self.assertEqual(header[-3:], ["model_gap", "model", "checker"])
                    rows = {}
                    for line in lines[1:]:
                        cells = line.split("\t")
                        self.assertEqual(len(cells), len(header), line)
                        rows["/".join(cells[:2])] = cells[-2:]
                    self.assertEqual(sorted(rows), units)
                    self.assertIn(DFLT, rows)
                    self.assertEqual(rows, {u: want.get(u, default) for u in units})


class MovedUnitPages(unittest.TestCase):
    def assert_moved_pages(self, root):
        """Each published fuzz target of the tree at root that is at a model of its own (unitmodel's own): at another
        model than release.yaml's (facts.Harness.at_another_model), its page gives the README's command in its own
        checker with the parts it has; at release.yaml's model by its own file's blocks, its page keeps release.yaml's
        section "Check it", byte for byte, the section of the page of a fuzz target at release.yaml's model
        (generate.harness_readme, needs_release; MovedUnitCommand.assert_release_page).  Returns the units of the tree
        and the units of each kind: (at another model, at release.yaml's)."""
        loaded = load_whole(root)
        models = unitmodel.units_of_tree(root)
        kinds = ([], [])
        for unit, model in models.items():
            if not model.own:
                continue
            project, harness = unit.split("/")
            h = loaded.projects[project].harnesses[harness]
            if not h.builds():
                continue
            with self.subTest(unit=unit), open(loaded.path(h.dir, "README.md"), encoding="utf-8") as f:
                page = f.read()
                if h.at_another_model():
                    parts = "statements,proofs" if any(st.proof for st in h.statements.values()) else "statements"
                    self.assertIn(docker_command(model.checker, unit, parts), page)
                    kinds[0].append(unit)
                else:
                    MovedUnitCommand.assert_release_page(self, page, unit)
                    kinds[1].append(unit)
        return models, kinds

    @unittest.skipUnless(os.path.isfile(os.path.join(REPO, "release.yaml"))
                         and os.path.isdir(os.path.join(REPO, "projects")),
                         "no release.yaml or projects/ around tools/oft: the runner image holds tools/oft alone")
    def test_every_published_moved_unit_names_the_parts_available_to_check(self):
        models, _ = self.assert_moved_pages(REPO)
        self.assertGreater(len(models), 1000, "a wrong tree cannot pass empty")

    def test_a_unit_whose_own_file_names_release_yaml_s_blocks_keeps_release_yaml_s_section_check_it(self):
        """Of the fixture's fuzz targets with a published build, zlib/checksum_fuzzer names model B in its harness.yaml
        and json/fuzzer-parse_bjdata names release.yaml's model and checker in its project.yaml: the first is at
        another model and its page gives the command; the second is at a model of its own but not at another model, so
        its page keeps release.yaml's section "Check it", byte for byte.  No unit of the repository is at release.yaml's
        model by its own file today: each fuzz target whose own file names a model (openssl/client and four of zlib's,
        each by its harness.yaml) is at another model.  So the walk over the repository above holds the first kind
        alone; this case holds the second (OSSV-135's architect, 2026-12-01 20:57Z), and so does MovedUnitCommand's
        test_a_fuzz_target_whose_file_names_release_yaml_s_model_and_checker_gets_release_yaml_s_text."""
        with tree() as t:
            OwnModel.fixture(t)
            release = t.yaml("release.yaml")
            name_harness_model(t)
            name_project_model(t, "json", commit=release["semantics"]["commit"], checker=release["images"]["checker"])
            self.assertEqual(t.generate(), 0, t.last_output)
            _, (another, release_model) = self.assert_moved_pages(t.root)
            self.assertIn(OWN, another)
            self.assertIn(DFLT, release_model)


CHECKSUM = "projects/zlib/checksum_fuzzer/"
API_DRIVER = "projects/zlib/api-driver/"
DFLT_PAGE = "projects/json/fuzzer-parse_bjdata/"
# two scenarios of the upstream fuzz target and two functions of a debug build: stand-ins, not facts of zlib
SCENARIOS = [{"name": "gzip-stream", "reason": "The recipe builds zlib without its gzip file functions."},
             {"name": "large-window", "reason": "The driver caps the window at 15 bits."}]
DEBUG_ADDITIONS = [{"function": "z_debug_dump", "source": "zutil.c"},
                   {"function": "inflate_table_check", "source": "contrib/debug/inftrees_check.c"}]
SANITIZERS = {"plain": "none", "ubsan": "undefined", "asan": "address", "asan-ubsan": "address+undefined"}


def flat(text):
    """text with every run of white space read as one space: the words of wrapped prose."""
    return " ".join(text.split())


def statement_docs(text):
    """{statement name: its doc comment, flat} of a rendered Statements.v."""
    return {m.group(2): flat(m.group(1)) for m in re.finditer(r"\(\*\* (.*?) \*\)\nDefinition (\w+)", text, re.S)}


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


EXCLUDED_DOC = ("No binary that this statement is about runs these scenarios of the upstream fuzz target: "
                "- gzip-stream: The recipe builds zlib without its gzip file functions. "
                "- large-window: The driver caps the window at 15 bits.")
EXCLUDED_README = ("No binary that the statements here are about runs these scenarios of the upstream fuzz target:\n\n"
                   "- `gzip-stream`: The recipe builds zlib without its gzip file functions.\n"
                   "- `large-window`: The driver caps the window at 15 bits.")
DEBUG_DOC = ("Each binary that this statement is about contains zlib built with its debug configuration: ENABLE_DEBUG "
             "and UNITTESTS. The statement claims only the exact binary of each build that it is about. It claims "
             "nothing about zlib built without this configuration. The harness calls these functions, which this "
             "build makes callable from outside their file: - [z_debug_dump] in zutil.c - [inflate_table_check] in "
             "contrib/debug/inftrees_check.c The maintainers of zlib can refuse a witness found only through these "
             "functions.")
DEBUG_README = ("Each binary that the statements here are about contains zlib built with its debug configuration: "
                "`ENABLE_DEBUG` and `UNITTESTS`. Each statement claims only the exact binary of each build that it is "
                "about. It claims nothing about zlib built without this configuration.\n\n"
                "The harness calls these functions, which this build makes callable from outside their file:\n\n"
                "- `z_debug_dump` in `zutil.c`\n- `inflate_table_check` in `contrib/debug/inftrees_check.c`\n\n"
                "The maintainers of zlib can refuse a witness found only through these functions.")


class ExcludedScenariosAndDebugBuild(unittest.TestCase):
    """harness.yaml excluded_scenarios, deviation and debug_additions: comment text in every rendered statement's doc
    and in the harness README, which `oft generate --check` holds to the facts (spec R3, check C3)."""

    def test_two_excluded_scenarios_are_in_each_statement_and_in_the_readme(self):
        with tree() as t:
            with_fields(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            docs = statement_docs(t.read(CHECKSUM + "Statements.v"))
            self.assertEqual(sorted(docs), sorted(t.yaml(CHECKSUM + "harness.yaml")["statements"]))
            for name, doc in docs.items():
                self.assertIn(EXCLUDED_DOC, doc, name)
                self.assertNotIn("debug configuration", doc, name)
            readme = t.read(CHECKSUM + "README.md")
            self.assertIn(EXCLUDED_README, readme)
            self.assertNotIn("debug configuration", readme)
            self.assertEqual(t.generate(check=True), 0, t.last_output)

    def test_a_debug_build_names_its_configuration_its_functions_and_the_refusal_in_both_files(self):
        with tree() as t:
            with_fields(t, scenarios=None, enable_debug=True, unittests=True, additions=DEBUG_ADDITIONS)
            self.assertEqual(t.generate(), 0, t.last_output)
            docs = statement_docs(t.read(CHECKSUM + "Statements.v"))
            self.assertEqual(len(docs), 11)
            for name, doc in docs.items():
                self.assertTrue(doc.endswith(DEBUG_DOC), name)
                self.assertNotIn("scenarios of the upstream fuzz target", doc, name)
            readme = t.read(CHECKSUM + "README.md")
            self.assertIn(DEBUG_README, readme)
            self.assertIn("- `enable_debug` is `true`: the builds compile zlib with its `ENABLE_DEBUG` setting.",
                          readme)
            self.assertIn("- `unittests` is `true`: the builds compile zlib with its `UNITTESTS` setting.", readme)

    def test_one_debug_setting_is_named_alone(self):
        with tree() as t:
            with_fields(t, scenarios=None, unittests=True)
            self.assertEqual(t.generate(), 0, t.last_output)
            doc = statement_docs(t.read(CHECKSUM + "Statements.v"))["plain_halts"]
            self.assertIn("contains zlib built with its debug configuration: UNITTESTS. The statement claims only", doc)
            self.assertNotIn("ENABLE_DEBUG", doc)
            self.assertNotIn("can refuse a witness", doc)       # no debug_additions: no list and no refusal note
            readme = t.read(CHECKSUM + "README.md")
            self.assertIn("its debug configuration: `UNITTESTS`. Each statement", readme)
            self.assertIn("- `enable_debug` is `false`: the builds compile zlib without its `ENABLE_DEBUG` setting.",
                          readme)

    def test_the_readme_says_each_deviation_field_in_words(self):
        with tree() as t:
            with_fields(t, scenarios=None)
            self.assertEqual(t.generate(), 0, t.last_output)
            readme = t.read(CHECKSUM + "README.md")
            self.assertIn(
                "## The build these statements are about\n"
                "The `deviation` record in harness.yaml says what these builds are. It also says where they differ "
                "from the builds of OSS-Fuzz.\n\n"
                "- `library_commit` is `51b7f2abdade71cd9bb0e7a373ef2610ec6f9daf`: the builds use zlib at this "
                "commit.\n"
                "- `tls_backend` is `none`: the binaries link no TLS library.\n"
                "- `enable_debug` is `false`: the builds compile zlib without its `ENABLE_DEBUG` setting.\n"
                "- `unittests` is `false`: the builds compile zlib without its `UNITTESTS` setting.\n"
                "- `sanitizer` gives the sanitizers of each build:\n"
                "  - plain: no sanitizer\n  - ubsan: UndefinedBehaviorSanitizer\n  - asan: AddressSanitizer\n"
                "  - asan-ubsan: AddressSanitizer and UndefinedBehaviorSanitizer\n"
                "- `origin` (where the fuzz target comes from) is `oss-fuzz`: the fuzz target is the file of "
                "OSS-Fuzz.\n"
                "- `harness_origin` (what the harness source is) is `patched`: the build applies a patch to the "
                "harness source.\n"
                "- `architecture` is `riscv64`: the binaries are riscv64 programs.\n\n"
                "## What the harness checks\n", readme)
            self.assertNotIn("scenarios of the upstream fuzz target", readme)
            y = t.yaml(CHECKSUM + "harness.yaml")
            y["deviation"]["tls_backend"] = "wolfssl"
            t.put_yaml(CHECKSUM + "harness.yaml", y)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertIn("- `tls_backend` is `wolfssl`: the binaries link the TLS library wolfSSL.\n",
                          t.read(CHECKSUM + "README.md"))

    def test_with_every_build_withheld_the_readme_says_that_no_check_reads_tls_backend(self):
        """No published build has a scan, so deviation.compare takes any tls_backend: the README says that, and not
        what the binaries link.  A harness that publishes a build says what they link, as before, also with another
        build withheld."""
        unread = "- `tls_backend` is `%s`: no published build has a scan, so no check reads this value.\n"
        with tree() as t:
            n = 0
            for rel, only in ((CHECKSUM, None), (API_DRIVER, {"asan-ubsan"})):
                with_fields(t, rel=rel, scenarios=None)
                y = t.yaml(rel + "harness.yaml")
                y["deviation"]["tls_backend"] = "openssl"
                withheld = only or set(y["builds"])
                for b in withheld:
                    y["builds"][b] = {"file": y["builds"][b]["file"], "withheld": "not-yet-published"}
                    n += 1
                for s in y["statements"].values():
                    if withheld & set(s["builds"]):
                        for k in ("witness", "binds_checks"):
                            s.pop(k, None)
                        s["status"], s["withheld"] = "withheld", "not-yet-published"
                t.put_yaml(rel + "harness.yaml", y)
            r = t.yaml("release.yaml")
            r["counts"]["binaries"] -= n
            t.put_yaml("release.yaml", r)
            self.assertEqual(t.generate(), 1)         # checksum_fuzzer's statement files are no longer produced
            for line in t.last_output.splitlines():
                if line.endswith("no longer produce; remove it"):
                    os.unlink(t.path(line.split(":")[0]))
            for tls in ("openssl", "none"):
                y = t.yaml(CHECKSUM + "harness.yaml")
                y["deviation"]["tls_backend"] = tls
                t.put_yaml(CHECKSUM + "harness.yaml", y)
                self.assertEqual(t.generate(), 0, t.last_output)
                readme = t.read(CHECKSUM + "README.md")
                self.assertIn("commit.\n" + unread % tls + "- `enable_debug` is", readme)
                self.assertNotIn("TLS library", readme)
            readme = t.read(API_DRIVER + "README.md")
            self.assertIn("commit.\n- `tls_backend` is `openssl`: the binaries link the TLS library OpenSSL.\n", readme)
            self.assertNotIn("no check reads", readme)

    def test_a_withheld_statement_gets_none_of_the_text(self):
        with tree() as t:
            with_fields(t, rel=API_DRIVER, enable_debug=True, additions=DEBUG_ADDITIONS)
            self.assertEqual(t.generate(), 0, t.last_output)
            s = t.read(API_DRIVER + "Statements.v")
            self.assertIn("(* asan_ubsan_agrees: withheld; see README.md. *)\n", s)
            docs = statement_docs(s)
            self.assertNotIn("asan_ubsan_agrees", docs)
            for name, doc in docs.items():
                self.assertIn(EXCLUDED_DOC, doc, name)
                self.assertIn("The driver calls these functions, which this build makes callable from outside their "
                              "file", doc)
            self.assertEqual(flat(s).count("No binary that this statement is about"), len(docs))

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

    def test_a_harness_with_none_of_the_fields_renders_as_before_them(self):
        """No section, no paragraph and no blank line of the new text: removing the fields renders every file as
        it was before they were added."""
        with tree() as t:
            before = generate.render_all(facts.load(t.root))
            readme = before[CHECKSUM + "README.md"]
            for absent in ("## The build these statements are about", "## Instances", "debug configuration",
                           "scenarios of the upstream fuzz target"):
                self.assertNotIn(absent, readme + before[CHECKSUM + "Statements.v"])
            self.assertIn("prints each return value.\n\n## What the harness checks\n", readme)
            self.assertIn("| open |\n\n## Builds\n", readme)
            plain = t.read(CHECKSUM + "harness.yaml")
            statements = t.yaml(CHECKSUM + "harness.yaml")["statements"]
            statements["plain_halts"]["instance"] = InstanceList.HALTS
            with_fields(t, enable_debug=True, additions=DEBUG_ADDITIONS, statements=statements)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertIn("## Instances", t.read(CHECKSUM + "README.md"))
            t.write(CHECKSUM + "harness.yaml", plain)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(generate.render_all(facts.load(t.root)), before)
            self.assertEqual(t.generate(check=True), 0, t.last_output)

    def test_rendered_before_a_scenario_was_added_fails_the_check(self):
        with tree() as t:
            with_fields(t, scenarios=SCENARIOS[:1])
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(t.generate(check=True), 0, t.last_output)
            with_fields(t)
            self.assertEqual(t.generate(check=True), 1)
            self.assertIn(CHECKSUM + "Statements.v: differs from its rendering", t.last_output)
            self.assertIn(CHECKSUM + "README.md: differs from its rendering", t.last_output)

    def test_rendered_before_enable_debug_was_set_true_fails_the_check(self):
        with tree() as t:
            with_fields(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            with_fields(t, enable_debug=True)
            self.assertEqual(t.generate(check=True), 1)
            self.assertIn(CHECKSUM + "Statements.v: differs from its rendering", t.last_output)
            self.assertIn(CHECKSUM + "README.md: differs from its rendering", t.last_output)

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


WORKFLOWS = os.path.join(REPO, ".github", "workflows")
# partial_checkouts searches every file of the repository but those of the facts trees: projects/ and the old
# layout's top folders hold facts and proofs, and no script or workflow that makes a checkout.  It leaves out Markdown
# files too, since a document makes no checkout (no job runs it), and tests, which check out trees of their own.
FACTS_TREES = ("projects",) + layout.OLD_TOPS
# the paths the guard (partial_checkouts) leaves out: a file under a facts tree, a Markdown file, and a test (one under
# a tests or testdata folder, or whose name starts with test_).
GUARD_SKIPS = (r"^(%s)/" % "|".join(FACTS_TREES), r"\.md$", r"(^|/)(tests|testdata)/", r"(^|/)test_[^/]*$")
# a line that makes or widens a partial checkout: a `git sparse-checkout set` or `add`, in shell or as the words of a
# Python list or call, or a write of git's sparse-checkout file itself.
SPARSE_COMMAND = r"sparse-checkout[^A-Za-z0-9_-]+(set|add)([^A-Za-z0-9_-]|$)|info/sparse-checkout"
EXPRESSION = re.compile(r"\$\{\{.*?\}\}")   # a GitHub Actions expression
# a step's sparse-checkout that is the plan's output checkout_<job> alone: pr.yml's check, controls and made_from, which
# check out the set the plan's lint_gate step (.github/scripts/pr/plan-lint-gate.sh) writes there (planned_patterns)
PLANNED = re.compile(r"\$\{\{\s*needs\.plan\.outputs\.checkout_(\w+)\s*\}\}")
# a `git -C base sparse-checkout set --no-cone --stdin <<< "$<name>"` whose $<name> holds the lines of the base's own
# `pr_checkout.py patterns <job>` (pr.yml's base steps of the plan and keys jobs, Dispatch issue OSSV-1029's A3):
# partial_checkouts reads it as the set planned_patterns gives for that job
STDIN_SET = re.compile(r'git -C base sparse-checkout set --no-cone --stdin <<< "\$(\w+)"')
_WHOLE = "whole directories in cone mode, so each proof library is in the checkout whole or not at all"
_FOLDERS = ("whole folders in or out, none inside a proof library, so each proof library is in the checkout whole or "
            "not at all")
# The tools prologue (dev/stream/bin/ossv_tools_bootstrap.py, THE PROLOGUE), which each entry program of the submission
# tools starts with, prints the command that makes a new main clone when a copy has no bootstrap beside it, and makes
# no checkout: in the Python form the line of the command that names its set; in the shell form its printf, which
# partial_checkouts reads as one line, or, in the shell form that the bootstrap's docstring shows, the line that ends
# with the set.
PROLOGUE_CLONE_LINE = '\'"$d" sparse-checkout set dev/evals/paired-run dev/stream tools/enroll tools/oft tools/publish, and \''
PROLOGUE_SHELL_CLONE_END = '"$d" && git -C "$d" sparse-checkout set \' \\'
PROLOGUE_REFUSAL = "so it is no copy of the tools and creates nothing"


def prologue_line(text):
    return text == PROLOGUE_CLONE_LINE or text.endswith(PROLOGUE_SHELL_CLONE_END) or PROLOGUE_REFUSAL in text


# Each line that partial_checkouts finds and cannot read, by (file, the line with its indent removed): a partial
# checkout whose patterns it cannot read, or a line that names one in another way; and why it makes no tree that keeps
# a proof library's lib/dune without its other sources.  A new such line, or a changed one, fails InstanceList until a
# person reads it and writes it here.
UNREAD = {
    (".github/workflows/pr.yml",
     "${{ matrix.leg != 'hosted' && needs.plan.outputs.checkout_enroll_publish_tests || '/*' }}\n"
     "/dev/stream/submission-tools.txt\n!/proofs/*/*/lib/\n!/projects/*/*/proofs/lib/"):
        "enroll_publish_tests: either sparse set is followed by both whole-library exclusions, so no lib/dune remains",
    (".github/scripts/pr/unread-tables-touched.sh", 'git -C head sparse-checkout add "${dirs[@]}"'):
        "the touched step of pr.yml's unread_tables job (#3566): the folders /projects/<p>/<h>/ of the fuzz targets "
        "the change touches, added to the job's non-cone set /dev/stream/: " + _FOLDERS,
    (".github/workflows/pr.yml", 'git -C base sparse-checkout set --no-cone "${paths[@]}"'):
        "the release_window job's DRIFT_PATHS (/tools/ /theories/ /common/ /toolchain/ /tests/ /dune-project "
        "/release.yaml .gitattributes), which platform_drift reads: no file of a fuzz target's proof library",
    (".github/workflows/pr.yml", 'git -C head sparse-checkout set --no-cone "${paths[@]}"'):
        "the release_window job's DRIFT_PATHS (/tools/ /theories/ /common/ /toolchain/ /tests/ /dune-project "
        "/release.yaml .gitattributes), which platform_drift reads: no file of a fuzz target's proof library",
    (".github/workflows/publish-gate.yml", "${{ inputs.platform && '/tools/publish/' || '' }}"):
        "lint-base's and lint-own's checkout of work/ (OSSV-1072), which keep the whole cut: on the platform route "
        "/tools/publish/ alone in non-cone mode, and the step right after it, s-copy whole, fetches every other blob "
        "of B and checks the whole tree out; on publish.yml's route no sparse checkout: no library, or each one whole",
    (".github/workflows/publish-gate.yml",
     "${{ (inputs.platform || steps.narrow.outputs.narrow == 'true') && '/tools/publish/' || '' }}"):
        "the other gate jobs' checkout of work/ (OSSV-1072, OSSV-1091): /tools/publish/ alone in non-cone mode on the "
        "platform route or where B's guard answers true (the step narrow), else no sparse checkout; the step right "
        "after it, s-copy whole with an older B, fetches every other blob of B and checks the whole tree out, and "
        "with the narrowing s-copy objects writes no file and job-setup's job-copy gives work/ its own set (job-copy's "
        "entry below): no library, or each one whole",
    (".github/workflows/publish-gate.yml", "${{ !inputs.image-only && (inputs.platform || "
                                           "steps.narrow.outputs.narrow == 'true') && '/tools/publish/' || '' }}"):
        "the image job's checkout of work/ (OSSV-1072, OSSV-1091): as the other gate jobs' checkout of work/ above, "
        "and in image-only mode no sparse checkout of B with its parent: no library, or each one whole",
    ("tools/publish/job-copy",
     'git -C "$repo" sparse-checkout set --no-cone -- "${patterns[@]}"      '
     '|| fail "$repo: git sparse-checkout set of ${patterns[*]} failed"'):
        "a release job's narrowed checkout (OSSV-1091: job-copy select, copy and worktree, for publish-gate.yml's "
        "job-setup and gate-job and for platform-release.yml): with --metadata or --unit, first the metadata "
        "projection, the lines of `pr_checkout.py patterns check`, which this test reads as pr.yml's check job's set "
        "and compares, then each --unit's library whole; the guard's literal entries its callers give (toolchain/, "
        "tools/oft/, a model line's cut, recipe overlays and harness patches, place-drafts, a sweep leg's unit "
        "folders whole), and in copy before them the job's own actions/checkout set, which this test reads; with "
        "--objects '!/*': each library whole, as the lint set keeps it, or not at all",
    ("tools/publish/pr_checkout.py",
     'git(repo, "sparse-checkout", "add", "--stdin", data="".join(p + "\\n" for p in patterns).encode())'):
        "materialize, the base's preparation of a narrowed checkout of pr.yml (OSSV-1091): it adds to the checkout, "
        "by literal path or whole folder, files its caller found in the commit: the libraries of check's selected "
        "units and the proofs/ folders of made_from's units, whole; the lib/dune and lib/Instances/ of every other "
        "library (the plan job), and with them its top-lemmas.txt and dependencies.yaml (check_route), as the lint "
        "set this test compares keeps them; Dune includes "
        "(controls, whose set holds no release.yaml, so oft generate refuses it); the .v files a made_from proof "
        "names, with no lib/dune, so no library",
    (".github/workflows/publish.yml", "${{ needs.cut.result != 'success' && 'tools/publish' || '' }}"):
        "tools/publish in cone mode, or no sparse checkout: no library, or each one whole",
    ("dev/stream/bin/ossv-gittree",
     'g sparse-checkout set --cone --sparse-index -- "${folders[@]}" && g checkout -q --detach "$commit"'):
        "a Git tree of a role's workspace, for the blocks of dev/stream/docs/remote-build.md, which name theories, "
        "common, tools/oft and the unit's own folder: " + _WHOLE,
    ("dev/stream/bin/ossv-gittree",
     '{ [ ${#add[@]} -eq 0 ] || g sparse-checkout add -- "${add[@]}"; } && g checkout -q --detach "$commit" ||'):
        "the same tree, which takes the folders of a later block: " + _WHOLE,
    ("dev/stream/bin/ossv-gittree",
     'rm -f -- "$t/.git/index.lock" "$t/.git/HEAD.lock" "$t/.git/info/sparse-checkout.lock" &&'):
        "the locks that a killed run of the same script left, which it removes: no checkout",
    ("dev/stream/bin/ossv-measure-clone", 'git "${cred[@]}" sparse-checkout add "proofs/$t1" checker-image vendor'):
        "added to the cone of `git clone --sparse`: " + _WHOLE,
    ("dev/stream/bin/ossv-measure-clone", 'git "${cred[@]}" sparse-checkout add "proofs/$t2"'):
        "added to the cone of `git clone --sparse`: " + _WHOLE,
    ("dev/stream/bin/ossv-measure-clone",
     'record "A2 sparse-checkout add proofs/$t1 checker-image vendor; submodule update --init" . "$s"'):
        "the name under which the script records the time of the add above it",
    ("dev/stream/bin/ossv-measure-clone", 'record "B1 sparse-checkout add proofs/$t2" . "$s"'):
        "the name under which the script records the time of the add above it",
    ("dev/stream/bin/ossv-queue-check", '`info/sparse-checkout`, and each checkout of `base/` applies it with'):
        "docstring text, which makes no checkout: it names the base worktree's pattern /tools/, no file of a proof "
        "library",
    ("dev/stream/bin/ossv_queue_check_body.py",
     'patterns = Path(path, git(path, "rev-parse", "--git-path", "info/sparse-checkout", what="the sparse checkout"))'):
        "the base worktree's own sparse-checkout file, which worktree() fills with the one pattern /tools/ (each "
        "caller gives sparse=\"tools\"): no file of a proof library",
    ("dev/stream/bin/ossv_queue_check_body.py",
     'f\'      https://github.com/{REPO} "$d" && git -C "$d" sparse-checkout set {stream} {oft}\\n\''):
        "a command line that --help prints, which makes no checkout here; the clone it names takes dev/stream and "
        "tools/oft in cone mode: no file of a proof library",
    ("dev/stream/bin/ossv_tools_decision.py",
     'f\'https://github.com/{TOOLS_REPO} "$d" && git -C "$d" sparse-checkout set \''):
        "TOOLS_CLONE, the command a refusal of the tools decision prints, which makes no checkout here; the clone it "
        "names takes, in cone mode, each directory that holds a member of the submission-tool set, on the next line: no "
        "file of a proof library",
    ("dev/stream/bin/ossv_tools_bootstrap.py",
     'f\'https://github.com/{TOOLS_REPO} "$d" && git -C "$d" sparse-checkout set \''):
        "TOOLS_CLONE, the command a refusal of the tools bootstrap prints, the decision module's word for word, which "
        "makes no checkout here; the clone it names takes, in cone mode, each directory that holds a member of the "
        "submission-tool set, on the next line: no file of a proof library",
    ("dev/stream/bin/ossv-wt-add",
     '${sparse_lock[@]+"${sparse_lock[@]}"} git -C "$destination" sparse-checkout set --cone -- "${sparse[@]}"'):
        "top-level directories, proofs/lib and the folders of the projects in the lane: " + _WHOLE,
    ("tools/oft/ci/facts-review-gather",
     'git -C "$git_dir" sparse-checkout set --no-cone "${paths[@]/#//}" "${sparse[@]}" "${moved[@]/#//}"'):
        "no file of a proof library: of a fuzz target's proofs it takes the provenance folder alone, in either layout",
    (".github/scripts/pr/lint-binscan.sh", 'git("sparse-checkout", "set", "--no-cone", *SPARSE, where=was)'):
        "the base's worktree of the name scan, in Python inside the step's script: SPARSE, the patterns of pr.yml's "
        "lint checkout without the proof libraries (lib/dune and Instances/ kept), which this test reads in pr.yml; "
        "test_workflow_verdicts' SparseCheckoutTest holds the two equal",
    ("dev/stream/ci/name-scan.sh", 'git -C "$s/head" sparse-checkout set --no-cone --stdin < "$s/sparse"'):
        "the guide's name scan uses the same lint-binscan.sh SPARSE patterns for the head that the step uses for the "
        "base: lib/dune and lib/Instances/ stay, and the lint checkout's patterns are checked in pr.yml",
    ("tools/oft/ci/pr-steps.sh",
     "printf '/*\\n!/proofs/*/*/lib/\\n!/projects/*/*/proofs/lib/\\n' > \"$checkout/.git/info/sparse-checkout\""):
        "release-check.yml's plan set (test_workflow_verdicts holds them equal): no library, dune included",
    ("tools/oft/ci/pr-steps.sh", 'cp "$W/plan-sparse" "$checkout/.git/info/sparse-checkout" &&'):
        "--plan-only's checkout: plan-sparse holds the patterns of the plan job's checkout step in the pr.yml it "
        "rehearses, which this test reads in this repository's pr.yml: no file of a proof library, dune included",
    ("tools/oft/layout.py", 'lines.append("  git sparse-checkout add %s" % (lib if in_cone else "/%s/" % lib))'):
        "advice that oft prints to a person: it adds one library back whole",
    ("tools/publish/dry-run", 'git(path, "sparse-checkout", "set", "--no-cone", *sparse)'):
        "each caller gives DRIFT_PATHS or a few of /tools/, /release.yaml, /toolchain/allowed-axioms.txt and "
        "/.github/actions/place-drafts/: no file of a proof library",
    (".github/workflows/weekly.yml", '[ "${#libs[@]}" -eq 0 ] || git -C work sparse-checkout add "${libs[@]}"'):
        "the sweep job's add, to its checkout in pr.yml's lint set (each proof library's lib/dune and lib/Instances/, "
        "which this test compares), of the library of each unit of its leg as /projects/<p>/<h>/proofs/lib/**: each "
        "library whole, or as the lint set keeps it (test_workflow_verdicts' TagCheckoutTest)",
    # on main since #2581; the entry stands only where the file is, so it holds at every base too
    ("dev/stream/bin/ossv-find-mirror", 'git(["sparse-checkout", "set", "--no-cone"] + sparse_patterns(row), path)'):
        "a mirror of another repository's published proof corpus, at its pinned commit: not a tree of this "
        "repository, and no oft generate or lint runs over it",
    ("dev/stream/bin/ossv-verdicts",
     'repo, "sparse-checkout", "set", "--no-cone", "--stdin", stdin="".join(f"{p}\\n" for p in patterns).encode()'):
        "check_out (the inputs of a check job of verdicts.yml): '/*' with the projects and dev folders out and, back "
        "in, projects/.gitattributes and each project of the leg whole, proofs and libraries in it, and for a leg that "
        "takes the model dev/gateway-model/theories/ with each .gitattributes on the way to it: " + _FOLDERS,
}

# check_route's two sets (OSSV-1011), the head's checkout and the base's worktree: '/*' without every proof library and,
# back in, "${libs[@]}", /projects/<p>/*/proofs/lib/ and /proofs/<p>/*/lib/ for each project of the route entry, so
# whole projects/<p>/*/proofs/lib/ folders.  They lie in a marked block of pr.yml, which the cut takes out of the
# public copy, so only this repository's pr.yml holds them: dev/stream/, which the cut removes too, tells the two
# checkouts apart, as test_workflow_verdicts' ROUTE_HERE does.
if os.path.isdir(os.path.join(REPO, "dev", "stream")):
    UNREAD.update({
        (".github/workflows/pr.yml", "git -C %s sparse-checkout set --no-cone '/*' '!/proofs/*/*/lib/' "
                                     "'!/projects/*/*/proofs/lib/' \"${libs[@]}\"" % side):
            "check_route's %s: '/*' without every proof library and, back in, each library of the route entry's "
            "projects, as /projects/<p>/*/proofs/lib/ and /proofs/<p>/*/lib/: %s" % (what, _FOLDERS)
        for side, what in (("head", "checkout of the head"), ("base", "worktree of the base"))})


def _sparse_set(verb, words):
    """(cone, [pattern]) of `git sparse-checkout <verb> <words>`, or None when the words do not say what it checks
    out: an `add` widens a set made elsewhere, --stdin reads the patterns from elsewhere, a set that names neither
    --cone nor --no-cone keeps the mode the checkout had, and a pattern can hold a value of the script's own (a word
    that is not text, in Python, is None).  A value that is a whole part of a non-cone pattern's path, in a pattern
    with a part that is text, names one project or fuzz target: it reads as `*`, which is that set for each name at
    once (/projects/$p/ reads as /projects/*/).  A pattern of values alone ("$PATTERNS", or a workflow's
    ${{ inputs.x }}) can stand for any patterns at all, so it is not read."""
    if verb != "set":
        return None
    cone, patterns, options = None, [], True
    for w in words:
        if options and w == "--":
            options = False
        elif options and w in ("--cone", "--no-cone"):
            cone = w == "--cone"
        elif options and w in ("--skip-checks", "--sparse-index", "--no-sparse-index"):
            continue
        elif w is None or (options and w.startswith("-")):
            return None
        else:
            patterns.append(w)
    if cone is None or not patterns:
        return None
    out = []
    for p in patterns:
        if "$" in p or "`" in p:
            if cone:
                return None
            p = "/".join("*" if re.fullmatch(r"\$(\w+|\{\w+\})", part) else part for part in p.split("/"))
            if "$" in p or "`" in p or not re.search(r"[^!/*]", p):
                return None
        out.append(p)
    return cone, out


def _shell_lines(text):
    """(number, line) of each line of shell text, with a line that ends in a backslash joined to the next."""
    out, lines, i = [], text.split("\n"), 0
    while i < len(lines):
        n, line = i + 1, lines[i]
        while line.endswith("\\") and i + 1 < len(lines):
            i += 1
            line = line[:-1] + " " + lines[i]
        out.append((n, line))
        i += 1
    return out


def _folded_lines(text):
    """The numbers of the lines of YAML text inside a folded block scalar: after a key whose value is `>`, `>-` or
    `>+` (an indentation digit allowed), each later line that is blank or indented more than the key's line.  YAML
    joins those lines, so a command there can run on to the next line with no backslash: the test does not read them."""
    out, key = set(), None
    for n, line in enumerate(text.split("\n"), 1):
        if key is not None and (not line.strip() or len(line) - len(line.lstrip(" ")) > key):
            out.add(n)
            continue
        m = re.match(r"( *)(-\s+)?[^\s#][^#]*:\s+>([1-9][-+]?|[-+][1-9]?)?\s*(#.*)?$", line)
        key = len(m.group(1)) if m else None
    return out


def _shell_command(line):
    """(verb, [word]) of the `git sparse-checkout set` or `add` of one line of shell; "comment" when the line names
    one only in a comment; None when it names one in another way (in a string, or as git's sparse-checkout file)."""
    lex = shlex.shlex(EXPRESSION.sub("${expression}", line), posix=True, punctuation_chars=True)
    lex.whitespace_split = True
    try:
        tokens = list(lex)
    except ValueError:                  # a quote that the line does not close
        return None
    for i in range(len(tokens) - 1):
        if tokens[i] == "sparse-checkout" and tokens[i + 1] in ("set", "add"):
            words = []
            for w in tokens[i + 2:]:
                if w[:1] and w[0] in "();<>|&":
                    if w[0] in "<>" and words and words[-1].isdigit():
                        words.pop()     # the file descriptor of a redirection, as in 2>
                    break
                words.append(w)
            return tokens[i + 1], words
    named = re.search(SPARSE_COMMAND, line)
    if named and re.search(r"(^|\s)#", line[:named.start()]) and not re.search(SPARSE_COMMAND, " ".join(tokens)):
        return "comment"
    return None


def _python_commands(text):
    """{line: (verb, [word])} of each `git sparse-checkout set` or `add` of Python source: a list, a tuple or a call
    whose items run "sparse-checkout", then "set" or "add".  An item that is no string constant is None."""
    found = {}
    for node in ast.walk(ast.parse(text)):
        items = (node.elts if isinstance(node, (ast.List, ast.Tuple))
                 else node.args if isinstance(node, ast.Call) else [])
        words = [n.value if isinstance(n, ast.Constant) and isinstance(n.value, str) else None for n in items]
        for i in range(len(words) - 1):
            if words[i] == "sparse-checkout" and words[i + 1] in ("set", "add"):
                found[items[i].lineno] = (words[i + 1], words[i + 2:])
    return found


def _language(root, rel):
    """"python" or "shell": the language of the file rel of the repository at root, by its name or its #! line (the
    `run:` lines of a workflow or an action are shell); None for any other file."""
    if rel.endswith(".py"):
        return "python"
    if rel.endswith((".sh", ".bash", ".yml", ".yaml")):
        return "shell"
    with open(os.path.join(root, rel), "rb") as f:
        first = f.readline().decode("utf-8", "replace")
    if not first.startswith("#!"):
        return None
    return "python" if "python" in first else "shell" if re.search(r"\b(ba|da|z)?sh\b", first) else None


def planned_patterns(root, job):
    """The sparse set that pr.yml's plan gives the checkout of job where the tree at root is the base: the lines that
    root's tools/publish/pr_checkout.py prints for `patterns job`, as the plan's lint_gate step writes them where the
    base's guard answers true; or "", no sparse checkout, where root has no such file (a release has no tools/publish/),
    as that step writes on a base with no guard."""
    script = os.path.join(root, "tools", "publish", "pr_checkout.py")
    if not os.path.isfile(script):
        return ""
    r = subprocess.run([sys.executable, "-B", script, "patterns", job], capture_output=True, text=True)
    assert r.returncode == 0, "%s patterns %s: %s" % (script, job, r.stderr)
    return r.stdout.strip()


# What partial_checkouts does not see:
# - A file is searched only when git grep finds a line of it that matches SPARSE_COMMAND, such as `sparse-checkout`
#   and `set` on one line.  So a command split over two lines is never found in a file with no other such line: the
#   two words on two lines, a shell continuation before `set`, or a Python list with one item per line.
# - A plain (not folded) multi-line YAML value is read from its first line only.  `- run: git sparse-checkout set
#   --no-cone '/*'`, with more patterns on a deeper next line, reads as ['/*'], the whole tree.
# - _folded_lines takes the block's indent from the line of the key: the column of its `-`.  So after `- if: >-` it
#   counts the other keys of that step as folded.  A readable one-line `run:` there is refused, and its UNREAD entry
#   takes the set out of the comparison.
# - An UNREAD entry is keyed on the line of the `set` (or the line that names one) alone.  So for each entry whose
#   patterns come from other lines, a change to those lines is not seen: for example the asan_cone, ship_cone and
#   sparse_patterns of asan-unit-base.sh, ship.sh and zdraftbase.py, the cb scripts' sp, and pr-vm-check's
#   nolib_patterns and lint_base_sparse_args.
# - Each set is compared only on the fixture tree of InstanceList, in both layouts: its one proof library is
#   zlib/checksum_fuzzer's.  A set is never applied to this repository's own index.
# - A value that holds two path parts reads as one `*`, which matches one part.  In the cb scripts `$u` is `P/H`, so a
#   pattern such as `/proofs/$u/` there would be compared as `/proofs/*/`, which is not the script's set.
def partial_checkouts(root=REPO):
    """The partial checkouts of the repository at root: ([(where, cone, [pattern])], [(where, file, line)]).  The
    first list holds each one whose patterns this reads: the `sparse-checkout` of each step of a workflow or an
    action (where it is the plan's output checkout_<job> alone, the set planned_patterns gives), and each `git
    sparse-checkout set` that git grep finds in a shell or Python file outside FACTS_TREES (a `--stdin` set of the
    base's own `patterns <job>` lines, STDIN_SET, as the set planned_patterns gives).  The second holds each one
    that _sparse_set cannot read (each `add` among them, and each set with a pattern of values alone), each line of a
    folded block of a YAML file (`run: >-`, _folded_lines), whose text this does not unfold, and each line that names
    one in another way: a string, a write of git's sparse-checkout file, a file in another language.  Markdown files
    and tests are left out (GUARD_SKIPS): a document makes no checkout, and a test checks out trees of its own."""
    read, unread = [], []

    def take(where, rel, text, verb, words):
        got = _sparse_set(verb, words)
        if got:
            read.append((where,) + got)
        else:
            unread.append((where, rel, text))

    steps = []
    for path in sorted(glob.glob(os.path.join(root, ".github", "workflows", "*.y*ml"))):
        for job, data in (yamlio.load_file(path).get("jobs") or {}).items():
            steps += [("%s: %s" % (os.path.relpath(path, root), job), s) for s in data.get("steps") or []]
    for path in sorted(glob.glob(os.path.join(root, ".github", "actions", "**", "action.y*ml"), recursive=True)):
        steps += [(os.path.relpath(path, root), s) for s in (yamlio.load_file(path).get("runs") or {}).get("steps")
                  or []]
    for where, step in steps:
        given = (step.get("with") or {}) if isinstance(step, dict) else {}
        text = str(given.get("sparse-checkout") or "").strip()
        planned = PLANNED.fullmatch(text)
        if planned:
            text = planned_patterns(root, planned.group(1))
        if text:
            cone = given.get("sparse-checkout-cone-mode", True) not in (False, "false")
            take(where, where.split(":")[0], text, "set",
                 ["--cone" if cone else "--no-cone"] + EXPRESSION.sub("${expression}", text).split())
    r = subprocess.run(["git", "-C", root, "grep", "-z", "-l", "-I", "-E", "-e", SPARSE_COMMAND, "--", "."]
                       + [":(exclude)%s" % top for top in FACTS_TREES], capture_output=True, text=True)
    assert r.returncode in (0, 1), r.stderr
    for rel in sorted(p for p in r.stdout.split("\0") if p):
        if any(re.search(p, rel) for p in GUARD_SKIPS):
            continue
        language = _language(root, rel)
        with open(os.path.join(root, rel), encoding="utf-8", errors="replace") as f:
            source = f.read()
        folded = _folded_lines(source) if rel.endswith((".yml", ".yaml")) else set()
        lines = _shell_lines(source) if language == "shell" else list(enumerate(source.split("\n"), 1))
        commands = {}
        if language == "python":
            try:
                commands = _python_commands(source)
            except SyntaxError:
                pass
        for n, line in lines:
            if language == "python":
                got = commands.get(n)
                if got is None and (line.strip().startswith("#") or not re.search(SPARSE_COMMAND, line)):
                    continue
            elif not re.search(SPARSE_COMMAND, line):
                continue
            elif n in folded:
                got = None
            else:
                got = _shell_command(line) if language == "shell" else None
                if got == "comment":
                    continue
                stdin = STDIN_SET.search(line)
                if stdin:
                    # a set of the lines of the base's own `pr_checkout.py patterns <job>` (pr.yml's base steps,
                    # Dispatch issue OSSV-1029's A3): read as the set planned_patterns gives; in a tree without that
                    # script (a release's) the step's presence test leaves the line unrun, and it checks out nothing
                    made = re.findall(r"\b%s=\$\(python3? base/tools/publish/pr_checkout\.py patterns (\w+)\b"
                                      % stdin.group(1), source)
                    if len(set(made)) == 1:
                        patterns = planned_patterns(root, made[0])
                        if not patterns:
                            continue
                        got = ("set", ["--no-cone"] + patterns.split())
            if got is None:
                unread.append(("%s:%d" % (rel, n), rel, line.strip()))
            else:
                take("%s:%d" % (rel, n), rel, line.strip(), *got)
    return read, unread


class InstanceList(unittest.TestCase):
    """statements.<s>.instance: the harness README lists each statement's instance under what an instance shows.  A
    row names its lemma file (lib/Instances/<s>.v of the proof library) when the file is in the tree and `oft check`
    checks it, and only of those rows does the README say that every premise holds; a row with no lemma is recorded,
    not yet proved, and a withheld or withdrawn statement's row is not proved."""
    HALTS = {"file": "plain_halts.bin", "sha256": "ab" * 32, "bytes": 0, "path": "refused-by-driver"}
    BOUND = {"file": "asan_disagrees_at_most.bin", "sha256": "cd" * 32, "bytes": 4102, "path": "reaches-harness"}
    SHOWS = ("An instance is one input file that the record of a statement names. An instance does not show that any "
             "harness code ran on the input.")
    PROVED = ("For each row that names a lemma, the lemma proves that every premise of the statement holds on the "
              "file. Thus the premises of the statement can hold together.")
    RECORDED = ("For each row that is recorded, not yet proved, there is no lemma yet. Nothing proves that the "
                "premises of the statement hold on the file.")
    FINITE = ("For a bound or decidability statement, the lemma proves that the instance is a valid finite input with "
              "a valid entry on both builds. It does not show that the two builds disagree on it. A disagreement of "
              "the two builds is the event that a bound statement measures, not a premise.")
    HEAD = "| statement | file | bytes | sha256 | path | lemma |\n|---|---|---:|---|---|---|\n"
    HALTS_ROW = ("| `plain_halts` | `proofs/provenance/evidence/instances/plain_halts.bin` | 0 | `%s` | "
                 "`refused-by-driver`: the driver exits with status 2 before it calls the harness | " % ("ab" * 32))
    BOUND_ROW = ("| `asan_disagrees_at_most` | `proofs/provenance/evidence/instances/asan_disagrees_at_most.bin` | "
                 "4,102 | `%s` | `reaches-harness`: the driver calls the harness on the file | " % ("cd" * 32))

    def put(self, t, **instances):
        y = t.yaml(CHECKSUM + "harness.yaml")
        for name, rec in instances.items():
            y["statements"][name]["instance"] = rec
        t.put_yaml(CHECKSUM + "harness.yaml", y)

    def lemma(self, t, name):
        """Write the lemma file of statement name's instance; its path from the harness folder."""
        st = facts.load(t.root).projects["zlib"].harnesses["checksum_fuzzer"].statements[name]
        t.write(st.instance_lemma(), "Lemma %s_instance : True. Proof. exact I. Qed.\n" % name)
        return os.path.relpath(st.instance_lemma(), CHECKSUM)

    def section(self, t):
        readme = t.read(CHECKSUM + "README.md")
        return readme[readme.index("## Instances\n"):readme.index("\n\n## Builds\n")]

    def test_rows_with_no_lemma_are_recorded_not_yet_proved(self):
        with tree() as t:
            statements, prints = t.read(CHECKSUM + "Statements.v"), fingerprints(t)
            self.put(t, plain_halts=self.HALTS, asan_disagrees_at_most=self.BOUND)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertIn("|\n\n## Instances\n", t.read(CHECKSUM + "README.md"))
            self.assertEqual(self.section(t), "## Instances\n" + self.SHOWS + "\n\n" + self.RECORDED + "\n\n"
                             + self.HEAD + self.HALTS_ROW + "recorded, not yet proved |\n"
                             + self.BOUND_ROW + "recorded, not yet proved |")
            self.assertNotIn("every premise", self.section(t))
            self.assertEqual(t.read(CHECKSUM + "Statements.v"), statements)
            self.assertEqual(fingerprints(t), prints)

    def test_rows_with_a_lemma_name_it_and_only_they_have_every_premise_hold(self):
        with tree() as t:
            self.put(t, plain_halts=self.HALTS, asan_disagrees_at_most=self.BOUND)
            halts, bound = self.lemma(t, "plain_halts"), self.lemma(t, "asan_disagrees_at_most")
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(self.section(t), "## Instances\n" + self.SHOWS + "\n\n" + self.PROVED + "\n\n"
                             + self.FINITE + "\n\n" + self.HEAD + self.HALTS_ROW + "`%s` |\n" % halts
                             + self.BOUND_ROW + "`%s` |" % bound)
            self.assertEqual(halts, "proofs/lib/Instances/plain_halts.v")

    def test_a_lemma_on_some_rows_says_each_sentence_of_its_own_rows(self):
        with tree() as t:
            self.put(t, plain_halts=self.HALTS, asan_disagrees_at_most=self.BOUND)
            halts = self.lemma(t, "plain_halts")
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(self.section(t), "## Instances\n" + self.SHOWS + "\n\n" + self.PROVED + "\n\n"
                             + self.RECORDED + "\n\n" + self.HEAD + self.HALTS_ROW + "`%s` |\n" % halts
                             + self.BOUND_ROW + "recorded, not yet proved |")
            self.assertNotIn("valid finite input", self.section(t), "no lemma proves the bound's instance")

    def test_with_no_bound_or_decidability_instance_the_finite_sentence_is_absent(self):
        with tree() as t:
            self.put(t, plain_halts=self.HALTS)
            self.lemma(t, "plain_halts")
            self.assertEqual(t.generate(), 0, t.last_output)
            readme = t.read(CHECKSUM + "README.md")
            self.assertIn("## Instances\n" + self.SHOWS + "\n\n" + self.PROVED + "\n\n| statement |", readme)
            self.assertNotIn("valid finite input", readme)

    def test_a_withheld_statement_s_lemma_is_not_proved(self):
        """check.instances_to_check checks only the instances of the statements Statements.v carries, so a withheld
        statement's row is not proved although its lemma file is there; the bound's row, which is checked, names its
        lemma."""
        with tree() as t:
            self.put(t, plain_halts=self.HALTS, asan_disagrees_at_most=self.BOUND)
            y = t.yaml(CHECKSUM + "harness.yaml")
            y["statements"]["plain_halts"].update(status="withheld", withheld="not-yet-published")
            t.put_yaml(CHECKSUM + "harness.yaml", y)
            self.lemma(t, "plain_halts")
            bound = self.lemma(t, "asan_disagrees_at_most")
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(self.section(t), "## Instances\n" + self.SHOWS + "\n\n" + self.PROVED + "\n\n"
                             + self.FINITE + "\n\n" + self.HEAD + self.HALTS_ROW
                             + "not proved: `oft check` does not check the lemma of a withheld statement |\n"
                             + self.BOUND_ROW + "`%s` |" % bound)
            # the bound's lemma gone and the statement withdrawn: no row is proved, and the README says of none that a
            # lemma proves it
            os.remove(t.path(CHECKSUM, bound))
            y["statements"]["plain_halts"] = dict(y["statements"]["plain_halts"], status="withdrawn",
                                                  reason="A stand-in reason.")
            del y["statements"]["plain_halts"]["withheld"]
            t.put_yaml(CHECKSUM + "harness.yaml", y)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(self.section(t), "## Instances\n" + self.SHOWS + "\n\n" + self.RECORDED + "\n\n"
                             + self.HEAD + self.HALTS_ROW
                             + "not proved: `oft check` does not check the lemma of a withdrawn statement |\n"
                             + self.BOUND_ROW + "recorded, not yet proved |")

    @unittest.skipUnless(os.path.isdir(WORKFLOWS) and os.path.exists(os.path.join(REPO, ".git")),
                         "no .github/workflows or no git: tools/oft without the checkout around it")
    def test_a_checkout_without_the_library_sources_renders_the_same_readme(self):
        """Each partial checkout of the repository (partial_checkouts) that keeps a proof library's lib/dune is a tree
        that `oft generate` may render.  Two of them leave out the library's other sources and are rendered: pr.yml's
        lint job (`generate --check`) and enroll.yml's facts job (facts-tree.sh: `generate`).  Each one, applied by
        git, renders every generated file as the whole tree does, in both layouts, whether it leaves out the library's
        other sources (here lib/Helper.v) or keeps the whole library.  A checkout that `oft generate` refuses before
        it renders (generate.run: an error of the facts, or a proof library left unwritten) is not compared: such a
        tree gets no README from oft generate, so it cannot render a wrong one.  The controls: without its Instances/
        lines a set that leaves out the other sources leaves out the lemma, and the row is recorded, not yet proved;
        and a set that keeps lib/dune and lib/Helper.v but not lib/Instances/ is rendered and compared, and its README
        differs, so its comparison fails.

        What the test reads: the `sparse-checkout` of each step of a workflow or an action (one that is the plan's
        output checkout_<job> alone, as pr.yml's check, controls and made_from have it, as the set this tree's
        `tools/publish/pr_checkout.py patterns <job>` prints: planned_patterns), and each `git sparse-checkout set`
        with --cone or --no-cone and patterns of text, in a shell or Python file (a value that is a whole part of a
        non-cone pattern's path, in a pattern with a part that is text, reads as `*`).  What it
        refuses: a pattern of values alone ("$PATTERNS", ${{ inputs.x }}), a line of a folded YAML block (`run: >-`),
        an `add`, and each other line that it finds and cannot read; each one fails the test, naming the file and the
        line, until UNREAD says why it is no such tree.  What it leaves out: the facts trees (FACTS_TREES), Markdown
        files and tests.  A set that leaves out all of lib/, dune included, is out of scope: facts.load finds a library
        by its lib/dune, so that tree has no library at all, and it is no tree to render.

        What it does not see (the comment above partial_checkouts says each one in full).  git grep lists a file only
        when a line of it matches SPARSE_COMMAND, such as `sparse-checkout` and `set` on one line.  So a command split
        over two lines is never found in a file with no other such line: the two words on two lines, a shell
        continuation before `set`, or a Python list with one item per line.  A plain (not folded) multi-line YAML
        value is read from its first line only.  After `- if: >-`, _folded_lines counts the other keys of that step as
        folded: a readable one-line `run:` there is refused, and its UNREAD entry takes the set out of the comparison.
        An UNREAD entry is keyed on the line of the `set` (or the line that names one) alone, so for each entry whose
        patterns come from other lines a change to those lines is not seen: for example the asan_cone, ship_cone and
        sparse_patterns of asan-unit-base.sh, ship.sh and zdraftbase.py, the cb scripts' sp, and pr-vm-check's
        nolib_patterns and lint_base_sparse_args.  Each set is compared only on this test's fixture tree, in both
        layouts, and never applied to this repository's own index.  A value that holds two path parts (in the cb
        scripts, `$u` is `P/H`) reads as one `*`, which matches one part."""
        checkouts, unread = partial_checkouts()
        self.assertEqual(["%s: %s" % (where, text) for where, rel, text in unread
                          if (rel, text) not in UNREAD and not prologue_line(text)], [],
                         "partial checkouts whose patterns this test cannot read: give each one literal patterns, or "
                         "add it to UNREAD with the reason that it keeps no proof library without its sources")
        found = {(rel, text) for _where, rel, text in unread}
        self.assertEqual([k for k in UNREAD if os.path.exists(os.path.join(REPO, k[0])) and k not in found], [],
                         "UNREAD entries that their file no longer holds")
        sets = {}
        for where, cone, patterns in checkouts:
            sets.setdefault((cone, tuple(patterns)), []).append(where)
        for name, make in (("new", lambda t: None), ("old", old_layout_tree)):
            with self.subTest(layout=name), tree() as t:
                make(t)
                self.put(t, plain_halts=self.HALTS)
                halts = self.lemma(t, "plain_halts")
                lib = os.path.normpath(os.path.join(CHECKSUM, halts, "..", ".."))
                lemma = os.path.normpath(os.path.join(CHECKSUM, halts))
                t.write(os.path.join(lib, "Helper.v"), "Definition one := 1.\n")
                self.assertEqual(t.generate(), 0, t.last_output)
                git_repo(t.root)
                work = t.path("..", "checkout")
                git(t.root, "worktree", "add", "-q", "--detach", work, "HEAD")
                want = generate.render_all(facts.load(work))
                self.assertIn(self.HALTS_ROW + "`%s` |" % halts, want[CHECKSUM + "README.md"])
                rendered = []
                for (cone, patterns), wheres in sorted(sets.items()):
                    if self.renders_alike(work, lib, lemma, want, cone, list(patterns), wheres):
                        rendered += wheres
                # the control: a set that keeps lib/dune and lib/Helper.v and leaves out lib/Instances/ is compared,
                # and its README, whose row is recorded, not yet proved, is not the whole tree's
                self.assertRaises(self.failureException, self.renders_alike, work, lib, lemma, want, False,
                                  ["/*", "!/proofs/*/*/lib/*/", "!/projects/*/*/proofs/lib/*/"], ["the control"])
                self.assertEqual([os.path.exists(os.path.join(work, p))
                                  for p in (os.path.join(lib, "dune"), os.path.join(lib, "Helper.v"), lemma)],
                                 [True, True, False])
                got = self.rendering(work)
                self.assertIsNotNone(got, "oft generate refuses the control's checkout")
                self.assertIn(self.HALTS_ROW + "recorded, not yet proved |", got[CHECKSUM + "README.md"])
                for where in (".github/workflows/pr.yml: lint", ".github/workflows/enroll.yml: facts"):
                    if os.path.exists(os.path.join(REPO, where.split(":")[0])):
                        self.assertTrue([w for w in rendered if w.startswith(where)], (where, rendered))

    def renders_alike(self, work, lib, lemma, want, cone, patterns, wheres):
        """Check out the sparse set patterns in the worktree work; unless the checkout has no lib/dune of the library
        lib, or `oft generate` refuses it (rendering), assert that it renders every file as want (the whole tree's
        rendering) has it, failing with wheres.  When the checkout leaves out the library's other sources
        (lib/Helper.v), the control too: without its Instances/ lines the set leaves out the lemma file, and the row
        is recorded, not yet proved.  Whether it compared."""
        self.sparse(work, cone, patterns)
        if not os.path.isfile(os.path.join(work, lib, "dune")):
            return False
        got = self.rendering(work)
        if got is None:
            return False
        self.assertEqual(sorted(k for k in set(got) | set(want) if got.get(k) != want.get(k)), [], ", ".join(wheres))
        if not os.path.exists(os.path.join(work, lib, "Helper.v")) and any("/Instances/" in p for p in patterns):
            self.sparse(work, cone, [p for p in patterns if "/Instances/" not in p])
            self.assertFalse(os.path.exists(os.path.join(work, lemma)), ", ".join(wheres))
            got = self.rendering(work)
            self.assertIsNotNone(got, ", ".join(wheres))
            self.assertIn(self.HALTS_ROW + "recorded, not yet proved |", got[CHECKSUM + "README.md"], ", ".join(wheres))
        return True

    @staticmethod
    def rendering(root):
        """generate.render_all of the tree at root, or None when `oft generate` refuses the tree before it renders, as
        generate.run does: facts.load, rules.check and rules.symbol_facts give an error, or a proof library of the
        commit is left unwritten (layout.unwritten_libraries)."""
        loaded = facts.load(root)
        rules.check(loaded)
        rules.symbol_facts(loaded)
        if loaded.errors or layout.unwritten_libraries(
                root, sorted("%s/%s" % (h.project.name, h.name) for h in loaded.harnesses())):
            return None
        return generate.render_all(loaded)

    @staticmethod
    def sparse(path, cone, patterns):
        """Make the worktree at path hold what the sparse set patterns holds, in cone mode or not."""
        git(path, "sparse-checkout", "set", "--cone" if cone else "--no-cone", "--skip-checks", "--", *patterns)


class PartialCheckouts(unittest.TestCase):
    """partial_checkouts on a git repository of its own, by the path that the repository's test takes: what it reads,
    what it refuses, and what it leaves out."""
    VALUE_ALONE = 'git sparse-checkout set --no-cone "$PATTERNS"'
    LITERAL = "git -C \"$d\" sparse-checkout set --no-cone '/*' '!/proofs/*/*/lib/*/' \"/projects/$p/\""
    WORKFLOW = "\n".join([
        "on: push",
        "jobs:",
        "  build:",
        "    runs-on: ubuntu-latest",
        "    steps:",
        "      - uses: actions/checkout@v4",
        "        with:",
        "          sparse-checkout: ${{ inputs.paths }}",
        "          sparse-checkout-cone-mode: false",
        "      - run: >-",
        "          git sparse-checkout set --no-cone '/*'",
        "          '!/proofs/*/*/lib/*/'",
        "      - run: |",
        "          git sparse-checkout set --no-cone '/*' \\",
        "            '!/proofs/*/*/lib/*/'",
        ""])

    PLANNED = "\n".join([
        "on: pull_request",
        "jobs:",
        "  check:",
        "    runs-on: ubuntu-latest",
        "    steps:",
        "      - uses: actions/checkout@v4",
        "        with:",
        "          filter: ${{ needs.plan.outputs.checkout_filter }}",
        "          sparse-checkout-cone-mode: false",
        "          sparse-checkout: '${{ needs.plan.outputs.checkout_check }}'",
        ""])
    # a base's tools/publish/pr_checkout.py as the plan's lint_gate step runs it: `patterns NAME` prints NAME's set
    PR_CHECKOUT = "\n".join([
        "import sys",
        "sets = {'check': ['/*', '!/proofs/*/*/lib/*/', '/proofs/*/*/lib/dune']}",
        "assert sys.argv[1] == 'patterns', sys.argv",
        "print('\\n'.join(sets[sys.argv[2]]))",
        ""])

    def test_what_it_reads_refuses_and_leaves_out(self):
        """It reads a script's literal patterns and a `run: |` block; it refuses a pattern of values alone and a line
        of a `run: >-` block, naming the file and the line; it reads no file of a facts tree and no Markdown file."""
        files = {"dev/lane/x.sh": "#!/bin/bash\n%s\n" % self.VALUE_ALONE,
                 "dev/lane/y.sh": "#!/bin/bash\n%s\n" % self.LITERAL,
                 ".github/workflows/w.yml": self.WORKFLOW,
                 "projects/zlib/x.sh": "#!/bin/bash\n%s\n" % self.VALUE_ALONE,
                 "proofs/zlib/y.sh": "#!/bin/bash\n%s\n" % self.LITERAL,
                 "docs/checkouts.md": "Check out a part of the tree with `%s`.\n" % self.VALUE_ALONE}
        with tempfile.TemporaryDirectory(prefix="oft-test-") as root:
            for rel, text in files.items():
                os.makedirs(os.path.join(root, os.path.dirname(rel)), exist_ok=True)
                with open(os.path.join(root, rel), "w", encoding="utf-8") as f:
                    f.write(text)
            git_repo(root)
            read, unread = partial_checkouts(root)
        self.assertEqual([c[0] for c in read + unread if c[0].startswith(("projects/", "proofs/")) or ".md:" in c[0]],
                         [], "a file of a facts tree, or a Markdown file")
        self.assertEqual(unread, [
            (".github/workflows/w.yml: build", ".github/workflows/w.yml", "${{ inputs.paths }}"),
            (".github/workflows/w.yml:11", ".github/workflows/w.yml", "git sparse-checkout set --no-cone '/*'"),
            ("dev/lane/x.sh:2", "dev/lane/x.sh", self.VALUE_ALONE)])
        self.assertEqual(read, [(".github/workflows/w.yml:14", False, ["/*", "!/proofs/*/*/lib/*/"]),
                                ("dev/lane/y.sh:2", False, ["/*", "!/proofs/*/*/lib/*/", "/projects/*/"])])

    def test_a_checkout_the_plan_narrows_reads_as_the_set_the_tree_s_pr_checkout_prints(self):
        """A step whose sparse-checkout is the plan's output checkout_<job> alone reads as the set that the tree's
        tools/publish/pr_checkout.py prints for `patterns <job>`, in the step's mode; in a tree without that file, as
        a release is, it is no partial checkout, neither read nor refused: the plan writes no set there."""
        with tempfile.TemporaryDirectory(prefix="oft-test-") as root:
            os.makedirs(os.path.join(root, ".github", "workflows"))
            with open(os.path.join(root, ".github", "workflows", "w.yml"), "w", encoding="utf-8") as f:
                f.write(self.PLANNED)
            git_repo(root)
            self.assertEqual(partial_checkouts(root), ([], []))
            os.makedirs(os.path.join(root, "tools", "publish"))
            with open(os.path.join(root, "tools", "publish", "pr_checkout.py"), "w", encoding="utf-8") as f:
                f.write(self.PR_CHECKOUT)
            got = partial_checkouts(root)
        self.assertEqual(got, ([(".github/workflows/w.yml: check", False,
                                 ["/*", "!/proofs/*/*/lib/*/", "/proofs/*/*/lib/dune"])], []))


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

    def test_a_pair_renders_literals_and_names_both_budgets(self):
        with tree() as t:
            set_project_budgets(t, self.PAIR)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            s = t.read("projects/zlib/checksum_fuzzer/Statements.v")
            r = t.read("projects/zlib/checksum_fuzzer/README.md")
            facts_tree = facts.load(t.root)
        self.assertIn("Definition ubsan_agrees : Prop :=\n  agrees 0x80000000%Z 0x50000000000%Z Images.plain "
                      "Images.ubsan.", s)
        doc = s[:s.index("Definition ubsan_agrees")]
        flat = " ".join(doc[doc.rindex("(**"):].split())
        # stated in full, never "As [asan_agrees]": the own pair puts it in a family of its own
        self.assertTrue(flat.startswith("(** On every input on which the plain build is never refused memory for "
                                        "exceeding 2 GiB,"), flat)
        self.assertIn("This statement has this project's own budgets: 2 GiB for the plain build (default 16 GiB) and "
                      "5 TiB for the UBSan build (default 512 GiB). The project's notes say why.", flat)
        self.assertIn("Not claimed: anything about inputs on which the plain build needs more than 2 GiB.", flat)
        self.assertIn("(this project's own budgets: 2 GiB / 5 TiB)", r)
        # the ASan statements keep their enum
        self.assertIn("agrees Budgets.Asan.lim_source Budgets.Asan.lim_target Images.plain Images.asan.", s)
        self.assertNotIn("for the UBSan build, with 2 GiB for the plain build", s)
        st = next(x for x in facts_tree.statements() if x.id == "zlib/checksum_fuzzer/ubsan_agrees")
        self.assertEqual(st.shape_name(), "agrees")

    def test_the_as_path_carries_the_own_budgets_sentence(self):
        with tree() as t:
            set_project_budgets(t, {"agrees": {"address": ["1GiB", "1TiB"]}},
                                drop=("asan_agrees", "asan_ubsan_agrees"))
            self.assertEqual(t.generate(), 0, t.last_output)
            s = " ".join(t.read("projects/zlib/checksum_fuzzer/Statements.v").split())
        self.assertIn("As [asan_agrees], for the ASan+UBSan build, with 1 GiB for the plain build.", s)
        self.assertEqual(s.count("This statement has this project's own budgets: 1 GiB for the plain build "
                                 "(default 2 GiB) and 1 TiB for the"), 2)
        self.assertIn("1 TiB for the ASan+UBSan build (default 512 GiB)", s)
        # an address pair says nothing of UBSan's budgets, and the UBSan statement, on the enum, is not stated
        # "As" one with the pair
        self.assertNotIn("default 16 GiB", s)
        self.assertNotIn("As [asan_agrees], for the UBSan build", s)
        # the UBSan statement keeps the enum
        self.assertIn("agrees Budgets.Standard.lim_source Budgets.Standard.lim_target Images.plain Images.ubsan.", s)

    def test_a_pair_beside_a_harness_enum_is_refused(self):
        with tree() as t:
            set_project_budgets(t, self.PAIR, drop=())
            self.assertEqual(t.generate(), 1)
            self.assertIn("project.yaml budgets.agrees.undefined sets this statement's budgets, so it names none",
                          t.last_output)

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

    def test_literals_and_words_come_from_bytes(self):
        st = {"kind": "agreement", "builds": ["plain", "ubsan"], "reading": "alloc-forced-only"}
        pb = {"budgets": {"agrees": {"undefined": ["1024MiB", "4352GiB"]}}}
        self.assertEqual(shapes.term(st, pb, distribution=False)[1],
                         "agrees_in Env.alloc_forced_only 0x40000000%Z 0x44000000000%Z Images.plain Images.ubsan")
        self.assertEqual(shapes.budget_words(st, pb), ("1 GiB", "4352 GiB", True))
        self.assertEqual(shapes.size_bytes("4096"), 4096)

    def test_the_units_are_the_schemas(self):
        """shapes.UNITS turns the units of schemas/project.yaml's size pattern into bytes: the two name the same."""
        import re
        pattern = schema.load_schema("project")["defs"]["size"]["pattern"]
        self.assertEqual(set(re.search(r"\(([^)]*)\)\?\$$", pattern).group(1).split("|")), set(shapes.UNITS) - {""})

    def test_empty_blocks_mean_no_pair(self):
        with tree() as t:
            before = fingerprints(t)
            for pb in ({}, {"agrees": {}}):
                y = t.yaml("projects/zlib/project.yaml")
                y["budgets"] = pb
                t.put_yaml("projects/zlib/project.yaml", y)
                self.assertEqual(fingerprints(t), before)
                self.assertEqual(t.generate(check=True), 0, t.last_output)

    def test_a_pair_needs_the_projects_notes(self):
        """The text says the project's notes give the reason, so a project with its own pair has notes."""
        for notes in (None, "  \n"):
            with tree() as t:
                if notes is None:
                    os.remove(t.path("notes/zlib.md"))
                else:
                    t.write("notes/zlib.md", notes)
                set_project_budgets(t, self.PAIR)
                self.assertEqual(t.generate(), 1)
                self.assertIn("projects/zlib/project.yaml: budgets.agrees.undefined is this project's own pair, so "
                              "notes/zlib.md says why", t.last_output)
                found = [str(f) for f in t.lint()]
            self.assertTrue(any("so notes/zlib.md says why" in f for f in found), found)

    def test_a_pair_no_statement_uses_is_still_checked(self):
        """json has no UBSan agreement statement; its bad undefined pair is refused at project.yaml all the same."""
        with tree() as t:
            y = t.yaml("projects/json/project.yaml")
            y["budgets"] = {"agrees": {"undefined": ["5TiB", "2GiB"]}}
            t.put_yaml("projects/json/project.yaml", y)
            self.assertEqual(t.generate(), 1)
            self.assertIn("projects/json/project.yaml: budgets.agrees.undefined: the sanitizer budget is at least the "
                          "plain one", t.last_output)

    def test_a_bad_pair_is_reported_once(self):
        with tree() as t:
            set_project_budgets(t, {"agrees": {"undefined": ["4095", "5TiB"]}})
            self.assertEqual(facts.load(t.root).errors,
                             ["projects/zlib/project.yaml: budgets.agrees.undefined: the plain budget is at least "
                              "4096 bytes"])
            self.assertEqual(t.generate(), 1)
            self.assertEqual(t.last_output.count("budgets.agrees.undefined: the plain budget is at least 4096 bytes"),
                             1, t.last_output)

    def test_a_bad_pair_hides_no_other_shape_error(self):
        with tree() as t:
            set_project_budgets(t, {"agrees": {"address": ["1GiB", "2GiB", "3GiB"]}},
                                drop=("asan_agrees", "asan_ubsan_agrees"))
            h = t.yaml(ZLIB_UBSAN_AGREES[0])
            h["statements"]["asan_agrees"]["exits"] = "any"
            h["statements"]["asan_ubsan_agrees"]["shape"] = "agrees_in"
            t.put_yaml(ZLIB_UBSAN_AGREES[0], h)
            self.assertEqual(t.generate(), 1)
        self.assertIn("projects/zlib/project.yaml: budgets.agrees.address is [plain, sanitizer]", t.last_output)
        self.assertIn("statements.asan_agrees: only halts statements have exits", t.last_output)
        self.assertIn("statements.asan_ubsan_agrees: shape is agrees_in, but its fields give agrees", t.last_output)

    def test_revisions_refuses_a_tree_with_a_bad_pair(self):
        from oft import revisions
        for bad in ("previous", "current"):
            with tree() as prev, tree() as cur:
                set_project_budgets(prev if bad == "previous" else cur, {"agrees": {"undefined": ["5TiB", "2GiB"]}})
                buf = io.StringIO()
                self.assertEqual(revisions.run(cur.root, prev.root, out=buf), 1, bad)
                self.assertIn("budgets.agrees.undefined: the sanitizer budget is at least the plain one", buf.getvalue())

    def test_the_internal_schema_is_a_strict_subset_of_the_public_shape(self):
        """String sizes with an optional unit, per sanitizer; public validate.py also takes a bare integer."""
        ok = {"agrees": {"undefined": ["2GiB", "5TiB"], "address": ["512MiB", "1TiB"]}}
        base = {"schema": "oss-fuzz-theorems/project/1", "project": "x", "language": "c", "status": "available"}
        self.assertEqual(schema.validate("project", dict(base, budgets=ok)), [])
        for bad in ({"agrees": {"undefined": ["2 GiB", "5TiB"]}}, {"agrees": {"thread": ["2GiB", "5TiB"]}},
                    {"halts": "16GiB"}, {"agrees": {"undefined": [2147483648, "5TiB"]}}):
            self.assertNotEqual(schema.validate("project", dict(base, budgets=bad)), [], bad)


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

    def test_a_harness_without_one_gets_none(self):
        with tree() as t:
            h = facts.load(t.root).projects["json"].harnesses["fuzzer-parse_bjdata"]
            self.assertTrue(h.builds())
            self.assertIsNone(generate.symbols_v(h))
            self.assertFalse(os.path.exists(t.path(h.dir, "Symbols.v")))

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

    def test_a_size_never_clashes_with_an_address(self):
        """musl's static old_tz and old_tz_size (__tz.c), in every ASan build of libreac: the size of old_tz and the
        address of old_tz_size are both s_old_tz_size, the one in Size and the other not, so both names are kept."""
        with tree() as t:
            put_symbol_fact(t, "plain", [("old_tz", "object", 0x13000, 8), ("old_tz_size", "object", 0x13008, 8)])
            self.assertEqual(t.generate(), 0, t.last_output)
            text = t.read(SYMBOLS_V)
            self.assertEqual(text[text.index("Module Plain."):], (
                "Module Plain.\n"
                "Definition s_old_tz : Z := 0x13000.\n"
                "Definition s_old_tz_size : Z := 0x13008.\n"
                "\n"
                "Module Size.\n"
                "Definition s_old_tz : Z := 8.\n"
                "Definition s_old_tz_size : Z := 8.\n"
                "End Size.\n"
                "End Plain.\n"))

    def test_sections_have_a_namespace_of_their_own(self):
        """A section is named in the build's module Sec, less the leading . of its name: the section .got and a
        function got are both s_got, in two modules; a name two sections share is left out of Sec, which says so."""
        with tree() as t:
            put_symbol_fact(t, "plain", [("got", "func", 0x11270, 8), (".got", "section", 0x14000, 16),
                                         (".data", "section", 0x15000, 8), (".data", "section", 0x16000, 8)])
            self.assertEqual(t.generate(), 0, t.last_output)
            text = t.read(SYMBOLS_V)
            self.assertEqual(text[text.index("Module Plain."):], (
                "Module Plain.\n"
                "Definition s_got : Z := 0x11270.\n"
                "\n"
                "Module Size.\n"
                "Definition s_got : Z := 8.\n"
                "End Size.\n"
                "\n"
                "Module Sec.\n"
                "(** Two or more sections of this build are named [.data], so this module defines\n"
                "    no identifier for it. *)\n"
                "Definition s_got : Z := 0x14000.\n"
                "\n"
                "Module Size.\n"
                "Definition s_got : Z := 16.\n"
                "End Size.\n"
                "End Sec.\n"
                "End Plain.\n"))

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

    def test_oft_checks_rules_leave_the_symbol_facts_alone(self):
        """The rule is not in rules.check, which `oft check` runs: symbols.py is not the checker
        (keys.NOT_THE_CHECKER), so a check opens it for no fuzz target, not even one whose symbol fact has a clash."""
        with tree() as t:
            put_symbol_fact(t, "plain", [("crc32.z", "func", 0x11270, 8), ("crc32_z", "func", 0x11278, 8)])
            tools = os.path.dirname(os.path.dirname(os.path.abspath(generate.__file__)))
            done = subprocess.run([sys.executable, "-c", "import sys; from oft import facts, rules; "
                                   "e = rules.check(facts.load(sys.argv[1])); "
                                   "print([x for x in e if 'symbols' in x], 'oft.symbols' in sys.modules)", t.root],
                                  capture_output=True, text=True, env=dict(os.environ, PYTHONPATH=tools))
            self.assertEqual((done.returncode, done.stdout, done.stderr), (0, "[] False\n", ""))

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

    def test_a_unique_name_keeps_its_identifier(self):
        """A name one function alone has keeps s_<name> in a whole program, as in a fuzz target, though its row names
        its object file; such a row with no object file (`-`) is no error, and keeps it too."""
        with tree() as t:
            program_tree(t)
            module = plain_module(t.read(TOY_SYMBOLS_V))
            for name, address in (("_start", 0x11160), ("b_entry", 0x111a4), ("c_entry", 0x11200)):
                self.assertIn("Definition s_%s : Z := 0x%x.\n" % (name, address), module)
            put_program_fact(t, lambda rows: [r._replace(object="-") if r.name == "c_entry" else r for r in rows])
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(plain_module(t.read(TOY_SYMBOLS_V)), module)

    def test_a_function_whose_name_only_a_data_object_shares_keeps_its_identifier(self):
        """In a whole program's fact (revision 4) the one function of a name keeps s_<name> though a data object has
        that name too (OSSV-980's R6, D7), and the object, of a name two rows share, gets none; functions of a name
        other functions share are named by their object files.  In a fuzz target's fact (revision 2) neither row of
        such a name gets one, as before."""
        rows = [symbols.Sym(n, k, 0x11270 + 8 * i, 8, "-", "-", "-", "-", o) for i, (n, k, o) in enumerate((
            ("foo", "func", "a.o"), ("foo", "object", "-"), ("bar", "func", "b.o"), ("bar", "func", "c.o")))]
        self.assertEqual(names.symbol_idents(rows), ["s_foo", None, "s_bar__b_o", "s_bar__c_o"])
        self.assertEqual(names.symbol_idents([r._replace(object=None) for r in rows[:2]]), [None, None])

    def test_a_whole_program_says_which_data_objects_share_a_function_s_name(self):
        """A whole program's Symbols.v with a function foo and a data object foo defines s_foo once, for the function,
        and its comment says that the object foo has no identifier, and not that foo has none; the same of a data
        object shared, whose functions are named by their object files.  The header says so of every such name."""
        with tree() as t:
            program_tree(t)
            put_program_fact(t, lambda rows: rows + [
                symbols.Sym("foo", "func", 0x11300, 8, "1f" * 32, "2e" * 32, "-", "-", "x.o"),
                symbols.Sym("foo", "object", 0x13000, 8, "1f" * 32, "-", "-", "-", "-"),
                symbols.Sym("shared", "object", 0x13008, 8, "1f" * 32, "-", "-", "-", "-")])
            self.assertEqual(t.generate(), 0, t.last_output)
            text = t.read(TOY_SYMBOLS_V)
        module = plain_module(text)
        self.assertEqual(re.findall(r"^Definition s_foo : Z := (\S+)\.$", module, re.M), ["0x11300", "8"])
        self.assertEqual(" ".join(module[module.index("(**") + 3:module.index("*)")].split()), (
            "The data object named [foo] shares its name with the function [s_foo], so this module defines no "
            "identifier for the object. The data object named [shared] shares its name with the functions "
            "[s_shared__a_o], [s_shared__b_o] and [s_shared__libtoy_a_c_o_], so this module defines no identifier for "
            "the object."))
        self.assertNotIn("Two or more", module)
        self.assertIn("A function whose name only data objects share keeps [s_<name>], and a data object whose name a "
                      "function shares has no identifier.", " ".join(text[:text.index("*)")].split()))

    def test_the_identifier_does_not_hold_the_address_or_the_build_path(self):
        """The toy linked in other folders (its map names out/build/a.o, out/build/b.o, out/build/start.o and
        /opt/lib/libtoy.a(c.o)) gives the same fact and the same Symbols.v: the object is the base name and the member,
        and an identifier is made of a name and an object, with no folder and no address in it."""
        from oft.tests.test_symbols import TOY_MAP, TOY_SHA, toy
        elsewhere = facts.read(TOY_MAP)
        for name in ("a.o", "b.o", "start.o"):
            elsewhere = elsewhere.replace(" %s:(" % name, " out/build/%s:(" % name)
        elsewhere = elsewhere.replace(" libtoy.a(c.o):(", " /opt/lib/libtoy.a(c.o):(")
        self.assertEqual(elsewhere.count("out/build/"), 6)
        with tree() as t:
            program_tree(t)
            before = t.read(TOY_SYMBOLS_V)
            symbols.write(t.path(PROGRAM_FACT), toy(elsewhere), TOY_SHA)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(t.read(TOY_SYMBOLS_V), before)
            _pin, rows = symbols.load(t.path(PROGRAM_FACT))
        for r in rows:
            if r.kind == "func":
                self.assertNotIn("%x" % r.address, TOY_IDENTS[r.name, r.object])
        self.assertEqual(sorted(re.findall(r"^Definition (\S+) : Z := 0x", before, re.M)),
                         sorted(list(TOY_IDENTS.values()) + ["s_text"]))

    def test_a_function_that_moves_keeps_its_identifier(self):
        """A rebuild that moves every function and the section by 0x100 changes the addresses Symbols.v gives and no
        identifier: an identifier comes from the name and the object file, never from the address."""
        with tree() as t:
            program_tree(t)
            before = t.read(TOY_SYMBOLS_V)
            put_program_fact(t, lambda rows: [r._replace(address=r.address + 0x100) for r in rows])
            self.assertEqual(t.generate(), 0, t.last_output)
            after = t.read(TOY_SYMBOLS_V)
        self.assertNotEqual(after, before)
        self.assertEqual(re.findall(r"^Definition (\S+) :", after, re.M), re.findall(r"^Definition (\S+) :", before, re.M))
        self.assertIn("Definition s_shared__b_o : Z := 0x112e4.\n", after)
        self.assertIn("Definition s_shared__b_o : Z := 0x111e4.\n", before)

    def test_two_functions_of_one_name_and_one_object_are_refused_and_named(self):
        """Two functions of one name in one object file: nothing tells them apart, so oft generate refuses the fact,
        names both, and renders nothing (rules.symbol_facts)."""
        with tree() as t:
            program_tree(t)
            put_program_fact(t, lambda rows: [r._replace(object="a.o") if (r.name, r.object) == ("shared", "b.o")
                                              else r for r in rows])
            self.assertEqual(t.generate(), 1, t.last_output)
            self.assertEqual(generate_errors(t), [
                "error: %s: 2 functions named 'shared' are of one object file, a.o, so their name and object do not "
                "tell them apart: at 0x11194 and 0x111e4" % PROGRAM_FACT])
            self.assertIn("nothing rendered", t.last_output)

    def test_two_names_one_identifier_is_still_refused(self):
        """The clash check holds for a whole program's identifiers too: a function shared__a.o, whose name no other
        function has, gives s_shared__a_o, as shared of a.o does; and crc32.z beside crc32_z gives s_crc32_z twice, as
        in a fuzz target.  oft generate refuses the fact, naming both, and renders nothing."""
        for extra, clash in (([("shared__a.o", "x.o")], "'shared' of a.o and 'shared__a.o' both give s_shared__a_o"),
                             ([("crc32.z", "x.o"), ("crc32_z", "y.o")], "'crc32.z' and 'crc32_z' both give s_crc32_z")):
            with self.subTest(clash=clash), tree() as t:
                program_tree(t)
                put_program_fact(t, lambda rows, extra=extra: rows + [
                    symbols.Sym(n, "func", 0x11300 + 8 * i, 8, "1f" * 32, "2e" * 32, "-", "-", o)
                    for i, (n, o) in enumerate(extra)])
                self.assertEqual(t.generate(), 1, t.last_output)
                errors = generate_errors(t)
                self.assertEqual(len(errors), 1, t.last_output)
                self.assertTrue(errors[0].startswith("error: %s: two names give one identifier of Symbols.v"
                                                     % PROGRAM_FACT), errors)
                self.assertIn(clash, errors[0])
                self.assertIn("nothing rendered", t.last_output)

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

    def test_a_whole_program_s_fact_of_revision_2_is_refused(self):
        """A whole program's symbol fact names each function's object file (R6), so that Symbols.v gives each function
        an identifier: one of revision 2, which names none (the toy's rows with no object), is refused by oft generate
        and lint, naming the fact.  Inside a revision 4 fact a function of a unique name may still name none
        (test_a_unique_name_keeps_its_identifier)."""
        why = ("a whole program's symbol fact names each function's object file (revision 4), which oft symbols --map "
               "writes from the link map, and this one, of revision 1 or 2, names none")
        with tree() as t:
            program_tree(t)
            put_program_fact(t, lambda rows: [r._replace(object=None) for r in rows])
            self.assertTrue(t.read(PROGRAM_FACT).startswith("# oss-fuzz-theorems/symbols/2 sha256="))
            self.assertEqual(t.generate(), 1, t.last_output)
            self.assertEqual(generate_errors(t), ["error: %s: %s" % (PROGRAM_FACT, why)])
            self.assertIn("nothing rendered", t.last_output)
            self.assertEqual([str(f) for f in t.lint() if PROGRAM_FACT in str(f)],
                             ["schema %s: %s" % (PROGRAM_FACT, why)])

    def test_only_a_whole_program_has_a_fact_with_objects(self):
        """A fuzz target's symbol fact names no object file (revision 4 is a whole program's, which oft symbols writes
        from the link map): oft generate and lint refuse one that does, naming the fact."""
        why = ("a fuzz target's symbol fact names no object file: revision 4, which names them, is a whole "
               "program's (oft symbols --map)")
        with tree() as t:
            pin, rows = symbols.load(t.path(SYMBOL_FACT))
            symbols.write(t.path(SYMBOL_FACT), [r._replace(object="x.o" if r.kind == "func" else "-") for r in rows], pin)
            self.assertEqual(t.generate(), 1, t.last_output)
            self.assertEqual(generate_errors(t), ["error: %s: %s" % (SYMBOL_FACT, why)])
            self.assertEqual([str(f) for f in t.lint() if SYMBOL_FACT in str(f)], ["schema %s: %s" % (SYMBOL_FACT, why)])

    @unittest.skipUnless(os.path.isdir(os.path.join(REPO, "projects")),
                         "no projects/ around tools/oft: the runner image holds tools/oft alone")
    def test_the_three_fuzz_targets_keep_their_symbols_v(self):
        """The Symbols.v of each fuzz target of the repository with a symbol fact (three when this was written), read
        here and never written, is what symbols_v renders from its harness.yaml and its facts, byte for byte.  The units
        are found, not named: a unit of a held project may not be named in a file the release keeps (lint's held)."""
        facts_of = sorted(glob.glob(os.path.join(REPO, "projects", "*", "*", "symbols", "*.tsv")))
        units = sorted({layout.unit_of(os.path.relpath(p, REPO)) for p in facts_of})
        self.assertGreaterEqual(len(units), 3, units)
        in_repo = types.SimpleNamespace(path=lambda *parts: os.path.join(REPO, *parts))
        for unit in units:
            p, h = unit.split("/")
            with self.subTest(unit=unit):
                harness = facts.Harness(types.SimpleNamespace(name=p, tree=in_repo), h,
                                        yamlio.load_file(os.path.join(REPO, "projects", p, h, "harness.yaml")))
                with open(os.path.join(REPO, "projects", p, h, "Symbols.v"), encoding="utf-8", newline="") as f:
                    self.assertEqual(generate.symbols_v(harness), f.read())


class SharedFiles(unittest.TestCase):
    """The shared generated files (paths.SHARED): the ones `oft generate` renders from the whole tree.  main holds
    none of them and no pull request carries one; `oft generate --shared-only` renders them in a checkout."""

    def run_generate(self, root, **kw):
        buf = io.StringIO()
        rc = generate.run(root, out=buf, **kw)
        return rc, buf.getvalue()

    def test_every_shared_pattern_is_a_gen_row(self):
        for p in paths.SHARED:
            self.assertIn(("gen", p), paths.TABLE)

    def test_is_shared(self):
        for rel in ("README.md", "index/STATUS.md", "index/PROOFS.md", "index/statements.tsv", "index/binaries.tsv",
                    "analyses/known-issues.md", "analyses/harness-checks/checks.tsv", "projects/zlib/README.md"):
            self.assertTrue(paths.is_shared(rel), rel)
        for rel in ("dune-project", "projects/zlib/checksum_fuzzer/README.md",
                    "proofs/zlib/checksum_fuzzer/plain_halts/dune", "proofs/zlib/checksum_fuzzer/lib/dune",
                    "index/x/statements.tsv", "docs/statements.md", "tools/publish/private-harnesses.txt"):
            self.assertFalse(paths.is_shared(rel), rel)

    def test_skip_shared_ignores_a_stale_shared_file(self):
        with tree() as t:
            t.write("index/statements.tsv", "stale\n")
            rc, out = self.run_generate(t.root, check=True, shared=False)
            self.assertEqual(rc, 0, out)
            rc, out = self.run_generate(t.root, check=True)
            self.assertEqual(rc, 1, out)
            self.assertIn("index/statements.tsv", out)

    def test_skip_shared_still_checks_a_target_file(self):
        with tree() as t:
            t.write("projects/zlib/checksum_fuzzer/README.md", "stale\n")
            rc, out = self.run_generate(t.root, check=True, shared=False)
            self.assertEqual(rc, 1, out)
            self.assertIn("projects/zlib/checksum_fuzzer/README.md", out)

    def test_shared_only_writes_only_shared_files(self):
        with tree() as t:
            good = t.read("index/statements.tsv")
            t.write("index/statements.tsv", "stale\n")
            t.write("projects/zlib/checksum_fuzzer/README.md", "stale\n")
            rc, out = self.run_generate(t.root, shared=True)
            self.assertEqual(rc, 0, out)
            self.assertEqual(t.read("index/statements.tsv"), good)
            self.assertEqual(t.read("projects/zlib/checksum_fuzzer/README.md"), "stale\n")

    def test_skip_shared_writes_no_shared_file(self):
        with tree() as t:
            t.write("index/statements.tsv", "stale\n")
            rc, out = self.run_generate(t.root, shared=False)
            self.assertEqual(rc, 0, out)
            self.assertEqual(t.read("index/statements.tsv"), "stale\n")
            self.assertIn("are left to the line's render", out)

    def test_shared_only_deletes_a_shared_file_the_facts_no_longer_produce(self):
        with tree() as t:
            t.write("index/gone.tsv", "x\n")
            rc, out = self.run_generate(t.root, check=True, shared=True)
            self.assertEqual(rc, 1, out)
            self.assertIn("index/gone.tsv", out)
            rc, out = self.run_generate(t.root, shared=True)
            self.assertEqual(rc, 0, out)
            self.assertFalse(os.path.lexists(t.path("index/gone.tsv")), out)
            self.assertIn("removed index/gone.tsv", out)

    def test_the_summary_line_keeps_its_form(self):
        with tree() as t:
            for scope in (False, True):
                rc, out = self.run_generate(t.root, check=True, shared=scope)
                self.assertEqual(rc, 0, out)
                last = out.rstrip("\n").rsplit("\n", 1)[-1]
                self.assertRegex(last, r"\Aoft generate --check: \d+ files, 0 problem\(s\)\Z")

    def test_the_shared_files_do_not_read_proof_libraries(self):
        with tree() as t:
            t.write("proofs/zlib/checksum_fuzzer/lib/Helper.v", "Definition one := 1.\n")
            self.assertEqual(t.generate(), 0, t.last_output)
            shared = [rel for rel in generate.existing_generated(t.root) if paths.is_shared(rel)]
            self.assertTrue(shared)
            want = {rel: t.read(rel) for rel in shared}
            copy = t.path("..", "sparse")
            shutil.copytree(t.root, copy)
            for p in glob.glob(os.path.join(copy, "proofs", "*", "*", "lib")):
                shutil.rmtree(p)
            for rel in shared:
                with open(os.path.join(copy, rel), "w") as f:
                    f.write("stale\n")
            rc, out = self.run_generate(copy, shared=True)
            self.assertEqual(rc, 0, out)
            for rel in shared:
                with open(os.path.join(copy, rel), encoding="utf-8") as f:
                    self.assertEqual(f.read(), want[rel], rel)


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


class ClaimsFollowDeclarations(unittest.TestCase):
    """A sentence a page writes says only what the declaration it comes from supports."""

    # the sentence a harness with no check of its own gives for each kind of its statements, in the order given
    NO_CHECK = (("halts", "Its halts statements say only that the code it calls never crashes, hangs or trips a "
                          "sanitizer."),
                ("agreement", "Its agreement statements say only that the code never crashes or trips a sanitizer, "
                              "and allow a run that never ends."),
                ("bound", "Its bound statements say only how often its builds may disagree."),
                ("decidability", "Its decidability statements say only that some program decides where its builds "
                                 "agree."))
    NOTHING = "No statement here says anything about the code it calls."
    # the one sentence of the four classifier kinds, after the others
    CLASSIFIER = "Its classifier statements say only how the classifier programs of its pairs answer."

    def no_check_pages(self, kinds):
        """The harness README and Statements.v of the fixture's checksum_fuzzer, each with its whitespace runs made
        one space, rendered once, after its checks are removed and each of its statements of a kind not in KINDS is
        withdrawn."""
        p = "projects/zlib/checksum_fuzzer/harness.yaml"
        with tree(render=False) as t:
            y = t.yaml(p)
            y["checks"] = []
            for st in y["statements"].values():
                st.pop("binds_checks", None)
                if st["kind"] not in kinds:
                    st.pop("witness", None)
                    st.update(status="withdrawn", reason="Withdrawn for this test.")
            t.put_yaml(p, y)
            self.assertEqual(t.generate(), 0, t.last_output)
            return [" ".join(t.read("projects/zlib/checksum_fuzzer/" + f).split())
                    for f in ("README.md", "Statements.v")]

    def assert_says_only(self, pages, sentences):
        """Each page says that the harness makes no check and then exactly SENTENCES, none of the other kinds' and
        none of the old forms."""
        for page in pages:
            self.assertIn("makes no check of its own beyond not crashing. " + " ".join(sentences), page)
            for _kind, other in self.NO_CHECK + ((None, self.NOTHING),):
                if other not in sentences:
                    self.assertNotIn(other, page)
            self.assertNotIn("a statement about it says only", page)
            for kind, _sentence in self.NO_CHECK:
                self.assertNotIn("; its %s statements" % kind, page)

    def test_a_harness_with_no_check_says_what_each_kind_of_its_statements_says(self):
        """Only a halts statement rules out a run that never ends: an agreement statement allows one, and a bound or a
        decidability statement says nothing of one run.  Each kind among the statements has a sentence of its own."""
        self.assert_says_only(self.no_check_pages({k for k, _ in self.NO_CHECK}), [s for _, s in self.NO_CHECK])
        with tree() as t:     # the fixture's api-driver has no check and agreement statements only
            agrees_only = " ".join(t.read("projects/zlib/api-driver/README.md").split())
        self.assert_says_only([agrees_only], [dict(self.NO_CHECK)["agreement"]])

    def test_each_kind_alone_gets_only_its_own_sentence(self):
        for kind, sentence in self.NO_CHECK:
            with self.subTest(kind=kind):
                self.assert_says_only(self.no_check_pages({kind}), [sentence])

    def test_a_harness_with_no_live_statement_says_none_says_anything(self):
        self.assert_says_only(self.no_check_pages(set()), [self.NOTHING])

    def test_the_classifier_statements_have_one_sentence_after_the_others(self):
        """The four classifier kinds share one sentence, after the decidability statements', as _order gives the
        kinds; a harness whose live statements are classifier statements says that sentence alone."""
        def no_check(y):
            y["checks"] = []
            for st in y["statements"].values():
                st.pop("binds_checks", None)

        def classifier_only(y):
            no_check(y)
            for st in y["statements"].values():
                if st["kind"] not in shapes.CLASSIFIER_KINDS:
                    st.pop("witness", None)
                    st.update(status="withdrawn", reason="Withdrawn for this test.")
        unit = "projects/zlib/checksum_fuzzer/"
        for change, sentences in ((no_check, [s for _, s in self.NO_CHECK] + [self.CLASSIFIER]),
                                  (classifier_only, [self.CLASSIFIER])):
            with self.subTest(change=change.__name__), tree(render=False) as t:
                ci.with_images(t, change)
                h = facts.load(t.root).projects["zlib"].harnesses["checksum_fuzzer"]
                self.assertEqual(generate._no_check_claim(h), " ".join(sentences))
                self.assertEqual(t.generate(), 0, t.last_output)
                self.assert_says_only([" ".join(t.read(unit + f).split()) for f in ("README.md", "Statements.v")],
                                      sentences)

    def test_the_main_page_counts_the_statements_known_false(self):
        """It says some are known false only when the count beside it says so."""
        with tree() as t:
            n_false = sum(1 for s in facts.load(t.root).statements()
                          if s.status in ("refuted", "counterexample", "witnessed-false"))
            self.assertGreater(n_false, 0)
            self.assertIn("%d are known to be false" % n_false if n_false > 1 else "1 is known to be false",
                          t.read("README.md"))
            y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
            st = y["statements"]["ubsan_halts_may_fail"]
            del st["witness"]
            st["status"] = "open"
            t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
            shutil.rmtree(t.path("counterexamples"))
            self.assertEqual(t.generate(), 0, t.last_output)
            readme = t.read("README.md")
        self.assertIn("none is known to be false", readme)
        self.assertIn("0 known false", readme)
        self.assertNotIn("some are known to be false", readme)

    def test_unlisted_patches_are_placed_where_the_release_has_them(self):
        """A recipe-built project that attaches its source has its unlisted patches in that recipe; one that does
        not attach its source (the fixture's json: a recipe and no source archive, as mosquitto is) says that no
        published archive holds them.  Neither page says they ship in a source bundle."""
        with tree() as t:
            recipe_built_zlib(t, regenerate=True)
            z = t.yaml("projects/zlib/project.yaml")
            z.pop("withheld", None)
            z["library"]["patch_count"] = 3
            t.put_yaml("projects/zlib/project.yaml", z)
            j = t.yaml("projects/json/project.yaml")
            j["library"]["patch_count"] = 1
            t.put_yaml("projects/json/project.yaml", j)
            self.assertEqual(t.generate(), 0, t.last_output)
            zlib, json = t.read("projects/zlib/README.md"), t.read("projects/json/README.md")
        self.assertIn("  - 2 patches more, whose text is not in this repository: it is in `recipe.tar.zst` in release "
                      "[v2026.11.0](https://github.com/theorem-labs/oss-verify-proofs/releases/tag/v2026.11.0), under "
                      "`patches/`, in the order `patches/series.tsv` gives", zlib)
        self.assertIn("  - 1 patch, whose text is not in this repository, and no published archive holds it\n", json)
        for page in (zlib, json):
            self.assertNotIn("whose text is not in this release yet", page)
            self.assertNotIn("source bundle", page)
