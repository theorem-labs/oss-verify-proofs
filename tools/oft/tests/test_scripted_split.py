"""A scripted driver's halts statements, split at the driver's counting bit (shapes.SPLIT_SHAPES): exits [0, 2, 3] on
the inputs that do not ask for counting mode, and their counting twins (exits: count) on those that do.  Both shapes
and both sets are in the fuzz target's own ScriptedShapes.v, which `oft generate` renders, so theories/ does not
change and no other statement's fingerprint moves."""
import os
import re
import shutil
import string
import types
import unittest
from unittest import mock

from oft import check, facts, generate, layout, names, paths, render, revisions, rules, shapes
from oft.tests.helpers import add_findings, align_unpatched_pins, edit, errors, rename_namespace, tree

DSL = "projects/zlib/api-driver/harness.yaml"
DSL_UNIT = "projects/zlib/api-driver"
OTHER = "projects/zlib/checksum_fuzzer/harness.yaml"
OTHER_UNIT = "projects/zlib/checksum_fuzzer"
SID = "zlib/api-driver/"
BUILDS = ("plain", "ubsan", "asan", "asan-ubsan")
# two driver headers with no config bytes: the first asks for counting mode (bit 15 of the config word, bit 7 of the
# second byte), the second does not
COUNTING = bytes([0x00, 0x80]) + b"\0" * 4
ORDINARY = b"\0" * 6
RUNNER = "qemu-riscv64 10.0.11"


def halts(build, exits, twin=None):
    st = {"kind": "halts", "builds": [build], "reading": "budget", "exits": exits, "status": "open"}
    if twin:
        st["twin"] = twin
    return st


def with_split(y):
    """The statements of zlib's sysfail_fuzzer, on the fixture's DSL fuzz target: per build, [0, 2, 3] outside
    counting mode, its counting twin, and its any-exit twin."""
    for b in BUILDS:
        first = names.statement_name("halts", [b], "budget")
        y["statements"][first] = halts(b, [0, 2, 3])
        y["statements"][first + "_counting"] = halts(b, "count", "counting")
        y["statements"][first + "_any_exit"] = halts(b, "any", "any-exit")


class Names(unittest.TestCase):
    def test_a_counting_twin_is_named_after_its_first(self):
        self.assertEqual(names.statement_name("halts", ["plain"], "budget", twin="counting"), "plain_halts_counting")
        self.assertEqual(names.statement_name("halts", ["asan-ubsan"], "budget", twin="counting"),
                         "asan_ubsan_halts_counting")
        self.assertEqual(names.statement_builds("asan_halts_counting"), ("asan",))


class Shapes(unittest.TestCase):
    def test_exit_and_panic_checks_bind_only_the_ordinary_halts_statement(self):
        ordinary = halts("plain", [0, 2, 3])
        counting = halts("plain", "count", "counting")
        harness = {"failure_handlers": "none"}
        for check in ({"live": True, "stops_with": "exit", "exit_reaches_guard": True},
                      {"live": True, "stops_with": "panic"}):
            with self.subTest(stops_with=check["stops_with"]):
                self.assertTrue(shapes.binds(check, ordinary, harness))
                self.assertFalse(shapes.binds(check, counting, harness))

    def test_the_split_terms(self):
        self.assertEqual(shapes.term(halts("plain", [3, 0, 2]), distribution=False),
                         ("", "halts_within_budget_not_counting Budgets.Standard.lim_source "
                              "Exits.ok_refused_or_check_failed Images.plain"))
        self.assertEqual(shapes.term(halts("asan-ubsan", "count", "counting"), distribution=False),
                         ("", "halts_within_budget_counting Budgets.Standard.lim_source Exits.count_status "
                              "Images.asan_ubsan"))

    def test_the_other_halts_terms_are_the_ones_they_were(self):
        self.assertEqual(shapes.term(halts("plain", [0, 2]), distribution=False),
                         ("", "halts_within_budget Budgets.Standard.lim_source Exits.ok_or_refused Images.plain"))
        self.assertEqual(shapes.term(halts("ubsan", "any"), distribution=False),
                         ("", "halts_within_budget Budgets.Standard.lim_source Exits.any Images.ubsan"))

    def test_a_split_set_is_read_budget_only(self):
        st = dict(halts("plain", [0, 2, 3]), reading="may-fail")
        with self.assertRaisesRegex(shapes.ShapeError, "reading budget only"):
            shapes.term(st, distribution=False)

    def test_exit_codes(self):
        self.assertIsNone(shapes.exit_codes("any"))
        self.assertEqual(shapes.exit_codes("count"), list(range(252)))
        self.assertEqual(shapes.exit_codes([2, 0]), [2, 0])
        self.assertTrue(shapes.scripted(halts("plain", "count")))
        self.assertTrue(shapes.scripted(halts("plain", [2, 3, 0])))
        self.assertFalse(shapes.scripted(halts("plain", [0, 2])))


class Rules(unittest.TestCase):
    def found(self, rel, change):
        with tree() as t:
            edit(t, rel, change)
            return [str(e) for e in errors(t)]

    def assert_found(self, text, rel, change):
        got = self.found(rel, change)
        self.assertTrue(any(text in e for e in got), "%r not in %r" % (text, got))

    def test_the_split_on_a_dsl_fuzz_target_is_clean(self):
        self.assertEqual(self.found(DSL, with_split), [])

    def test_the_split_is_a_dsl_fuzz_targets_only(self):
        def on_other(y):
            y["statements"]["plain_halts"] = halts("plain", [0, 2, 3])
            y["statements"]["plain_halts_counting"] = halts("plain", "count", "counting")
        self.assert_found("is a scripted driver's, split at the counting bit: entry target_run only", OTHER, on_other)

    def test_each_half_goes_with_the_other(self):
        def no_twin(y):
            with_split(y)
            del y["statements"]["ubsan_halts_counting"]
        self.assert_found("statements.ubsan_halts: exits [0, 2, 3] leaves counting mode out, so it goes with its "
                          "counting twin ubsan_halts_counting", DSL, no_twin)

        def no_first(y):
            with_split(y)
            for n in ("asan_halts", "asan_halts_any_exit"):
                del y["statements"][n]
        self.assert_found("a twin goes with its first statement asan_halts, which harness.yaml does not list", DSL,
                          no_first)

    def test_count_is_a_counting_twins(self):
        def count_first(y):
            with_split(y)
            y["statements"]["plain_halts"]["exits"] = "count"
        self.assert_found("statements.plain_halts: exits count is a counting twin's", DSL, count_first)

        def twin_beside_ok_or_refused(y):
            with_split(y)
            y["statements"]["plain_halts"]["exits"] = [0, 2]
        self.assert_found("twin counting allows the counting-mode statuses (exits: count), beside its first "
                          "plain_halts, which allows exactly 0, 2 and 3", DSL, twin_beside_ok_or_refused)

        def twin_with_a_list(y):
            with_split(y)
            y["statements"]["plain_halts_counting"]["exits"] = [0, 2, 3]
        self.assert_found("twin counting allows the counting-mode statuses", DSL, twin_with_a_list)

    def test_count_needs_no_rejects(self):
        """count holds 78, which is a count there, not the driver's rejected status."""
        got = self.found(DSL, with_split)
        self.assertFalse(any("exactly when the harness lists rejects" in e for e in got), got)


def stub(fields):
    return types.SimpleNamespace(kind=fields["kind"], data=fields)


def run(exit=0, signal=None):
    r = {"exit": exit, "stdout_sha256": "0" * 64, "stderr_sha256": "0" * 64}
    if signal:
        r["signal"] = signal
    return r


class CountingHalf(unittest.TestCase):
    """Each half of the split speaks about its own inputs only: a run on an input of the other half shows it neither
    false nor true, so the checks that judge a run by its exit or its signal judge it only on an input of the
    statement's half, and only when they have the input's bytes."""

    def test_the_counting_bit_is_bit_7_of_the_second_byte(self):
        self.assertTrue(facts.counting_requested(COUNTING))
        self.assertTrue(facts.counting_requested(bytes([0xff, 0xff])))
        for data in (b"", b"\x80", ORDINARY, bytes([0xff, 0x7f]) + b"\0" * 4):
            self.assertFalse(facts.counting_requested(data), data)

    def test_which_half_an_input_is_of(self):
        first, twin = halts("plain", [0, 2, 3]), halts("plain", "count", "counting")
        self.assertIs(facts.in_half(first, ORDINARY), True)
        self.assertIs(facts.in_half(first, COUNTING), False)
        self.assertIs(facts.in_half(twin, COUNTING), True)
        self.assertIs(facts.in_half(twin, ORDINARY), False)
        self.assertIsNone(facts.in_half(first, None))
        self.assertIs(facts.in_half(halts("plain", [0, 2]), COUNTING), True)
        self.assertIs(facts.in_half(halts("plain", "any"), None), True)

    def test_a_count_does_not_show_the_first_false_on_a_counting_input(self):
        st = stub(halts("plain", [0, 2, 3]))
        runs = {"plain": run(17)}
        self.assertFalse(facts.shows_false(st, runs, COUNTING))
        self.assertTrue(facts.shows_false(st, runs, ORDINARY))
        self.assertFalse(facts.shows_false(st, runs))
        self.assertFalse(facts._recorded_false(st, runs, COUNTING))
        self.assertTrue(facts._recorded_false(st, runs, ORDINARY))

    def test_a_signal_or_a_status_above_251_shows_the_twin_false_only_in_counting_mode(self):
        st = stub(halts("plain", "count", "counting"))
        for r in (run(134, "SIGABRT"), run(252)):
            runs = {"plain": r}
            self.assertTrue(facts.shows_false(st, runs, COUNTING), r)
            self.assertFalse(facts.shows_false(st, runs, ORDINARY), r)
            self.assertTrue(facts._recorded_false(st, runs, COUNTING), r)
            self.assertFalse(facts._recorded_false(st, runs, ORDINARY), r)
        self.assertFalse(facts.shows_false(st, {"plain": run(251)}, COUNTING))

    def test_a_signal_on_an_ordinary_input_still_shows_the_first_false(self):
        st = stub(halts("plain", [0, 2, 3]))
        self.assertTrue(facts.shows_false(st, {"plain": run(139, "SIGSEGV")}, ORDINARY))
        self.assertFalse(facts.shows_false(st, {"plain": run(139, "SIGSEGV")}, COUNTING))

    def test_the_hold_keeps_back_a_split_statement_whose_input_it_cannot_read(self):
        st = stub(halts("plain", [0, 2, 3]))
        self.assertTrue(facts._recorded_false(st, {"plain": run(17)}, None))

    def test_a_statement_that_is_not_split_is_judged_as_before(self):
        for exits, code in (([0, 2], 3), ("any", 0)):
            st = stub(halts("plain", exits))
            for data in (COUNTING, ORDINARY, None):
                self.assertEqual(facts.shows_false(st, {"plain": run(code)}, data), exits != "any", (exits, data))
                self.assertTrue(facts.shows_false(st, {"plain": run(code, "SIGABRT")}, data), (exits, data))


class SplitWitnesses(unittest.TestCase):
    """A witness of a split statement gives its input's bytes, and they are of the statement's half."""

    def problems(self, fields, **witness):
        wt = dict({"build": "plain", "outcome": "exit", "runner": RUNNER}, **witness)
        return rules.witness_problems(dict(fields, status="witnessed-false", witness=wt), {"builds": {"plain": {}}})

    def test_a_count_is_no_witness_against_the_first(self):
        found = self.problems(halts("plain", [0, 2, 3]), input_hex=COUNTING.hex(), exit=17)
        self.assertTrue(any("asks for counting mode" in p for p in found), found)
        self.assertEqual(self.problems(halts("plain", [0, 2, 3]), input_hex=ORDINARY.hex(), exit=17), [])

    def test_an_ordinary_signal_is_no_witness_against_the_twin(self):
        twin = halts("plain", "count", "counting")
        found = self.problems(twin, input_hex=ORDINARY.hex(), outcome="abort")
        self.assertTrue(any("does not ask for counting mode" in p for p in found), found)
        self.assertEqual(self.problems(twin, input_hex=COUNTING.hex(), outcome="abort"), [])
        self.assertEqual(self.problems(twin, input_hex=COUNTING.hex(), exit=252), [])

    def test_a_witness_of_a_split_statement_gives_its_bytes(self):
        found = self.problems(halts("plain", [0, 2, 3]), input={"bytes": 600, "sha256": "0" * 64}, exit=17)
        self.assertTrue(any("gives its input's bytes (input_hex)" in p for p in found), found)
        self.assertEqual(self.problems(halts("plain", [0, 2]), input={"bytes": 600, "sha256": "0" * 64}, exit=17), [])

    def test_lint_reports_a_witness_of_the_other_half(self):
        def witnessed(y):
            with_split(y)
            y["statements"]["plain_halts"].update(status="witnessed-false", witness={
                "build": "plain", "input_hex": COUNTING.hex(), "outcome": "exit", "exit": 17, "runner": RUNNER})
        with tree() as t:
            edit(t, DSL, witnessed)
            found = [str(e) for e in errors(t)]
        self.assertTrue(any("statements.plain_halts" in e and "asks for counting mode" in e for e in found), found)


class SplitCounterexamples(unittest.TestCase):
    """A counterexample of a split statement runs an input of its half, and its control is of that half too."""

    def found(self, statement, observed, input_bytes, control_bytes):
        with tree() as t:
            edit(t, DSL, with_split)
            cx = layout.counterexample_dir("zlib", "api-driver", statement, layout.of_tree(t.root))
            t.put_yaml(cx + "/expect.yaml", {
                "schema": "oss-fuzz-theorems/counterexample/1", "statement": SID + statement, "input": "input.bin",
                "observed": dict(observed, build="plain"), "control": {"input": "control.bin", "exit": 0},
                "disclosure": "public", "note": "A stand-in counterexample for these tests."})
            t.write(cx + "/input.bin", input_bytes, mode="wb")
            t.write(cx + "/control.bin", control_bytes, mode="wb")
            return [str(e) for e in errors(t) if "counting mode" in str(e)]

    def test_a_count_in_counting_mode_is_no_counterexample_to_the_first(self):
        found = self.found("plain_halts", {"exit": 17}, COUNTING, ORDINARY)
        self.assertTrue(any("the input (input.bin) asks for counting mode" in e for e in found), found)
        self.assertEqual(self.found("plain_halts", {"exit": 17}, ORDINARY, ORDINARY), [])

    def test_the_control_is_of_the_statement_s_half(self):
        found = self.found("plain_halts", {"exit": 17}, ORDINARY, COUNTING)
        self.assertTrue(any("the control (control.bin) asks for counting mode" in e for e in found), found)

    def test_an_ordinary_abort_is_no_counterexample_to_the_twin(self):
        observed = {"exit": 134, "signal": "SIGABRT"}
        found = self.found("plain_halts_counting", observed, ORDINARY, COUNTING)
        self.assertTrue(any("the input (input.bin) does not ask for counting mode" in e for e in found), found)
        self.assertEqual(self.found("plain_halts_counting", observed, COUNTING, COUNTING), [])


SPLIT_FINDING = "findings/zlib/api-driver/split-stand-in"
# the fixture's patched finding of checksum_fuzzer: a finding that is not open holds its project whole
STAND_IN = "findings/zlib/checksum_fuzzer/stand-in-abort"


def add_split_finding(t, statements, input_bytes, input_run, control_bytes, control_run):
    """The fixture's findings (helpers.add_findings, whose unpatched pins have api-driver's builds), and an open finding
    of the DSL fuzz target that names these statements, with these input and control files and runs of plain."""
    add_findings(t)
    t.put_yaml(SPLIT_FINDING + "/finding.yaml", {
        "schema": "oss-fuzz-theorems/finding/1", "statements": statements, "state": "open",
        "summary": "A stand-in finding for these tests; it describes no bug in zlib.", "calls": 1,
        "input": {"plain": input_run}, "control": {"plain": control_run}})
    t.write(SPLIT_FINDING + "/input.bin", input_bytes, mode="wb")
    t.write(SPLIT_FINDING + "/control.bin", control_bytes, mode="wb")


class SplitFindings(unittest.TestCase):
    """A finding's input shows a split statement false only when it is of the statement's half, and its control is of
    that half too (rules._finding, which reads both files' first bytes)."""

    def found(self, statements, input_bytes, input_run, control_bytes, control_run):
        with tree() as t:
            edit(t, DSL, with_split)
            add_split_finding(t, statements, input_bytes, input_run, control_bytes, control_run)
            return [str(e) for e in errors(t) if SPLIT_FINDING in str(e)]

    def test_a_counting_mode_death_with_a_counting_mode_control_is_a_finding_of_the_twin(self):
        self.assertEqual(self.found(["plain_halts_counting"], COUNTING, run(139, "SIGSEGV"), COUNTING + b"c",
                                    run(7)), [])

    def test_an_ordinary_input_does_not_show_the_twin_false(self):
        found = self.found(["plain_halts_counting"], ORDINARY, run(139, "SIGSEGV"), COUNTING + b"c", run(7))
        self.assertTrue(any("the input does not show plain_halts_counting false: the input does not ask for counting "
                            "mode" in e for e in found), found)

    def test_a_count_does_not_show_the_first_false(self):
        found = self.found(["plain_halts"], COUNTING, run(17), ORDINARY + b"c", run(0))
        self.assertTrue(any("the input does not show plain_halts false: the input asks for counting mode" in e
                            for e in found), found)
        self.assertEqual(self.found(["plain_halts"], ORDINARY, run(17), ORDINARY + b"c", run(0)), [])

    def test_a_control_of_the_other_half_is_refused(self):
        found = self.found(["plain_halts"], ORDINARY, run(17), COUNTING, run(139, "SIGSEGV"))
        self.assertTrue(any("the control is not of plain_halts's half: the control asks for counting mode" in e
                            for e in found), found)
        found = self.found(["plain_halts_counting"], COUNTING, run(139, "SIGSEGV"), ORDINARY, run(0))
        self.assertTrue(any("the control is not of plain_halts_counting's half: the control does not ask for counting "
                            "mode" in e for e in found), found)


class SplitHold(unittest.TestCase):
    """A finding of an enrolled project holds back the statements its input shows false.  An input of the counting
    half can show the counting twin false and not its first, which leaves counting mode out and goes with it
    (rules._scripted): so the hold keeps the twin's first statement, and that statement's other twins, with it, and
    the cut keeps the pair together."""

    def test_a_held_counting_twin_holds_its_first_and_the_cut_keeps_the_pair_together(self):
        with tree() as t:
            edit(t, DSL, with_split)
            add_split_finding(t, ["plain_halts_counting"], COUNTING, run(139, "SIGSEGV"), COUNTING + b"c", run(7))
            shutil.rmtree(t.path(STAND_IN))
            t.write("findings/zlib/checksum_fuzzer/series", "")
            rel = "projects/zlib/project.yaml"
            t.put_yaml(rel, dict(t.yaml(rel), enrolled=True))
            align_unpatched_pins(t)
            loaded = facts.load(t.root)
            held = facts.hold(loaded)
            self.assertEqual(held.held, set())
            got = held.statements.get("zlib", set())
            for s in ("plain_halts_counting", "plain_halts", "plain_halts_any_exit"):
                self.assertIn("api-driver/" + s, got, sorted(got))
            # the other builds' halves stay: the finding has no run of them
            self.assertNotIn("api-driver/ubsan_halts", got)
            facts.cut(loaded, set(), held)
            rules.check(loaded)
            self.assertEqual([str(e) for e in loaded.errors if "counting" in str(e)], [])


class SplitInstances(unittest.TestCase):
    """The instance of a split statement holds its one more premise: the input does not ask for counting mode, or,
    for the counting twin, does."""

    def test_the_instance_type_carries_the_counting_premise(self):
        i = shapes.INSTANCE_INPUT
        self.assertTrue(shapes.instance_type(halts("plain", [0, 2, 3])).endswith(
            r" /\ ~ ScriptedShapes.counting_requested %s" % i))
        twin = shapes.instance_type(halts("plain", "count", "counting"))
        self.assertTrue(twin.endswith(r" /\ ScriptedShapes.counting_requested %s" % i), twin)
        self.assertNotIn("~ ScriptedShapes", twin)
        self.assertNotIn("counting_requested", shapes.instance_type(halts("plain", [0, 2])))

    def test_the_wrapper_requires_scripted_shapes_for_a_split_statement_only(self):
        with tree() as t:
            edit(t, DSL, with_split)
            h = facts.load(t.root).projects["zlib"].harnesses["api-driver"]
            for name, wanted in (("plain_halts", True), ("plain_halts_counting", True),
                                 ("plain_halts_any_exit", False)):
                st = h.statements[name]
                inst = types.SimpleNamespace(harness=h, name=st.name, data=dict(st.data, instance={
                    "path": "reaches-harness"}))
                text = check.instance_wrapper(inst, ORDINARY, "Lemmas.L", "OssFuzzTheorems.Core")
                line = "From %s Require ScriptedShapes.\n" % h.data["rocq"]
                self.assertEqual(line in text, wanted, name)
                self.assertEqual("counting_requested" in text, wanted, name)


class Rendering(unittest.TestCase):
    def test_scripted_shapes_v_is_a_generated_file(self):
        self.assertTrue(paths.is_gen(DSL_UNIT + "/ScriptedShapes.v"))

    def test_scripted_shapes_v_is_reserved_as_a_harness_name(self):
        self.assertEqual(paths.classify("projects/zlib/ScriptedShapes.v/README.md"), [])

    def test_generate_check_reports_scripted_shapes_v_after_the_split_is_removed(self):
        rel = DSL_UNIT + "/ScriptedShapes.v"
        with tree() as t:
            original = t.read(DSL)
            edit(t, DSL, with_split)
            self.assertEqual(t.generate(), 0, t.last_output)
            scripted_shapes = t.read(rel)

            t.write(DSL, original)
            os.unlink(t.path(rel))
            self.assertEqual(t.generate(), 0, t.last_output)
            t.write(rel, scripted_shapes)
            self.assertEqual(t.generate(check=True), 1, t.last_output)
            self.assertIn(rel + ": generated file that the facts no longer produce; remove it",
                          t.last_output.splitlines())

    def test_statements_v_imports_the_split_shapes_and_states_each_half(self):
        with tree() as t:
            edit(t, DSL, with_split)
            self.assertEqual(t.generate(), 0, t.last_output)
            raw = t.read(DSL_UNIT + "/Statements.v")
            sv = " ".join(raw.split())
            self.assertIn("From OssFuzzTheorems.Core Require Import Shapes.\n"
                          "From OssFuzzTheorems.zlib.api_driver Require Images.\n"
                          "From OssFuzzTheorems.zlib.api_driver Require Import ScriptedShapes.\n", raw)
            for b in BUILDS:
                i = shapes.BUILD_IDENT[b]
                self.assertIn("Definition %s_halts : Prop := halts_within_budget_not_counting "
                              "Budgets.Standard.lim_source Exits.ok_refused_or_check_failed Images.%s." % (i, i), sv)
                self.assertIn("Definition %s_halts_counting : Prop := halts_within_budget_counting "
                              "Budgets.Standard.lim_source Exits.count_status Images.%s." % (i, i), sv)
                self.assertIn("Definition %s_halts_any_exit : Prop := halts_within_budget "
                              "Budgets.Standard.lim_source Exits.any Images.%s." % (i, i), sv)
            self.assertIn("which does not ask the driver for counting mode", sv)
            self.assertIn("exits with status 0, 2 or 3.", sv)
            before_counting = sv[:sv.index("Definition plain_halts_counting :")]
            counting_doc = before_counting[before_counting.rindex("(**"):]
            self.assertIn("which asks the driver for counting mode", counting_doc)
            self.assertIn("exits with a status from 0 to 251.", counting_doc)
            self.assertIn("Not claimed: that the status is the number of allocations the run made", counting_doc)
            order = re.findall(r"Definition (\w+)", sv)
            self.assertLess(order.index("asan_ubsan_halts"), order.index("plain_halts_counting"))
            readme = t.read(DSL_UNIT + "/README.md")
            self.assertIn("| `plain_halts_counting` |", readme)

    def test_scripted_shapes_v_is_the_templates(self):
        with tree() as t:
            edit(t, DSL, with_split)
            self.assertEqual(t.generate(), 0, t.last_output)
            got = t.read(DSL_UNIT + "/ScriptedShapes.v")
            want = render.fill("ScriptedShapes.v.tmpl", "file", project="zlib", harness="api-driver",
                               namespace="OssFuzzTheorems", rocq="OssFuzzTheorems.zlib.api_driver") + "\n"
            self.assertEqual(got, want)
            for d in ("counting_requested", "halts_within_budget_not_counting", "halts_within_budget_counting",
                      "ok_refused_or_check_failed", "count_status"):
                self.assertIn("Definition %s " % d, got)
            self.assertNotIn("Definition any ", got)
            self.assertNotIn("Definition ok_or_refused ", got)
            self.assertEqual(t.generate(check=True), 0, t.last_output)

    def test_no_other_fuzz_target_gets_the_file_or_the_import(self):
        with tree() as t:
            edit(t, DSL, with_split)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertNotIn("ScriptedShapes", t.read(OTHER_UNIT + "/Statements.v"))
            self.assertFalse(any(p.endswith("/ScriptedShapes.v") and not p.startswith(DSL_UNIT + "/")
                                 for p in t.files()))

    def test_without_the_split_nothing_is_rendered_differently(self):
        with tree() as t:
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertFalse(any(p.endswith("ScriptedShapes.v") for p in t.files()))
            for p in t.files():
                if p.endswith("/Statements.v"):
                    self.assertNotIn("ScriptedShapes", t.read(p), p)


class ReadmeScopes(unittest.TestCase):
    cases = (("plain_halts", " not asking for counting mode", "status 0, 2 or 3"),
             ("plain_halts_counting", " asking for counting mode", "a status from 0 to 251"),
             ("plain_halts_any_exit", "", "any status"))

    def test_harness_statement_rows_name_the_inputs_covered(self):
        with tree() as t:
            edit(t, DSL, with_split)
            self.assertEqual(t.generate(), 0, t.last_output)
            page = t.read(DSL_UNIT + "/README.md")
            for name, inputs, exits in self.cases:
                with self.subTest(statement=name):
                    row = next(line for line in page.splitlines() if line.startswith("| `%s` |" % name))
                    self.assertIn("on every input%s on which the plain build" % inputs, row)
                    self.assertIn("it exits with %s" % exits, row)
            row = next(line for line in t.read(OTHER_UNIT + "/README.md").splitlines()
                       if line.startswith("| `plain_halts` |"))
            self.assertIn("on every input on which the plain build", row)
            self.assertIn("it exits with status 0 or 2", row)

    def test_project_family_names_the_inputs_of_each_exit_set(self):
        with tree() as t:
            edit(t, DSL, with_split)
            self.assertEqual(t.generate(), 0, t.last_output)
            line = next(line for line in t.read("projects/zlib/README.md").splitlines()
                        if line.startswith("- **`<build>_halts`"))
            self.assertIn("status 0, 2 or 3 on inputs not asking for counting mode for api-driver", line)
            self.assertIn("a status from 0 to 251 on inputs asking for counting mode for api-driver", line)
            self.assertIn("status 0 or 2 for checksum_fuzzer", line)
            self.assertIn("any status for api-driver", line)

    def test_selected_readme_example_names_its_inputs_with_and_without_a_bound_check(self):
        with tree() as t:
            edit(t, DSL, with_split)
            file = "source/check.cc"
            t.write(DSL_UNIT + "/" + file,
                    "#include <cassert>\nvoid check(unsigned a, unsigned b) { assert(a == b); }\n")
            edit(t, DSL, lambda y: y.update(source={"files": [file], "modified": False, "licence": "MIT"}))
            check = dict(t.yaml(OTHER)["checks"][0], where=file + ":2", what="Both checksums agree.")
            for checks in ([], [check]):
                edit(t, DSL, lambda y: y.update(checks=checks, failure_handlers="none"))
                for name, inputs, exits in self.cases:
                    with self.subTest(statement=name, bound=bool(checks)):
                        with mock.patch.object(generate, "EXAMPLE", SID + name):
                            self.assertEqual(t.generate(), 0, t.last_output)
                        example = next(line for line in t.read("README.md").splitlines()
                                       if line.startswith("[`%s`]" % (SID + name)))
                        self.assertIn("on every input%s on which the plain build" % inputs, example)
                        self.assertIn("every execution exits with " + exits, example)
                        self.assertEqual("The harness `api-driver` asserts that both checksums agree" in example,
                                         bool(checks))

    def test_counting_exit_range_allows_language_failures_at_status_79(self):
        for language in ("rust", "python"):
            with self.subTest(language=language), tree() as t:
                edit(t, "projects/zlib/project.yaml", lambda y: y.update(language=language))
                edit(t, DSL, with_split)
                with mock.patch.object(generate, "EXAMPLE", SID + "plain_halts_counting"):
                    self.assertEqual(t.generate(), 0, t.last_output)
                example = next(line for line in t.read("README.md").splitlines()
                               if line.startswith("[`%splain_halts_counting`]" % SID))
                with self.subTest(page="README.md"):
                    self.assertIn("status 79, which it allows", example)
                family = next(line for line in t.read("projects/zlib/README.md").splitlines()
                              if line.startswith("- **`<build>_halts`"))
                with self.subTest(page="project README"):
                    self.assertIn("counting-mode range", family)
                    self.assertIn("status 79", family)
                    self.assertNotIn("without crashing, failing an assertion", family)
                statements = " ".join(t.read(DSL_UNIT + "/Statements.v").split())
                plain_doc = statements.split("Definition plain_halts_counting :", 1)[0].rsplit("(**", 1)[-1]
                with self.subTest(statement="plain_halts_counting"):
                    self.assertIn("status 79, which this statement allows", plain_doc)
                if language == "rust":
                    for name in ("ubsan_halts_counting", "asan_ubsan_halts_counting"):
                        doc = statements.split("Definition %s :" % name, 1)[0].rsplit("(**", 1)[-1]
                        with self.subTest(statement=name):
                            self.assertIn("A failed rustc UB check exits with status 79, which this statement allows", doc)


class Fingerprints(unittest.TestCase):
    split = {SID + shapes.BUILD_IDENT[b] + suffix for b in BUILDS for suffix in ("_halts", "_halts_counting")}

    def test_a_shape_rendering_error_leaves_only_the_split_statements_without_fingerprints(self):
        with tree() as t:
            edit(t, DSL, with_split)
            baseline = facts.load(t.root)
            fingerprints = {s.id: s.fingerprint for s in baseline.statements()}
            self.assertTrue(all(fingerprints[sid] for sid in self.split))
            with mock.patch.object(facts.claims, "scripted_shapes_v", side_effect=ValueError("invalid harness name")):
                result = facts.load(t.root)
        expected_errors = [sid + ": cannot be stated: invalid harness name" for sid in self.split]
        self.assertCountEqual(result.errors, baseline.errors + expected_errors)
        fingerprints.update(dict.fromkeys(self.split))
        self.assertEqual({s.id: s.fingerprint for s in result.statements()}, fingerprints)

    def test_the_split_moves_no_other_fingerprint(self):
        with tree() as t:
            before = {s.id: s.fingerprint for s in facts.load(t.root).statements()}
            edit(t, DSL, with_split)
            after = {s.id: s.fingerprint for s in facts.load(t.root).statements()}
        for sid, fp in before.items():
            self.assertEqual(after[sid], fp, sid)
        new = set(after) - set(before)
        self.assertEqual(len(new), 12, new)
        self.assertEqual(len({after[s] for s in new}), 12)

    def test_only_the_split_fingerprints_move_when_the_counting_bit_changes(self):
        with tree() as t:
            edit(t, DSL, with_split)
            before = {s.id: s.fingerprint for s in facts.load(t.root).statements()}
            self.assertTrue(all(before[sid] for sid in self.split))
            rename_namespace(t)
            self.assertEqual({s.id: s.fingerprint for s in facts.load(t.root).statements()}, before)
            blocks = render.blocks("ScriptedShapes.v.tmpl")
            changed = blocks["file"].template.replace("Z.testbit (bv_unsigned b1) 7", "Z.testbit (bv_unsigned b1) 6")
            with mock.patch.dict(blocks, file=string.Template(changed)):
                after = {s.id: s.fingerprint for s in facts.load(t.root).statements()}
            self.assertEqual({sid for sid in before if after[sid] != before[sid]}, self.split)

    def test_rerendered_names_only_the_split_when_its_shape_code_changes_or_is_missing(self):
        with tree() as t:
            edit(t, DSL, with_split)
            self.assertEqual(t.generate(), 0, t.last_output)
            loaded = facts.load(t.root)
            rel = DSL_UNIT + "/ScriptedShapes.v"
            code = t.read(rel)
            t.write(rel, "(* old release *)\n" + code)
            self.assertEqual(revisions.rerendered(loaded), set())
            t.write(rel, code.replace("Z.testbit (bv_unsigned b1) 7", "Z.testbit (bv_unsigned b1) 6"))
            self.assertEqual(revisions.rerendered(loaded), self.split)
            os.unlink(t.path(rel))
            self.assertEqual(revisions.rerendered(loaded), self.split)


if __name__ == "__main__":
    unittest.main()
