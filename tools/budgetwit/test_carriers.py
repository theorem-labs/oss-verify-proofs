"""Regression cases for carrier soundness and generation refusal, on trees of the tests' own.  The cases that read a
released unit at the census commit are test_released.py's (released.py), which only the internal repository has."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from . import carriers, control, units

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = ("carriers/YK15FixedRob.v.in",)


def yk15_tree(root, third):
    """A fixed-ACFG YK15 carrier tree under root whose node_ok ends with the conjunct THIRD (or none)."""
    lib = root / "proofs/lib"
    (lib / "Reusable/R").mkdir(parents=True)
    (lib / "dune").write_text("(include_subdirs qualified)\n(rocq.theory\n (name T.p.h.lib))\n")
    for name in ("YZ00", "YK16", "YK0n", "YK0i", "YK0v", "YK02", "YK1i", "RomBase", "RomStable"):
        (lib / f"Reusable/{name}.v").write_text("Definition x : nat := 1.\n")
    (lib / "Reusable/R/Cfg.v").write_text(
        "Section c.\nVariable segs : list Segment.\nDefinition cfg_transparent (c : config) : Prop :=\n"
        "forall e st, sstep segs c e st -> sstep_cfg segs ACFG c e st.\nEnd c.\n")
    (lib / "Reusable/YK15.v").write_text(
        "(* Copyright 2026 Anthropic PBC *)\n(* SPDX-License-Identifier: Apache-2.0 OR MIT *)\n"
        "(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3. *)\n"
        "From T.p.h.lib.Reusable Require YZ00.\nSection d.\nVariable segs : list Segment.\n"
        "Definition node_ok (c : config) (I : Type)\n(evs : I -> list event) (nx : I -> config) : Prop :=\n"
        "(forall i, sstep_cfg segs ACFG c (evs i) (SNext (nx i)))\n"
        "/\\ (forall e st, sstep_cfg segs ACFG c e st -> exists i, e = evs i /\\ st = SNext (nx i))"
        + (f"\n(* the node's system call reads no byte the run's backing adds *)\n/\\ {third}" if third else "") + ".\n"
        "Inductive realizes : config -> TSet -> Prop :=\n| rz_node : forall c, realizes c t_nil.\nEnd d.\n")
    return units.Unit(root, "p/h", root, lib, "T.p.h.lib", {}, ())


class NodeOkShapeTests(unittest.TestCase):
    def test_a_node_ok_with_a_conjunct_no_template_is_written_for_is_refused(self):
        with TemporaryDirectory() as directory:
            unit = yk15_tree(Path(directory), "other_prop segs c")
            profile = carriers.detect(unit.lib_dir)
            with self.assertRaisesRegex(ValueError, "no soundness template for a fixed node_ok over ACFG"):
                profile.render(unit)
            self.assertEqual(profile.node_step.conjuncts, ("steps", "complete", "other_prop segs c"))

    def test_a_node_ok_with_the_sys_rob_conjunct_renders_the_727298f3_template(self):
        with TemporaryDirectory() as directory:
            unit = yk15_tree(Path(directory), "sys_rob segs c")
            try:
                text = carriers.detect(unit.lib_dir).render(unit)
            except ValueError as error:
                self.fail(f"no template rendered: {error}")
            header = ("(* Copyright 2026 Anthropic PBC *)\n(* SPDX-License-Identifier: Apache-2.0 OR MIT *)\n"
                      "(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3. *)\n"
                      "(* Modified by Theorem Labs, 2026-11: made from Reusable/YK15.v: the relation realizes with a "
                      "no-allocation-call check at each node (rzb)")
            self.assertTrue(text.startswith(header), text[:600])
            for line in ("From T.p.h.lib.Reusable Require Import YK16 YK0n YK0i YK0v YK02 YK1i YK15.",
                         "From T.p.h.lib.Reusable.R Require Import Cfg.",
                         "From T.p.h.lib.Reusable Require Import RomBase.", "From T.p.h.lib.Reusable Require RomStable.",
                         "intros [ms model] I evs nx [_ [Hc _]] Hg [Hh Hb].", "Theorem rzb_run_init"):
                self.assertIn(line, text)
            self.assertNotIn("{{", text)
            self.assertNotIn("ffmpeg", text)


class ControlScopeTests(unittest.TestCase):
    def test_a_second_witness_in_the_twin_directory_is_not_the_reference(self):
        reference = {'W.StartB', 'W.UsageB', 'W.BudgetWitness', 'W.Rzb', 'W.AW.YK18_w', 'W.AsanWitness'}
        reached = {'W.BudgetWitness', 'W.StartB', 'W.UsageB'}
        walk, skipped = control.walk_scope(reference, reached, {'W.BudgetWitness', 'W.Rzb'})
        self.assertEqual(walk, {'W.StartB', 'W.UsageB'})
        self.assertEqual(skipped, ['W.AW.YK18_w', 'W.AsanWitness'])

    def test_an_unpaired_file_the_entry_reaches_stays_in_scope(self):
        walk, skipped = control.walk_scope({'W.StartB', 'W.Other'}, {'W.StartB', 'W.Other'}, set())
        self.assertEqual(walk, {'W.StartB', 'W.Other'})
        self.assertEqual(skipped, [])


if __name__ == '__main__':
    unittest.main()
