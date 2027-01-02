(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/TopLevel.v (lines 520-557: run_of_tree, here
   must_exit_of_tree_mf, as in ck/PlainModel's must_exit_of_tree, with a halting conclusion at the may-fail setting and
   its proof changed to match) at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the other lemmas are new; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); the Requires of MFNodes
   and MFSafe removed, as other Requires of this file already load them (the Imports of MFNodes and MFSafe kept). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(** * ck/PlainMF: halting whatever the environment refuses, from the tree walk

    [plain_halts_may_fail_of_walk]: the plain walk in tree form
    ([PlainModel.plain_walk_stmt], the hypothesis W1) gives
    [Statements.plain_halts_may_fail].  No walk at the may-fail setting
    (W2) is needed: [Lib/ITree.impl] takes every answer of every node, so
    one walk serves every setting; only the model side reads the setting.
    - Safety over every may-fail answer: [MFModel.prog_model_ok_mf].
    - Node soundness at [may_fail_cfg]: [MFNodes.nodes_sound_mf].
    - Halting: [must_exit_of_tree_mf], [PlainModel.must_exit_of_tree] at
      [may_fail_cfg] through [Lib/ITreeFO.impl_run_must_exit2_cfg]; every
      exit code is a byte, so in [Exits.any] ([nexit_any]).

    No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.zlib.checksum_fuzzer Require Images Statements.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes ITreeFO RegsEquivFO.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes ITreeFO RegsEquivFO.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require ModelMayFailSafetyAndMallocngTraces.
Import MayFailSetting.MFNodes MayFailSetting.MFSafe
  ModelMayFailSafetyAndMallocngTraces.MFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PlainModel.
Import ListNotations.
Open Scope Z_scope.

(** Every code [nexit] gives is a byte. *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma nexit_any : forall n mo code mo', nexit n mo code mo' -> In code Exits.any.
Proof.
  intros n mo code mo' H. destruct n; cbn [nexit] in H; try contradiction.
  destruct H as [-> _]. apply any_exit_covers.
Qed.

(** [PlainModel.must_exit_of_tree] at [may_fail_cfg]: a tree that the run
    implements, safe over every may-fail answer and with its exits in [S],
    makes the run exit in [S] whatever the environment refuses. *)
Lemma must_exit_of_tree_mf : forall {R : Type} segs pc ph lim (t : itree node R) (Q : R -> machine_state -> Prop) en inp S,
  valid_entry (mkImage segs pc ph) en inp ->
  in_va_size inp = Sv48 ->
  in_channel_reader inp = true ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep_mf t (mo0 segs lim en inp) ->
  tsafe nstep_mf nsafe t (mo0 segs lim en inp) ->
  (forall n mo1 code mo2, nexit n mo1 code mo2 -> In code S) ->
  must_exit_in_scfg may_fail_cfg S (mkImage segs pc ph) lim en inp.
Proof.
  intros R segs pc ph lim t Q en inp S Hve Hsv48 Hrdr Himpl Hleaves Hsafe HS.
  pose proof (mo0_minv segs pc ph lim en inp Hve Hsv48 Hrdr) as Hminv.
  pose proof (impl_lift segs (vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en)) t Q (ms0 segs pc ph en inp)
                (vdso_nonexec _ _ _) Himpl) as Himpl'.
  rewrite set_rom_ms0 in Himpl'.
  pose proof (nodes_sound_mf (segs ++ vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en))) as NS.
  pose proof (impl_run_must_exit2_cfg may_fail_cfg node _ _ nstep_mf nexit minv nsafe NS S t _ _ _
                Himpl' Hleaves (mo0_not_halted _ _ _ _) Hminv Hsafe HS) as H.
  pose proof (must_exit_in_at_cfg_init_ms _ may_fail_cfg S pc ph _ _ _ inp _ H) as H'.
  clear H Himpl' NS. destruct en as [sp brk mb rnd]. cbn [must_exit_in_scfg].
  unfold mo0 in H'. cbn [en_sp en_mmap_base en_draw en_brk] in H'.
  rewrite <- (run_segments_reserved segs inp sp mb) in H'. exact H'.
Qed.

(** ** The plain build *)

Theorem plain_halts_may_fail_of_walk : PlainModel.plain_walk_stmt -> Statements.plain_halts_may_fail.
Proof.
  intros W en inp Hv Hi. rewrite PlainModel.plain_is in *.
  pose proof (valid_input_either_of_valid_input _ Hi) as Hie.
  destruct (prog_model_ok_plain_mf source_alloc_limit PREAD_STAGE en inp Hv Hie) as [Hleaves Hsafe].
  exact (must_exit_of_tree_mf psegs p_init_pc p_phdrs source_alloc_limit _ _ en inp Exits.any Hv
           (valid_input_either_va_size _ Hie) (valid_input_either_reader _ Hie) (W en inp Hv Hie)
           Hleaves Hsafe nexit_any).
Qed.
