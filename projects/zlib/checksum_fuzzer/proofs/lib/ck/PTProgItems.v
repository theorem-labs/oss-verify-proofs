(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/RSimProg.v (lines 19-23, 412-413,
   490-491: io_node, HISTOK_amb0, pow2_le_1024') and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/EquivProg.v (lines 134-137: zlength_app',
   zlength_u8s'), both at theorem-labs/oss-verify-proofs@07c9dc0b0c67, word for word; REQMAX is an abbreviation of
   ck/PALaws.REQMAX, which states RSimProg's line 28 again; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); Spec/TargetSafe left out of the Require lines (Spec/TargetSafe.v
   is deleted). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded. *)
(** * ck/PTProgItems: small items for the model's safety (the PTsafe modules): the input and output nodes [io_node],
    the largest request [REQMAX], a size history's bounds, and lengths of byte lists.

    No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad MSafe MPaths
  STree Stdio ProgramModel Driver StepB MI_Inv LB_Inv LB_Sum SizeHist.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad MSafe MPaths STree
  Stdio ProgramModel.Harness ProgramModel.Adapter Driver StepB MI_Inv LB_Inv LB_Sum SizeHist.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require AllocatorLemma_PASemAndPALaws.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition io_node (n : node) : Prop :=
  match n with
  | NWrite _ _ | NWritev _ _ | NOpen _ | NRead _ _ _ | NClose _ | NIoctl _ _ | NSetTid | NExit _ => True
  | _ => False
  end.

Abbreviation REQMAX := AllocatorLemma_PASemAndPALaws.PALaws.REQMAX.

Lemma HISTOK_amb0 n (Z : list Z) : (length Z <= 3)%nat -> HISTOK (n :: Z).
Proof. intros HL. apply (HISTOK_amb n [] Z); [apply Forall_nil| unfold BCs, zsum; cbn; unfold HB; lia| unfold N4s, N24s, zcount, zlen; cbn; lia| exact HL]. Qed.

Lemma pow2_le_1024' : forall k, (k <= 10)%nat -> 1 <= 2 ^ Z.of_nat k <= 1024.
Proof. intros k Hk. split; [pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k) ltac:(lia) ltac:(lia)); lia|]. change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia. Qed.

Lemma zlength_app' {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.
Lemma zlength_u8s' : forall bs, zlength (u8s_of_bytes bs) = zlength bs.
Proof. intros. unfold u8s_of_bytes, zlength. rewrite length_map. reflexivity. Qed.
