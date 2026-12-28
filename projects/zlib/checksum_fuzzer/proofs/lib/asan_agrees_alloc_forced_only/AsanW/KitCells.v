(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the names that the walks for any image use and that load no image, moved whole,
   with their sections, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABytes.v
   (rw_cells_app, take_cells, rw_split), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points
   first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear
   unused section variables on 1 section lemma; a duplicate tactic deleted (one copy is kept in
   asan_agrees_alloc_forced_only/Lib/Step.v). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* KitCells.v: the cell lemma and tactics of AsanW/ABytes.v that name no image (rw_cells_app and the
   tactics that split a cell list), so that a walk for any image loads them without the ASan image.
   ABytes.v Require Exports this file; KitCore.v Requires it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Cells
  MachineStepsAndNumberGoals.
Import Mem Cells MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* From ABytes.v. *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Section CANSEC1.
Context {rc : runConstT}.
Lemma rw_cells_app : forall segs m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) <->
  rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof using . ltac2:(PinC.pin_clear []).
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split.
  - intros [[[W1 W2] [B1 B2]] WR].
    pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
    destruct WR as (HA & HN & HW).
    split; [split; [split; assumption|] | split; [split; assumption|]].
    + split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i)%Z with (A + (Z.of_nat (cells_size cs1) + i))%Z by lia. apply HW. lia.
  - intros [[[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)]].
    pose proof (cells_bytes_length cs1 W1) as L1.
    split; [split; [split; assumption|] |].
    + split; [exact B1|]. rewrite L1. exact B2.
    + split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
      * apply HW1. lia.
      * replace (A + i)%Z with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1)))%Z by lia. apply HW2.
        lia.
Qed.
End CANSEC1.
Ltac take_cells k cs :=
  lazymatch k with
  | O => constr:(@nil cell)
  | S ?k' => lazymatch cs with ?c :: ?rest => let p := take_cells k' rest in constr:(c :: p) end
  end.
Ltac rw_split H k H1 H2 :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs =>
    let cs1 := take_cells k cs in let cs2 := drop_cells k cs in
    let sz := eval cbv in (Z.of_nat (cells_size cs1)) in
    change cs with (cs1 ++ cs2) in H; apply rw_cells_app in H; destruct H as [H1 H2];
    change (Z.of_nat (cells_size cs1)) with sz in H2;
    repeat match type of H2 with rw_cells _ _ (?X + ?a + ?b)%Z _ =>
      lazymatch a with Z0 => fail | Zpos _ => idtac | Zneg _ => idtac end;
      lazymatch b with Z0 => fail | Zpos _ => idtac | Zneg _ => idtac end;
      let c := eval vm_compute in (a + b)%Z in
      replace (X + a + b)%Z with (X + c)%Z in H2 by lia end
  end.
