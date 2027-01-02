(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 3 section lemmas. Addresses of this
   build written as names of its symbol module, Symbols.Asan. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ACanary.v, SHA-256
   19dd6ddbe123ba4d1b20aa5422d2bc4314ea2c2b9bfd21e7198232e0c9d0fd9a; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ACanary.v, SHA-256
   afaf0e547db900d35d1124c86027ac07d9f779f637c0b281382075a405b10c0b; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More Cells MachineStepsAndNumberGoals Arr InitMem.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MachineStepsAndNumberGoals.Step Arr InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1. Context {rc : runConstT}.
Lemma rw_bytes_b_any : forall bs A (m : word -> option byte),
  rw_bytes_b asegs A bs = true -> (0 <= A)%Z -> (A + Z.of_nat (length bs) <= 2^64)%Z ->
  forall i, (i < length bs)%nat ->
    (exists b, mrd asegs m (wa (A + Z.of_nat i)) = Some b) /\ wview asegs m (wa (A + Z.of_nat i)) <> None.
Proof using . ltac2:(PinC.pin_clear []).
  induction bs as [|b0 bs IH]; intros A m Hb HA Hl i Hi; [cbn in Hi; lia|].
  cbn [rw_bytes_b] in Hb.
  destruct (seg_rom asegs (wa A)) as [b'|] eqn:Er; [|discriminate].
  destruct (wview asegs (fun _ => None) (wa A)) as [bw|] eqn:Ew; [|discriminate].
  apply andb_prop in Hb. destruct Hb as [_ Hb]. cbn [length] in Hl, Hi.
  destruct i as [|i].
  - rewrite Z.add_0_r. unfold mrd, wview in *. destruct (m (wa A)) as [b1|].
    + split; [exists b1; reflexivity| discriminate].
    + split; [exists b'; exact Er| rewrite Ew; discriminate].
  - replace (A + Z.of_nat (S i))%Z with ((A + 1) + Z.of_nat i)%Z by lia. apply (IH (A + 1)%Z m Hb); lia.
Qed.

Lemma rw_junk_image : forall (m : word -> option byte) A bs,
  rw_bytes_b asegs A bs = true -> (0 <= A)%Z -> (A + Z.of_nat (length bs) <= 2^64)%Z ->
  exists bs', rw_cells asegs m A [CB (length bs) bs'].
Proof using . ltac2:(PinC.pin_clear []).
  intros m A bs Hb HA Hl.
  set (f := fun i : nat => match mrd asegs m (wa (A + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end).
  exists (map f (seq 0 (length bs))).
  split; [split|].
  - cbn. rewrite length_map, length_seq. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. rewrite length_map, length_seq. split; [lia|].
    intros i Hi. rewrite nth_error_map, nth_error_seq. replace (PeanoNat.Nat.ltb i (length bs)) with true by (symmetry; apply PeanoNat.Nat.ltb_lt; exact Hi). cbn [option_map Nat.add].
    destruct (rw_bytes_b_any bs A m Hb HA Hl i Hi) as [[b Hmb] _]. unfold f. rewrite Hmb. reflexivity.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. replace i with (Z.of_nat (Z.to_nat i)) by lia. apply (proj2 (rw_bytes_b_any bs A m Hb HA Hl (Z.to_nat i) ltac:(lia))).
Qed.

Lemma premap_canary_any : forall m : word -> option byte, exists cb, rw_cells asegs m Symbols.Asan.s___stack_chk_guard
  [CB 8 cb].
Proof using . ltac2:(PinC.pin_clear []).
  intros m. destruct (rw_junk_image m Symbols.Asan.s___stack_chk_guard (le8 (Z_to_bv 64 0)) ltac:(vm_compute;
    reflexivity) ltac:(lia) ltac:(rewrite length_le8; lia)) as [bs H].
  rewrite length_le8 in H. exists bs. exact H.
Qed.

End CANSEC1.
