(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
Import ListNotations.
Open Scope Z_scope.

 
Definition gz_locale_pin0A (psegsS : list Segment) (LOCPS : Z) (m : word -> option byte) (tp : word) : Prop :=
  GzCallAU.gz_locale_pinA psegsS LOCPS m tp
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsS m (LOCPS + 40) [C8 (Z_to_bv 64 0)].

 
Lemma gz_locale_pin0A_pin : forall psegsS LOCPS m tp,
  gz_locale_pin0A psegsS LOCPS m tp -> GzCallAU.gz_locale_pinA psegsS LOCPS m tp.
Proof. intros psegsS LOCPS m tp [H _]. exact H. Qed.

 
Lemma gz_locale_pin0A_pre : forall psegsS LOCPS m tp,
  gz_locale_pin0A psegsS LOCPS m tp ->
  48 <= bv_unsigned tp
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsS m (bv_unsigned tp - 48) [C8 (Z_to_bv 64 LOCPS)]
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsS m
       (bv_unsigned (Z_to_bv 64 LOCPS) + 40) [C8 (Z_to_bv 64 0)].
Proof.
  intros psegsS LOCPS m tp [H C0]. unfold GzCallAU.gz_locale_pinA in H.
  destruct H as (T & LR & C1 & _ & _).
  pose proof (Mem.wa_unsigned LOCPS LR) as E. unfold Mem.wa in E.
  split; [exact T|]. split; [exact C1|]. rewrite E. exact C0.
Qed.

 
Lemma gz_locale_pin0A_of_unwritten : forall psegsS LOCPS m tp,
  GzCallAU.gz_locale_pinA psegsS LOCPS m tp ->
  (forall i, 0 <= i < 8 -> m (Mem.wa (LOCPS + 40 + i)) = None) ->
  (forall i, 0 <= i < 8 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsS (Mem.wa (LOCPS + 40 + i)) = Some (Z_to_bv 8 0)) ->
  gz_locale_pin0A psegsS LOCPS m tp.
Proof.
  intros psegsS LOCPS m tp H U ROM. split; [exact H|].
  pose proof H as H'. unfold GzCallAU.gz_locale_pinA in H'.
  destruct H' as (_ & _ & _ & (c & C2) & _).
  destruct C2 as [WF (B0 & B1 & _)].
  rewrite (cells_bytes_length _ WF) in B1. cbn [cells_size csize] in B1.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells, cells_at.
  split; [cbn; tauto|].
  assert (Z0 : cells_bytes [C8 (Z_to_bv 64 0)] = repeat (Z_to_bv 8 0) 8) by (vm_compute; reflexivity).
  rewrite Z0. unfold Mem.bytes_at. rewrite repeat_length.
  split; [exact B0|]. split; [lia|].
  intros i Hi. unfold Mem.mrd.
  rewrite (U (Z.of_nat i)) by lia. rewrite (ROM (Z.of_nat i)) by lia.
  destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; [reflexivity..| lia].
Qed.

 
Lemma gz_locale_pin0A_magree : forall psegsS LOCPS tp (P : Z -> Prop) (m m' : word -> option byte),
  DrvAgree.magree psegsS P m m' ->
  (forall a, GzCallAU.gz_locale_fpA LOCPS tp a -> P a) ->
  gz_locale_pin0A psegsS LOCPS m tp -> gz_locale_pin0A psegsS LOCPS m' tp.
Proof.
  intros psegsS LOCPS tp P m m' MG PP H.
  unfold gz_locale_pin0A, GzCallAU.gz_locale_pinA, GzCallAU.gz_locale_fpA in *.
  destruct H as ((T & LR & C1 & (c & C2) & R) & C0).
  split; [split; [exact T|]; split; [exact LR|]; split; [|split; [|exact R]]|].
  - destruct C1 as [WF BA]. split; [exact WF|].
    refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG BA _). intros a Ha. apply PP. left.
    rewrite (cells_bytes_length _ WF) in Ha. cbn in Ha. lia.
  - exists c. destruct C2 as [WF BA]. split; [exact WF|].
    refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG BA _). intros a Ha. apply PP. right.
    rewrite (cells_bytes_length _ WF) in Ha. cbn in Ha. lia.
  - destruct C0 as [WF BA]. split; [exact WF|].
    refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG BA _). intros a Ha. apply PP. right.
    rewrite (cells_bytes_length _ WF) in Ha. cbn in Ha. lia.
Qed.
