(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export DriverAstrSettingsOperandsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA ArmReadKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A38_proof.
From Stdlib Require Import ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD DslMonad VmRepA VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Module Reads := DriverAstrSettingsOperandsAU.
Module Reader := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.
Module Byte := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadKitSA.

Definition choices {X} (k : Z -> Z -> MD PStateA AsanCtrl.aptr zt zobj X) :=
  bindD (DslPrimD.dsl_choice 14) (fun a => bindD (DslPrimD.dsl_choice 9)
    (fun b => k (Z.of_N a - 2) (Z.of_N b - 2))).

Lemma decode {X} k (d:DS) c hp pay cfg :
  vm_rel hp pay cfg d c -> vm_wf d ->
  @choices X k d = k (Reads.arg c (to_bytes (d_prog d)) 14)
    (Reads.arg (Reads.next c) (to_bytes (d_prog d)) 9)
    (sd_pc d (U_u8.u8_pc (Reads.next c))).
Proof.
  intros REL WF.
  pose proof REL as (_ & _ & PC & _ & FE & _).
  pose proof (Reader.u8_simA hp pay cfg d c REL WF) as (BYTE & REL1 & WF1 & _).
  set (first := snd (Byte.u8DA d)) in *.
  change (vm_rel hp pay cfg first (Reads.next c)) in REL1.
  pose proof REL1 as (_ & _ & PC1 & _ & FE1 & _).
  pose proof (Reader.u8_simA hp pay cfg first (Reads.next c) REL1 WF1) as (BYTE1 & _).
  assert (E1 : first = sd_pc d (U_u8.u8_pc c)) by exact (Kit.u8_stateA d c PC FE).
  assert (E2 : snd (Byte.u8DA first) = sd_pc d (U_u8.u8_pc (Reads.next c))).
  { rewrite (Kit.u8_stateA first (Reads.next c) PC1 FE1), E1. destruct d; reflexivity. }
  change (k (Z.of_N (Z.to_N (fst (Byte.u8DA d)) mod 14) - 2)
    (Z.of_N (Z.to_N (fst (Byte.u8DA first)) mod 9) - 2) (snd (Byte.u8DA first)) = k (Reads.arg c (to_bytes (d_prog d)) 14)
    (Reads.arg (Reads.next c) (to_bytes (d_prog d)) 9) (sd_pc d (U_u8.u8_pc (Reads.next c)))).
  change (fst (Byte.u8DA d) = U_u8.u8_val c (to_bytes (d_prog d))) in BYTE.
  change (fst (Byte.u8DA first) = U_u8.u8_val (Reads.next c) (to_bytes (d_prog first))) in BYTE1.
  rewrite BYTE, BYTE1, E2, E1. unfold Reads.arg.
  rewrite !SU_A38_proof.choice_val; try reflexivity.
  all: unfold U_u8.u8_val; destruct (_ <? _); [apply (proj1 (USpTac.zbyte_at_range _ _))|lia].
Qed.
