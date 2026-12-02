(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag.    
Import ListNotations.
Open Scope Z_scope.

 
Lemma s27_flag_views : forall (c : vmc) (P : list byte), mv_nbits c = 0 ->
  flag_val c P = fst (obyte (mv_frame_end c) P (mv_pc c)) mod 2
  /\ mv_pc (flag_vmc c P) = snd (obyte (mv_frame_end c) P (mv_pc c))
  /\ mv_frame_end (flag_vmc c P) = mv_frame_end c.
Proof.
  intros c P NB. unfold flag_val, flag_bits, flag_vmc, flag_pc. rewrite NB. cbn [Z.eqb].
  split; [| split; reflexivity].
  change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity.
Qed.

 
Lemma chb_obyte : forall v payload, chb v payload = fst (obyte (mv_frame_end v) payload (mv_pc v)) /\ chpc v = snd (obyte (mv_frame_end v) payload (mv_pc v)).
Proof. intros v payload. unfold chb, chpc, obyte. destruct (mv_pc v <? mv_frame_end v); split; reflexivity. Qed.

 
Lemma kind_of_odd : forall b : Z, (if Z.odd b then 2 else 1) = b mod 2 + 1.
Proof. intros b. rewrite Zmod_odd. destruct (Z.odd b); reflexivity. Qed.
