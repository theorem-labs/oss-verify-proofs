(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import flag_siteS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Local Lemma flag_srl : forall b, 0 <= b < 256 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (sx32 (Z_to_bv 64 b)))) 1) = Z.shiftr b 1
  /\ Z.land (bv_unsigned (sx32 (Z_to_bv 64 b))) 1 = Z.land b 1.
Proof.
  intros b H. rewrite (sx32_small b) by lia. rewrite unsigned_lit by lia. split; [| reflexivity].
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296. rewrite (Z.mod_small b) by lia.
  apply swrap32_id. rewrite Z.shiftr_div_pow2 by lia. change (2^1) with 2.
  assert (0 <= b / 2 <= b) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]). lia.
Qed.

Theorem P_dsl_flag_S : P_dsl_flag_S_stmt.
Proof.
  unfold P_dsl_flag_S_stmt. intros until x31. intros V PB MI PRE FOK.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
  destruct FOK as [FB FNB].
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
  unfold S_DSL_FLAG.
   
  zstep. zstep. rewrite (sx32_small (mv_nbits v)) by lia.
  destruct (Z.eqb_spec (mv_nbits v) 0) as [N0|N0].
  -  
    br_t K1. clear K1.
    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    + br_f K2. clear K2.
       
      zstep. zstep. zstep. zstep.
      destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bb & NB & ZB).
      pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) bb (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
      zstep. cbn beta. rewrite <- ZB. zstep.
      pose proof (zbyte_at_range payload (mv_pc v)) as ZR.
       
       
      zstep. zstep. rewrite (srliw1_small (zbyte_at payload (mv_pc v))) by lia.
      zstep. zstep. zstep. zstep.
      apply evt_done. unfold P_dsl_flag_S_post. do 6 eexists.
      split. { unfold flag_val, flag_bits, obyte. rewrite N0, (proj2 (Z.ltb_lt _ _) LT). cbn [Z.eqb fst]. reflexivity. }
      split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [| eassumption].
      unfold flag_vmc, flag_bits, flag_pc, flag_nbits, obyte. rewrite N0, (proj2 (Z.ltb_lt _ _) LT). cbn [Z.eqb fst snd].
      vat_close. eassumption.
    + br_t K2. clear K2.
       
      zstep.
       
      zstep. zstep. try rewrite (srliw1_small 0) by lia.
      zstep. zstep. zstep. zstep.
      apply evt_done. unfold P_dsl_flag_S_post. do 6 eexists.
      split. { unfold flag_val, flag_bits, obyte. rewrite N0, (proj2 (Z.ltb_ge _ _) GE). cbn [Z.eqb fst]. reflexivity. }
      split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [| eassumption].
      unfold flag_vmc, flag_bits, flag_pc, flag_nbits, obyte. rewrite N0, (proj2 (Z.ltb_ge _ _) GE). cbn [Z.eqb fst snd].
      vat_close. eassumption.
  -  
    br_f K1. clear K1.
    zstep. zstep. zstep.
     
    zstep. zstep.
    destruct (flag_srl (mv_bits v) FB) as [S1 S2]. rewrite S1, S2.
    zstep. zstep. zstep. zstep.
    apply evt_done. unfold P_dsl_flag_S_post. do 6 eexists.
    split. { unfold flag_val, flag_bits. rewrite (proj2 (Z.eqb_neq _ _) N0). reflexivity. }
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [| eassumption].
    unfold flag_vmc, flag_bits, flag_pc, flag_nbits. rewrite (proj2 (Z.eqb_neq _ _) N0). vat_close. eassumption.
Qed.
