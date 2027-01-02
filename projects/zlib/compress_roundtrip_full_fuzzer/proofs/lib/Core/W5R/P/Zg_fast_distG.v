(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         geometry unit g-Zg_fast_distG: prove each frozen W5R/P/ZGS_fast.v statement below (mmap-port template r2; the old
   script of W5R/P/Zg_fast_dist.v is in in/guide/). Keep every Lemma name and type exactly as here. *)
(* The premises are the FROZEN statements of lower lemmas that other units prove (fast_tdist1G, fast_tdist2G, fast_noinsG, fast_insbrG): where the
   old script calls <dep>, introduce the premise (e.g. intros H_<dep>) and call it as the template
   says a consumer calls <dep>G. Do not prove the premises here. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                      md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_fast_dist.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_lmatch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_iface2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.ZGS_fast.

Lemma fast_distG_of : fast_tdist1_stmtG -> fast_tdist2_stmtG -> fast_noins_stmtG -> fast_insbr_stmtG -> fast_dist_stmtG.
Proof.
  intros H1 H2 H3 H4.
  unfold fast_dist_stmtG.
  intros L WS HS LB flush inp rest0 lo r F fc me CTX Q X SV ML3 DD0 RLA KH0 KA0.
  destruct DD0 as (MLLA & DD & SS2).
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  destruct Rsn as [Rsn1 Rsn2].
  destruct (tally_dist_eq X) as [EF ES].
  rewrite EF, ES in KH0, KA0. clear EF ES. cbv zeta in KH0, KA0.
  apply (H1 L WS HS LB flush inp rest0 lo r F fc me CTX Q X SV ML3 RLA).
  unfold KT1FG. intros until m'. intros SI1 EDD.
  assert (RD : 0 <= tdist_D X < 32768).
  { unfold tdist_D in *. pose proof (Z.mod_pos_bound (ds_strstart X - ds_match_start X + -1) (2^16) ltac:(lia)). lia. }
  assert (W1 : ds_w_size (tdist1 X) = ds_w_size X) by reflexivity.
  assert (HS1 : ds_hash_size (tdist1 X) = ds_hash_size X) by reflexivity.
  assert (LB1 : ds_lit_bufsize (tdist1 X) = ds_lit_bufsize X) by reflexivity.
  assert (ESN : ds_sym_next (tdist1 X) = ds_sym_next X + 3) by reflexivity.
  assert (ESE : ds_sym_end (tdist1 X) = ds_sym_end X) by reflexivity.
  assert (EML : ds_match_length (tdist1 X) = ds_match_length X) by reflexivity.
  assert (ELA : ds_lookahead (tdist1 X) = ds_lookahead X) by reflexivity.
  assert (ELZ : ds_max_lazy_match (tdist1 X) = ds_max_lazy_match X) by reflexivity.
  assert (EDC : forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc (tdist1 X)) i < 65536)
    by (intros i Hi; exact (Rdfc i Hi)).
  pose proof SI1 as SI1c. unfold FINVG in SI1c.
  destruct SI1c as (DR1 & DSZ1 & _).
  destruct DSZ1 as (DW & DH & DL).
  destruct DR1 as [_ ST1].
  destruct ST1 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GEO1].
  pose proof (geoG_ranges _ GEO1) as (Rgw & Rgh & Rgl).
  assert (Hws : ds_w_size X = WS) by lia.
  assert (Hhs : ds_hash_size X = HS) by lia.
  assert (Hlb : ds_lit_bufsize X = LB) by lia.
  assert (TSS : ds_strstart (tdist2 (tdist1 X) (d_code (tdist_D X))) = ds_strstart X) by reflexivity.
  assert (TML : ds_match_length (tdist2 (tdist1 X) (d_code (tdist_D X))) = ds_match_length X) by reflexivity.
  assert (TI : ILIFG WS HS (tdist2 (tdist1 X) (d_code (tdist_D X)))).
  { unfold ILIFG, tdist2, tdist1. cbv zeta. dsred.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros j Hj; apply Rwb; lia|].
    split; [intros j Hj; apply Rhb; lia | lia]. }
  assert (TSW : ds_strstart (tdist2 (tdist1 X) (d_code (tdist_D X))) + ds_match_length (tdist2 (tdist1 X) (d_code (tdist_D X))) + 2 <= 2 * WS)
    by (rewrite TSS, TML; lia).
  assert (TMLb : 3 <= ds_match_length (tdist2 (tdist1 X) (d_code (tdist_D X))) <= 258) by (rewrite TML; lia).
  assert (TMLn : 0 <= ds_match_length (tdist2 (tdist1 X) (d_code (tdist_D X))) <= 258) by (rewrite TML; lia).
  assert (SNb : 0 <= ds_sym_next (tdist1 X) < 2^32) by (rewrite ESN; lia).
  assert (SEb : 0 <= ds_sym_end (tdist1 X) < 2^32) by (rewrite ESE; lia).
  eapply (H2 L WS HS LB flush inp rest0 lo r F fc me CTX Q (tdist1 X) (tdist_D X) w10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' SI1 EDD RD).
  - rewrite EML; lia.
  - rewrite ELA; lia.
  - rewrite EML, ELA; lia.
  - rewrite ELZ; lia.
  - rewrite ESN; lia.
  - rewrite ESE; lia.
  - exact EDC.
  - intros IC. rewrite IC in KH0, KA0.
    apply (H4 L WS HS LB flush inp rest0 lo r F fc me CTX Q (tdist2 (tdist1 X) (d_code (tdist_D X))) (ds_sym_next (tdist1 X)) (ds_sym_end (tdist1 X)) TI TMLb TSW SNb SEb).
    + intros NE. apply KH0. apply Z.eqb_neq. rewrite ESN, ESE in NE. exact NE.
    + intros EQ. apply KA0. apply Z.eqb_eq. rewrite ESN, ESE in EQ. exact EQ.
  - intros IC. rewrite IC in KH0, KA0. rewrite noins_eq in KH0, KA0.
    apply (H3 L WS HS LB flush inp rest0 lo r F fc me CTX Q (tdist2 (tdist1 X) (d_code (tdist_D X))) (ds_sym_next (tdist1 X)) (ds_sym_end (tdist1 X)) TI TMLn TSW SNb SEb).
    + intros NE. apply KH0. apply Z.eqb_neq. rewrite ESN, ESE in NE. exact NE.
    + intros EQ. apply KA0. apply Z.eqb_eq. rewrite ESN, ESE in EQ. exact EQ.
Qed.
