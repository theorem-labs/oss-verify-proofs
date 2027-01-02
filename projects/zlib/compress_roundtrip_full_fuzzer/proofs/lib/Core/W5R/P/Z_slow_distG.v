(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         geometry unit g-Z_slow_distG: prove each frozen W5R/P/ZGS_slow.v statement below (mmap-port template r2; the old
   script of W5R/P/Z_slow_dist.v is in in/guide/). Keep every Lemma name and type exactly as here. *)
(* The premises are the FROZEN statements of lower lemmas that other units prove (slow_tdist1G, slow_tdist2G, slow_insG, slow_dexitG): where the
   old script calls <dep>, introduce the premise (e.g. intros H_<dep>) and call it as the template
   says a consumer calls <dep>G. Do not prove the premises here. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_slow_dist.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 666b6089e02dfeb22ada57f0c16fca02 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefFlushBlk13
  ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow2
  ubsan_halts.Z.RefDeflSlow3 ubsan_halts.Z.RefDeflSlow5 ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeW
  ubsan_halts.Z.LmatchModel ubsan_halts.Z.ZCorollaries.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.ZGS_slow.

(* The geometry bounds of a rep whose sizes are the context's WS HS. *)
Lemma sg_bounds : forall m L X WS HS LB, DREPG m L X -> dszG X WS HS LB ->
  512 <= WS <= 32768 /\ 256 <= HS <= 65536 /\ 128 <= LB <= 32768.
Proof.
  intros m L X WS HS LB [_ DS] [SW [SH SL]].
  pose proof (geoG_ranges _ (stg_geo _ _ _ _ DS)) as (Rw & Rh & Rl).
  repeat split; lia.
Qed.

Lemma slow_distG_of : slow_tdist1_stmtG -> slow_tdist2_stmtG -> slow_ins_stmtG -> slow_dexit_stmtG -> slow_dist_stmtG.
Proof.
  intros H_tdist1 H_tdist2 H_ins H_dexit.
  unfold slow_dist_stmtG.
  intros L WS HS LB flush inp rest0 lo r F fc me CTX Q X y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 m.
  intros SI SV DC (PLLA & SL3 & DD & _ & _) RLA KH0 KA0.
  unfold dist_cond in DC. apply andb_prop in DC. destruct DC as [DC1 _]. apply Z.leb_le in DC1.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  pose proof SI as (DR & SZ & _).
  pose proof (sg_bounds _ _ _ _ _ _ DR SZ) as (HWS & HHS & HLB).
  destruct SZ as (SZw & SZh & SZl).
  rewrite SZw in *. rewrite SZh in *. rewrite SZl in *.
  destruct (sdist_eq X DC1 PLLA ltac:(lia) SL3 ltac:(lia)) as [EF ES]. rewrite EF, ES in KH0, KA0. clear EF ES.
  eapply (H_tdist1 L WS HS LB flush inp rest0 lo r F fc me CTX Q X); [exact SI| exact SV| exact DC1| exact RLA|].
  unfold KT1G. intros until m'. intros SI1 EDD.
  eapply (H_tdist2 L WS HS LB flush inp rest0 lo r F fc me CTX Q (sdist1 X) (sdist_D X) w12); [exact SI1| exact EDD| | | | | | | | | | ].
  1:{ unfold sdist_D in *. pose proof (Z.mod_pos_bound (ds_strstart X - ds_prev_match X + -2) (2^16) ltac:(lia)). lia. }
  1:{ unfold sdist1. dsred. lia. } 1:{ unfold sdist1. dsred. lia. } 1:{ unfold sdist1. dsred. lia. } 1:{ unfold sdist1. dsred. lia. }
  1:{ unfold sdist1. dsred. lia. } 1:{ unfold sdist1. dsred. lia. } 1:{ unfold sdist1. dsred. lia. }
  1:{ intros i Hi. unfold sdist1. dsred. apply Rdfc. exact Hi. }
  remember (dist2_st (sdist2 (sdist1 X) (d_code (sdist_D X)))) as T eqn:ET.
  assert (TSS : ds_strstart T = ds_strstart X) by (rewrite ET; unfold dist2_st, sdist2, sdist1; dsred; reflexivity).
  assert (TPL : ds_prev_length T = ds_prev_length X - 2) by (rewrite ET; unfold dist2_st, sdist2, sdist1; dsred; reflexivity).
  assert (TI : ILIG WS HS T).
  { rewrite ET. unfold ILIG, dist2_st, sdist2, sdist1. dsred.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros j Hj; apply Rwb; lia | split; [intros j Hj; apply Rhb; lia | lia]]. }
  replace (ds_strstart (sdist1 X) + ds_lookahead (sdist1 X) - 3) with (ds_strstart X + ds_lookahead X - 3) by (unfold sdist1; dsred; reflexivity).
  eapply (H_ins L WS HS LB flush inp rest0 lo r F fc me CTX (Z.to_nat (ds_prev_length X - 2)) Q T (ds_strstart X + ds_lookahead X - 3)); [exact TI| rewrite TPL; lia| lia| lia| rewrite TSS; lia| lia| lia|].
  intros until m'0. intros SIF.
  eapply (H_dexit L WS HS LB flush inp rest0 lo r F fc me CTX Q _ (ds_sym_next (sdist1 X)) (ds_sym_end (sdist1 X))); [exact SIF| unfold sdist1; dsred; lia| unfold sdist1; dsred; lia| |].
  - intros NE. apply KH0. apply Z.eqb_neq. unfold sdist1 in NE. dsred in NE. exact NE.
  - intros EQ. apply KA0. apply Z.eqb_eq. unfold sdist1 in EQ. dsred in EQ. exact EQ.
Qed.
