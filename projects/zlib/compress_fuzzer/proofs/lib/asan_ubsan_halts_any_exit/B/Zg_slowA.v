(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zg_slow.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 407 of its 469 lines of code are new or changed and 291 lines of the source are left out. *)
(* Modified by Theorem Labs, 2027-01: files that nothing here uses are no longer loaded; comments are brought up to
   date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_slow_frame Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_defl_iface Z_slow_kit Z_slow_model Z_slow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zg_fast_model.  (* for SF_st_hash in wrapS_sbody, by its full name *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefDeflSafeLF.  (* for PF_fields in wrapS_fbo, by its full name *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefDeflSafeW RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow5 RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs D_kit D_rlkit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_env Z_dimgA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_defl_iface Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_slowA_defs Z_slowA_pro Z_slowA_kit Z_slowA_hash Z_slowA_lm Z_slowA_kit2 Z_slowA_kit3 Z_slowA_stages Z_slowA_tail1 Z_slowA_ledger Z_slowA_fbA Z_slowA_fbB Z_slowA_fbC Z_slowA_epi.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Zg_defl_ifaceA Zg_slowA_ledger Zg_slowA_epi Zg_slowA_fill Zg_slowA_kitD Zg_slowA_fbD Zg_slowA_tail.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

(* wrap's range: the slow loop keeps ds_wrap. The frame SF holds ds_wrap;
   fill_window keeps it (fw_rest), flush_block_only keeps it (PF). *)
Lemma wrapS_SF : forall a b, SF b = SF a -> ds_wrap b = ds_wrap a.
Proof. intros a b E. unfold SF in E. congruence. Qed.

Lemma wrapS_fbo : forall X last, ds_wrap (flush_block_only X last) = ds_wrap X.
Proof.
  intros X last.
  pose proof (OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefDeflSafeLF.PF_fields _ _ (PF_fbo X last)) as (_ & (_ & _ & _ & _ & _ & _ & _ & E) & _).
  exact E.
Qed.

Lemma wrapS_fill : forall s, ds_wrap (fill_window s) = ds_wrap s.
Proof. intros s. pose proof (fw_rest_fill_window s) as R. unfold fw_rest in R. congruence. Qed.

Lemma wrapS_fillst : forall s flush, ds_wrap (fst (st_fill s flush)) = ds_wrap s.
Proof.
  intros s flush. unfold st_fill. destruct (Z.ltb (ds_lookahead s) MIN_LOOKAHEAD); [|reflexivity]. cbv zeta.
  destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; apply wrapS_fill.
Qed.

Lemma wrapS_decide : forall X4, ds_wrap (fst (st_decide X4)) = ds_wrap X4.
Proof.
  intros X4. unfold st_decide. destruct (dist_cond X4).
  - rewrite st_bflush_fst. destruct (snd (st_sdist X4)); [rewrite wrapS_fbo|]; apply wrapS_SF; apply SF_st_sdist'.
  - destruct (negb (ds_match_available X4 =? 0)).
    + rewrite st_slit_eq. cbv zeta. cbn [fst]. rewrite (wrapS_SF _ _ (SF_ltail_st _)).
      destruct (Z.eqb (ds_sym_next X4 + 3) (ds_sym_end X4)); [rewrite wrapS_fbo|]; apply wrapS_SF; apply SF_slit1.
    + rewrite st_avail_eq. cbn [fst]. apply wrapS_SF; apply SF_avail0_st.
Qed.

Lemma wrapS_sbody : forall X flush, ds_wrap (fst (st_sbody X flush)) = ds_wrap X.
Proof.
  intros X flush. unfold st_sbody. rewrite <- (wrapS_fillst X flush).
  destruct (snd (st_fill X flush)); cbn [fst]; [reflexivity|].
  unfold st_srest. rewrite wrapS_decide, (wrapS_SF _ _ (SF_st_lm _ _)), (wrapS_SF _ _ (SF_prev_st _)), (wrapS_SF _ _ (OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P.Zg_fast_model.SF_st_hash _)).
  reflexivity.
Qed.

Section SLOWG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem) (BUD : Z).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_SLOW_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis CR0 : BUD <= rt_credit RT Σ0.

Local Notation KHQ' := (KHQ RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KD2' := (KD2 RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KLQ' := (KLQ RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KDI' := (KDI RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KLT' := (KLT RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KTL' := (KTL RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation SKA' := (SKA RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation SKAret' := (SKAret RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KSA' := (KSA RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KSB' := (KSB RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KSC' := (KSC RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).

Local Notation stage_hash' := (stage_hash RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_dec2' := (stage_dec2 RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_dist' := (stage_dist RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_ltail' := (stage_ltail RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_tail1' := (stage_tail1 RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_litq' := (stage_litq RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me MST LO LOS SPH LAY BEL IO AL ONO).
Local Notation slowA_fillg' := (slowA_fillg RT AF HFW Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO HFL).
Local Notation slowA_fbA' := (slowA_fbA RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO).
Local Notation slowA_fbB' := (slowA_fbB RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO).
Local Notation slowA_fbC' := (slowA_fbC RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO).
Local Notation slowA_fbD' := (slowA_fbD RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO).
Local Notation stage_tailg' := (stage_tailg RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation KSD' := (KSD RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).

Lemma room_OUT : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma KSA_za : forall T Σc k X, (za_same RT Σ0 Σc k -> KSA' T Σc k X) -> KSA' T Σc k X.
Proof. intros T Σc k X H. unfold KSA. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.
Lemma KSB_za : forall T Σc k X, (za_same RT Σ0 Σc k -> KSB' T Σc k X) -> KSB' T Σc k X.
Proof. intros T Σc k X H. unfold KSB. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.
Lemma KSC_za : forall T Σc k X, (za_same RT Σ0 Σc k -> KSC' T Σc k X) -> KSC' T Σc k X.
Proof. intros T Σc k X H. unfold KSC. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.

Lemma cred_flush : forall Σc k sn f, za_same RT Σ0 Σc k -> ledger_okg BUD k sn (S f) -> sn + 3 = 49149 ->
  ZA_TRFB_COST <= rt_credit RT Σc /\ ledger_okg BUD (k + ZA_TRFB_COST) 0 f /\ k + ZA_TRFB_COST <= BUD.
Proof.
  intros Σc k sn f SAME LED E. destruct (ledgerg_flush BUD k sn f LED E) as [C1 C2].
  split; [apply (ledgerg_credit RT Σ0 Σc BUD k SAME CR0); unfold ZA_TRFB_COST in *; lia|]. split; [exact C2|].
  pose proof (ledgerg_k _ _ _ _ C2). unfold ZA_TRFB_COST in *. lia.
Qed.

Section LITPATH.
Variables (T : TSet) (Σc : rts RT) (k : Z) (f : nat) (X4 : deflate_state).
Hypothesis C : SCFGg inp X4.
Hypothesis SYE : ds_sym_end X4 = 49149.
Hypothesis SV : strip_inv X4.
Hypothesis LED : ledger_okg BUD k (ds_sym_next X4) (S f).

Lemma lit_avail : ds_match_available X4 = 0 ->
  (forall Σ' k', ledger_okg BUD k' (ds_sym_next (avail0_st X4)) f -> ds_sym_end (avail0_st X4) = 49149 -> SKA' T Σ' k' SL_HEAD (avail0_st X4)) ->
  SKA' T Σc k SL_HEAD (avail0_st X4).
Proof using AF HFW TRFBLK FLP FDO MST LO LOS SPH LAY BEL IO AL INO ONO HFL CR0 C SYE SV LED.
  intros MA KC. pose proof (si_sn _ SV) as Rsn. pose proof (g_lbs _ _ C) as Clbs. destruct (SNE_avail0 X4) as [E1 E2].
  apply KC; [rewrite E1; eapply ledgerg_noflush; [exact LED| lia]| rewrite E2; exact SYE].
Qed.

End LITPATH.

Lemma lit_tail : forall (T : TSet) (Σc : rts RT) (k : Z) (f : nat) (Y : deflate_state),
  SCFGg inp Y -> ds_sym_end Y = 49149 -> 0 <= ds_strstart Y -> 1 <= ds_lookahead Y -> ds_strstart Y + ds_lookahead Y <= 2 * 32768 ->
  0 <= ds_sym_next Y -> ledger_okg BUD k (ds_sym_next Y) f ->
  (forall Σ' k', (if cs_avail_out (ds_strm (ltail_st Y)) =? 0 then LRet need_more else LCont) = LCont ->
                 ledger_okg BUD k' (ds_sym_next (ltail_st Y)) f -> ds_sym_end (ltail_st Y) = 49149 -> SKA' T Σ' k' SL_HEAD (ltail_st Y)) ->
  (forall Σ' k' bs, (if cs_avail_out (ds_strm (ltail_st Y)) =? 0 then LRet need_more else LCont) = LRet bs -> k' <= BUD ->
                 SKAret' T Σ' k' (bs_code bs) (ltail_st Y)) ->
  KLT' T Σc k Y.
Proof.
  intros T Σc k f Y CY SYE Y1 Y2 Y3 Y4 LED KC KR. destruct (SNE_ltail Y) as [E3 E4].
  apply (stage_ltail' T Σc k Y); [lia| lia| exact (g_aout _ _ CY)| |].
  - intros A0. replace (cs_avail_out (ds_strm (ltail_st Y))) with (cs_avail_out (ds_strm Y)) in KR by reflexivity.
    rewrite A0 in KR. apply (KR Σc k need_more eq_refl). exact (ledgerg_k _ _ _ _ LED).
  - intros A0. replace (cs_avail_out (ds_strm (ltail_st Y))) with (cs_avail_out (ds_strm Y)) in KC by reflexivity.
    replace (cs_avail_out (ds_strm Y) =? 0) with false in KC by (symmetry; apply Z.eqb_neq; exact A0).
    apply (KC Σc k eq_refl); [rewrite E3; exact LED| rewrite E4; exact SYE].
Qed.

Lemma slowA_litpath : forall (T : TSet) (Σc : rts RT) (k : Z) (f : nat) (X4 : deflate_state),
  SCFGg inp X4 -> ds_sym_end X4 = 49149 -> sdec_ok 32768 X4 -> sdec_fe X4 -> dist_cond X4 = false ->
  ROOM (fst (st_decide X4)) -> ledger_okg BUD k (ds_sym_next X4) (S f) ->
  (forall Σ' k', snd (st_decide X4) = LCont -> ledger_okg BUD k' (ds_sym_next (fst (st_decide X4))) f -> ds_sym_end (fst (st_decide X4)) = 49149 ->
                 SKA' T Σ' k' SL_HEAD (fst (st_decide X4))) ->
  (forall Σ' k' bs, snd (st_decide X4) = LRet bs -> k' <= BUD -> SKAret' T Σ' k' (bs_code bs) (fst (st_decide X4))) ->
  KLQ' T Σc k X4.
Proof.
  intros T Σc k f X4 C SYE (SV & RLA & D) [FED FEL] DC RM LED KC KR.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  pose proof C as [Cws Chs Clbs Cwrap Cwrap0 Cwrng Cain Caout Ctie]. rewrite Cws in Rsl.
  rewrite DC in D. unfold st_decide in RM, KC, KR. rewrite DC in RM, KC, KR.
  apply (stage_litq' T Σc k X4 SV Cws Clbs).
  - intros MA. replace (negb (ds_match_available X4 =? 0)) with true in D by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact MA). exact (proj1 D).
  - intros MA. lia.
  -
    intros MA. replace (negb (ds_match_available X4 =? 0)) with false in RM, KC, KR by (symmetry; apply negb_false_iff; apply Z.eqb_eq; exact MA).
    rewrite st_avail_eq in KC. apply (lit_avail T Σc k f X4 C SYE SV LED MA). intros Σ' k' L1 L2. exact (KC Σ' k' eq_refl L1 L2).
  -
    intros MA NB. replace (negb (ds_match_available X4 =? 0)) with true in D, RM, KC, KR by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact MA).
    destruct D as (SS1 & FOK & S2).

    rewrite st_slit_eq in RM, KC, KR. cbv zeta in S2, RM, KC, KR. cbn [fst snd] in RM, KC, KR.
    assert (B : (ds_sym_next X4 + 3 =? ds_sym_end X4) = false) by (apply Z.eqb_neq; exact NB). rewrite B in S2, RM, KC, KR.
    destruct S2 as (Y1 & Y2 & Y3). destruct (SNE_slit1 X4) as [E1 E2].
    apply (lit_tail T Σc k f _ (SCFGg_SF _ _ _ (SF_slit1 X4) C)); [rewrite E2; exact SYE| exact Y1| exact Y2| exact Y3| rewrite E1; lia| | exact KC| exact KR].
    rewrite E1. eapply ledgerg_noflush; [exact LED| lia].
  -
    intros MA BF. replace (negb (ds_match_available X4 =? 0)) with true in D, RM, KC, KR by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact MA).
    destruct D as (SS1 & FOK & S2).
    rewrite st_slit_eq in RM, KC, KR. cbv zeta in S2, RM, KC, KR. cbn [fst snd] in RM, KC, KR.
    assert (B : (ds_sym_next X4 + 3 =? ds_sym_end X4) = true) by (apply Z.eqb_eq; exact BF). pose proof (FEL DC MA B) as FE. rewrite B in S2, FOK, RM, KC, KR.
    specialize (FOK eq_refl). destruct S2 as (Y1 & Y2 & Y3).
    destruct (SNE_slit1 X4) as [E1 E2].
    pose proof (SCFGg_SF _ _ _ (SF_slit1 X4) C) as C1. pose proof (SCFGg_fbo _ _ _ C1 FOK) as CF.
    pose proof (SN_flush_block_only (slit1 X4) 0) as ESN. pose proof (SE_flush_block_only (slit1 X4) 0) as ESE. rewrite E2, SYE in ESE.
    apply KSB_za. intros SAME.
    destruct (cred_flush Σc k (ds_sym_next X4) f SAME LED ltac:(lia)) as (CRED & LED' & KB).
    apply (slowA_fbB' T Σc k (slit1 X4) FOK FE (g_lbs _ _ C1) (g_ws _ _ C1) (g_aout _ _ C1)).
    + apply room_OUT. destruct RM as [RM]. constructor. rewrite (OUT_SF _ _ (SF_ltail_st _)) in RM. exact RM.
    + exact CRED.
    + intros Σ'. apply (lit_tail T Σ' (k + ZA_TRFB_COST) f _ CF ESE Y1 Y2 Y3 ltac:(rewrite ESN; lia)); [rewrite ESN; exact LED'| exact KC| exact KR].
Qed.

Lemma slowA_distpath : forall (T : TSet) (Σc : rts RT) (k : Z) (f : nat) (X4 : deflate_state),
  SCFGg inp X4 -> ds_sym_end X4 = 49149 -> sdec_ok 32768 X4 -> sdec_fe X4 -> dist_cond X4 = true ->
  ROOM (fst (st_decide X4)) -> ledger_okg BUD k (ds_sym_next X4) (S f) ->
  (forall Σ' k', snd (st_decide X4) = LCont -> ledger_okg BUD k' (ds_sym_next (fst (st_decide X4))) f -> ds_sym_end (fst (st_decide X4)) = 49149 ->
                 SKA' T Σ' k' SL_HEAD (fst (st_decide X4))) ->
  (forall Σ' k' bs, snd (st_decide X4) = LRet bs -> k' <= BUD -> SKAret' T Σ' k' (bs_code bs) (fst (st_decide X4))) ->
  KDI' T Σc k X4.
Proof.
  intros T Σc k f X4 C SYE (SV & RLA & D) [FED FEL] DC RM LED KC KR.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  pose proof C as [Cws Chs Clbs Cwrap Cwrap0 Cwrng Cain Caout Ctie]. rewrite Cws in Rsl.
  rewrite DC in D. pose proof D as (PLLA & SL3 & DD & RLA' & FOK).
  pose proof (SCFGg_SF _ _ _ (SF_st_sdist' X4) C) as C'.
  assert (ED : st_decide X4 = st_bflush (fst (st_sdist X4)) (snd (st_sdist X4))) by (unfold st_decide; rewrite DC; reflexivity).
  rewrite ED in RM, KC, KR. clear ED.
  destruct (SNE_st_sdist X4) as (E1 & E2 & E3).
  apply (stage_dist' T Σc k X4 SV DC D ltac:(lia) Cws Chs Clbs).
  - intros B. rewrite B in KC. rewrite P.Z_slow.st_bflush_false in KC. rewrite P.Z_slow.fst_pr, P.Z_slow.snd_pr in KC.
    apply (KC Σc k eq_refl); [rewrite E1; eapply ledgerg_noflush; [exact LED| lia]| rewrite E2; exact SYE].
  - intros B. specialize (FOK B). pose proof (FED DC B) as FE. rewrite B in RM, KC, KR. rewrite P.Z_slow.st_bflush_true in RM, KC, KR. rewrite ?P.Z_slow.fst_pr, ?P.Z_slow.snd_pr in RM, KC, KR.
    pose proof (SCFGg_fbo _ _ _ C' FOK) as CF.
    assert (BF : ds_sym_next X4 + 3 = 49149) by (rewrite E3 in B; apply Z.eqb_eq in B; lia).
    apply KSA_za. intros SAME. destruct (cred_flush Σc k (ds_sym_next X4) f SAME LED BF) as (CRED & LED' & KB).
    apply (slowA_fbA' T Σc k (fst (st_sdist X4)) FOK FE (g_lbs _ _ C') (g_ws _ _ C') (g_aout _ _ C') (room_OUT _ RM) CRED).
    + intros Σ' A0. rewrite A0 in KR. apply (KR Σ' _ need_more eq_refl). exact KB.
    + intros Σ' A0. replace (cs_avail_out (ds_strm (flush_block_only (fst (st_sdist X4)) 0)) =? 0) with false in KC by (symmetry; apply Z.eqb_neq; exact A0).
      apply (KC Σ' _ eq_refl); [rewrite SN_flush_block_only; exact LED'| rewrite SE_flush_block_only, E2; exact SYE].
Qed.

Lemma slowA_dec2 : forall (T : TSet) (Σc : rts RT) (k : Z) (f : nat) (X4 : deflate_state),
  SCFGg inp X4 -> ds_sym_end X4 = 49149 -> sdec_ok 32768 X4 -> sdec_fe X4 -> 3 <= ds_prev_length X4 ->
  ROOM (fst (st_decide X4)) -> ledger_okg BUD k (ds_sym_next X4) (S f) ->
  (forall Σ' k', snd (st_decide X4) = LCont -> ledger_okg BUD k' (ds_sym_next (fst (st_decide X4))) f -> ds_sym_end (fst (st_decide X4)) = 49149 ->
                 SKA' T Σ' k' SL_HEAD (fst (st_decide X4))) ->
  (forall Σ' k' bs, snd (st_decide X4) = LRet bs -> k' <= BUD -> SKAret' T Σ' k' (bs_code bs) (fst (st_decide X4))) ->
  KD2' T Σc k X4.
Proof.
  intros T Σc k f X4 C SYE DOK DFE PL3 RM LED KC KR. pose proof DOK as (SV & _ & _).
  apply (stage_dec2' T Σc k X4 ltac:(pose proof (si_pl _ SV); lia) (si_ml _ SV)).
  - intros DC. exact (slowA_distpath T Σc k f X4 C SYE DOK DFE DC RM LED KC KR).
  - intros DC. exact (slowA_litpath T Σc k f X4 C SYE DOK DFE DC RM LED KC KR).
Qed.

Lemma slowA_decL : forall (T : TSet) (Σc : rts RT) (k : Z) (f : nat) (X4 : deflate_state),
  SCFGg inp X4 -> ds_sym_end X4 = 49149 -> sdec_ok 32768 X4 -> sdec_fe X4 -> ds_prev_length X4 < 3 ->
  ROOM (fst (st_decide X4)) -> ledger_okg BUD k (ds_sym_next X4) (S f) ->
  (forall Σ' k', snd (st_decide X4) = LCont -> ledger_okg BUD k' (ds_sym_next (fst (st_decide X4))) f -> ds_sym_end (fst (st_decide X4)) = 49149 ->
                 SKA' T Σ' k' SL_HEAD (fst (st_decide X4))) ->
  (forall Σ' k' bs, snd (st_decide X4) = LRet bs -> k' <= BUD -> SKAret' T Σ' k' (bs_code bs) (fst (st_decide X4))) ->
  KLQ' T Σc k X4.
Proof.
  intros T Σc k f X4 C SYE DOK DFE PL RM LED KC KR.
  apply (slowA_litpath T Σc k f X4 C SYE DOK DFE); [| exact RM| exact LED| exact KC| exact KR].
  unfold dist_cond. replace (3 <=? ds_prev_length X4) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
Qed.

Lemma SKA_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> SKA' T Σc k pc X) -> SKA' T Σc k pc X.
Proof. intros T Σc k pc X H. unfold SKA. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.

Lemma slowA_trip : forall (T : TSet) (Σc : rts RT) (k : Z) (f : nat) (X : deflate_state),
  SCFGg inp X -> ds_sym_end X = 49149 -> strip_ok 32768 32768 X flush -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 -> strip_fe X flush ->
  ROOM (fst (st_sbody X flush)) -> ledger_okg BUD k (ds_sym_next X) (S f) ->
  (forall Σ' k', snd (st_sbody X flush) = LCont -> ledger_okg BUD k' (ds_sym_next (fst (st_sbody X flush))) f -> ds_sym_end (fst (st_sbody X flush)) = 49149 ->
                 SKA' T Σ' k' SL_HEAD (fst (st_sbody X flush))) ->
  (forall Σ' k', snd (st_sbody X flush) = LBreak -> ledger_okg BUD k' (ds_sym_next (fst (st_sbody X flush))) f -> ds_sym_end (fst (st_sbody X flush)) = 49149 ->
                 KTL' T Σ' k' (fst (st_sbody X flush))) ->
  (forall Σ' k' bs, snd (st_sbody X flush) = LRet bs -> k' <= BUD -> SKAret' T Σ' k' (bs_code bs) (fst (st_sbody X flush))) ->
  SKA' T Σc k SL_HEAD X.
Proof.
  intros T Σc k f X C SYE TOK RBS SFE RM LED KC KB KR. pose proof TOK as (_ & FW & _ & HOK). unfold strip_fe in SFE.
  destruct (fill_frameg inp X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cwrap Cwrap0 Cwrng Cain Caout Ctie].
  destruct (SNE_fill X flush) as (F1 & F2 & _).
  apply SKA_za. intros SAME.
  assert (CRc : 0 <= rt_credit RT Σc) by (pose proof LED as [LK0 LKB]; pose proof (Z.div_pos (Z.max 0 (Z.min (ds_sym_next X) 49149) + 3 * Z.of_nat (S f)) 49149 ltac:(lia) ltac:(lia)); destruct SAME as (_ & _ & _ & CR); lia).
  apply (slowA_fillg' T Σc k X TOK Cwrap Cain Ctie RBS CRc).
  -
    intros Σ' X1 EF.
    assert (ES : st_sbody X flush = (X1, LRet need_more)) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite ES in KR. rewrite P.Z_slow.fst_pr, P.Z_slow.snd_pr in KR. exact (KR Σ' k need_more eq_refl (ledgerg_k _ _ _ _ LED)).
  -
    intros Σ' X1 EF.
    assert (ES : st_sbody X flush = (X1, LBreak)) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite ES in KB. rewrite P.Z_slow.fst_pr, P.Z_slow.snd_pr in KB. rewrite EF in F1, F2. rewrite P.Z_slow.fst_pr in F1, F2.
    apply (KB Σ' k eq_refl); [rewrite F1; eapply ledgerg_noflush; [exact LED| lia]| rewrite F2; exact SYE].
  -
    intros Σ' X1 EF LA3.
    assert (ES : st_sbody X flush = st_srest X1) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite (st_srest_hi X1 LA3) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1, F1, F2, SFE. rewrite P.Z_slow.fst_pr in CF1, F1, F2. rewrite P.Z_slow.fst_pr, P.Z_slow.snd_pr in HOK, SFE.
    destruct (shash_ok_hi _ _ (HOK eq_refl) LA3) as (SV1 & RLA1 & LMOK & DOK). pose proof (shash_fe_hi _ (SFE eq_refl) LA3) as DFE.
    pose proof SV1 as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
    pose proof (SCFGg_SF _ _ _ (SF_hash_st X1) CF1) as CH.
    assert (E4 : SF (st_lm (hash_st X1) (hash_hh X1)) = SF X1) by (rewrite SF_st_lm; apply SF_hash_st).
    destruct (SNE_hash_st X1) as [G1 G2]. destruct (SNE_st_lm (hash_st X1) (hash_hh X1)) as [G3 G4].
    assert (SYE4 : ds_sym_end (st_lm (hash_st X1) (hash_hh X1)) = 49149) by (rewrite G4, G2, F2; exact SYE).
    assert (LED4 : ledger_okg BUD k (ds_sym_next (st_lm (hash_st X1) (hash_hh X1))) (S f)) by (rewrite G3, G1, F1; exact LED).
    apply (stage_hash' T Σ' k X1 SV1 LA3 (g_ws _ _ CF1) (g_hs _ _ CF1)).
    + split; [exact Rml|]. split; [exact Rlazy|]. split; [exact (g_ws _ _ CH)|].
      split; [rewrite (g_ws _ _ CF1) in Rsl; unfold hash_st, RefDeflSlow2.ins_str; dsred; lia|].
      split; [reflexivity|].
      split; [unfold hash_hh; rewrite (g_hs _ _ CF1) in Rhb, Rhm;
              pose proof (update_hash_range X1 (ds_ins_h X1) (arr_get (ds_window X1) (ds_strstart X1 + 2)) ltac:(lia)) as RH;
              pose proof (Rhb (update_hash X1 (ds_ins_h X1) (arr_get (ds_window X1) (ds_strstart X1 + 2))) ltac:(lia)) as RHH; lia|].
      split; [exact Rstrat|]. split; [exact LMOK| exact (proj1 DOK)].
    + intros PL3. exact (slowA_dec2 T Σ' k f _ (SCFGg_SF _ _ _ E4 CF1) SYE4 DOK DFE PL3 RM LED4 KC KR).
    + intros PL3. exact (slowA_decL T Σ' k f _ (SCFGg_SF _ _ _ E4 CF1) SYE4 DOK DFE PL3 RM LED4 KC KR).
  -
    intros Σ' X1 EF LA3 ML3.
    assert (ES : st_sbody X flush = st_srest X1) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite (st_srest_lo X1 LA3) in ES. rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1, F1, F2, SFE. rewrite P.Z_slow.fst_pr in CF1, F1, F2. rewrite P.Z_slow.fst_pr, P.Z_slow.snd_pr in HOK, SFE.
    destruct (shash_ok_lo _ _ (HOK eq_refl) LA3) as (_ & _ & _ & DOK). rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in DOK.
    pose proof (shash_fe_lo _ (SFE eq_refl) LA3) as DFE. rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in DFE.
    destruct (SNE_prev_st X1) as [G1 G2].
    apply (slowA_dec2 T Σ' k f _ (SCFGg_SF _ _ _ (SF_prev_st X1) CF1)); [rewrite G2, F2; exact SYE| exact DOK| exact DFE| unfold prev_st; dsred; lia| exact RM| rewrite G1, F1; exact LED| exact KC| exact KR].
  -
    intros Σ' X1 EF LA3 ML3.
    assert (ES : st_sbody X flush = st_srest X1) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite (st_srest_lo X1 LA3) in ES. rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1, F1, F2, SFE. rewrite P.Z_slow.fst_pr in CF1, F1, F2. rewrite P.Z_slow.fst_pr, P.Z_slow.snd_pr in HOK, SFE.
    destruct (shash_ok_lo _ _ (HOK eq_refl) LA3) as (_ & _ & _ & DOK). rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in DOK.
    pose proof (shash_fe_lo _ (SFE eq_refl) LA3) as DFE. rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in DFE.
    destruct (SNE_prev_st X1) as [G1 G2].
    apply (slowA_decL T Σ' k f _ (SCFGg_SF _ _ _ (SF_prev_st X1) CF1)); [rewrite G2, F2; exact SYE| exact DOK| exact DFE| unfold prev_st; dsred; lia| exact RM| rewrite G1, F1; exact LED| exact KC| exact KR].
Qed.

Lemma slowA_tailallg : forall (T : TSet) (Σc : rts RT) (k : Z) (f : nat) (X1 : deflate_state),
  SCFGg inp X1 -> ds_sym_end X1 = 49149 -> - 2 <= ds_wrap X1 <= 2 -> stail_ok 32768 X1 flush -> stail_fe X1 -> flush <> Z_NO_FLUSH -> ROOM (fst (slow_tailres X1 flush)) ->
  ledger_okg BUD k (ds_sym_next X1) f ->
  (forall Σ' k', k' <= BUD -> SKAret' T Σ' k' (bs_code (snd (slow_tailres X1 flush))) (fst (slow_tailres X1 flush))) ->
  KTL' T Σc k X1.
Proof.
  intros T Σc k f X1 C SYE WRX (SV & RSS & MA1 & S2) TFE HNF RM LED KR. unfold stail_fe in TFE.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  pose proof C as [Cws Chs Clbs Cwrap Cwrap0 Cwrng Cain Caout Ctie].
  assert (ETL : slow_tailres X1 flush = deflate_tail (tail_st (if negb (ds_match_available X1 =? 0) then break1_st X1 else X1)) flush) by reflexivity.
  rewrite ETL in RM, KR. clear ETL.
  cbv zeta in S2. destruct S2 as (RS2 & RSN & FOK & FOKD). unfold Z_FINISH in FOK, FOKD. unfold Z_NO_FLUSH in HNF.
  apply (stage_tailg' T Σc k X1 SV HFL MA1 ltac:(lia) Cws Clbs ltac:(lia) FOK FOKD).
  -
    intros HF. specialize (FOK HF). pose proof (TFE 1 ltac:(lia)) as FE.
    set (sB := if negb (ds_match_available X1 =? 0) then break1_st X1 else X1) in *.
    assert (C2 : SCFGg inp sB) by (subst sB; destruct (negb _); [apply (SCFGg_SF _ _ _ (SF_break1_st X1) C)| exact C]).
    assert (WRB : - 2 <= ds_wrap (tail_st sB) <= 2).
    { change (ds_wrap (tail_st sB)) with (ds_wrap sB). subst sB.
      destruct (negb _); [rewrite (wrapS_SF _ _ (SF_break1_st X1))|]; exact WRX. }
    clearbody sB.
    replace (deflate_tail (tail_st sB) flush) with (deflate_tail (tail_st sB) Z_FINISH) in RM, KR by (unfold Z_FINISH; rewrite HF; reflexivity).
    rewrite P.Z_slow.deflate_tail_finish_eq in RM, KR. rewrite P.Z_slow.fst_pr in RM, KR. rewrite P.Z_slow.snd_pr in KR.
    assert (CT : ds_lit_bufsize (tail_st sB) = 16384 /\ ds_w_size (tail_st sB) = 32768 /\ 0 <= cs_avail_out (ds_strm (tail_st sB)) < 2^31)
      by (unfold tail_st; dsred; split; [exact (g_lbs _ _ C2)| split; [exact (g_ws _ _ C2)| exact (g_aout _ _ C2)]]).
    destruct CT as (CT1 & CT2 & CT3).
    apply KSC_za. intros SAME. pose proof (ledgerg_site _ _ _ _ LED) as CS.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (ledgerg_credit RT Σ0 Σc BUD k SAME CR0 CS).
    apply (slowA_fbC' T Σc k (tail_st sB) FOK FE CT1 CT2 CT3 WRB (room_OUT _ RM) CRED).
    (* FLUSH_BLOCK's finish test reads wrap (g_nraw), as large A's 1.4 text *)
    intros Σ'. replace (ds_wrap (flush_block_only (tail_st sB) 1) =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite wrapS_fbo; exact (g_nraw _ _ C2)). cbn [negb]. rewrite Bool.orb_true_r. destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (tail_st sB) 1)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; unfold ZA_TRFB_COST in *; lia.
  -
    intros NF S0.
    set (sB := if negb (ds_match_available X1 =? 0) then break1_st X1 else X1) in *. clearbody sB.
    rewrite (deflate_tail_nf_eq (tail_st sB) flush ltac:(unfold Z_FINISH; exact NF)) in RM, KR.
    replace (ds_sym_next (tail_st sB) =? 0) with true in RM, KR by (symmetry; apply Z.eqb_eq; cbn [ds_sym_next tail_st set_insert]; exact S0). cbn [negb] in RM, KR.
    rewrite P.Z_slow.fst_pr in RM, KR. rewrite P.Z_slow.snd_pr in KR. cbn [bs_code] in KR.
    apply KR. exact (ledgerg_k _ _ _ _ LED).
  -
    intros NF S1. specialize (FOKD NF S1). pose proof (TFE 0 ltac:(lia)) as FE.
    set (sB := if negb (ds_match_available X1 =? 0) then break1_st X1 else X1) in *.
    assert (C2 : SCFGg inp sB) by (subst sB; destruct (negb _); [apply (SCFGg_SF _ _ _ (SF_break1_st X1) C)| exact C]).
    clearbody sB.
    rewrite (deflate_tail_nf_eq (tail_st sB) flush ltac:(unfold Z_FINISH; exact NF)) in RM, KR.
    replace (ds_sym_next (tail_st sB) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; cbn [ds_sym_next tail_st set_insert]; exact S1). cbn [negb] in RM, KR.
    rewrite P.Z_slow.fst_pr in RM, KR. rewrite P.Z_slow.snd_pr in KR.
    assert (CT : ds_lit_bufsize (tail_st sB) = 16384 /\ ds_w_size (tail_st sB) = 32768 /\ 0 <= cs_avail_out (ds_strm (tail_st sB)) < 2^31)
      by (unfold tail_st; dsred; split; [exact (g_lbs _ _ C2)| split; [exact (g_ws _ _ C2)| exact (g_aout _ _ C2)]]).
    destruct CT as (CT1 & CT2 & CT3).
    assert (KSD_za : forall X, (za_same RT Σ0 Σc k -> KSD' T Σc k X) -> KSD' T Σc k X).
    { intros X H. unfold KSD. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. }
    apply KSD_za. intros SAME. pose proof (ledgerg_site _ _ _ _ LED) as CS.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (ledgerg_credit RT Σ0 Σc BUD k SAME CR0 CS).
    apply (slowA_fbD' T Σc k (tail_st sB) FOKD FE CT1 CT2 CT3 (room_OUT _ RM) CRED).
    intros Σ'. destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (tail_st sB) 0)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; unfold ZA_TRFB_COST in *; lia.
Qed.

Lemma slowA_loop : forall (f : nat) (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGg inp X -> ds_sym_end X = 49149 -> - 2 <= ds_wrap X <= 2 -> sloop_ok 32768 32768 f X flush -> tail_safe flush f X -> ROOM (fst (slow_res flush f X)) ->
  sbs_ok f X flush -> sloop_fe f X flush -> tail_fe flush f X ->
  ledger_okg BUD k (ds_sym_next X) f ->
  (forall Σ' k', k' <= BUD -> SKAret' T Σ' k' (bs_code (snd (slow_res flush f X))) (fst (slow_res flush f X))) ->
  SKA' T Σc k SL_HEAD X.
Proof.
  induction f as [|f IH]; intros T Σc k X C SYE WRX LOK TS RM SBS LFE TFE LED HRET; [destruct LOK|].
  assert (WR' : - 2 <= ds_wrap (fst (st_sbody X flush)) <= 2) by (rewrite wrapS_sbody; exact WRX).
  rewrite sloop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite tail_safe_S in TS. rewrite sbs_ok_S in SBS. destruct SBS as [RBS SBS].
  rewrite sloop_fe_S in LFE. destruct LFE as [SFE LFE]. rewrite tail_fe_S in TFE.
  destruct (sbody_frameg inp X flush C TOK) as [C' O'].
  rewrite slow_res_S in RM, HRET.
  remember (snd (st_sbody X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply (slowA_trip T Σc k f X C SYE TOK RBS SFE); [| exact LED| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_resg inp flush f _ C' LOK)| exact RM].
    + intros Σ' k' E' LED' SYE'. exact (IH T Σ' k' _ C' SYE' WR' LOK TS RM SBS LFE TFE LED' HRET).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs E'. rewrite ES in E'. discriminate.
  -
    pose proof (sbody_break_flush X flush ES) as HNF.
    apply (slowA_trip T Σc k f X C SYE TOK RBS SFE); [| exact LED| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_tailres| exact RM].
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' E' LED' SYE'. exact (slowA_tailallg T Σ' k' f _ C' SYE' WR' TS TFE HNF RM LED' HRET).
    + intros Σ' k' bs' E'. rewrite ES in E'. discriminate.
  -
    rewrite P.Z_slow.fst_pr, P.Z_slow.snd_pr in HRET. rewrite P.Z_slow.fst_pr in RM.
    apply (slowA_trip T Σc k f X C SYE TOK RBS SFE RM LED).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs' E' LK. rewrite ES in E'. injection E' as <-. exact (HRET Σ' k' LK).
Qed.
End SLOWG.

Section THM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.

Theorem deflate_slow_proofG : deflate_slow_cpsG RT.
Proof.
  unfold deflate_slow_cpsG.
  intros until lo. intros FDO MST -> -> -> [ZS ST] DIN TIE DOUT ENV DEPTH CRED BEL IO INO ONO SAFE HFL WS HS LBS SYE WRAP NRAW AIN RAO ROOM SBS [LFE TFE] WRP.
  intros T c Hc Hk.
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP AL SP0 LV FRM0 ZSH FRS LIBm].
  pose proof DEPTH as DEPTH0. unfold ZA_SLOW_STACK, RT_STACK in DEPTH0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). clearbody sp_. subst sp.
  pose proof (st_lay _ _ _ _ _ _ ST) as LAY. pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof BEL as BEL'. below_openA BEL'.

  pose proof SAFE as (DW & LOK & TSAFE). rewrite WS, HS in LOK. rewrite WS in TSAFE. fold (tail_safe flush (lz_fuel d) d) in TSAFE.
  assert (C0 : SCFGg inp d) by (constructor; assumption).
  rewrite deflate_slow_res in ROOM, Hk.
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_resg inp flush (lz_fuel d) d C0 LOK)| exact ROOM]. }

  pose proof (slowA_pro L flush lo sp_ gp (wz TP_A) m G_LO G_LOS G_SPH LAY BEL ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                ST0 MI0 (af_client_consts RT AF Σ m ART0)) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & j144 & j152 & j160 & j192 & j216 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y19 & y20 & y21 & y22 & y23 & y24 & y26 & y27 & -> & MU1 & WM1 & MI1 & STK1 & FR1) & Hc1'). clear Hc1.

  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof IO as IO'. destruct IO' as [NI0 NO0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 [(lo, sp_)] lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS).
  assert (SINV : SINVA RT Σ L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m Σ 0 d m1 j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv).
  { split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| lia]]]|]. split.
    { constructor.
      - exact ART1. - exact MI1. - exact STK1. - exact LOW. - unfold USTACK_TOP in *; lia. - clear - AL; Z.div_mod_to_equations; lia. - lia. - exact LV. - exact FRM0.
      - apply (zsh_munch bsegs _ m m1 (dl_S L) 14 ZSH MU1). cbn [disjoint_from]. lia.
      - exact FRS.
      - apply (LIB_A_of_munch m m1 [(lo, sp_)]); [exact LIBm| exact MU1|]. intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. cbn [outside]. lia. }
    split; [intros a Ha Ho; apply MU1; unfold slow_W in Ho; cbn [outside] in Ho |- *; lia|].
    split; [exact WM1|]. split; [exact FR1|]. split.
    { apply (DST_agree haI bsegs m m1 L d ST). eapply (ag_blocks_munch haI); [exact LAY| exact MU1| ..]; cbn [disjoint_from]; lia. }
    split.
    { pose proof (rw_cells_bound bsegs m _ _ ZS) as ZB.
      assert (EZ : Z.of_nat (cells_size (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv)) = 112).
      { unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. reflexivity. }
      apply (rw_cells_agree bsegs m m1 _ _ ZS). rewrite EZ in ZB |- *.
      eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
    split; [| split; [exact RMd|]].
    { eapply dout_agree; [exact DOUT| exact (unbox _ RMd)|]. eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
    unfold din in *. apply (bytes_at_agree bsegs m m1 _ _ DIN). rewrite zb8_length. fold (zlength inp).
    eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; unfold zlength in *; lia]. }

  assert (FNZ : (lz_fuel d <> 0)%nat) by (intros E0; rewrite E0 in LOK; exact LOK).
  assert (LED0 : ledger_okg (ZA_SLOW_COSTG d) 0 (ds_sym_next d) (lz_fuel d)) by (apply ledgerg_init_d; exact FNZ).
  refine (slowA_loop RT AF HFW TRFBLK FLP Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m (ZA_SLOW_COSTG d) FDO MST DEPTH G_LOS G_SPH LAY BEL IO AL INO ONO HFL CRED
            (lz_fuel d) T Σ 0 d C0 SYE WRP LOK TSAFE (P.Z_slow_kit.box _ ROOM) SBS LFE TFE LED0 _
            y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y26 y27 F fc m1 j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv c1 SINV _).
  -
    intros Σ' k' LK. apply (slowA_epig RT AF Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m MST DEPTH G_LOS G_SPH T Σ' (ZA_SLOW_COSTG d) k' _ _ LK).
    intros c' Hc'. apply Hk. first [exact Hc'| rewrite (unsigned_lit sp_) by lia; exact Hc'| rewrite (unsigned_lit sp_) in Hc' by lia; exact Hc'].
  - unfold slowRA. unfold SL_HEAD in Hc1'. first [exact Hc1'| rewrite (unsigned_lit sp_) in Hc1' by lia; exact Hc1'| rewrite (unsigned_lit sp_) by lia; exact Hc1'].
Qed.

End THM.
