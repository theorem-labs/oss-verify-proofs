(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_fast.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 425 of its 483 lines of code are new or changed and 164 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_fastA.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_frame Zg_slow_frame Zg_fast_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefDeflSafeW RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 LmatchModel DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit D_rlkit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_env Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_defl_iface Z_trees_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_slowA_defs Z_slowA_kit2 Z_slowA_ledger Zg_defl_ifaceA Zg_slowA_ledger.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_fast_fe Zg_defl_iface2A Zg_fastA_defs Zg_fastA_pro Zg_fastA_kit Zg_fastA_kit2 Zg_fastA_kit3 Zg_fastA_fill Zg_fastA_hash Zg_fastA_lm Zg_fastA_stages Zg_fastA_fbA Zg_fastA_tail Zg_fastA_fbC Zg_fastA_fbD Zg_fastA_epi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

Lemma fst_prf : forall {A B} (a : A) (b : B), fst (a, b) = a. Proof. reflexivity. Qed.
Lemma snd_prf : forall {A B} (a : A) (b : B), snd (a, b) = b. Proof. reflexivity. Qed.

Lemma st_bflush_trueA : forall s,
  st_bflush s true = (flush_block_only s 0, if cs_avail_out (ds_strm (flush_block_only s 0)) =? 0 then LRet need_more else LCont).
Proof. intros s. unfold st_bflush, flush_block. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

Lemma deflate_tail_finish_eqA : forall t,
  deflate_tail t Z_FINISH = (flush_block_only t 1, if cs_avail_out (ds_strm (flush_block_only t 1)) =? 0 then finish_started else finish_done).
Proof. intros t. unfold deflate_tail, flush_block. change (Z_FINISH =? Z_FINISH) with true. cbv iota zeta. destruct (_ =? 0); reflexivity. Qed.

Lemma st_tally_hiA : forall s, 3 <= ds_match_length s -> st_tally s = st_dist s.
Proof. intros s H. unfold st_tally, MIN_MATCH. destruct (Z.leb_spec 3 (ds_match_length s)); [reflexivity| lia]. Qed.

Lemma st_tally_loA : forall s, ds_match_length s < 3 -> st_tally s = st_lit s.
Proof. intros s H. unfold st_tally, MIN_MATCH. destruct (Z.leb_spec 3 (ds_match_length s)); [lia| reflexivity]. Qed.

Lemma SNE_ins_strF : forall X str, ds_sym_next (ins_str X str) = ds_sym_next X /\ ds_sym_end (ins_str X str) = ds_sym_end X.
Proof. intros X str. split; reflexivity. Qed.

Lemma SNE_st_match : forall s hh, ds_sym_next (st_match s hh) = ds_sym_next s /\ ds_sym_end (st_match s hh) = ds_sym_end s.
Proof.
  intros s hh. unfold st_match. destruct (lm_cond s hh); [| split; reflexivity].
  destruct (longest_match_ms s hh) as (ms & E). destruct (longest_match s hh) as [s' ml] eqn:EL. cbn [fst] in E. subst s'. split; reflexivity.
Qed.

Lemma SNE_fast_insert : forall n s, ds_sym_next (deflate_fast_insert n s) = ds_sym_next s /\ ds_sym_end (deflate_fast_insert n s) = ds_sym_end s.
Proof.
  induction n as [|n IH]; intros s; [split; reflexivity|].
  rewrite deflate_fast_insert_step. cbv zeta. destruct (negb _); [| split; reflexivity].
  destruct (IH (insl_st s)) as [A B]. rewrite A, B. split; reflexivity.
Qed.

Lemma SNE_st_tally : forall s, ds_sym_next (fst (st_tally s)) = ds_sym_next s + 3 /\ ds_sym_end (fst (st_tally s)) = ds_sym_end s.
Proof.
  intros s. unfold st_tally. destruct (MIN_MATCH <=? ds_match_length s).
  - rewrite (proj1 (tally_dist_eq s)). cbv zeta. destruct (ins_cond _).
    + rewrite st_ins_eq. cbv zeta.
      destruct (SNE_fast_insert (Z.to_nat (ds_match_length (tdist2 (tdist1 s) (d_code (tdist_D s))) - 1))
                                (set_match_length (tdist2 (tdist1 s) (d_code (tdist_D s))) (ds_match_length (tdist2 (tdist1 s) (d_code (tdist_D s))) - 1))) as [A B].
      cbn [ds_sym_next ds_sym_end set_strstart]. rewrite A, B. split; reflexivity.
    + rewrite noins_eq. split; reflexivity.
  - rewrite tally_lit_eq. cbn [fst]. split; reflexivity.
Qed.

(* W of the fast walk's steps (Zg_slowA_ledger has the shared ones) *)
Lemma W_ins_str : forall X str, za_W (ins_str X str) = za_W X.
Proof. intros X str. apply za_W_same; reflexivity. Qed.

Lemma W_st_match : forall s hh, za_W (st_match s hh) = za_W s /\ ds_match_available (st_match s hh) = ds_match_available s.
Proof.
  intros s hh. unfold st_match. destruct (lm_cond s hh); [| split; reflexivity].
  destruct (longest_match_ms s hh) as (ms & E). destruct (longest_match s hh) as [s' ml] eqn:EL. cbn [fst] in E. subst s'.
  split; [apply za_W_same; reflexivity| reflexivity].
Qed.

Lemma LAMA_fast_insert : forall n s, ds_lookahead (deflate_fast_insert n s) = ds_lookahead s
  /\ ds_match_available (deflate_fast_insert n s) = ds_match_available s.
Proof.
  induction n as [|n IH]; intros s; [split; reflexivity|].
  rewrite deflate_fast_insert_step. cbv zeta. destruct (negb _); [| split; reflexivity].
  destruct (IH (insl_st s)) as [A B]. rewrite A, B. split; reflexivity.
Qed.

Lemma LAMA_st_tally : forall s,
  ds_lookahead (fst (st_tally s)) = ds_lookahead s - (if MIN_MATCH <=? ds_match_length s then ds_match_length s else 1)
  /\ ds_match_available (fst (st_tally s)) = ds_match_available s.
Proof.
  intros s. unfold st_tally. destruct (MIN_MATCH <=? ds_match_length s).
  - rewrite (proj1 (tally_dist_eq s)). cbv zeta. destruct (ins_cond _).
    + rewrite st_ins_eq. cbv zeta.
      destruct (LAMA_fast_insert (Z.to_nat (ds_match_length (tdist2 (tdist1 s) (d_code (tdist_D s))) - 1))
                                 (set_match_length (tdist2 (tdist1 s) (d_code (tdist_D s))) (ds_match_length (tdist2 (tdist1 s) (d_code (tdist_D s))) - 1))) as [A B].
      cbn [ds_lookahead ds_match_available set_strstart]. rewrite A, B. split; reflexivity.
    + rewrite noins_eq. split; reflexivity.
  - rewrite tally_lit_eq. cbn [fst]. split; reflexivity.
Qed.

Lemma W_st_tally : forall s, za_W (fst (st_tally s)) = za_W s + 1 - (if MIN_MATCH <=? ds_match_length s then ds_match_length s else 1).
Proof.
  intros s. destruct (SNE_st_tally s) as [ESN _]. destruct (LAMA_st_tally s) as [EL EM].
  rewrite (za_W_sym3 s _ ESN), EL, EM, (AI_SF _ _ (SF_st_tally s)). lia.
Qed.

(* The walk keeps the W ledger (Zg_slowA_ledger): BUD is the credit at the call's entry, BW = 3 * W d and FO the
   call's forced flag (fast_forced), with BW + 49149 * FO <= 16383 * BUD. *)
Lemma wrap_fill_window : forall s, ds_wrap (fill_window s) = ds_wrap s.
Proof. intros s. pose proof (fw_rest_fill_window s) as R. unfold fw_rest in R. congruence. Qed.

Lemma wrap_st_fill : forall s flush, ds_wrap (fst (st_fill s flush)) = ds_wrap s.
Proof.
  intros s flush. unfold st_fill. destruct (_ <? _); [| reflexivity]. cbv zeta.
  destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; apply wrap_fill_window.
Qed.

Lemma wrap_fbo : forall X last, ds_wrap (flush_block_only X last) = ds_wrap X.
Proof.
  intros X last. pose proof (PF_fbo X last) as E.
  match type of E with ?f _ = _ => unfold f in E end. congruence.
Qed.

Lemma wrap_body : forall X flush, ds_wrap (fst (st_body X flush)) = ds_wrap X.
Proof.
  intros X flush. rewrite st_body_eq2. pose proof (wrap_st_fill X flush) as W1.
  destruct (snd (st_fill X flush)) as [o|]; cbn [fst]; [exact W1|]. rewrite <- W1.
  set (X1 := fst (st_fill X flush)). clearbody X1. unfold st_rest.
  set (X3 := st_match (fst (st_hash X1)) (snd (st_hash X1))).
  assert (E3 : SF X3 = SF X1) by (unfold X3; rewrite SF_st_match; apply SF_st_hash). clearbody X3.
  pose proof (SF_st_tally X3) as E7. rewrite st_bflush_fst.
  match type of E3 with ?f _ = _ => unfold f in E3, E7 end.
  destruct (snd (st_tally X3)); [rewrite wrap_fbo|]; congruence.
Qed.

Lemma wrap_break_rng : forall ws hs X flush, (ds_lookahead X < MIN_LOOKAHEAD -> fw_wf ws hs X) ->
  snd (st_body X flush) = LBreak -> 0 <= ds_wrap X <= 2.
Proof.
  intros ws hs X flush FW E. destruct (Z.ltb_spec (ds_lookahead X) MIN_LOOKAHEAD) as [LT|GE]; [exact (wf_wrap _ _ _ (FW LT))|].
  exfalso. rewrite st_body_eq2 in E. unfold st_fill in E.
  replace (ds_lookahead X <? MIN_LOOKAHEAD) with false in E by (symmetry; apply Z.ltb_ge; exact GE).
  cbn [snd fst] in E. unfold st_rest, st_bflush in E.
  destruct (snd (st_tally _)); [| simpl in E; discriminate].
  destruct (flush_block _ 0) as [s r]. destruct r; simpl in E; discriminate.
Qed.

Section FASTG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word) (me : mem) (BUD BW FO : Z).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_FAST_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis CR0 : BUD <= rt_credit RT Σ0.
Hypothesis CB : BW + 49149 * FO <= 16383 * BUD.
Hypothesis FO0 : 0 <= FO.

Local Notation FKHQ' := (FKHQ RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKMT' := (FKMT RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKDI' := (FKDI RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKLI' := (FKLI RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKTL' := (FKTL RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKA' := (FKA RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKAret' := (FKAret RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKSA' := (FKSA RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKSC' := (FKSC RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKSD' := (FKSD RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).

Local Notation stage_hash' := (stage_hash RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_mtest' := (stage_mtest RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_dist' := (stage_dist RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_lit' := (stage_lit RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me MST LO LOS SPH LAY BEL IO AL ONO).
Local Notation stage_tail' := (stage_tail RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation fastA_fill' := (fastA_fill RT AF HFW Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO HFL).
Local Notation fastA_fbA' := (fastA_fbA RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO).
Local Notation fastA_fbC' := (fastA_fbC RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO).
Local Notation fastA_fbD' := (fastA_fbD RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO).

Lemma room_OUT : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof using. intros s [H]. exact H. Qed.

Lemma FKSA_za : forall T Σc k X, (za_same RT Σ0 Σc k -> FKSA' T Σc k X) -> FKSA' T Σc k X.
Proof using. intros T Σc k X H. unfold FKSA. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.
Lemma FKSC_za : forall T Σc k X, (za_same RT Σ0 Σc k -> FKSC' T Σc k X) -> FKSC' T Σc k X.
Proof using. intros T Σc k X H. unfold FKSC. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.
Lemma FKSD_za : forall T Σc k X, (za_same RT Σ0 Σc k -> FKSD' T Σc k X) -> FKSD' T Σc k X.
Proof using. intros T Σc k X H. unfold FKSD. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.
Lemma FKA_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> FKA' T Σc k pc X) -> FKA' T Σc k pc X.
Proof using. intros T Σc k pc X H. unfold FKA. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.

(* a full block inside the loop: W pays it *)
Lemma cred_flush : forall Σc k X Y, za_same RT Σ0 Σc k -> ledgerW BW k X -> 16383 <= za_W X ->
  0 <= cs_avail_in (ds_strm Y) -> 0 <= ds_match_available Y -> za_W Y + 16383 <= za_W X ->
  ZA_TRFB_COST <= rt_credit RT Σc /\ ledgerW BW (k + ZA_TRFB_COST) Y.
Proof using FO0 CB CR0 FO BUD sp_.
  intros Σc k X Y SAME LED WX AY MY EY. split.
  - apply (credit_of_same RT Σ0 Σc BUD k SAME CR0). apply (ledgerW_credit BW BUD k X LED); [lia| exact WX].
  - exact (ledgerW_flush BW k X Y LED WX AY MY EY).
Qed.

Lemma fastA_siteA : forall (T : TSet) (Σc : rts RT) (k : Z) (X7 : deflate_state),
  SCFGg inp X7 -> flush_ok X7 0 -> fb_entry X7 0 -> ROOM (flush_block_only X7 0) -> ds_sym_next X7 = 49149 -> 0 <= ds_lookahead X7 -> ledgerW BW k X7 ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> retW BW FO k' (flush_block_only X7 0) -> FKAret' T Σ' k' 0 (flush_block_only X7 0)) ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> ledgerW BW k' (flush_block_only X7 0) ->
                 ds_sym_end (flush_block_only X7 0) = ds_sym_end X7 -> FKA' T Σ' k' FA_HEAD (flush_block_only X7 0)) ->
  FKSA' T Σc k X7.
Proof using FO0 CB CR0 ONO INO AL IO BEL LAY SPH LOS LO MST FDO BUD FLP TRFBLK AF.
  intros T Σc k X7 C FOK FE RM SN LA LED K0 K1.
  assert (S3 : ds_sym_next X7 / 3 = 16383) by (rewrite SN; reflexivity).
  assert (WX : 16383 <= za_W X7) by (pose proof (ledgerW_low _ _ _ LED); lia).
  assert (AY : 0 <= cs_avail_in (ds_strm (flush_block_only X7 0))) by (rewrite AI_fbo; exact (ledgerW_ai _ _ _ LED)).
  assert (MY : 0 <= ds_match_available (flush_block_only X7 0)) by (rewrite (proj2 (LA_fbo X7 0)); exact (ledgerW_ma _ _ _ LED)).
  assert (EY : za_W (flush_block_only X7 0) + 16383 <= za_W X7) by (rewrite W_fbo, S3; lia).
  apply FKSA_za. intros SAME. destruct (cred_flush Σc k X7 _ SAME LED WX AY MY EY) as (CRED & LED').
  apply (fastA_fbA' T Σc k X7 FOK FE (g_lbs _ _ C) (g_ws _ _ C) (g_aout _ _ C) (room_OUT _ RM) CRED).
  - intros Σ' A0. exact (K0 Σ' _ A0 (ledgerW_ret _ _ _ _ LED' FO0)).
  - intros Σ' A0. apply (K1 Σ' _ A0); [exact LED'| apply SE_flush_block_only].
Qed.

Lemma fastA_tally : forall (T : TSet) (Σc : rts RT) (k : Z) (sC : deflate_state),
  SCFGg inp sC -> ds_sym_end sC = 49149 -> tally_ok 32768 sC -> ftally_fe sC -> ROOM (fst (st_bflush (fst (st_tally sC)) (snd (st_tally sC)))) ->
  ledgerW BW k sC ->
  (forall Σ' k', snd (st_bflush (fst (st_tally sC)) (snd (st_tally sC))) = LCont ->
                 ledgerW BW k' (fst (st_bflush (fst (st_tally sC)) (snd (st_tally sC)))) ->
                 ds_sym_end (fst (st_bflush (fst (st_tally sC)) (snd (st_tally sC)))) = 49149 ->
                 FKA' T Σ' k' FA_HEAD (fst (st_bflush (fst (st_tally sC)) (snd (st_tally sC))))) ->
  (forall Σ' k' bs, snd (st_bflush (fst (st_tally sC)) (snd (st_tally sC))) = LRet bs ->
                    retW BW FO k' (fst (st_bflush (fst (st_tally sC)) (snd (st_tally sC)))) ->
                    FKAret' T Σ' k' (bs_code bs) (fst (st_bflush (fst (st_tally sC)) (snd (st_tally sC))))) ->
  (3 <= ds_match_length sC -> FKDI' T Σc k sC) /\ (ds_match_length sC < 3 -> FKLI' T Σc k sC).
Proof using FO0 CB CR0 ONO INO AL IO BEL LAY SPH LOS LO MST FDO BUD FLP TRFBLK AF.
  intros T Σc k sC C SYE (SV & RLA & DOK & RLA7 & FOK) FE3 RM LED KC KR. unfold ftally_fe in FE3.
  pose proof C as [Cws Chs Clbs Cain Caout Ctie].
  destruct (SNE_st_tally sC) as [ESN ESE]. pose proof (st_tally_snd sC) as EB. pose proof (ti_sn _ SV) as Rsn. rewrite Clbs in Rsn.
  assert (LED7 : ledgerW BW k (fst (st_tally sC))).
  { apply (ledgerW_step _ _ _ _ LED).
    - rewrite (AI_SF _ _ (SF_st_tally sC)). exact (ledgerW_ai _ _ _ LED).
    - rewrite (proj2 (LAMA_st_tally sC)). exact (ledgerW_ma _ _ _ LED).
    - rewrite W_st_tally. destruct (Z.leb_spec MIN_MATCH (ds_match_length sC)) as [H3|H3]; cbv iota; unfold MIN_MATCH in *; lia. }

  assert (BF : forall X7, fst (st_tally sC) = X7 -> SCFGg inp X7 ->
    (snd (st_tally sC) = false -> FKA' T Σc k FA_HEAD X7) /\ (snd (st_tally sC) = true -> FKSA' T Σc k X7)).
  { intros X7 E7 C7. rewrite E7 in RM, KC, KR, FOK, FE3, ESN, ESE, LED7, RLA7. split.
    - intros B. rewrite B, st_bflush_false, fst_prf, snd_prf in KC. apply (KC Σc k eq_refl); [exact LED7| rewrite ESE; exact SYE].
    - intros B. specialize (FOK B). specialize (FE3 B). rewrite B, st_bflush_trueA in RM, KC, KR. rewrite fst_prf in RM, KC, KR. rewrite snd_prf in KC, KR.
      assert (SN7 : ds_sym_next X7 = 49149) by (rewrite EB in B; apply Z.eqb_eq in B; lia).
      apply (fastA_siteA T Σc k X7 C7 FOK FE3 RM SN7 (proj1 RLA7) LED7).
      + intros Σ' k' A0 LK. rewrite A0 in KR. exact (KR Σ' k' need_more eq_refl LK).
      + intros Σ' k' A0 LED' SE'. replace (cs_avail_out (ds_strm (flush_block_only X7 0)) =? 0) with false in KC by (symmetry; apply Z.eqb_neq; exact A0).
        apply (KC Σ' k' eq_refl LED'). rewrite SE', ESE. exact SYE. }
  split.
  -
    intros ML3. rewrite (st_tally_hiA sC ML3) in BF.
    destruct (BF (fst (st_dist sC)) eq_refl (SCFGg_SF _ _ _ (SF_st_dist sC) C)) as [B0 B1].
    apply (stage_dist' T Σc k sC SV ML3 (DOK ltac:(unfold MIN_MATCH; lia)) RLA Cws Chs Clbs).
    + intros B. exact (B0 B).
    + intros B. exact (B1 B).
  -
    intros ML2. rewrite (st_tally_loA sC ML2), tally_lit_eq in BF.
    destruct (BF (tlit1 sC) eq_refl (SCFGg_SF _ _ _ (SF_tlit1 sC) C)) as [B0 B1]. rewrite snd_prf in B0, B1.
    pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn2 Rse Rwb Rhb Rpb Rlfc Rdfc]. rewrite Cws in Rsl.
    apply (stage_lit' T Σc k sC SV ltac:(lia) ltac:(lia) Cws Clbs).
    + intros NE. apply B0. apply Z.eqb_neq. exact NE.
    + intros EQ. apply B1. apply Z.eqb_eq. exact EQ.
Qed.

Lemma fastA_trip : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGg inp X -> ds_sym_end X = 49149 -> trip_ok 32768 32768 X flush -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 -> ftrip_fe X flush ->
  ROOM (fst (st_body X flush)) -> ledgerW BW k X ->
  (forall Σ' k', snd (st_body X flush) = LCont -> ledgerW BW k' (fst (st_body X flush)) -> ds_sym_end (fst (st_body X flush)) = 49149 ->
                 FKA' T Σ' k' FA_HEAD (fst (st_body X flush))) ->
  (forall Σ' k', snd (st_body X flush) = LBreak -> ledgerW BW k' (fst (st_body X flush)) -> ds_sym_end (fst (st_body X flush)) = 49149 ->
                 FKTL' T Σ' k' (fst (st_body X flush))) ->
  (forall Σ' k' bs, snd (st_body X flush) = LRet bs -> retW BW FO k' (fst (st_body X flush)) -> FKAret' T Σ' k' (bs_code bs) (fst (st_body X flush))) ->
  FKA' T Σc k FA_HEAD X.
Proof using FO0 CB CR0 HFL ONO INO AL IO BEL LAY SPH LOS LO MST FDO BUD FLP TRFBLK HFW AF.
  intros T Σc k X C SYE TOK RBS TFE RM LED KC KB KR. pose proof TOK as (_ & FW & _ & HOK). unfold ftrip_fe in TFE.
  destruct (fill_frameg inp X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cain Caout Ctie].
  destruct (SNE_fill X flush) as (F1 & F2 & _).
  assert (LED1 : ledgerW BW k (fst (st_fill X flush))).
  { apply (ledgerW_step _ _ _ _ LED); [exact (AI_fill X flush FW (ledgerW_ai _ _ _ LED))| rewrite MA_fill; exact (ledgerW_ma _ _ _ LED)| rewrite W_fill; lia]. }
  apply FKA_za. intros SAME.
  assert (CRc : 0 <= rt_credit RT Σc).
  { pose proof (ledgerW_kle BW BUD k X LED ltac:(lia)). pose proof (ledgerW_k _ _ _ LED). pose proof (za_same_credit RT Σ0 Σc k SAME). lia. }
  apply (fastA_fill' T Σc k X TOK Cain Ctie RBS CRc).
  -
    intros Σ' X1 EF.
    assert (ES : st_body X flush = (X1, LRet need_more)) by (rewrite st_body_eq2, EF; reflexivity).
    rewrite ES in KR. rewrite fst_prf, snd_prf in KR. rewrite EF, fst_prf in LED1.
    exact (KR Σ' k need_more eq_refl (ledgerW_ret _ _ _ _ LED1 FO0)).
  -
    intros Σ' X1 EF.
    assert (ES : st_body X flush = (X1, LBreak)) by (rewrite st_body_eq2, EF; reflexivity).
    rewrite ES in KB. rewrite fst_prf, snd_prf in KB. rewrite EF in F1, F2, LED1. rewrite fst_prf in F1, F2, LED1.
    apply (KB Σ' k eq_refl); [exact LED1| rewrite F2; exact SYE].
  -
    intros Σ' X1 EF LA3.
    assert (ES : st_body X flush = st_rest X1) by (rewrite st_body_eq2, EF; reflexivity).
    rewrite (st_rest_hi X1 LA3) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1, F1, F2, LED1, TFE. rewrite fst_prf in CF1, F1, F2, LED1. rewrite fst_prf, snd_prf in HOK. rewrite fst_prf, snd_prf in TFE.
    specialize (TFE eq_refl). cbv zeta in TFE. rewrite (st_hash_hi X1 LA3) in TFE. rewrite fst_prf, snd_prf in TFE.
    destruct (hash_ok_hi _ _ (HOK eq_refl) LA3) as (SV1 & RLA1 & LMOK & TOK7).
    pose proof SV1 as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
    pose proof (SCFGg_SF _ _ _ (SF_ins_str X1 (ds_strstart X1)) CF1) as C2.
    assert (LED2 : ledgerW BW k (ins_str X1 (ds_strstart X1)))
      by (apply (ledgerW_step _ _ _ _ LED1); [exact (ledgerW_ai _ _ _ LED1)| exact (ledgerW_ma _ _ _ LED1)| rewrite W_ins_str; lia]).
    set (sH := ins_str X1 (ds_strstart X1)) in *. set (hh := hash_hh X1) in *.
    pose proof (SCFGg_SF _ _ _ (SF_st_match sH hh) C2) as C3.
    destruct (SNE_ins_strF X1 (ds_strstart X1)) as [G1 G2]. fold sH in G1, G2. destruct (SNE_st_match sH hh) as [G3 G4].
    assert (SYE3 : ds_sym_end (st_match sH hh) = 49149) by (rewrite G4, G2, F2; exact SYE).
    assert (LED3 : ledgerW BW k (st_match sH hh)).
    { destruct (W_st_match sH hh) as [WM MM]. apply (ledgerW_step _ _ _ _ LED2).
      - rewrite (AI_SF _ _ (SF_st_match sH hh)). exact (ledgerW_ai _ _ _ LED2).
      - rewrite MM. exact (ledgerW_ma _ _ _ LED2).
      - rewrite WM. lia. }
    fold sH hh in TFE.
    destruct (fastA_tally T Σ' k (st_match sH hh) C3 SYE3 TOK7 TFE RM LED3 KC KR) as [KD KL].
    apply (stage_hash' T Σ' k X1 SV1 LA3 (g_ws _ _ CF1) (g_hs _ _ CF1)).
    + fold sH hh. split; [exact (g_ws _ _ C2)|].
      split; [subst sH; unfold ins_str; cbv zeta; dsred; rewrite (g_ws _ _ CF1) in Rsl; lia|].
      split; [subst sH; unfold ins_str; cbv zeta; dsred; exact Rml|].
      split; [subst hh; unfold hash_hh; rewrite (g_hs _ _ CF1) in Rhb, Rhm;
              pose proof (update_hash_range X1 (ds_ins_h X1) (arr_get (ds_window X1) (ds_strstart X1 + 2)) ltac:(lia)) as RH;
              pose proof (Rhb (update_hash X1 (ds_ins_h X1) (arr_get (ds_window X1) (ds_strstart X1 + 2))) ltac:(lia)) as RHH; lia|].
      split; [exact LMOK|]. destruct TOK7 as (SV3 & _). exact (ti_ml _ SV3).
    + exact KD.
    + exact KL.
  -
    intros Σ' X1 EF LA3.
    assert (ES : st_body X flush = st_rest X1) by (rewrite st_body_eq2, EF; reflexivity).
    rewrite (st_rest_lo X1 LA3) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1, F1, F2, LED1, TFE. rewrite fst_prf in CF1, F1, F2, LED1. rewrite fst_prf, snd_prf in HOK. rewrite fst_prf, snd_prf in TFE.
    specialize (TFE eq_refl). cbv zeta in TFE. rewrite (st_hash_lo X1 LA3) in TFE. rewrite fst_prf, snd_prf in TFE. rewrite st_match_nil in TFE.
    destruct (hash_ok_lo _ _ (HOK eq_refl) LA3) as (SV1 & RLA1 & TOK7).
    assert (SYE1 : ds_sym_end X1 = 49149) by (rewrite F2; exact SYE).
    destruct (fastA_tally T Σ' k X1 CF1 SYE1 TOK7 TFE RM LED1 KC KR) as [KD KL].
    apply (stage_mtest' T Σ' k X1 (ti_ml _ SV1) KD KL).
Qed.

(* the tail: FLUSH_BLOCK(s, 1) at Z_FINISH, FLUSH_BLOCK(s, 0) when sym_next <> 0; both have forced = 1, so FO pays *)
Lemma fastA_tailall : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  SCFGg inp X1 -> 0 < ds_wrap X1 <= 2 -> ds_sym_end X1 = 49149 -> tail_ok 32768 X1 flush -> ftail_fe1 X1 flush -> ROOM (fst (fast_tailres X1 flush)) ->
  ledgerW BW k X1 -> tail_forced (tail_st X1) flush <= FO ->
  (forall Σ' k', retW BW FO k' (fst (fast_tailres X1 flush)) -> FKAret' T Σ' k' (bs_code (snd (fast_tailres X1 flush))) (fst (fast_tailres X1 flush))) ->
  FKTL' T Σc k X1.
Proof using FO0 CB CR0 HFL ONO INO AL IO BEL LAY SPH LOS LO MST FDO BUD FLP TRFBLK AF.
  intros T Σc k X1 C WRR SYE (RSS & RSN & FOK & FOKD) [FEC FED] RM LED TF KR.
  assert (WRT : - 2 <= ds_wrap (tail_st X1) <= 2) by (change (ds_wrap (tail_st X1)) with (ds_wrap X1); lia).
  pose proof C as [Cws Chs Clbs Cain Caout Ctie].
  pose proof (SCFGg_tail_st inp X1 C) as CT.
  assert (CT3 : ds_lit_bufsize (tail_st X1) = 16384 /\ ds_w_size (tail_st X1) = 32768 /\ 0 <= cs_avail_out (ds_strm (tail_st X1)) < 2^31)
    by (split; [exact (g_lbs _ _ CT)| split; [exact (g_ws _ _ CT)| exact (g_aout _ _ CT)]]).
  destruct CT3 as (CT1 & CT2 & CT3).
  assert (WT : forall last, za_W (flush_block_only (tail_st X1) last) <= za_W X1).
  { intros last. rewrite W_fbo, W_tail_st. change (ds_sym_next (tail_st X1)) with (ds_sym_next X1).
    pose proof (Z.div_pos (ds_sym_next X1) 3 ltac:(lia) ltac:(lia)). lia. }
  unfold fast_tailres in RM, KR. unfold Z_FINISH in FOK, FOKD, FEC, FED.
  apply (stage_tail' T Σc k X1 HFL ltac:(lia) Cws Clbs RSN FOK FOKD).
  -
    intros HF. specialize (FOK HF). specialize (FEC HF).
    rewrite (tail_forced_one (tail_st X1) flush (or_introl ltac:(unfold Z_FINISH; exact HF))) in TF.
    replace (deflate_tail (tail_st X1) flush) with (deflate_tail (tail_st X1) Z_FINISH) in RM, KR by (unfold Z_FINISH; rewrite HF; reflexivity).
    rewrite deflate_tail_finish_eqA in RM, KR. rewrite fst_prf in RM, KR. rewrite snd_prf in KR.
    destruct (ledgerW_tail BW FO BUD k X1 _ LED CB TF (WT 1)) as (KB & RT1).
    apply FKSC_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (fastA_fbC' T Σc k (tail_st X1) FOK FEC CT1 CT2 CT3 WRT (room_OUT _ RM) CRED).
    (* B: fbC's return code is the 1.4 FLUSH_BLOCK(s, 1) answer, which reads wrap; wrap <> 0 here (WRR) *)
    intros Σ'. replace (ds_wrap (flush_block_only (tail_st X1) 1) =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite wrap_fbo; change (ds_wrap (tail_st X1)) with (ds_wrap X1); lia). cbn [negb]. rewrite Bool.orb_true_r. destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (tail_st X1) 1)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; exact RT1.
  -
    intros NF S0.
    rewrite (deflate_tail_nf_eq (tail_st X1) flush ltac:(unfold Z_FINISH; exact NF)) in RM, KR.
    replace (ds_sym_next (tail_st X1) =? 0) with true in RM, KR by (symmetry; apply Z.eqb_eq; cbn [ds_sym_next tail_st set_insert]; exact S0). cbn [negb] in RM, KR.
    rewrite fst_prf in RM, KR. rewrite snd_prf in KR. cbn [bs_code] in KR.
    apply KR. apply ledgerW_ret; [| exact FO0].
    apply (ledgerW_step _ _ _ _ LED); [exact (ledgerW_ai _ _ _ LED)| exact (ledgerW_ma _ _ _ LED)| rewrite W_tail_st; lia].
  -
    intros NF S1. specialize (FOKD NF S1). specialize (FED NF S1).
    rewrite (tail_forced_one (tail_st X1) flush (or_intror ltac:(cbn [ds_sym_next tail_st set_insert]; exact S1))) in TF.
    rewrite (deflate_tail_nf_eq (tail_st X1) flush ltac:(unfold Z_FINISH; exact NF)) in RM, KR.
    replace (ds_sym_next (tail_st X1) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; cbn [ds_sym_next tail_st set_insert]; exact S1). cbn [negb] in RM, KR.
    rewrite fst_prf in RM, KR. rewrite snd_prf in KR.
    destruct (ledgerW_tail BW FO BUD k X1 _ LED CB TF (WT 0)) as (KB & RT1).
    apply FKSD_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (fastA_fbD' T Σc k (tail_st X1) FOKD FED CT1 CT2 CT3 (room_OUT _ RM) CRED).
    intros Σ'. destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (tail_st X1) 0)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; exact RT1.
Qed.

Lemma fastA_loop : forall (f : nat) (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGg inp X -> ds_wrap X <> 0 -> ds_sym_end X = 49149 -> loop_ok 32768 32768 f X flush -> ftail_safe flush f X -> fbs_ok f X flush -> floop_fe f X flush -> ftail_fe flush f X ->
  ROOM (fst (fast_res flush f X)) ->
  ledgerW BW k X -> loop_forced (deflate_fast_loop f X flush) tail_st flush <= FO ->
  (forall Σ' k', retW BW FO k' (fst (fast_res flush f X)) -> FKAret' T Σ' k' (bs_code (snd (fast_res flush f X))) (fst (fast_res flush f X))) ->
  FKA' T Σc k FA_HEAD X.
Proof using FO0 CB CR0 HFL ONO INO AL IO BEL LAY SPH LOS LO MST FDO BUD FLP TRFBLK HFW AF.
  induction f as [|f IH]; intros T Σc k X C WR SYE LOK TS FBS LFE TFE RM LED TF HRET; [destruct LOK|].
  rewrite loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite ftail_safe_S in TS.
  rewrite fbs_ok_S in FBS. destruct FBS as [RBS FBS]. rewrite floop_fe_S in LFE. destruct LFE as [TRFE LFE]. rewrite ftail_fe_S in TFE.
  destruct (fbody_frameg inp X flush C TOK) as [C' O'].
  assert (WR' : ds_wrap (fst (st_body X flush)) <> 0) by (rewrite wrap_body; exact WR).
  rewrite fast_res_S in RM, HRET. rewrite floop_step' in TF.
  remember (snd (st_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply (fastA_trip T Σc k X C SYE TOK RBS TRFE); [| exact LED| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_fres inp flush f _ C' LOK)| exact RM].
    + intros Σ' k' _ LED' SYE'. exact (IH T Σ' k' _ C' WR' SYE' LOK TS FBS LFE TFE RM LED' TF HRET).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs E'. rewrite ES in E'. discriminate.
  -
    apply (fastA_trip T Σc k X C SYE TOK RBS TRFE); [| exact LED| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_ftailres| exact RM].
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' _ LED' SYE'.
      assert (WRR : 0 < ds_wrap (fst (st_body X flush)) <= 2).
      { pose proof WR' as WR2. rewrite wrap_body in WR2 |- *. destruct TOK as (_ & FW & _).
        pose proof (wrap_break_rng _ _ X flush FW ES). lia. }
      exact (fastA_tailall T Σ' k' _ C' WRR SYE' TS TFE RM LED' TF HRET).
    + intros Σ' k' bs' E'. rewrite ES in E'. discriminate.
  -
    rewrite fst_prf, snd_prf in HRET. rewrite fst_prf in RM.
    apply (fastA_trip T Σc k X C SYE TOK RBS TRFE RM LED).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs' E' LK. rewrite ES in E'. injection E' as <-. exact (HRET Σ' k' LK).
Qed.
End FASTG.

Section THM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.

Theorem deflate_fast_proofG : deflate_fast_cpsG RT.
Proof using FLP TRFBLK HFW AF.
  unfold deflate_fast_cpsG.
  intros until lo. intros FDO MST -> -> -> [ZS ST] DIN TIE DOUT ENV DEPTH CRED BEL IO INO ONO SAFE FBS0 [LFE0 TFE0] HFL WRAP0 WS HS LBS SYE SN0 MA0 AIN RAO ROOM WRP FCZ.
  intros T c Hc Hk.
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP AL SP0 LV FRM0 ZSH FRS LIBm].
  pose proof DEPTH as DEPTH0. unfold ZA_FAST_STACK, RT_STACK in DEPTH0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). clearbody sp_. subst sp.
  pose proof (st_lay _ _ _ _ _ _ ST) as LAY. pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof BEL as BEL'. below_openA BEL'.

  destruct (fast_safe_open d flush SAFE WS HS) as (DW & LOK & TSAFE).
  assert (C0 : SCFGg inp d) by (constructor; [assumption| assumption| assumption| exact (proj2 AIN)| assumption| assumption]).
  rewrite deflate_fast_res in ROOM, Hk.
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_fres inp flush (lz_fuel d) d C0 LOK)| exact ROOM]. }

  pose proof (fastA_pro L flush lo sp_ gp (wz TP_A) m G_LO G_LOS G_SPH LAY BEL ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                ST0 MI0 (af_client_consts RT AF Σ m ART0)) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & j0 & j32 & j176 & j192 & y1 & y5 & y6 & y7 & y8 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y21 & y23 & y24 & y28 & y29 & y30 & y31 & -> & MU1 & WM1 & MI1 & STK1 & FR1) & Hc1'). clear Hc1.

  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 [(lo, sp_)] lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS).
  assert (SINV : FINVA RT Σ L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 m Σ 0 d m1 j32 j176 j192 zp1 zp2 zp3 zresv).
  { split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity|]; lia]]]|]. split.
    { constructor.
      - exact ART1. - exact MI1. - exact STK1. - exact LOW. - unfold USTACK_TOP in *; lia. - clear - AL; Z.div_mod_to_equations; lia. - lia. - exact LV. - exact FRM0.
      - apply (zsh_munch bsegs _ m m1 (dl_S L) 14 ZSH MU1). cbn [disjoint_from]. lia.
      - exact FRS.
      - apply (LIB_A_of_munch m m1 [(lo, sp_)]); [exact LIBm| exact MU1|]. intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. cbn [outside]. lia. }
    split; [intros a Ha Ho; apply MU1; unfold slow_W in Ho; cbn [outside] in Ho |- *; lia|].
    split; [exact WM1|]. split; [exact FR1|]. split.
    { apply (DST_agree haI bsegs m m1 L d ST). eapply (ag_blocks_munch haI); [exact LAY| exact MU1| ..]; cbn [disjoint_from]; lia. }
    split.
    { pose proof (rw_cells_bound bsegs m _ _ ZS) as ZB. apply (rw_cells_agree bsegs m m1 _ _ ZS). revert ZB.
      unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. intros ZB.
      eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
    split; [| split; [exact RMd|]].
    { eapply dout_agree; [exact DOUT| exact (unbox _ RMd)|]. eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
    unfold din in *. apply (bytes_at_agree bsegs m m1 _ _ DIN). rewrite zb8_length. fold (zlength inp).
    destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
    pose proof (dio_full_of _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
    destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _]. pose proof NI0 as NI0'.
    eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; unfold zlength, io_low in *; lia]. }

  assert (LA0 : 0 <= ds_lookahead d).
  { revert LOK. destruct (lz_fuel d) as [|f0]; [intros []|]. intros LOK. rewrite loop_ok_S in LOK. destruct LOK as [(LA & _) _]. lia. }
  assert (LED0 : ledgerW (3 * za_W d) 0 d)
    by (apply ledgerW_init; [exact (proj1 AIN)| exact MA0| apply za_W_nonneg; [exact SN0| exact LA0| exact (proj1 AIN)| exact MA0]]).
  pose proof (wpre_budget d (fast_forced d flush)) as CB0.
  pose proof (loop_forced_range (deflate_fast_loop (lz_fuel d) d flush) tail_st flush) as FOR.
  refine (fastA_loop RT AF HFW TRFBLK FLP Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 m
            (ZA_FAST_COSTG d flush) (3 * za_W d) (fast_forced d flush) FDO MST DEPTH G_LOS G_SPH LAY BEL IO AL INO ONO HFL CRED CB0 (proj1 FOR)
            (lz_fuel d) T Σ 0 d C0 WRAP0 SYE LOK TSAFE FBS0 LFE0 TFE0 (P.Z_slow_kit.box _ ROOM) LED0 (Z.le_refl _) _
            y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y21 y23 y24 y28 y29 y30 y31 F (mkFc fc FCZ) m1 j32 j176 j192 zp1 zp2 zp3 zresv c1 SINV _).
  -
    intros Σ' k' LK.
    apply (fastA_epig RT AF Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 m MST DEPTH G_LOS G_SPH T Σ'
             (Z.min (za_wpost d (fst (fast_res flush (lz_fuel d) d)) (fast_forced d flush)) (ZA_FAST_COSTG d flush)) k' _ _ (ret_cost _ _ _ _ LK)).
    intros c' Hc'. apply Hk. first [exact Hc'| rewrite (unsigned_lit sp_) by lia; exact Hc'| rewrite (unsigned_lit sp_) in Hc' by lia; exact Hc'].
  - unfold fastRA. unfold FA_HEAD, fastRA in Hc1'. first [exact Hc1'| rewrite (unsigned_lit sp_) in Hc1' by lia; exact Hc1'| rewrite (unsigned_lit sp_) by lia; exact Hc1'].
Qed.
End THM.
