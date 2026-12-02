(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_frame Zg_slow_frame Zg_fast_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefDeflSafeW RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 DeflateOverlay RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit Zlib_iface Zh_kit ZA_kit ZA_env Z_dimgA Z_defl_iface Z_trees_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_slowA_defs Z_slowA_kit2 Z_slowA_ledger Zg_defl_ifaceA Zg_slowA_ledger Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_Model DAA_HfModel DAA_RlModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Iface DAB_HfDefs DAB_HfFe DAB_FbKit DAB_HfFbC DAB_RlDefs DAB_RlKit DAB_RlPro DAB_RlFillw
  DAB_RlFill DAB_RlScan DAB_RlMatch DAB_RlLit DAB_RlFe DAB_RlFbKit DAB_RlFbA DAB_RlTail DAB_RlFbC DAB_RlFbD DAB_RlEpi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require RefDeflSafeLF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

(** ** The image-free lemmas (projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzDAA/DAA_RlTop.v), B-suffixed *)

Lemma SNE_rl_fillB : forall X fl, ds_sym_next (fst (rl_fill X fl)) = ds_sym_next X /\ ds_sym_end (fst (rl_fill X fl)) = ds_sym_end X.
Proof.
  intros X fl. unfold rl_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ <=? _); [| split; reflexivity].
  cbv zeta. destruct (_ && _); [|destruct (_ =? 0)]; cbn [fst]; decompose [and] K; split; assumption.
Qed.

Lemma W_rl_fillB : forall X fl, za_W (fst (rl_fill X fl)) = za_W X /\ ds_match_available (fst (rl_fill X fl)) = ds_match_available X.
Proof.
  intros X fl. unfold rl_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ <=? _); [| split; reflexivity].
  destruct K as (_ & _ & _ & _ & _ & _ & _ & K8 & _ & _ & _ & _ & _ & K14 & _ & _ & _ & _ & _ & _ & K21).
  cbv zeta. destruct (_ && _); [|destruct (_ =? 0)]; cbn [fst]; (split; [unfold za_W; rewrite K8, K14; lia| exact K14]).
Qed.

Lemma AI_rl_fillB : forall X fl, (ds_lookahead X <= MAX_MATCH -> fw_wf 32768 32768 X) -> 0 <= cs_avail_in (ds_strm X) ->
  0 <= cs_avail_in (ds_strm (fst (rl_fill X fl))).
Proof.
  intros X fl FW A0. unfold rl_fill. destruct (Z.leb_spec (ds_lookahead X) MAX_MATCH) as [Hl|Hl]; [| exact A0].
  pose proof (fill_window_facts 32768 32768 X (FW Hl) ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia)) as F.
  cbv zeta in F. destruct F as (HW' & _). pose proof (wf_ai _ _ _ HW') as AI.
  cbv zeta. destruct (_ && _); [|destruct (_ =? 0)]; cbn [fst]; lia.
Qed.

Lemma W_tlit1RB : forall X, za_W (tlit1 X) = za_W X.
Proof.
  intros X. assert (E : ds_sym_next (tlit1 X) = ds_sym_next X + 3) by reflexivity.
  rewrite (za_W_sym3 X _ E).
  assert (E2 : ds_lookahead (tlit1 X) = ds_lookahead X - 1) by reflexivity.
  assert (E3 : cs_avail_in (ds_strm (tlit1 X)) = cs_avail_in (ds_strm X)) by reflexivity.
  assert (E4 : ds_match_available (tlit1 X) = ds_match_available X) by reflexivity.
  rewrite E2, E3, E4. lia.
Qed.
Lemma AI_tlit1RB : forall X, cs_avail_in (ds_strm (tlit1 X)) = cs_avail_in (ds_strm X). Proof. reflexivity. Qed.
Lemma MA_tlit1RB : forall X, ds_match_available (tlit1 X) = ds_match_available X. Proof. reflexivity. Qed.
Lemma LA_tlit1RB : forall X, ds_lookahead (tlit1 X) = ds_lookahead X - 1. Proof. reflexivity. Qed.

Lemma W_set_mlB : forall X v, za_W (set_match_length X v) = za_W X.
Proof. intros X v. apply za_W_same; reflexivity. Qed.
Lemma W_rl_scanB : forall X, za_W (rl_scan X) = za_W X.
Proof. intros X. rewrite (rl_scan_ml X) at 1. apply W_set_mlB. Qed.
Lemma AI_rl_scanB : forall X, cs_avail_in (ds_strm (rl_scan X)) = cs_avail_in (ds_strm X).
Proof. intros X. rewrite (rl_scan_ml X) at 1. reflexivity. Qed.
Lemma MA_rl_scanB : forall X, ds_match_available (rl_scan X) = ds_match_available X.
Proof. intros X. rewrite (rl_scan_ml X) at 1. reflexivity. Qed.

Lemma SN_rdB : forall Y, ds_sym_next (rdist2 (rdist1 Y)) = ds_sym_next Y + 3. Proof. reflexivity. Qed.
Lemma LA_rdB : forall Y, ds_lookahead (rdist2 (rdist1 Y)) = ds_lookahead Y - ds_match_length Y. Proof. reflexivity. Qed.
Lemma AI_rdB : forall Y, cs_avail_in (ds_strm (rdist2 (rdist1 Y))) = cs_avail_in (ds_strm Y). Proof. reflexivity. Qed.
Lemma MA_rdB : forall Y, ds_match_available (rdist2 (rdist1 Y)) = ds_match_available Y. Proof. reflexivity. Qed.
Lemma W_rdB : forall Y, za_W (rdist2 (rdist1 Y)) = za_W Y + 1 - ds_match_length Y.
Proof. intros Y. rewrite (za_W_sym3 Y _ (SN_rdB Y)), LA_rdB, AI_rdB, MA_rdB. lia. Qed.

Lemma rwrapB_SF : forall s s', SF s' = SF s -> ds_wrap s' = ds_wrap s.
Proof. intros s s' E. unfold SF in E. congruence. Qed.

Lemma rwrapB_fbo : forall X last, ds_wrap (flush_block_only X last) = ds_wrap X.
Proof. intros X last. pose proof (RefDeflSafeLF.PF_fields _ _ (PF_fbo X last)) as (_ & (_ & _ & _ & _ & _ & _ & _ & Ew) & _). exact Ew. Qed.

Lemma rwrapB_fill_window : forall s, ds_wrap (fill_window s) = ds_wrap s.
Proof. intros s. pose proof (fw_rest_fill_window s) as R. unfold fw_rest in R. congruence. Qed.

Lemma rwrapB_rl_fill : forall X flush, ds_wrap (fst (rl_fill X flush)) = ds_wrap X.
Proof.
  intros X flush. unfold rl_fill. destruct (Z.leb_spec (ds_lookahead X) MAX_MATCH) as [E|NE]; [|reflexivity]. cbv zeta.
  destruct (_ && _); [|destruct (_ =? 0)]; cbn [fst]; apply rwrapB_fill_window.
Qed.

Lemma rwrapB_rbody : forall X flush, ds_wrap (fst (deflate_rle_body X flush)) = ds_wrap X.
Proof.
  intros X flush. rewrite <- (rwrapB_rl_fill X flush). rewrite rle_body_eq.
  destruct (snd (rl_fill X flush)); cbn [fst]; [reflexivity|]. set (X1 := fst (rl_fill X flush)). clearbody X1.
  rewrite st_bflush_fst.
  assert (E7 : ds_wrap (fst (rl_tally (rl_scan X1))) = ds_wrap X1)
    by (rewrite (rwrapB_SF _ _ (SF_rl_tally (rl_scan X1))); exact (rwrapB_SF _ _ (SF_rl_scan X1))).
  destruct (snd (rl_tally (rl_scan X1))); [rewrite rwrapB_fbo|]; exact E7.
Qed.

Lemma rwrapB_break_rng : forall ws hs X flush, (ds_lookahead X <= MAX_MATCH -> fw_wf ws hs X) ->
  snd (deflate_rle_body X flush) = LBreak -> 0 <= ds_wrap X <= 2.
Proof.
  intros ws hs X flush FW B. destruct (Z.leb_spec (ds_lookahead X) MAX_MATCH) as [E|NE]; [exact (wf_wrap _ _ _ (FW E))|].
  exfalso. revert B. rewrite rle_body_eq. unfold rl_fill.
  replace (ds_lookahead X <=? MAX_MATCH) with false by (symmetry; apply Z.leb_gt; exact NE).
  cbn [fst snd]. destruct (snd (rl_tally (rl_scan X))).
  - rewrite hf_bflush_true. cbn [snd]. destruct (_ =? 0); discriminate.
  - unfold st_bflush. cbn [snd]. discriminate.
Qed.

(** zlib 1.4's FLUSH_BLOCK(s, 1) answer with wrap <> 0: the model's ([DAB_HfFbC.fin_codeB], as DAB_HfTop.hfin_codeB_wrap) *)
Lemma rfin_codeB_wrap : forall Y, 0 < ds_wrap Y <= 2 -> fin_codeB Y = if cs_avail_out (ds_strm Y) =? 0 then 2 else 3.
Proof.
  intros Y W. unfold fin_codeB. destruct (cs_avail_out (ds_strm Y) =? 0); [|reflexivity].
  replace (ds_wrap Y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite orb_true_r. reflexivity.
Qed.

Section RLEG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem) (j0 : list byte) (BUD BW FO : Z).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_HR_STACK <= sp_.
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

Local Notation RI := (RINVB RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKB' := (RKB RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKB9' := (RKB9 RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKS' := (RKS RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKBret' := (RKBret RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKBk' := (RKBk RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKBt' := (RKBt RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKDB' := (RKDB RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation ROOM s := (Box (le (OUT s) (length rest0))).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Local Ltac rinvb_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUTd & ROOMd & DIN);
  pose proof (de_live _ _ _ _ _ _ ENV) as LV; pose proof (de_low _ _ _ _ _ _ ENV) as LOW;
  pose proof (RINVB_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 SPH ONO _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVRB_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 _ _ _ _ _ _ _ _ SINV) as W0.

Local Notation ROW W SINV :=
  (RINVB_of_WINVRB RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 LOS SPH LAY BEL IO ONO
     _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W) (only parsing).

(** the match site [RB_MATCH_T], a3 = match_length (the scan's exit with a run of 3 or more) *)
Definition RKMB (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x10 x11 x12 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    RI Σc k X m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (rleRB L sp_ x1 gp (wz TP_A) x5 x10 x11 x12 (wz (ds_match_length X)) x14 x15 x16 x17
                              (wz (Z.shiftr (dl_As L + 96) 3)) x26 x29 x30 x31)
                        F (wz RB_MATCH_T) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

(** the post "the continuation at this state" *)
Definition KQ (T : TSet) (Σc : rts RT) : machine_state -> Prop := fun ms => forall c, ASTA RT Σc PMc (eq ms) c -> rz bsegs c T.

Lemma KQ_close : forall T Σc ms0 c, evt bsegs (KQ T Σc) ms0 -> ASTA RT Σc PMc (eq ms0) c -> rz bsegs c T.
Proof.
  intros T Σc ms0 c W Hc. walk_cps W c Hc Σc MST.
  intros c1 Hc1. destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & HQ & Hc1'). exact (HQ c1 Hc1').
Qed.

Lemma room_OUT : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma RKB_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> RKB' T Σc k pc X) -> RKB' T Σc k pc X.
Proof.
  intros T Σc k pc X H. unfold RKB.
  intros x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  exact (H (proj1 SINV) x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc).
Qed.
Lemma RKB9_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> RKB9' T Σc k pc X) -> RKB9' T Σc k pc X.
Proof.
  intros T Σc k pc X H. unfold RKB9.
  intros x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  exact (H (proj1 SINV) x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc).
Qed.
Lemma RKBt_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> RKBt' T Σc k pc X) -> RKBt' T Σc k pc X.
Proof.
  intros T Σc k pc X H. unfold RKBt.
  intros x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  exact (H (proj1 SINV) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc).
Qed.
Lemma RKDB_za : forall T Σc k X, (za_same RT Σ0 Σc k -> RKDB' T Σc k X) -> RKDB' T Σc k X.
Proof.
  intros T Σc k X H. unfold RKDB.
  intros x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  exact (H (proj1 SINV) x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc).
Qed.

(* a full block inside the loop: W pays it *)
Lemma cred_flushR : forall Σc k X Y, za_same RT Σ0 Σc k -> ledgerW BW k X -> 16383 <= za_W X ->
  0 <= cs_avail_in (ds_strm Y) -> 0 <= ds_match_available Y -> za_W Y + 16383 <= za_W X ->
  ZA_TRFB_COST <= rt_credit RT Σc /\ ledgerW BW (k + ZA_TRFB_COST) Y.
Proof.
  intros Σc k X Y SAME LED WX AY MY EY. split.
  - apply (credit_of_same RT Σ0 Σc BUD k SAME CR0). apply (ledgerW_credit BW BUD k X LED); [lia| exact WX].
  - exact (ledgerW_flush BW k X Y LED WX AY MY EY).
Qed.

(** ** the stages: each walk piece closed at the continuation of each of its exits *)

Lemma stage_litR : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  trip_inv Y -> 1 <= ds_lookahead Y -> ds_w_size Y = 32768 -> ds_lit_bufsize Y = 16384 ->
  (ds_sym_next Y + 3 <> ds_sym_end Y -> RKB' T Σc k RB_HEAD (tlit1 Y)) ->
  (ds_sym_next Y + 3 = ds_sym_end Y -> RKB9' T Σc k RB_FBA (tlit1 Y)) ->
  RKB9' T Σc k RB_LIT Y.
Proof.
  intros T Σc k Y SV LA1 WS LBS KH KA.
  unfold RKB9. intros x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc. rinvb_open SINV.
  pose proof LO as LO'. unfold ZA_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQ_close T Σc _ c _ Hc).
  apply (rleB_lit RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQ T Σc) m Y x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 SV LA1 WS LBS).
  - intros NE. unfold ERHB. intros y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y25 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KH NE y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y25 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
  - intros EQ. unfold ERB9. intros y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KA EQ y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
Qed.

(** the match test with a run under 3: on to the literal *)
Lemma stage_mtestR : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  0 <= ds_match_length Y < 3 -> RKB9' T Σc k RB_LIT Y -> RKB9' T Σc k RB_MATCH Y.
Proof.
  intros T Σc k Y ML KL.
  unfold RKB9. intros x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc. rinvb_open SINV.
  pose proof LO as LO'. unfold ZA_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQ_close T Σc _ c _ Hc).
  apply (rleB_mtest RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQ T Σc) m Y x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 ML).
  unfold ERB9. intros y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
  apply evt_done. intros c1 Hc1.
  exact (KL y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
Qed.

Lemma stage_matchR : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  trip_inv Y -> 3 <= ds_match_length Y -> ds_match_length Y <= ds_lookahead Y -> ds_strstart Y + ds_match_length Y <= 65536 ->
  ds_w_size Y = 32768 -> ds_lit_bufsize Y = 16384 ->
  (ds_sym_next Y + 3 <> ds_sym_end Y -> RKB' T Σc k RB_HEAD (rdist2 (rdist1 Y))) ->
  (ds_sym_next Y + 3 = ds_sym_end Y -> RKB9' T Σc k RB_FBA (rdist2 (rdist1 Y))) ->
  RKMB T Σc k Y.
Proof.
  intros T Σc k Y SV ML3 MLLA SSML WS LBS KH KA.
  unfold RKMB. intros x1 x5 x10 x11 x12 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc. rinvb_open SINV.
  pose proof LO as LO'. unfold ZA_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WS in Rsl. rewrite LBS in Rsn.
  refine (KQ_close T Σc _ c _ Hc).
  apply (rleB_dist1 RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQ T Σc) m Y x1 x5 x10 x11 x12 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 SV ML3 WS LBS).
  unfold KD1B. intros y1 y5 y10 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
  assert (EML : ds_match_length (rdist1 Y) = ds_match_length Y) by reflexivity.
  assert (ELA : ds_lookahead (rdist1 Y) = ds_lookahead Y) by reflexivity.
  assert (ESS : ds_strstart (rdist1 Y) = ds_strstart Y) by reflexivity.
  assert (ESN : ds_sym_next (rdist1 Y) = ds_sym_next Y + 3) by reflexivity.
  assert (ESE : ds_sym_end (rdist1 Y) = ds_sym_end Y) by reflexivity.
  assert (EDT : ds_dyn_dtree_fc (rdist1 Y) = ds_dyn_dtree_fc Y) by reflexivity.
  apply (rleB_dist2 RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQ T Σc) m (rdist1 Y) y1 y5 y10 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv AM W1).
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - rewrite EDT. exact Rdfc.
  - intros NE. unfold ERHB. intros u1 u5 u10 u11 u12 u13 u14 u15 u16 u17 u25 u26 u29 u30 u31 F2 fc2 m2 zr1 zr2 zr3 zrv W2.
    apply evt_done. intros c2 Hc2.
    exact (KH ltac:(lia) u1 u5 u10 u11 u12 u13 u14 u15 u16 u17 u25 u26 u29 u30 u31 F2 fc2 m2 zr1 zr2 zr3 zrv c2 (ROW W2 SINV) Hc2).
  - intros EQ. unfold ERB9. intros u1 u5 u10 u11 u12 u13 u14 u15 u16 u17 u26 u29 u30 u31 F2 fc2 m2 zr1 zr2 zr3 zrv W2.
    apply evt_done. intros c2 Hc2.
    exact (KA ltac:(lia) u1 u5 u10 u11 u12 u13 u14 u15 u16 u17 u26 u29 u30 u31 F2 fc2 m2 zr1 zr2 zr3 zrv c2 (ROW W2 SINV) Hc2).
Qed.

Lemma stage_scanR : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  trip_inv Y -> ds_w_size Y = 32768 -> 3 <= ds_lookahead Y <= 65536 -> (0 < ds_strstart Y -> ds_strstart Y + 258 < 65536) ->
  (ds_match_length (rl_scan Y) < 3 -> RKB9' T Σc k RB_MATCH (rl_scan Y)) ->
  (3 <= ds_match_length (rl_scan Y) -> RKMB T Σc k (rl_scan Y)) ->
  RKS' T Σc k (set_match_length Y 0).
Proof.
  intros T Σc k Y TI WS LA SSB KL KM.
  unfold RKS. intros x1 x5 x10 x11 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc. rinvb_open SINV.
  pose proof LO as LO'. unfold ZA_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQ_close T Σc _ c _ Hc).
  apply (rleB_scan RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQ T Σc) m Y x1 x5 x10 x11 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 TI WS LA SSB).
  - intros ML. unfold ERB9. intros y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KL ML y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
  - intros ML. unfold ERMB. intros y1 y5 y10 y11 y12 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KM ML y1 y5 y10 y11 y12 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
Qed.

Lemma stage_tailR : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  0 <= ds_sym_next X1 < 2^31 ->
  (flush = 4 -> RKBt' T Σc k RB_FBC (set_insert X1 0)) ->
  (flush <> 4 -> ds_sym_next X1 = 0 -> RKBret' T Σc k 1 (set_insert X1 0)) ->
  (flush <> 4 -> ds_sym_next X1 <> 0 -> RKDB' T Σc k (set_insert X1 0)) ->
  RKBk' T Σc k X1.
Proof.
  intros T Σc k X1 RSN KC KR KD.
  unfold RKBk. intros x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc. rinvb_open SINV.
  pose proof LO as LO'. unfold ZA_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQ_close T Σc _ c _ Hc).
  apply (rleB_tail RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQ T Σc) m X1 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 RSN ltac:(lia)).
  - intros F4. unfold ERBt. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KC F4 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
  - intros F4 S0. unfold ERBe.
    intros y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KR F4 S0 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1
             (ROW W1 SINV) Hc1).
  - intros F4 S1. unfold ERBd. intros y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KD F4 S1 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
Qed.

(** ** the loop *)

Lemma rleB_siteA : forall (T : TSet) (Σc : rts RT) (k : Z) (X7 : deflate_state),
  SCFGg inp X7 -> flush_ok X7 0 -> fb_entry X7 0 -> ROOM (flush_block_only X7 0) -> ds_sym_next X7 = 49149 -> 0 <= ds_lookahead X7 ->
  ledgerW BW k X7 ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> retW BW FO k' (flush_block_only X7 0) -> RKBret' T Σ' k' 0 (flush_block_only X7 0)) ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> ledgerW BW k' (flush_block_only X7 0) ->
                 ds_sym_end (flush_block_only X7 0) = ds_sym_end X7 -> RKB' T Σ' k' RB_HEAD (flush_block_only X7 0)) ->
  RKB9' T Σc k RB_FBA X7.
Proof.
  intros T Σc k X7 C FOK FE RM SN LA LED K0 K1.
  assert (S3 : ds_sym_next X7 / 3 = 16383) by (rewrite SN; reflexivity).
  assert (WX : 16383 <= za_W X7) by (pose proof (ledgerW_low _ _ _ LED); lia).
  assert (AY : 0 <= cs_avail_in (ds_strm (flush_block_only X7 0))) by (rewrite AI_fbo; exact (ledgerW_ai _ _ _ LED)).
  assert (MY : 0 <= ds_match_available (flush_block_only X7 0)) by (rewrite (proj2 (LA_fbo X7 0)); exact (ledgerW_ma _ _ _ LED)).
  assert (EY : za_W (flush_block_only X7 0) + 16383 <= za_W X7) by (rewrite W_fbo, S3; lia).
  apply RKB9_za. intros SAME. destruct (cred_flushR Σc k X7 _ SAME LED WX AY MY EY) as (CRED & LED').
  apply (rleB_fbA RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 FDO MST LO LOS SPH LAY BEL IO AL INO ONO
           T Σc k X7 FOK FE (g_lbs _ _ C) (g_ws _ _ C) (g_aout _ _ C) (room_OUT _ RM) CRED).
  - intros Σ' A0. exact (K0 Σ' _ A0 (ledgerW_ret _ _ _ _ LED' FO0)).
  - intros Σ' A0. apply (K1 Σ' _ A0); [exact LED'| apply SE_flush_block_only].
Qed.

(** after the tally (literal or match) of state Z2 into T7: back to the head, or the flush site *)
Lemma rle_after_tallyB : forall (T : TSet) (Σ' : rts RT) (k : Z) (Z2 T7 : deflate_state),
  SCFGg inp T7 -> ds_sym_next T7 = ds_sym_next Z2 + 3 -> ds_sym_end T7 = ds_sym_end Z2 -> ds_sym_end Z2 = 49149 ->
  0 <= ds_lookahead T7 -> ledgerW BW k T7 ->
  (ds_sym_next Z2 + 3 = ds_sym_end Z2 -> flush_ok T7 0) ->
  (ds_sym_next Z2 + 3 = ds_sym_end Z2 -> fb_entry T7 0) ->
  ROOM (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2))) ->
  (forall Σ'' k', snd (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2)) = LCont ->
     ledgerW BW k' (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2))) ->
     ds_sym_end (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2))) = 49149 ->
     RKB' T Σ'' k' RB_HEAD (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2)))) ->
  (forall Σ'' k' bs, snd (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2)) = LRet bs ->
     retW BW FO k' (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2))) ->
     RKBret' T Σ'' k' (bs_code bs) (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2)))) ->
  (ds_sym_next Z2 + 3 <> ds_sym_end Z2 -> RKB' T Σ' k RB_HEAD T7) /\ (ds_sym_next Z2 + 3 = ds_sym_end Z2 -> RKB9' T Σ' k RB_FBA T7).
Proof.
  intros T Σ' k Z2 T7 C7 SN7 SE7 SYE LA7 LED FOK FE RM KC KR. split.
  - intros NE. replace (ds_sym_next Z2 + 3 =? ds_sym_end Z2) with false in KC by (symmetry; apply Z.eqb_neq; exact NE).
    rewrite st_bflush_false, hf_fst, hf_snd in KC.
    apply (KC Σ' k eq_refl); [exact LED| rewrite SE7; exact SYE].
  - intros EQ. replace (ds_sym_next Z2 + 3 =? ds_sym_end Z2) with true in RM, KC, KR by (symmetry; apply Z.eqb_eq; exact EQ).
    specialize (FOK EQ). specialize (FE EQ). rewrite hf_bflush_true in RM, KC, KR. rewrite hf_fst in RM, KC, KR. rewrite hf_snd in KC, KR.
    apply (rleB_siteA T Σ' k T7 C7 FOK FE RM); [lia| exact LA7| exact LED| |].
    + intros Σ'' k' A0 LK. rewrite A0 in KR. exact (KR Σ'' k' need_more eq_refl LK).
    + intros Σ'' k' A0 LED' SE'. replace (cs_avail_out (ds_strm (flush_block_only T7 0)) =? 0) with false in KC
        by (symmetry; apply Z.eqb_neq; exact A0).
      apply (KC Σ'' k' eq_refl LED'). rewrite SE', SE7. exact SYE.
Qed.

Lemma rleB_trip : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGg inp X -> ds_sym_end X = 49149 -> rle_trip_ok 32768 32768 X flush -> ROOM (fst (deflate_rle_body X flush)) ->
  ledgerW BW k X -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 -> rtrip_fe X flush ->
  (forall Σ' k', snd (deflate_rle_body X flush) = LCont -> ledgerW BW k' (fst (deflate_rle_body X flush)) ->
                 ds_sym_end (fst (deflate_rle_body X flush)) = 49149 -> RKB' T Σ' k' RB_HEAD (fst (deflate_rle_body X flush))) ->
  (forall Σ' k', snd (deflate_rle_body X flush) = LBreak -> ledgerW BW k' (fst (deflate_rle_body X flush)) ->
                 ds_sym_end (fst (deflate_rle_body X flush)) = 49149 -> RKBk' T Σ' k' (fst (deflate_rle_body X flush))) ->
  (forall Σ' k' bs, snd (deflate_rle_body X flush) = LRet bs -> retW BW FO k' (fst (deflate_rle_body X flush)) ->
                    RKBret' T Σ' k' (bs_code bs) (fst (deflate_rle_body X flush))) ->
  RKB' T Σc k RB_HEAD X.
Proof.
  intros T Σc k X C SYE TOK RM LED RBS TFE KC KB KR. pose proof TOK as (RLA & FW & RLA1 & HOK).
  destruct (rl_fill_frameg inp X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cain Caout Ctie].
  destruct (SNE_rl_fillB X flush) as [F1 F2].
  assert (LED1 : ledgerW BW k (fst (rl_fill X flush))).
  { destruct (W_rl_fillB X flush) as [WF MF]. apply (ledgerW_step _ _ _ _ LED).
    - exact (AI_rl_fillB X flush FW (ledgerW_ai _ _ _ LED)).
    - rewrite MF. exact (ledgerW_ma _ _ _ LED).
    - rewrite WF. lia. }
  apply RKB_za. intros SAME.
  assert (CRc : 0 <= rt_credit RT Σc).
  { pose proof (ledgerW_kle BW BUD k X LED ltac:(lia)). pose proof (ledgerW_k _ _ _ LED). pose proof (za_same_credit RT Σ0 Σc k SAME). lia. }
  unfold rtrip_fe in TFE.
  apply (rleB_fill RT AF HFW Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 FDO MST LO LOS SPH LAY BEL IO AL INO ONO HFL
           T Σc k X RLA FW RLA1 Cain Ctie CRc RBS).
  - (* need_more *)
    intros Σ' X1 EF.
    assert (ES : deflate_rle_body X flush = (X1, LRet need_more)) by (rewrite rle_body_eq, EF; reflexivity).
    rewrite ES in KR. rewrite hf_fst, hf_snd in KR. rewrite EF, hf_fst in LED1.
    exact (KR Σ' k need_more eq_refl (ledgerW_ret _ _ _ _ LED1 FO0)).
  - (* the break *)
    intros Σ' X1 EF.
    assert (ES : deflate_rle_body X flush = (X1, LBreak)) by (rewrite rle_body_eq, EF; reflexivity).
    rewrite ES in KB. rewrite hf_fst, hf_snd in KB. rewrite EF in F1, F2, LED1. rewrite hf_fst in F1, F2, LED1.
    apply (KB Σ' k eq_refl); [exact LED1| rewrite F2; exact SYE].
  - (* lookahead under 3: the literal, no scan *)
    intros Σ' X1 EF LA3.
    assert (ES : deflate_rle_body X flush = st_bflush (fst (rl_tally (rl_scan X1))) (snd (rl_tally (rl_scan X1))))
      by (rewrite rle_body_eq, EF; reflexivity).
    rewrite EF in HOK, CF1, F1, F2, LED1, TFE. cbn [fst snd] in HOK, CF1, F1, F2, LED1, TFE. specialize (HOK eq_refl). specialize (TFE eq_refl).
    cbv zeta in HOK.
    destruct HOK as (TI1 & RLA1' & _ & TI2 & _ & FOK).
    assert (RS : rl_scan X1 = set_match_length X1 0) by (apply rl_scan_short; left; unfold MIN_MATCH; lia).
    rewrite RS in ES, TI2, FOK, TFE.
    rewrite (rl_tally_lit (set_match_length X1 0) ltac:(unfold MIN_MATCH; cbn; lia)) in ES, FOK, TFE. cbn [fst snd] in FOK, TFE.
    rewrite ES in RM, KC, KR. clear ES KB.
    pose proof (SCFGg_SF _ _ _ (SF_tlit1 _) (SCFGg_set_ml inp X1 0 CF1)) as C7.
    assert (LED7 : ledgerW BW k (tlit1 (set_match_length X1 0))).
    { apply (ledgerW_step _ _ _ _ LED1).
      - rewrite AI_tlit1RB. exact (ledgerW_ai _ _ _ LED1).
      - rewrite MA_tlit1RB. exact (ledgerW_ma _ _ _ LED1).
      - rewrite W_tlit1RB, W_set_mlB. lia. }
    destruct (rle_after_tallyB T Σ' k (set_match_length X1 0) (tlit1 (set_match_length X1 0)) C7 eq_refl eq_refl
                ltac:(cbn [ds_sym_end set_match_length]; rewrite F2; exact SYE)
                ltac:(rewrite LA_tlit1RB; cbn [ds_lookahead set_match_length]; lia) LED7
                (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) (fun E => TFE (proj2 (Z.eqb_eq _ _) E)) RM KC KR) as [A1 A2].
    exact (stage_litR T Σ' k (set_match_length X1 0) TI2 ltac:(cbn [ds_lookahead set_match_length]; lia)
             (g_ws _ _ (SCFGg_set_ml inp X1 0 CF1)) (g_lbs _ _ (SCFGg_set_ml inp X1 0 CF1)) A1 A2).
  - (* the scan *)
    intros Σ' X1 EF LA3.
    assert (ES : deflate_rle_body X flush = st_bflush (fst (rl_tally (rl_scan X1))) (snd (rl_tally (rl_scan X1))))
      by (rewrite rle_body_eq, EF; reflexivity).
    rewrite EF in HOK, CF1, F1, F2, LED1, TFE. cbn [fst snd] in HOK, CF1, F1, F2, LED1, TFE. specialize (HOK eq_refl). specialize (TFE eq_refl).
    cbv zeta in HOK.
    destruct HOK as (TI1 & RLA1' & SSB & TI2 & MLB & FOK).
    rewrite ES in RM, KC, KR. clear ES KB.
    pose proof (SCFGg_SF _ _ _ (SF_rl_scan X1) CF1) as C2.
    assert (SE2 : ds_sym_end (rl_scan X1) = ds_sym_end X1) by (rewrite (rl_scan_ml X1) at 1; reflexivity).
    assert (LED2 : ledgerW BW k (rl_scan X1)).
    { apply (ledgerW_step _ _ _ _ LED1).
      - rewrite AI_rl_scanB. exact (ledgerW_ai _ _ _ LED1).
      - rewrite MA_rl_scanB. exact (ledgerW_ma _ _ _ LED1).
      - rewrite W_rl_scanB. lia. }
    pose proof (ti_ml _ TI2) as ML2.
    apply (stage_scanR T Σ' k X1 TI1 (g_ws _ _ CF1) ltac:(unfold MIN_MATCH in *; lia) ltac:(intros SS0; specialize (SSB ltac:(unfold MIN_MATCH; lia) SS0); unfold MAX_MATCH in SSB; lia)).
    + (* run under 3: the match test, then the literal *)
      intros SHORT.
      rewrite (rl_tally_lit (rl_scan X1) SHORT) in RM, KC, KR, FOK, TFE. cbn [fst snd] in FOK, TFE.
      pose proof (SCFGg_SF _ _ _ (SF_tlit1 _) C2) as C7.
      assert (LED7 : ledgerW BW k (tlit1 (rl_scan X1))).
      { apply (ledgerW_step _ _ _ _ LED2).
        - rewrite AI_tlit1RB. exact (ledgerW_ai _ _ _ LED2).
        - rewrite MA_tlit1RB. exact (ledgerW_ma _ _ _ LED2).
        - rewrite W_tlit1RB. lia. }
      destruct (rle_after_tallyB T Σ' k (rl_scan X1) (tlit1 (rl_scan X1)) C7 eq_refl eq_refl
                  ltac:(rewrite SE2, F2; exact SYE) ltac:(rewrite LA_tlit1RB, rl_scan_la; lia) LED7
                  (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) (fun E => TFE (proj2 (Z.eqb_eq _ _) E)) RM KC KR) as [A1 A2].
      apply (stage_mtestR T Σ' k (rl_scan X1) ltac:(unfold MIN_MATCH in SHORT; lia)).
      exact (stage_litR T Σ' k (rl_scan X1) TI2 ltac:(rewrite rl_scan_la; lia) (g_ws _ _ C2) (g_lbs _ _ C2) A1 A2).
    + (* a run: the match at distance 1 *)
      intros LONG.
      destruct (rl_tally_dist_eq (rl_scan X1) LONG) as [E1 E2].
      specialize (MLB LONG). rewrite rl_scan_la, rl_scan_ss in MLB.
      assert (CT : SCFGg inp (rdist2 (rdist1 (rl_scan X1)))) by (rewrite <- E1; exact (SCFGg_SF _ _ _ (SF_rl_tally _) C2)).
      rewrite E1, E2 in RM, KC, KR. rewrite E1, E2 in FOK. rewrite E1, E2 in TFE.
      assert (LED7 : ledgerW BW k (rdist2 (rdist1 (rl_scan X1)))).
      { apply (ledgerW_step _ _ _ _ LED2).
        - rewrite AI_rdB. exact (ledgerW_ai _ _ _ LED2).
        - rewrite MA_rdB. exact (ledgerW_ma _ _ _ LED2).
        - rewrite W_rdB. unfold MIN_MATCH in LONG. lia. }
      destruct (rle_after_tallyB T Σ' k (rl_scan X1) (rdist2 (rdist1 (rl_scan X1))) CT eq_refl eq_refl
                  ltac:(rewrite SE2, F2; exact SYE) ltac:(rewrite LA_rdB, rl_scan_la; lia) LED7
                  (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) (fun E => TFE (proj2 (Z.eqb_eq _ _) E)) RM KC KR) as [A1 A2].
      exact (stage_matchR T Σ' k (rl_scan X1) TI2 ltac:(unfold MIN_MATCH in LONG; lia) ltac:(rewrite rl_scan_la; lia) ltac:(rewrite rl_scan_ss; lia)
               (g_ws _ _ C2) (g_lbs _ _ C2) A1 A2).
Qed.

(* the tail: FLUSH_BLOCK(s, 1) at Z_FINISH, FLUSH_BLOCK(s, 0) when sym_next <> 0; both have forced = 1, so FO pays *)
Lemma rleB_tailall : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  SCFGg inp X1 -> 0 < ds_wrap X1 <= 2 ->
  ds_sym_end X1 = 49149 -> hr_tail_ok 32768 X1 flush -> htail_fe1 X1 flush -> ROOM (fst (huff_tailres X1 flush)) ->
  ledgerW BW k X1 -> tail_forced (set_insert X1 0) flush <= FO ->
  (forall Σ' k', retW BW FO k' (fst (huff_tailres X1 flush)) -> RKBret' T Σ' k' (bs_code (snd (huff_tailres X1 flush))) (fst (huff_tailres X1 flush))) ->
  RKBk' T Σc k X1.
Proof.
  intros T Σc k X1 C WR SYE (RSS & RSN & FOK & FOKD) (FEC & FED) RM LED TF KR.
  pose proof (SCFGg_set_insert inp X1 0 C) as CT.
  assert (WI : za_W (set_insert X1 0) = za_W X1) by (apply za_W_same; reflexivity).
  assert (WT : forall last, za_W (flush_block_only (set_insert X1 0) last) <= za_W X1).
  { intros last. rewrite W_fbo, WI. change (ds_sym_next (set_insert X1 0)) with (ds_sym_next X1).
    pose proof (Z.div_pos (ds_sym_next X1) 3 ltac:(lia) ltac:(lia)). lia. }
  assert (WRT : - 2 <= ds_wrap (set_insert X1 0) <= 2) by (change (ds_wrap (set_insert X1 0)) with (ds_wrap X1); lia).
  unfold huff_tailres in RM, KR.
  apply (stage_tailR T Σc k X1 RSN).
  -
    intros HF. specialize (FOK HF). specialize (FEC HF).
    rewrite (tail_forced_one (set_insert X1 0) flush (or_introl ltac:(unfold Z_FINISH; exact HF))) in TF.
    replace (deflate_tail (set_insert X1 0) flush) with (deflate_tail (set_insert X1 0) Z_FINISH) in RM, KR by (unfold Z_FINISH; rewrite HF; reflexivity).
    rewrite hf_tail_finish_eq in RM, KR. rewrite hf_fst in RM, KR. rewrite hf_snd in KR.
    destruct (ledgerW_tail BW FO BUD k X1 _ LED CB TF (WT 1)) as (KB & RT1).
    apply RKBt_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (rleB_fbC RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 FDO MST LO LOS SPH LAY BEL IO AL INO ONO
             T Σc k (set_insert X1 0) FOK FEC (g_lbs _ _ CT) (g_ws _ _ CT) (g_aout _ _ CT) WRT (room_OUT _ RM) CRED).
    intros Σ'. rewrite (rfin_codeB_wrap (flush_block_only (set_insert X1 0) 1) ltac:(rewrite rwrapB_fbo; exact WR)).
    destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 1)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; exact RT1.
  -
    intros NF S0.
    rewrite (deflate_tail_nf_eq (set_insert X1 0) flush ltac:(unfold Z_FINISH; exact NF)) in RM, KR.
    replace (ds_sym_next (set_insert X1 0) =? 0) with true in RM, KR by (symmetry; apply Z.eqb_eq; cbn [ds_sym_next set_insert]; exact S0). cbn [negb] in RM, KR.
    rewrite hf_fst in RM, KR. rewrite hf_snd in KR. cbn [bs_code] in KR.
    apply KR. apply ledgerW_ret; [| exact FO0].
    apply (ledgerW_step _ _ _ _ LED); [exact (ledgerW_ai _ _ _ LED)| exact (ledgerW_ma _ _ _ LED)| rewrite WI; lia].
  -
    intros NF S1. specialize (FOKD NF S1). specialize (FED NF S1).
    rewrite (tail_forced_one (set_insert X1 0) flush (or_intror ltac:(cbn [ds_sym_next set_insert]; exact S1))) in TF.
    rewrite (deflate_tail_nf_eq (set_insert X1 0) flush ltac:(unfold Z_FINISH; exact NF)) in RM, KR.
    replace (ds_sym_next (set_insert X1 0) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; cbn [ds_sym_next set_insert]; exact S1). cbn [negb] in RM, KR.
    rewrite hf_fst in RM, KR. rewrite hf_snd in KR.
    destruct (ledgerW_tail BW FO BUD k X1 _ LED CB TF (WT 0)) as (KB & RT1).
    apply RKDB_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (rleB_fbD RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 FDO MST LO LOS SPH LAY BEL IO AL INO ONO
             T Σc k (set_insert X1 0) FOKD FED (g_lbs _ _ CT) (g_ws _ _ CT) (g_aout _ _ CT) (room_OUT _ RM) CRED).
    intros Σ'. destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 0)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; exact RT1.
Qed.

Lemma rleB_loop : forall (f : nat) (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGg inp X -> ds_wrap X <> 0 ->
  ds_sym_end X = 49149 -> rle_loop_ok 32768 32768 f X flush -> rtail_safe flush f X ->
  rloop_fe f X flush -> rtail_fe flush f X -> rbs_ok f X flush -> ROOM (fst (rle_res flush f X)) ->
  ledgerW BW k X -> loop_forced (deflate_rle_loop f X flush) (fun s => set_insert s 0) flush <= FO ->
  (forall Σ' k', retW BW FO k' (fst (rle_res flush f X)) -> RKBret' T Σ' k' (bs_code (snd (rle_res flush f X))) (fst (rle_res flush f X))) ->
  RKB' T Σc k RB_HEAD X.
Proof.
  induction f as [|f IH]; intros T Σc k X C CW SYE LOK TS LFE TFE RBS RM LED TF HRET; [destruct LOK|].
  rewrite rle_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite rtail_safe_S in TS.
  rewrite rloop_fe_S in LFE. destruct LFE as [TRFE LFE]. rewrite rtail_fe_S in TFE. rewrite rbs_ok_S in RBS. destruct RBS as [RBS0 RBS].
  destruct (rbody_frameg inp X flush C TOK) as [C' O'].
  rewrite rle_res_S in RM, HRET. rewrite rl_loop_step in TF.
  remember (snd (deflate_rle_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply (rleB_trip T Σc k X C SYE TOK); [| exact LED| exact RBS0| exact TRFE| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_rres inp flush f _ C' LOK)| exact RM].
    + intros Σ' k' _ LED' SYE'.
      assert (CW' : ds_wrap (fst (deflate_rle_body X flush)) <> 0) by (rewrite rwrapB_rbody; exact CW).
      exact (IH T Σ' k' _ C' CW' SYE' LOK TS LFE TFE RBS RM LED' TF HRET).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs E'. rewrite ES in E'. discriminate.
  -
    apply (rleB_trip T Σc k X C SYE TOK); [| exact LED| exact RBS0| exact TRFE| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_htailres| exact RM].
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' _ LED' SYE'.
      assert (WR : 0 < ds_wrap (fst (deflate_rle_body X flush)) <= 2)
        by (rewrite rwrapB_rbody; pose proof (rwrapB_break_rng _ _ X flush (proj1 (proj2 TOK)) ES); lia).
      exact (rleB_tailall T Σ' k' _ C' WR SYE' TS TFE RM LED' TF HRET).
    + intros Σ' k' bs' E'. rewrite ES in E'. discriminate.
  -
    rewrite hf_fst, hf_snd in HRET. rewrite hf_fst in RM.
    apply (rleB_trip T Σc k X C SYE TOK RM LED RBS0 TRFE).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs' E' LK. rewrite ES in E'. injection E' as <-. exact (HRET Σ' k' LK).
Qed.
End RLEG.

Section THM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.

Theorem deflate_rle_proofA : deflate_rle_cpsA RT.
Proof.
  unfold deflate_rle_cpsA.
  intros until lo. intros FDO MST -> -> -> [ZS ST] DIN TIE DOUT ENV DEPTH CRED BEL IO INO ONO SAFE RFE RBS HFL WRP WS HS LBS SYE SN0 MA0 AIN RAO ROOM FRM.
  intros T c Hc Hk.
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP AL SP0 LV FRM0 ZSH FRS LIBm].
  pose proof DEPTH as DEPTH0. unfold ZA_HR_STACK, RT_STACK in DEPTH0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). clearbody sp_. subst sp.
  pose proof (st_lay _ _ _ _ _ _ ST) as LAY. pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof BEL as BEL'. below_openA BEL'.

  destruct (rle_safe_open d flush SAFE WS HS) as (DW & LOK & TSAFE).
  destruct RFE as (LFE & TFE).
  assert (C0 : SCFGg inp d) by (constructor; [assumption| assumption| assumption| exact (proj2 AIN)| assumption| assumption]).
  rewrite deflate_rle_res in ROOM, Hk.
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_rres inp flush (lz_fuel d) d C0 LOK)| exact ROOM]. }

  pose proof (rleB_pro L flush lo sp_ gp (wz TP_A) m G_LO G_LOS G_SPH LAY BEL ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                ST0 MI0 (af_client_consts RT AF Σ m ART0)) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1)
    as (ms1 & (m1 & j0 & y1 & y5 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y25 & y26 & y29 & y30 & y31 & -> & MU1 & WM1 & MI1 & STK1 & FR1) & Hc1').
  clear Hc1.

  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 [(lo, sp_)] lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS).
  assert (SINV : RINVB RT Σ L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m j0 Σ 0 d m1 zp1 zp2 zp3 zresv).
  { split; [repeat split; try reflexivity; lia|]. split.
    { constructor.
      - exact ART1. - exact MI1. - exact STK1. - exact LOW. - unfold USTACK_TOP in *; lia. - clear - AL; Z.div_mod_to_equations; lia. - lia. - exact LV. - exact FRM0.
      - apply (zsh_munch bsegs _ m m1 (dl_S L) 14 ZSH MU1). cbn [disjoint_from]. lia.
      - exact FRS.
      - apply (LIB_A_of_munch m m1 [(lo, sp_)]); [exact LIBm| exact MU1|]. intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. cbn [outside]. lia. }
    split; [intros a Ha Ho; apply MU1; unfold slow_W in Ho; cbn [outside] in Ho |- *; lia|].
    split; [exact WM1|]. split; [unfold FRRB; exact FR1|]. split.
    { apply (DST_agree haI bsegs m m1 L d ST). eapply (ag_blocks_munch haI); [exact LAY| exact MU1| ..]; cbn [disjoint_from]; lia. }
    split.
    { pose proof (rw_cells_bound bsegs m _ _ ZS) as ZB. apply (ZG_dview.rw_cells_agree bsegs m m1 _ _ ZS). revert ZB.
      unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. intros ZB.
      eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
    split; [| split; [exact RMd|]].
    { eapply dout_agree; [exact DOUT| exact (unbox _ RMd)|]. eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
    unfold din in *. apply (ZG_dview.bytes_at_agree bsegs m m1 _ _ DIN). rewrite zb8_length. fold (zlength inp).
    destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
    pose proof (dio_full_of _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
    pose proof (fi_ni _ _ _ _ _ _ IO') as NI0. pose proof (fi_io _ _ _ _ _ _ IO') as SEPio. pose proof (fi_is _ _ _ _ _ _ IO') as SEPis. pose proof (fi_iw _ _ _ _ _ _ IO') as SEPiw. pose proof (fi_ip _ _ _ _ _ _ IO') as SEPip. pose proof (fi_ih _ _ _ _ _ _ IO') as SEPih. pose proof (fi_ib _ _ _ _ _ _ IO') as SEPib. pose proof (fi_iS _ _ _ _ _ _ IO') as SEPiS. pose proof NI0 as NI0'.
    eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; unfold zlength, io_low in *; lia]. }

  assert (LA0 : 0 <= ds_lookahead d).
  { revert LOK. destruct (lz_fuel d) as [|f0]; [intros []|]. intros LOK. rewrite rle_loop_ok_S in LOK. destruct LOK as [(LA & _) _]. lia. }
  assert (LED0 : ledgerW (3 * za_W d) 0 d)
    by (apply ledgerW_init; [exact (proj1 AIN)| exact MA0| apply za_W_nonneg; [exact SN0| exact LA0| exact (proj1 AIN)| exact MA0]]).
  pose proof (wpre_budget d (rle_forced d flush)) as CB0.
  pose proof (loop_forced_range (deflate_rle_loop (lz_fuel d) d flush) (fun s => set_insert s 0) flush) as FOR.
  refine (rleB_loop RT AF HFW TRFBLK FLP Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m j0
            (ZA_RLE_COSTG d flush) (3 * za_W d) (rle_forced d flush) FDO MST DEPTH G_LOS G_SPH LAY BEL IO AL INO ONO HFL CRED CB0 (proj1 FOR)
            (lz_fuel d) T Σ 0 d C0 WRP SYE LOK TSAFE LFE TFE RBS (P.Z_slow_kit.box _ ROOM) LED0 (Z.le_refl _) _
            y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y25 y26 y29 y30 y31 F (mkFc fc FRM) m1 zp1 zp2 zp3 zresv c1 SINV _).
  -
    intros Σ' k' LK.
    apply (rleB_epig RT AF Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m j0 MST DEPTH G_LOS G_SPH T Σ'
             (Z.min (za_wpost d (fst (rle_res flush (lz_fuel d) d)) (rle_forced d flush)) (ZA_RLE_COSTG d flush)) k' _ _ (ret_cost _ _ _ _ LK)).
    intros c' Hc'. apply Hk. first [exact Hc'| rewrite (unsigned_lit sp_) by lia; exact Hc'| rewrite (unsigned_lit sp_) in Hc' by lia; exact Hc'].
  - unfold rleRB. unfold RB_HEAD, rleRB in Hc1'. first [exact Hc1'| rewrite (unsigned_lit sp_) in Hc1' by lia; exact Hc1'| rewrite (unsigned_lit sp_) by lia; exact Hc1'].
Qed.
End THM.
