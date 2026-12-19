(** * GzUW.UW_Rl_top — deflate_rle (0x217f0) on gzio_fuzzer's patched UBSan link (U-B2 row 15,                 ,
    2026-10-22)

    The U twin of the plain lineage's GzDA.Rl_top: [deflate_rle_specgU] proves [UW_DA_Stmt.deflate_rle_stmtg] from
    the U kit's fill_window (the wrap-2 form, [UW_defl_iface.fill_window_stmtgW]), _tr_flush_block and _tr_flush_bits
    statements: the prologue (a 128-byte frame, [UW_Rl_defs.rleU_frame]: 8 bytes never written, dyn_dtree's address
    and its complement, s11 .. s0, ra; UBSan's alignment check on s), the loop by induction on the fuel
    ([rleU_loopg] over [UW_Rl_model.rle_res]), each trip by [rleU_tripg] (fill, the run scan, the literal or the
    distance-1 match, the flush site), the tail by [rleU_tailallg] and the epilogue [UW_Rl_kit.rleU_epi].
    The statement's [rbs_ok] gives block_start's range at each trip's start (fill_window's statement asks it) and after
    the trip's fill (the FLUSH_BLOCK sites' UBSan checks ask it; the scan, the tally and insert = 0 leave block_start
    alone: [bsU_*]).  _tr_flush_block's statement is the U lineage's fb_entry form ([tr_flush_block_stmtE]); the
    statement's [rle_fe] ([UW_Rl_fe.rfe_ok] at the fuel) gives the entry facts: [rtrip_fe] at each trip's tally, [rtail_fe1] at the
    tail. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model
  Z_slow_frame Z_slow_kit Z_ukit Zg_defl_iface Zg_slow_frame Zg_fast_model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 RefDeflSafeFB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import DA_Model Rl_scanm Rl_distm.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_defl_iface UW_DA_Stmt UW_Hf_model
  UW_Rl_fe UW_Rl_defs UW_Rl_kit UW_Rl_model UW_Rl_fill UW_Rl_lit UW_Rl_scan UW_Rl_match UW_Rl_fbA UW_Rl_fbB UW_Rl_fbC UW_Rl_tail.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma rlU_bflush_true : forall s,
  st_bflush s true = (flush_block_only s 0, if cs_avail_out (ds_strm (flush_block_only s 0)) =? 0 then LRet need_more else LCont).
Proof. intros s. unfold st_bflush, flush_block. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

Lemma rlU_tail_finish_eq : forall t,
  deflate_tail t Z_FINISH = (flush_block_only t 1, if cs_avail_out (ds_strm (flush_block_only t 1)) =? 0 then finish_started else finish_done).
Proof. intros t. unfold deflate_tail, flush_block. change (Z_FINISH =? Z_FINISH) with true. cbv iota zeta. destruct (_ =? 0); reflexivity. Qed.

(** pair projections as rewrites (as GzDA.Hf_top's [hf_fst] / [hf_snd]) *)
Lemma rlU_fst : forall {A B} (a : A) (b : B), fst (a, b) = a. Proof. reflexivity. Qed.
Lemma rlU_snd : forall {A B} (a : A) (b : B), snd (a, b) = b. Proof. reflexivity. Qed.

(** the scan only sets match_length *)
Lemma rlU_scan_ml : forall s, rl_scan s = set_match_length s (ds_match_length (rl_scan s)).
Proof.
  intros s. unfold rl_scan. cbv zeta.
  destruct (_ && _); [|reflexivity].
  destruct (rle_cmpk _ _ _ _) as [scan ok]. destruct ok; [|reflexivity].
  destruct (_ <? _); reflexivity.
Qed.
Lemma rlU_scan_la : forall s, ds_lookahead (rl_scan s) = ds_lookahead s. Proof. intros s. rewrite (rlU_scan_ml s) at 1. reflexivity. Qed.
Lemma rlU_scan_ss : forall s, ds_strstart (rl_scan s) = ds_strstart s. Proof. intros s. rewrite (rlU_scan_ml s) at 1. reflexivity. Qed.

Lemma rlU_tally_lit : forall s, ds_match_length s < MIN_MATCH -> rl_tally s = (tlit1 s, ds_sym_next s + 3 =? ds_sym_end s).
Proof.
  intros s H. unfold rl_tally. replace (MIN_MATCH <=? ds_match_length s) with false by (symmetry; apply Z.leb_gt; exact H).
  apply tally_lit_eq.
Qed.

(** block_start through a trip after its fill, and at the tail *)
Lemma bsU_scan : forall s, ds_block_start (rl_scan s) = ds_block_start s. Proof. intros s. rewrite (rlU_scan_ml s) at 1. reflexivity. Qed.
Lemma bsU_tlit1 : forall s, ds_block_start (tlit1 s) = ds_block_start s. Proof. intros s. reflexivity. Qed.
Lemma bsU_rdist : forall s, ds_block_start (rdist2 (rdist1 s)) = ds_block_start s. Proof. intros s. reflexivity. Qed.
Lemma bsU_set_ml : forall s v, ds_block_start (set_match_length s v) = ds_block_start s. Proof. intros s v. reflexivity. Qed.
Lemma bsU_set_insert : forall s v, ds_block_start (set_insert s v) = ds_block_start s. Proof. intros s v. reflexivity. Qed.

Section RLEGU.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtgW.
Hypothesis HTFBLK : tr_flush_block_stmtE.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HFL : 0 <= flush <= 5.

Local Notation RKq := (RKU L flush rest0 lo r fj F fc me).
Local Notation RKr := (RKretU L rest0 lo r fj F fc me).
Local Notation ROOM s := (Box (le (OUT s) (length rest0))).

Lemma room_OUTrU : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma rleU_siteA : forall (Q : machine_state -> Prop) (X7 : deflate_state),
  SCFGg inp X7 -> flush_ok X7 0 -> fb_entry X7 0 -> ROOM (flush_block_only X7 0) -> - 2 ^ 62 <= ds_block_start X7 ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> RKr Q 0 (flush_block_only X7 0)) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> RKq Q UR_HEAD (flush_block_only X7 0)) ->
  RKAU L flush rest0 lo r fj F fc me Q X7.
Proof.
  intros Q X7 C FOK FE RM BS K0 K1. pose proof (SCFGg_fbo _ _ _ C FOK) as CF.
  apply (rleU_fbA L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q X7);
    [exact FOK| exact FE| exact (g_lbs _ _ C)| exact (g_ws _ _ C)| exact (g_aout _ _ C)| exact (room_OUTrU _ RM)| exact BS|].
  apply (rleU_aout L flush inp rest0 lo r fj F fc me CTX); [exact (g_aout _ _ CF)| exact K1| exact K0].
Qed.

(** after the tally (literal or match) of state Z2 into T: back to the head, or the flush site *)
Lemma rleU_after_tally : forall (Q : machine_state -> Prop) (Z2 T : deflate_state),
  SCFGg inp T -> - 2 ^ 62 <= ds_block_start T -> fb_entry T 0 -> (ds_sym_next Z2 + 3 = ds_sym_end Z2 -> flush_ok T 0) ->
  ROOM (fst (st_bflush T (ds_sym_next Z2 + 3 =? ds_sym_end Z2))) ->
  (snd (st_bflush T (ds_sym_next Z2 + 3 =? ds_sym_end Z2)) = LCont -> RKq Q UR_HEAD (fst (st_bflush T (ds_sym_next Z2 + 3 =? ds_sym_end Z2)))) ->
  (forall bs, snd (st_bflush T (ds_sym_next Z2 + 3 =? ds_sym_end Z2)) = LRet bs -> RKr Q (bs_code bs) (fst (st_bflush T (ds_sym_next Z2 + 3 =? ds_sym_end Z2)))) ->
  (ds_sym_next Z2 + 3 <> ds_sym_end Z2 -> RKq Q UR_HEAD T) /\ (ds_sym_next Z2 + 3 = ds_sym_end Z2 -> RKAU L flush rest0 lo r fj F fc me Q T).
Proof.
  intros Q Z2 T CT BS FE FOK RM KC KR. split.
  - intros NE. replace (ds_sym_next Z2 + 3 =? ds_sym_end Z2) with false in KC by (symmetry; apply Z.eqb_neq; exact NE).
    exact (KC eq_refl).
  - intros EQ. replace (ds_sym_next Z2 + 3 =? ds_sym_end Z2) with true in RM, KC, KR by (symmetry; apply Z.eqb_eq; exact EQ).
    specialize (FOK EQ). rewrite rlU_bflush_true in RM, KC, KR. rewrite rlU_fst in RM, KC, KR. rewrite rlU_snd in KC, KR.
    apply rleU_siteA; [exact CT| exact FOK| exact FE| exact RM| exact BS| |].
    + intros A0. rewrite A0 in KR. exact (KR need_more eq_refl).
    + intros A0. replace (cs_avail_out (ds_strm (flush_block_only T 0)) =? 0) with false in KC
        by (symmetry; apply Z.eqb_neq; exact A0).
      exact (KC eq_refl).
Qed.

Lemma rleU_tripg : forall (Q : machine_state -> Prop) (X : deflate_state),
  SCFGg inp X -> rle_trip_ok 32768 32768 X flush -> bs_rng X -> bs_rng (fst (rl_fill X flush)) -> rtrip_fe X flush ->
  ROOM (fst (deflate_rle_body X flush)) ->
  (snd (deflate_rle_body X flush) = LCont -> RKq Q UR_HEAD (fst (deflate_rle_body X flush))) ->
  (snd (deflate_rle_body X flush) = LBreak -> bs_rng (fst (deflate_rle_body X flush)) ->
     RKq Q UR_TAIL (fst (deflate_rle_body X flush))) ->
  (forall bs, snd (deflate_rle_body X flush) = LRet bs -> RKr Q (bs_code bs) (fst (deflate_rle_body X flush))) ->
  RKq Q UR_HEAD X.
Proof.
  intros Q X C TOK BS0 BS1 FE RM KC KB KR. pose proof TOK as (_ & FW & _ & HOK). unfold rtrip_fe in FE.
  destruct (rl_fill_frameg inp X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cwrap0 Cwrng Cain Caout Ctie].
  apply (rleU_fill L flush inp rest0 lo r fj F fc me CTX HFW Q X C TOK HFL Cain Ctie BS0).
  - intros X1 EF.
    assert (ES : deflate_rle_body X flush = (X1, LRet need_more)) by (rewrite rle_body_eq, EF; reflexivity).
    rewrite ES in KR. exact (KR need_more eq_refl).
  - intros X1 EF.
    assert (ES : deflate_rle_body X flush = (X1, LBreak)) by (rewrite rle_body_eq, EF; reflexivity).
    rewrite ES in KB. rewrite EF in BS1. exact (KB eq_refl BS1).
  - (* the literal, no scan *)
    intros X1 EF SH.
    assert (ES : deflate_rle_body X flush = st_bflush (fst (rl_tally (rl_scan X1))) (snd (rl_tally (rl_scan X1))))
      by (rewrite rle_body_eq, EF; reflexivity).
    rewrite EF in HOK, CF1, BS1, FE. cbn [fst snd] in HOK, CF1, BS1, FE. specialize (HOK eq_refl). cbv zeta in HOK.
    specialize (FE eq_refl).
    destruct HOK as (TI1 & RLA1 & _ & TI2 & _ & FOK).
    assert (RS : rl_scan X1 = set_match_length X1 0) by (apply rl_scan_short; unfold MIN_MATCH in *; lia).
    rewrite RS in ES, TI2, FOK, FE.
    rewrite (rlU_tally_lit (set_match_length X1 0) ltac:(unfold MIN_MATCH; reflexivity)) in ES, FOK, FE.
    cbn [fst snd] in FOK, FE.
    rewrite ES in RM, KC, KR. clear ES KB.
    pose proof (SCFGg_SF _ _ _ (SF_tlit1 _) (SCFGg_set_ml inp X1 0 CF1)) as C7.
    assert (BS7 : - 2 ^ 62 <= ds_block_start (tlit1 (set_match_length X1 0)))
      by (rewrite bsU_tlit1, bsU_set_ml; unfold bs_rng in BS1; lia).
    destruct (rleU_after_tally Q (set_match_length X1 0) (tlit1 (set_match_length X1 0)) C7 BS7 FE
                (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) RM KC KR) as [A1 A2].
    apply (rleU_lit L flush inp rest0 lo r fj F fc me CTX Q (set_match_length X1 0) TI2
             ltac:(cbn [ds_lookahead set_match_length]; lia) (g_ws _ _ CF1) (g_lbs _ _ CF1) A1 A2).
  - (* the scan *)
    intros X1 EF H3 H0.
    assert (ES : deflate_rle_body X flush = st_bflush (fst (rl_tally (rl_scan X1))) (snd (rl_tally (rl_scan X1))))
      by (rewrite rle_body_eq, EF; reflexivity).
    rewrite EF in HOK, CF1, BS1, FE. cbn [fst snd] in HOK, CF1, BS1, FE. specialize (HOK eq_refl). cbv zeta in HOK.
    specialize (FE eq_refl).
    destruct HOK as (TI1 & RLA1 & SSB & TI2 & MLB & FOK).
    rewrite ES in RM, KC, KR. clear ES KB.
    pose proof (SCFGg_SF _ _ _ (SF_rl_scan X1) CF1) as C2.
    apply (rleU_scan L flush inp rest0 lo r fj F fc me CTX Q X1 TI1 (g_ws _ _ CF1) (g_lbs _ _ CF1)
             ltac:(unfold MIN_MATCH in *; lia) H0 ltac:(specialize (SSB H3 H0); lia)).
    + intros SHORT.
      rewrite (rlU_tally_lit (rl_scan X1) SHORT) in RM, KC, KR, FOK, FE. cbn [fst snd] in FOK, FE.
      pose proof (SCFGg_SF _ _ _ (SF_tlit1 _) C2) as C7.
      assert (BS7 : - 2 ^ 62 <= ds_block_start (tlit1 (rl_scan X1)))
        by (rewrite bsU_tlit1, bsU_scan; unfold bs_rng in BS1; lia).
      destruct (rleU_after_tally Q (rl_scan X1) (tlit1 (rl_scan X1)) C7 BS7 FE
                  (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) RM KC KR) as [A1 A2].
      apply (rleU_lit L flush inp rest0 lo r fj F fc me CTX Q (rl_scan X1) TI2 ltac:(rewrite rlU_scan_la; lia)
               (g_ws _ _ C2) (g_lbs _ _ C2) A1 A2).
    + intros LONG.
      destruct (rl_tally_dist_eq (rl_scan X1) LONG) as [E1 E2].
      specialize (MLB LONG). rewrite rlU_scan_la, rlU_scan_ss in MLB.
      assert (CT : SCFGg inp (rdist2 (rdist1 (rl_scan X1)))) by (rewrite <- E1; exact (SCFGg_SF _ _ _ (SF_rl_tally _) C2)).
      rewrite E1, E2 in RM, KC, KR. rewrite E1, E2 in FOK. rewrite E1 in FE.
      assert (BS7 : - 2 ^ 62 <= ds_block_start (rdist2 (rdist1 (rl_scan X1))))
        by (rewrite bsU_rdist, bsU_scan; unfold bs_rng in BS1; lia).
      destruct (rleU_after_tally Q (rl_scan X1) (rdist2 (rdist1 (rl_scan X1))) CT BS7 FE
                  (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) RM KC KR) as [A1 A2].
      apply (rleU_match L flush inp rest0 lo r fj F fc me CTX Q (rl_scan X1) TI2
               ltac:(pose proof (ti_ml _ TI2); unfold MIN_MATCH in *; lia)
               ltac:(rewrite rlU_scan_la; lia) ltac:(rewrite rlU_scan_ss; lia) (g_ws _ _ C2) (g_lbs _ _ C2) A1 A2).
Qed.

Lemma rleU_tailallg : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  SCFGg inp X1 -> hr_tail_ok 32768 X1 flush -> bs_rng X1 -> rtail_fe1 X1 flush -> ROOM (fst (huff_tailres X1 flush)) ->
  RKr Q (bs_code (snd (huff_tailres X1 flush))) (fst (huff_tailres X1 flush)) ->
  RKq Q UR_TAIL X1.
Proof.
  intros Q X1 C (RSS & RSN & FOK & FOKD) BS (FE1 & FE0) RM KR.
  pose proof (SCFGg_set_insert inp X1 0 C) as CT.
  pose proof C as [_ _ _ CW1 CW2 _ _ _].
  assert (CT3 : ds_lit_bufsize (set_insert X1 0) = 16384 /\ ds_w_size (set_insert X1 0) = 32768 /\ 0 <= cs_avail_out (ds_strm (set_insert X1 0)) < 2^31)
    by (split; [exact (g_lbs _ _ CT)| split; [exact (g_ws _ _ CT)| exact (g_aout _ _ CT)]]).
  destruct CT3 as (CT1 & CT2 & CT3).
  assert (BST : - 2 ^ 62 <= ds_block_start (set_insert X1 0)) by (rewrite bsU_set_insert; unfold bs_rng in BS; lia).
  unfold huff_tailres in RM, KR.
  apply (rleU_tail L flush inp rest0 lo r fj F fc me CTX Q X1 HFL).
  - intros HF. specialize (FOK HF). specialize (FE1 HF).
    replace (deflate_tail (set_insert X1 0) flush) with (deflate_tail (set_insert X1 0) Z_FINISH) in RM, KR by (rewrite HF; reflexivity).
    rewrite rlU_tail_finish_eq in RM, KR. rewrite rlU_fst in RM, KR. rewrite rlU_snd in KR.
    apply (rleU_fbB L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q);
      [exact FOK| exact FE1| exact CT1| exact CT2| exact CT3| exact (room_OUTrU _ RM)| exact BST|].
    apply (rleU_finB L flush inp rest0 lo r fj F fc me CTX); [|rewrite fbo_wrap; exact CW1 | rewrite fbo_wrap; exact CW2|].
    2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 1)) =? 0); exact KR. }
    pose proof (fbo_avail_out (set_insert X1 0) 1 FOK CT1 CT3). lia.
  - intros NF. rewrite (deflate_tail_nf_eq (set_insert X1 0) flush NF) in RM, KR.
    apply rleU_symC; [cbn [ds_sym_next set_insert]; clear - RSN; lia| |].
    + intros S0. replace (ds_sym_next (set_insert X1 0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; exact S0). cbn [negb] in KR.
      rewrite rlU_fst, rlU_snd in KR. exact KR.
    + intros S1. specialize (FOKD NF ltac:(cbn [ds_sym_next set_insert] in S1; exact S1)).
      specialize (FE0 NF ltac:(cbn [ds_sym_next set_insert] in S1; exact S1)).
      replace (ds_sym_next (set_insert X1 0) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; exact S1). cbn [negb] in RM, KR.
      rewrite rlU_fst in RM, KR. rewrite rlU_snd in KR.
      apply (rleU_fbC L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q);
        [exact FOKD| exact FE0| exact CT1| exact CT2| exact CT3| exact (room_OUTrU _ RM)| exact BST|].
      apply (rleU_finC L flush inp rest0 lo r fj F fc me CTX); [|].
      2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 0)) =? 0); exact KR. }
      pose proof (fbo_avail_out (set_insert X1 0) 0 FOKD CT1 CT3). lia.
Qed.

Lemma rleU_loopg : forall (f : nat) (X : deflate_state),
  SCFGg inp X -> rle_loop_ok 32768 32768 f X flush -> rtail_safe flush f X -> rbs_ok f X flush -> rfe_ok f X flush ->
  ROOM (fst (rle_res flush f X)) ->
  RKq (slow_post_gen r F fc L (fst (rle_res flush f X)) (bs_code (snd (rle_res flush f X))) inp rest0 lo me) UR_HEAD X.
Proof.
  induction f as [|f IH]; intros X C LOK TS RBS RFE RM; [destruct LOK|].
  rewrite rle_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite rtail_safe_S in TS.
  cbn [rbs_ok] in RBS. destruct RBS as (BS0 & BS1 & RBS).
  cbn [rfe_ok] in RFE. destruct RFE as (TFE & RFE).
  destruct (rbody_frameg inp X flush C TOK) as [C' O'].
  rewrite rle_res_S in RM |- *.
  remember (snd (deflate_rle_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  - apply rleU_tripg; [exact C| exact TOK| exact BS0| exact BS1| exact TFE| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_rres inp flush f _ C' LOK)| exact RM].
    + intros _. apply IH; assumption.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs E'. rewrite ES in E'. discriminate.
  - apply rleU_tripg; [exact C| exact TOK| exact BS0| exact BS1| exact TFE| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_htailres| exact RM].
    + intros E'. rewrite ES in E'. discriminate.
    + intros _ BSB. apply rleU_tailallg; [exact C'| exact TS| exact BSB| exact RFE| exact RM|].
      apply (rleU_epi L inp rest0 lo r fj F fc me CTX).
    + intros bs E'. rewrite ES in E'. discriminate.
  - rewrite rlU_fst, rlU_snd. rewrite rlU_fst in RM.
    apply rleU_tripg; [exact C| exact TOK| exact BS0| exact BS1| exact TFE| exact RM| | |].
    + intros E'. rewrite ES in E'. discriminate.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs' E'. rewrite ES in E'. injection E' as <-. apply (rleU_epi L inp rest0 lo r fj F fc me CTX).
Qed.
End RLEGU.

Theorem deflate_rle_specgU : fill_window_stmtgW -> tr_flush_block_stmtE -> tr_flush_bits_stmt -> deflate_rle_stmtg.
Proof.
  intros HFW HTFBLK HTFB. unfold deflate_rle_stmtg.
  intros until m. intros DR DIN TIE DOUT MI RELRO STK LO SP16 BEL IO SAFE HFL WS HS LBS WRAP0 WRNG AIN RAO ROOM RBS RFE -> ->.
  unfold Z_DEFLATE_RLE.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (st_lay _ _ _ _ (proj2 DR)) as LAY.
  assert (CTX : slow_ctx L inp rest0 lo r m) by (constructor; assumption).
  destruct (rle_safe_open d flush SAFE WS HS) as (DW & LOK & TSAFE).
  assert (C : SCFGg inp d) by (constructor; assumption).
  rewrite deflate_rle_res in ROOM.
  lay_open LAY. pose proof BEL as BEL0. below_open BEL0. pose proof IO as I0. io_open I0. unfold Z_RLE_STACK in LO.
  pose proof (munch_refl (slow_W L rest0 lo r) m) as MU. unfold slow_W in MU. cbn [r_sp r] in MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf. pose proof (wmono_refl usegs m) as WMf.
  carve_frame 128%nat STK.
  (* UBSan's alignment check on s (0x2182c): s is 16-aligned (blk_ok) *)
  destruct (lo_s _ LAY) as (_ & ALs & _ & _).
  uwalk UR_HEAD UR_TRAP. name_mem mP.
  (* s9 and the frame's sp+16 hold complements; [rleRU] / [rleU_frame] state them as differences *)
  rewrite ?(zb_lxor_ones (dl_As L + 212)) by lia.
  rewrite ?(zb_lxor_ones (dl_As L + 2504)) in FR by lia.
  lazymatch type of FR with rw_cells _ _ _ (CB 8 ?j :: _) => set (fj := j) in FR end.
  assert (RM0 : Box (OUT (fst (rle_res flush (lz_fuel d) d)) <= length rest0)%nat) by (constructor; exact ROOM).
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_rres inp flush (lz_fuel d) d C LOK)| exact ROOM]. }
  assert (SI : RINVU L rest0 lo r fj m d mP).
  { split.
    { apply (DREP_agree m mP L d DR).
      - eapply ag_blocks_munch; [exact LAY| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
      - apply (agree_on_of_munch [(lo, bv_unsigned sp)]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
    split; [apply (dout_munch _ m mP L rest0 _ DOUT RMd MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact RMd|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  eapply evt_mono.
  { eapply (rleU_loopg L flush inp rest0 lo r fj F fc m CTX HFW HTFBLK HTFB HFL (lz_fuel d) d C LOK TSAFE RBS RFE RM0).
    exact SI. }
  intros ms' P. unfold deflate_rle_post. rewrite deflate_rle_res. exact P.
Qed.
