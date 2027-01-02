(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_fast.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 160 of its 222 lines of code are new or changed and 160 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/Rl_top.v of this fuzz target, with its module paths changed. *)
(** * GzDA.Rl_top: deflate_rle (0x1afa8), row 6

    [deflate_rle_specg] proves [DA_Stmt.deflate_rle_stmtg] from the kit's fill_window, _tr_flush_block and
    _tr_flush_bits statements, as [Hf_top] does for deflate_huff: the prologue (a 128-byte frame with the
    _dist_code / _length_code addresses from the GOT and dyn_dtree's address below the saved registers), then the
    loop by induction on the fuel ([rle_loopg] over [Rl_model.rle_res]), each trip by [rle_tripg] (fill, the run
    scan, the literal or the distance-1 match, the flush site), the tail by [rle_tailallg] and the epilogue
    [Rl_kit.rle_epi]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model Z_slow_frame Z_slow_kit
  Z_tr_rod Zg_defl_iface Zg_slow_frame Zg_fast_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Model DA_Stmt Hf_model Hf_top
  Rl_kit Rl_model Rl_tail Rl_fill Rl_lit Rl_scanm Rl_scan Rl_distm Rl_match Rl_fbA Rl_fbB Rl_fbC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zg_slow_frameW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Hf_modelW Rl_modelW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** the scan only sets match_length *)
Lemma rl_scan_ml : forall s, rl_scan s = set_match_length s (ds_match_length (rl_scan s)).
Proof.
  intros s. unfold rl_scan. cbv zeta.
  destruct (_ && _); [|reflexivity].
  destruct (rle_cmpk _ _ _ _) as [scan ok]. destruct ok; [|reflexivity].
  destruct (_ <? _); reflexivity.
Qed.
Lemma rl_scan_la : forall s, ds_lookahead (rl_scan s) = ds_lookahead s. Proof. intros s. rewrite (rl_scan_ml s) at 1. reflexivity. Qed.
Lemma rl_scan_ss : forall s, ds_strstart (rl_scan s) = ds_strstart s. Proof. intros s. rewrite (rl_scan_ml s) at 1. reflexivity. Qed.

Lemma rl_tally_lit : forall s, ds_match_length s < MIN_MATCH -> rl_tally s = (tlit1 s, ds_sym_next s + 3 =? ds_sym_end s).
Proof.
  intros s H. unfold rl_tally. replace (MIN_MATCH <=? ds_match_length s) with false by (symmetry; apply Z.leb_gt; exact H).
  apply tally_lit_eq.
Qed.

Section RLEG.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtg.
Hypothesis HTFBLK : tr_flush_block_stmt.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HFL : 0 <= flush <= 5.

Local Notation RKq := (RK L flush rest0 lo r F fc me).
Local Notation RKr := (RKret L rest0 lo r F fc me).
Local Notation ROOM s := (Box (le (OUT s) (length rest0))).

Lemma room_OUTr : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma rle_siteA : forall (Q : machine_state -> Prop) (X7 : deflate_state),
  SCFGgW inp X7 -> flush_ok X7 0 -> ROOM (flush_block_only X7 0) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> RKr Q 0 (flush_block_only X7 0)) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> RKq Q Z_RLE_HEAD (flush_block_only X7 0)) ->
  RKA L flush rest0 lo r F fc me Q X7.
Proof.
  intros Q X7 C FOK RM K0 K1. pose proof (SCFGgW_fbo _ _ _ C FOK) as CF.
  apply (rle_fbA L flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q X7); [exact FOK| exact (gw_lbs _ _ C)| exact (gw_ws _ _ C)| exact (gw_aout _ _ C)| exact (room_OUTr _ RM)|].
  apply rle_aexit; [exact (gw_aout _ _ CF)| exact K0| exact K1].
Qed.

(** after the tally (literal or match) of state Z2 into T: back to the head, or the flush site *)
Lemma rle_after_tally : forall (Q : machine_state -> Prop) (Z2 T : deflate_state),
  SCFGgW inp T -> (ds_sym_next Z2 + 3 = ds_sym_end Z2 -> flush_ok T 0) ->
  ROOM (fst (st_bflush T (ds_sym_next Z2 + 3 =? ds_sym_end Z2))) ->
  (snd (st_bflush T (ds_sym_next Z2 + 3 =? ds_sym_end Z2)) = LCont -> RKq Q Z_RLE_HEAD (fst (st_bflush T (ds_sym_next Z2 + 3 =? ds_sym_end Z2)))) ->
  (forall bs, snd (st_bflush T (ds_sym_next Z2 + 3 =? ds_sym_end Z2)) = LRet bs -> RKr Q (bs_code bs) (fst (st_bflush T (ds_sym_next Z2 + 3 =? ds_sym_end Z2)))) ->
  (ds_sym_next Z2 + 3 <> ds_sym_end Z2 -> RKq Q Z_RLE_HEAD T) /\ (ds_sym_next Z2 + 3 = ds_sym_end Z2 -> RKA L flush rest0 lo r F fc me Q T).
Proof.
  intros Q Z2 T CT FOK RM KC KR. split.
  - intros NE. replace (ds_sym_next Z2 + 3 =? ds_sym_end Z2) with false in KC by (symmetry; apply Z.eqb_neq; exact NE).
    exact (KC eq_refl).
  - intros EQ. replace (ds_sym_next Z2 + 3 =? ds_sym_end Z2) with true in RM, KC, KR by (symmetry; apply Z.eqb_eq; exact EQ).
    specialize (FOK EQ). rewrite hf_bflush_true in RM, KC, KR. rewrite hf_fst in RM, KC, KR. rewrite hf_snd in KC, KR.
    apply rle_siteA; [exact CT| exact FOK| exact RM| |].
    + intros A0. rewrite A0 in KR. exact (KR need_more eq_refl).
    + intros A0. replace (cs_avail_out (ds_strm (flush_block_only T 0)) =? 0) with false in KC
        by (symmetry; apply Z.eqb_neq; exact A0).
      exact (KC eq_refl).
Qed.

Lemma rle_tripg : forall (Q : machine_state -> Prop) (X : deflate_state),
  SCFGgW inp X -> rle_trip_ok 32768 32768 X flush -> ROOM (fst (deflate_rle_body X flush)) ->
  (snd (deflate_rle_body X flush) = LCont -> RKq Q Z_RLE_HEAD (fst (deflate_rle_body X flush))) ->
  (snd (deflate_rle_body X flush) = LBreak -> RKq Q Z_RLE_TAIL (fst (deflate_rle_body X flush))) ->
  (forall bs, snd (deflate_rle_body X flush) = LRet bs -> RKr Q (bs_code bs) (fst (deflate_rle_body X flush))) ->
  RKq Q Z_RLE_HEAD X.
Proof.
  intros Q X C TOK RM KC KB KR. pose proof TOK as (_ & FW & _ & HOK).
  destruct (rl_fill_framegW inp X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cwrap0 Cwrng Cain Caout Ctie].
  apply (rle_fill L flush inp rest0 lo r F fc me CTX HFW Q X C TOK HFL Cain Ctie).
  - intros X1 EF.
    assert (ES : deflate_rle_body X flush = (X1, LRet need_more)) by (rewrite rle_body_eq, EF; reflexivity).
    rewrite ES in KR. exact (KR need_more eq_refl).
  - intros X1 EF.
    assert (ES : deflate_rle_body X flush = (X1, LBreak)) by (rewrite rle_body_eq, EF; reflexivity).
    rewrite ES in KB. exact (KB eq_refl).
  - (* the literal, no scan *)
    intros X1 EF SH.
    assert (ES : deflate_rle_body X flush = st_bflush (fst (rl_tally (rl_scan X1))) (snd (rl_tally (rl_scan X1))))
      by (rewrite rle_body_eq, EF; reflexivity).
    rewrite EF in HOK, CF1. cbn [fst snd] in HOK, CF1. specialize (HOK eq_refl). cbv zeta in HOK.
    destruct HOK as (TI1 & RLA1 & _ & TI2 & _ & FOK).
    assert (RS : rl_scan X1 = set_match_length X1 0) by (apply rl_scan_short; unfold MIN_MATCH in *; lia).
    rewrite RS in ES, TI2, FOK.
    rewrite (rl_tally_lit (set_match_length X1 0) ltac:(unfold MIN_MATCH; reflexivity)) in ES, FOK. cbn [fst snd] in FOK.
    rewrite ES in RM, KC, KR. clear ES KB.
    pose proof (SCFGgW_SF _ _ _ (SF_tlit1 _) (SCFGgW_set_ml inp X1 0 CF1)) as C7.
    destruct (rle_after_tally Q (set_match_length X1 0) (tlit1 (set_match_length X1 0)) C7
                (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) RM KC KR) as [A1 A2].
    apply (rle_lit L flush inp rest0 lo r F fc me CTX Q (set_match_length X1 0) TI2 ltac:(cbn [ds_lookahead set_match_length]; lia)
             (gw_ws _ _ CF1) (gw_lbs _ _ CF1) A1 A2).
  - (* the scan *)
    intros X1 EF H3 H0.
    assert (ES : deflate_rle_body X flush = st_bflush (fst (rl_tally (rl_scan X1))) (snd (rl_tally (rl_scan X1))))
      by (rewrite rle_body_eq, EF; reflexivity).
    rewrite EF in HOK, CF1. cbn [fst snd] in HOK, CF1. specialize (HOK eq_refl). cbv zeta in HOK.
    destruct HOK as (TI1 & RLA1 & SSB & TI2 & MLB & FOK).
    rewrite ES in RM, KC, KR. clear ES KB.
    pose proof (SCFGgW_SF _ _ _ (SF_rl_scan X1) CF1) as C2.
    apply (rle_scan L flush inp rest0 lo r F fc me CTX Q X1 TI1 (gw_ws _ _ CF1) (gw_lbs _ _ CF1) ltac:(unfold MIN_MATCH in *; lia) H0
             ltac:(specialize (SSB H3 H0); lia)).
    + intros SHORT.
      rewrite (rl_tally_lit (rl_scan X1) SHORT) in RM, KC, KR, FOK. cbn [fst snd] in FOK.
      pose proof (SCFGgW_SF _ _ _ (SF_tlit1 _) C2) as C7.
      destruct (rle_after_tally Q (rl_scan X1) (tlit1 (rl_scan X1)) C7
                  (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) RM KC KR) as [A1 A2].
      apply (rle_lit L flush inp rest0 lo r F fc me CTX Q (rl_scan X1) TI2 ltac:(rewrite rl_scan_la; lia)
               (gw_ws _ _ C2) (gw_lbs _ _ C2) A1 A2).
    + intros LONG.
      destruct (rl_tally_dist_eq (rl_scan X1) LONG) as [E1 E2].
      specialize (MLB LONG). rewrite rl_scan_la, rl_scan_ss in MLB.
      assert (CT : SCFGgW inp (rdist2 (rdist1 (rl_scan X1)))) by (rewrite <- E1; exact (SCFGgW_SF _ _ _ (SF_rl_tally _) C2)).
      rewrite E1, E2 in RM, KC, KR. rewrite E1, E2 in FOK.
      destruct (rle_after_tally Q (rl_scan X1) (rdist2 (rdist1 (rl_scan X1))) CT
                  (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) RM KC KR) as [A1 A2].
      apply (rle_match L flush inp rest0 lo r F fc me CTX Q (rl_scan X1) TI2 ltac:(pose proof (ti_ml _ TI2); unfold MIN_MATCH in *; lia)
               ltac:(rewrite rl_scan_la; lia) ltac:(rewrite rl_scan_ss; lia) (gw_ws _ _ C2) (gw_lbs _ _ C2) A1 A2).
Qed.

Lemma rle_tailallg : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  SCFGgW inp X1 -> hr_tail_ok 32768 X1 flush -> ROOM (fst (huff_tailres X1 flush)) ->
  RKr Q (bs_code (snd (huff_tailres X1 flush))) (fst (huff_tailres X1 flush)) ->
  RKq Q Z_RLE_TAIL X1.
Proof.
  intros Q X1 C (RSS & RSN & FOK & FOKD) RM KR.
  pose proof (SCFGgW_set_insert inp X1 0 C) as CT.
  assert (CT3 : ds_lit_bufsize (set_insert X1 0) = 16384 /\ ds_w_size (set_insert X1 0) = 32768 /\ 0 <= cs_avail_out (ds_strm (set_insert X1 0)) < 2^31)
    by (split; [exact (gw_lbs _ _ CT)| split; [exact (gw_ws _ _ CT)| exact (gw_aout _ _ CT)]]).
  destruct CT3 as (CT1 & CT2 & CT3).
  unfold huff_tailres in RM, KR.
  apply (rle_tail L flush inp rest0 lo r F fc me CTX Q X1 HFL).
  -
    intros HF. specialize (FOK HF).
    replace (deflate_tail (set_insert X1 0) flush) with (deflate_tail (set_insert X1 0) Z_FINISH) in RM, KR by (rewrite HF; reflexivity).
    rewrite hf_tail_finish_eq in RM, KR. rewrite hf_fst in RM, KR. rewrite hf_snd in KR.
    apply (rle_fbB L flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q); [exact FOK| exact CT1| exact CT2| exact CT3| exact (room_OUTr _ RM)|].
    pose proof (SCFGgW_fbo _ _ _ CT FOK) as CFB. (* 1.4: the finish test reads wrap *)
    apply rle_finB; [| exact (gw_nraw _ _ CFB)| pose proof (gw_wrng _ _ CFB); lia|].
    2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 1)) =? 0); exact KR. }
    pose proof (fbo_avail_out (set_insert X1 0) 1 FOK CT1 CT3). lia.
  -
    intros NF. rewrite (deflate_tail_nf_eq (set_insert X1 0) flush NF) in RM, KR.
    apply rle_symC; [cbn [ds_sym_next set_insert]; clear - RSN; lia| |].
    + intros S0. replace (ds_sym_next (set_insert X1 0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; exact S0). cbn [negb] in KR.
      rewrite hf_fst, hf_snd in KR. exact KR.
    + intros S1. specialize (FOKD NF ltac:(cbn [ds_sym_next set_insert] in S1; exact S1)).
      replace (ds_sym_next (set_insert X1 0) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; exact S1). cbn [negb] in RM, KR.
      rewrite hf_fst in RM, KR. rewrite hf_snd in KR.
      apply (rle_fbC L flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q); [exact FOKD| exact CT1| exact CT2| exact CT3| exact (room_OUTr _ RM)|].
      apply rle_finC; [|].
      2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 0)) =? 0); exact KR. }
      pose proof (fbo_avail_out (set_insert X1 0) 0 FOKD CT1 CT3). lia.
Qed.

Lemma rle_loopg : forall (f : nat) (X : deflate_state),
  SCFGgW inp X -> rle_loop_ok 32768 32768 f X flush -> rtail_safe flush f X -> ROOM (fst (rle_res flush f X)) ->
  RKq (slow_post_gen r F fc L (fst (rle_res flush f X)) (bs_code (snd (rle_res flush f X))) inp rest0 lo me) Z_RLE_HEAD X.
Proof.
  induction f as [|f IH]; intros X C LOK TS RM; [destruct LOK|].
  rewrite rle_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite rtail_safe_S in TS.
  destruct (rbody_framegW inp X flush C TOK) as [C' O'].
  rewrite rle_res_S in RM |- *.
  remember (snd (deflate_rle_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply rle_tripg; [exact C| exact TOK| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_rresW inp flush f _ C' LOK)| exact RM].
    + intros _. apply IH; assumption.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    apply rle_tripg; [exact C| exact TOK| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_htailres| exact RM].
    + intros E'. rewrite ES in E'. discriminate.
    + intros _. apply rle_tailallg; [exact C'| exact TS| exact RM|]. apply (rle_epi L inp rest0 lo r F fc me CTX).
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    rewrite hf_fst, hf_snd. rewrite hf_fst in RM.
    apply rle_tripg; [exact C| exact TOK| exact RM| | |].
    + intros E'. rewrite ES in E'. discriminate.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs' E'. rewrite ES in E'. injection E' as <-. apply (rle_epi L inp rest0 lo r F fc me CTX).
Qed.
End RLEG.

Theorem deflate_rle_specg : fill_window_stmtg -> tr_flush_block_stmt -> tr_flush_bits_stmt -> deflate_rle_stmtg.
Proof.
  intros HFW HTFBLK HTFB. unfold deflate_rle_stmtg.
  intros until m. intros DR DIN TIE DOUT MI RELRO STK LO SP16 BEL IO SAFE HFL WS HS LBS WRAP0 WRNG AIN RAO ROOM -> ->.
  unfold Z_DEFLATE_RLE.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (st_lay _ _ _ _ (proj2 DR)) as LAY.
  assert (CTX : slow_ctx L inp rest0 lo r m) by (constructor; assumption).
  destruct (rle_safe_open d flush SAFE WS HS) as (DW & LOK & TSAFE).
  assert (C : SCFGgW inp d) by (constructor; assumption).
  rewrite deflate_rle_res in ROOM.

  lay_open LAY. pose proof BEL as BEL0. below_open BEL0. pose proof IO as I0. io_open I0. unfold Z_RLE_STACK in LO.
  pose proof (munch_refl (slow_W L rest0 lo r) m) as MU. unfold slow_W in MU. cbn [r_sp r] in MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf. pose proof (wmono_refl psegs m) as WMf.
  (* 1.4: _length_code is pc-relative (auipc + add), s11 = auipc; no GOT read, no [sp] store *)
  carve_frame 128%nat STK.
  do 33 zs. try change (wz 0x11f4c) with (wz Z_LENGTH_CODE). try change (wz 0x11f4c) with (wz Z_LENGTH_CODE) in FR. name_mem mP.
  assert (RM0 : Box (OUT (fst (rle_res flush (lz_fuel d) d)) <= length rest0)%nat) by (constructor; exact ROOM).
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_rresW inp flush (lz_fuel d) d C LOK)| exact ROOM]. }
  assert (SI : RINV L rest0 lo r m d mP).
  { split.
    { apply (DREP_agree m mP L d DR).
      - eapply ag_blocks_munch; [exact LAY| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
      - apply (agree_on_of_munch [(lo, bv_unsigned sp)]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
    split; [apply (dout_munch _ m mP L rest0 _ DOUT RMd MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact RMd|]. split; [eexists; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  eapply evt_mono.
  { eapply (rle_loopg L flush inp rest0 lo r F fc m CTX HFW HTFBLK HTFB HFL (lz_fuel d) d C LOK TSAFE RM0). exact SI. }
  intros ms' P. unfold deflate_rle_post. rewrite deflate_rle_res. exact P.
Qed.
