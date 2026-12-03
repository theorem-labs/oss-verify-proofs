(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_fast.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 125 of its 192 lines of code are new or changed and 155 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/Hf_top.v of this fuzz target, with its module paths changed. *)
(** * GzDA.Hf_top: deflate_huff (0x1abf0), row 5

    [deflate_huff_specg] proves [DA_Stmt.deflate_huff_stmtg] from the kit's fill_window, _tr_flush_block and
    _tr_flush_bits statements, as the kit's [P.Zg_fast.deflate_fast_specg] does for deflate_fast: the prologue
    (an 80-byte frame, s4 = 0xffffffff, s5 = s + 5888, s6 = s + 212), then the loop by induction on the fuel
    ([huff_loopg] over [Hf_model.huff_res]), each trip by [huff_tripg] (fill, literal, flush site), the tail by
    [huff_tailallg], and the epilogue [Hf_kit.huff_epi]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model Z_slow_frame Z_slow_kit
  Z_tr_rod Zg_defl_iface Zg_slow_frame Zg_fast_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Model DA_Stmt Hf_kit Hf_model Hf_tail Hf_fill Hf_lit Hf_fbA Hf_fbB Hf_fbC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zg_slow_frameW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Hf_modelW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma hf_bflush_true : forall s,
  st_bflush s true = (flush_block_only s 0, if cs_avail_out (ds_strm (flush_block_only s 0)) =? 0 then LRet need_more else LCont).
Proof. intros s. unfold st_bflush, flush_block. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

Lemma hf_tail_finish_eq : forall t,
  deflate_tail t Z_FINISH = (flush_block_only t 1, if cs_avail_out (ds_strm (flush_block_only t 1)) =? 0 then finish_started else finish_done).
Proof. intros t. unfold deflate_tail, flush_block. change (Z_FINISH =? Z_FINISH) with true. cbv iota zeta. destruct (_ =? 0); reflexivity. Qed.

(** pair projections as rewrites: [cbn [fst snd]] leaves the kernel to compare [fst (a, b)] with [a], and it may
    unfold [a] (a symbolic flush_block_only, say) first *)
Lemma hf_fst : forall {A B} (a : A) (b : B), fst (a, b) = a. Proof. reflexivity. Qed.
Lemma hf_snd : forall {A B} (a : A) (b : B), snd (a, b) = b. Proof. reflexivity. Qed.

(** the fill's early exit: need_more at Z_NO_FLUSH, else out of the loop *)
Lemma hu_fill_some : forall X flush X1 o, hu_fill X flush = (X1, Some o) ->
  o = if flush =? Z_NO_FLUSH then LRet need_more else LBreak.
Proof.
  intros X flush X1 o EF. unfold hu_fill in EF. destruct (ds_lookahead X =? 0); [|discriminate]. cbv zeta in EF.
  destruct (ds_lookahead (fill_window X) =? 0); [|discriminate].
  destruct (flush =? Z_NO_FLUSH); injection EF as _ E2; subst o; reflexivity.
Qed.

Section HUFFG.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtg.
Hypothesis HTFBLK : tr_flush_block_stmt.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HFL : 0 <= flush <= 5.

Local Notation HKq := (HK L flush rest0 lo r F fc me).
Local Notation HKr := (HKret L rest0 lo r F fc me).
Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).

Lemma room_OUTh : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma huff_siteA : forall (Q : machine_state -> Prop) (X7 : deflate_state),
  SCFGgW inp X7 -> flush_ok X7 0 -> ROOM (flush_block_only X7 0) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> HKr Q 0 (flush_block_only X7 0)) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> HKq Q Z_HUFF_HEAD (flush_block_only X7 0)) ->
  HKA L flush rest0 lo r F fc me Q X7.
Proof.
  intros Q X7 C FOK RM K0 K1. pose proof (SCFGgW_fbo _ _ _ C FOK) as CF.
  apply (huff_fbA L flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q X7); [exact FOK| exact (gw_lbs _ _ C)| exact (gw_ws _ _ C)| exact (gw_aout _ _ C)| exact (room_OUTh _ RM)|].
  apply huff_aexit; [exact (gw_aout _ _ CF)| exact K0| exact K1].
Qed.

Lemma huff_tripg : forall (Q : machine_state -> Prop) (X : deflate_state),
  SCFGgW inp X -> huff_trip_ok 32768 32768 X flush -> ROOM (fst (deflate_huff_body X flush)) ->
  (snd (deflate_huff_body X flush) = LCont -> HKq Q Z_HUFF_HEAD (fst (deflate_huff_body X flush))) ->
  (snd (deflate_huff_body X flush) = LBreak -> flush <> Z_NO_FLUSH -> HKq Q Z_HUFF_TAIL (fst (deflate_huff_body X flush))) ->
  (forall bs, snd (deflate_huff_body X flush) = LRet bs -> HKr Q (bs_code bs) (fst (deflate_huff_body X flush))) ->
  HKq Q Z_HUFF_HEAD X.
Proof.
  intros Q X C TOK RM KC KB KR. pose proof TOK as (_ & FW & _ & HOK).
  destruct (hu_fill_framegW inp X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cwrap0 Cwrng Cain Caout Ctie].
  apply (huff_fill L flush inp rest0 lo r F fc me CTX HFW Q X TOK HFL Cain Ctie).
  -
    intros X1 o EF. pose proof (hu_fill_some X flush X1 o EF) as EO.
    assert (ES : deflate_huff_body X flush = (X1, o)) by (rewrite huff_body_eq, EF; reflexivity).
    rewrite ES in KR, KB. cbn [fst snd] in KR, KB.
    destruct (Z.eqb_spec flush Z_NO_FLUSH) as [F0|F0]; subst o.
    + apply (huff_tail L flush inp rest0 lo r F fc me CTX Q X1 HFL).
      * intros _. exact (KR need_more eq_refl).
      * intros FF. exfalso. unfold Z_NO_FLUSH, Z_FINISH in *. lia.
      * intros NF. exfalso. unfold Z_NO_FLUSH in *. lia.
    + exact (KB eq_refl F0).
  -
    intros X1 EF.
    assert (ES : deflate_huff_body X flush = st_bflush (fst (st_lit (set_match_length X1 0))) (snd (st_lit (set_match_length X1 0))))
      by (rewrite huff_body_eq, EF; reflexivity).
    rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1. cbn [fst snd] in HOK, CF1. specialize (HOK eq_refl). cbv zeta in HOK.
    destruct HOK as (SV1 & RLA1 & FOK).
    change (ds_lookahead (set_match_length X1 0)) with (ds_lookahead X1) in RLA1.
    pose proof (SCFGgW_SF _ _ _ (SF_tlit1 _) (SCFGgW_set_ml inp X1 0 CF1)) as C7.
    (* the literal's state stays a variable Y7 (= tlit1 (set_match_length X1 0)) from here on *)
    pose proof (tally_lit_eq (set_match_length X1 0)) as EL.
    remember (st_lit (set_match_length X1 0)) as P7 eqn:EP. destruct P7 as [Y7 b7]. injection EL as E7 Eb. subst b7. clear EP.
    cbn [fst snd] in RM, KC, KR, FOK. rewrite <- E7 in C7.
    change (ds_sym_next (set_match_length X1 0)) with (ds_sym_next X1) in RM, KC, KR, FOK.
    change (ds_sym_end (set_match_length X1 0)) with (ds_sym_end X1) in RM, KC, KR, FOK.
    apply (huff_lit L flush inp rest0 lo r F fc me CTX Q X1 SV1 ltac:(lia) (gw_ws _ _ CF1) (gw_lbs _ _ CF1)).
    + intros NE. rewrite <- E7. replace (ds_sym_next X1 + 3 =? ds_sym_end X1) with false in KC by (symmetry; apply Z.eqb_neq; exact NE).
      exact (KC eq_refl).
    + intros EQ. rewrite <- E7. replace (ds_sym_next X1 + 3 =? ds_sym_end X1) with true in RM, KC, KR, FOK by (symmetry; apply Z.eqb_eq; exact EQ).
      specialize (FOK eq_refl). rewrite hf_bflush_true in RM, KC, KR. rewrite hf_fst in RM, KC, KR. rewrite hf_snd in KC, KR.
      apply huff_siteA; [exact C7| exact FOK| exact RM| |].
      * intros A0. rewrite A0 in KR. exact (KR need_more eq_refl).
      * intros A0. replace (cs_avail_out (ds_strm (flush_block_only Y7 0)) =? 0) with false in KC
          by (symmetry; apply Z.eqb_neq; exact A0).
        exact (KC eq_refl).
Qed.

Lemma huff_tailallg : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  SCFGgW inp X1 -> flush <> Z_NO_FLUSH -> hr_tail_ok 32768 X1 flush -> ROOM (fst (huff_tailres X1 flush)) ->
  HKr Q (bs_code (snd (huff_tailres X1 flush))) (fst (huff_tailres X1 flush)) ->
  HKq Q Z_HUFF_TAIL X1.
Proof.
  intros Q X1 C NF0 (RSS & RSN & FOK & FOKD) RM KR.
  pose proof (SCFGgW_set_insert inp X1 0 C) as CT.
  assert (CT3 : ds_lit_bufsize (set_insert X1 0) = 16384 /\ ds_w_size (set_insert X1 0) = 32768 /\ 0 <= cs_avail_out (ds_strm (set_insert X1 0)) < 2^31)
    by (split; [exact (gw_lbs _ _ CT)| split; [exact (gw_ws _ _ CT)| exact (gw_aout _ _ CT)]]).
  destruct CT3 as (CT1 & CT2 & CT3).
  unfold huff_tailres in RM, KR.
  apply (huff_tail L flush inp rest0 lo r F fc me CTX Q X1 HFL).
  - intros F0. exfalso. unfold Z_NO_FLUSH in NF0. lia.
  -
    intros HF. specialize (FOK HF).
    replace (deflate_tail (set_insert X1 0) flush) with (deflate_tail (set_insert X1 0) Z_FINISH) in RM, KR by (rewrite HF; reflexivity).
    rewrite hf_tail_finish_eq in RM, KR. rewrite hf_fst in RM, KR. rewrite hf_snd in KR.
    apply (huff_fbB L flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q); [exact FOK| exact CT1| exact CT2| exact CT3| exact (room_OUTh _ RM)|].
    pose proof (SCFGgW_fbo _ _ _ CT FOK) as CFB. (* 1.4: the finish test reads wrap *)
    apply huff_finB; [| exact (gw_nraw _ _ CFB)| pose proof (gw_wrng _ _ CFB); lia|].
    2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 1)) =? 0); exact KR. }
    pose proof (fbo_avail_out (set_insert X1 0) 1 FOK CT1 CT3). lia.
  -
    intros _ NF. rewrite (deflate_tail_nf_eq (set_insert X1 0) flush NF) in RM, KR.
    apply huff_symC; [cbn [ds_sym_next set_insert]; clear - RSN; lia| |].
    + intros S0. replace (ds_sym_next (set_insert X1 0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; exact S0). cbn [negb] in KR.
      rewrite hf_fst, hf_snd in KR. exact KR.
    + intros S1. specialize (FOKD NF ltac:(cbn [ds_sym_next set_insert] in S1; exact S1)).
      replace (ds_sym_next (set_insert X1 0) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; exact S1). cbn [negb] in RM, KR.
      rewrite hf_fst in RM, KR. rewrite hf_snd in KR.
      apply (huff_fbC L flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q); [exact FOKD| exact CT1| exact CT2| exact CT3| exact (room_OUTh _ RM)|].
      apply huff_finC; [|].
      2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 0)) =? 0); exact KR. }
      pose proof (fbo_avail_out (set_insert X1 0) 0 FOKD CT1 CT3). lia.
Qed.

Lemma huff_loopg : forall (f : nat) (X : deflate_state),
  SCFGgW inp X -> huff_loop_ok 32768 32768 f X flush -> htail_safe flush f X -> ROOM (fst (huff_res flush f X)) ->
  HKq (slow_post_gen r F fc L (fst (huff_res flush f X)) (bs_code (snd (huff_res flush f X))) inp rest0 lo me) Z_HUFF_HEAD X.
Proof.
  induction f as [|f IH]; intros X C LOK TS RM; [destruct LOK|].
  rewrite huff_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite htail_safe_S in TS.
  destruct (hbody_framegW inp X flush C TOK) as [C' O'].
  rewrite huff_res_S in RM |- *.
  remember (snd (deflate_huff_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply huff_tripg; [exact C| exact TOK| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_hresW inp flush f _ C' LOK)| exact RM].
    + intros _. apply IH; assumption.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    apply huff_tripg; [exact C| exact TOK| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_htailres| exact RM].
    + intros E'. rewrite ES in E'. discriminate.
    + intros _ NF. apply huff_tailallg; [exact C'| exact NF| exact TS| exact RM|]. apply (huff_epi L inp rest0 lo r F fc me CTX).
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    rewrite hf_fst, hf_snd. rewrite hf_fst in RM.
    apply huff_tripg; [exact C| exact TOK| exact RM| | |].
    + intros E'. rewrite ES in E'. discriminate.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs' E'. rewrite ES in E'. injection E' as <-. apply (huff_epi L inp rest0 lo r F fc me CTX).
Qed.
End HUFFG.

Theorem deflate_huff_specg : fill_window_stmtg -> tr_flush_block_stmt -> tr_flush_bits_stmt -> deflate_huff_stmtg.
Proof.
  intros HFW HTFBLK HTFB. unfold deflate_huff_stmtg.
  intros until m. intros DR DIN TIE DOUT MI RELRO STK LO SP16 BEL IO SAFE HFL WS HS LBS WRAP0 WRNG AIN RAO ROOM -> ->.
  unfold Z_DEFLATE_HUFF.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (st_lay _ _ _ _ (proj2 DR)) as LAY.
  assert (CTX : slow_ctx L inp rest0 lo r m) by (constructor; assumption).
  destruct (huff_safe_open d flush SAFE WS HS) as (DW & LOK & TSAFE).
  assert (C : SCFGgW inp d) by (constructor; assumption).
  rewrite deflate_huff_res in ROOM.

  lay_open LAY. pose proof BEL as BEL0. below_open BEL0. pose proof IO as I0. io_open I0. unfold Z_HUFF_STACK in LO.
  pose proof (munch_refl (slow_W L rest0 lo r) m) as MU. unfold slow_W in MU. cbn [r_sp r] in MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf. pose proof (wmono_refl psegs m) as WMf.
  carve_frame 80%nat STK.
  do 19 zs. name_mem mP. (* 1.4: no sd s8 *)
  assert (RM0 : Box (OUT (fst (huff_res flush (lz_fuel d) d)) <= length rest0)%nat) by (constructor; exact ROOM).
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_hresW inp flush (lz_fuel d) d C LOK)| exact ROOM]. }
  assert (SI : HINV L rest0 lo r m d mP).
  { split.
    { apply (DREP_agree m mP L d DR).
      - eapply ag_blocks_munch; [exact LAY| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
      - apply (agree_on_of_munch [(lo, bv_unsigned sp)]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
    split; [apply (dout_munch _ m mP L rest0 _ DOUT RMd MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact RMd|]. split; [eexists; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  eapply evt_mono.
  { eapply (huff_loopg L flush inp rest0 lo r F fc m CTX HFW HTFBLK HTFB HFL (lz_fuel d) d C LOK TSAFE RM0). exact SI. }
  intros ms' P. unfold deflate_huff_post. rewrite deflate_huff_res. exact P.
Qed.
