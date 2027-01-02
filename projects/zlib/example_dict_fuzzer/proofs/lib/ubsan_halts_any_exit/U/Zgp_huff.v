(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; the faster step tactics of asan_agrees_alloc_forced_only/Lib/WalkMem.v are loaded. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface Zp_slow_model Zp_slow_frame Zp_slow_kit Zp_ukit
  Zgp_defl_iface Zg_fast_fe Zgp_hr_fe Zgp_defl_iface2 Zgp_defl_iface3 Zgp_slow_frame Zgp_fast_model Zgp_fast_kit Zgp_huff_model Zgp_huff_kit Zgp_huff_fill Zgp_huff_lit
  Zgp_huff_fbA Zgp_huff_fbB Zgp_huff_fbC Zgp_huff_tail.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 DeflateSafe RefDeflSafeFB.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma st_bflush_true'' : forall s,
  st_bflush s true = (flush_block_only s 0, if cs_avail_out (ds_strm (flush_block_only s 0)) =? 0 then LRet need_more else LCont).
Proof. intros s. unfold st_bflush, flush_block. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

Lemma deflate_tail_finish_eq'' : forall t,
  deflate_tail t Z_FINISH = (flush_block_only t 1, if cs_avail_out (ds_strm (flush_block_only t 1)) =? 0 then finish_started else finish_done).
Proof. intros t. unfold deflate_tail, flush_block. change (Z_FINISH =? Z_FINISH) with true. cbv iota zeta. destruct (_ =? 0); reflexivity. Qed.

Lemma SF_set_match_length0 : forall s, SF (set_match_length s 0) = SF s. Proof. reflexivity. Qed.

Section HUFFG.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtg.
Hypothesis HTFBLK : tr_flush_block_stmtE.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HFL : 0 <= flush <= 5.

Local Notation HKq := (HK L flush rest0 lo r fj F fc me).
Local Notation HKr := (HKret L flush rest0 lo r fj F fc me).
Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).

Lemma room_OUTh : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof using. intros s [H]. exact H. Qed.

Lemma huff_siteA : forall (Q : machine_state -> Prop) (X7 : deflate_state),
  SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp X7 -> flush_ok X7 0 -> fb_entry X7 0 -> ROOM (flush_block_only X7 0) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> HKr Q 0 (flush_block_only X7 0)) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> HKq Q Z_HUFF_HEAD (flush_block_only X7 0)) ->
  HKA L flush rest0 lo r fj F fc me Q X7.
Proof using HTFB HTFBLK CTX.
  intros Q X7 C FOK FE RM K0 K1. pose proof (SCFGg_fbo _ _ _ C FOK) as CF.
  unfold HKA. intros until m'. intros SI.
  eapply (huff_fbA L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q X7); [exact SI| exact FOK| exact FE| exact (g_lbs _ _ C)| exact (g_ws _ _ C)| exact (g_aout _ _ C)| exact (room_OUTh _ RM)|].
  apply (huff_aexit L flush inp rest0 lo r fj F fc me CTX Q); [exact (g_aout _ _ CF)| exact K0| exact K1].
Qed.

Lemma huff_tallyg : forall (Q : machine_state -> Prop) (s1 : deflate_state),
  SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp s1 -> hf_tally_ok fb_safe s1 -> htally_fe s1 -> ROOM (fst (st_bflush (fst (hf_tally s1)) (snd (hf_tally s1)))) ->
  (snd (st_bflush (fst (hf_tally s1)) (snd (hf_tally s1))) = LCont -> HKq Q Z_HUFF_HEAD (fst (st_bflush (fst (hf_tally s1)) (snd (hf_tally s1))))) ->
  (forall bs, snd (st_bflush (fst (hf_tally s1)) (snd (hf_tally s1))) = LRet bs -> HKr Q (bs_code bs) (fst (st_bflush (fst (hf_tally s1)) (snd (hf_tally s1))))) ->
  HKq Q Z_HUFF_LIT s1.
Proof using HTFB HTFBLK CTX.
  intros Q s1 C (DOK1 & LA1 & SL & SN0 & SN3 & SE & WB & LFC & FOK) FE3 RM KC KR. unfold htally_fe in FE3.
  pose proof C as [Cws Chs Clbs Cwrap Cnraw Cwrng Cain Caout Ctie].
  rewrite hf_tally_eq in RM, KC, KR, FOK, FE3. rewrite ?fst_prf in RM, KC, KR, FOK, FE3. rewrite ?snd_prf in RM, KC, KR, FOK, FE3.
  set (X7 := tlit1 (set_match_length s1 0)) in *.
  assert (C7 : SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp X7).
  { apply (SCFGg_SF _ _ _ (eq_trans (SF_tlit1 (set_match_length s1 0)) (SF_set_match_length0 s1)) C). }
  unfold HK. intros until m'. intros SI.
  eapply (huff_lit L flush inp rest0 lo r fj F fc me CTX Q s1);
    [ exact SI | exact (proj1 (ok_strstart _ DOK1)) | exact LA1 | rewrite <- Cws; exact SL | exact SN0 | rewrite <- Clbs; exact SN3 | exact SE
    | rewrite <- Cws; exact WB | exact LFC | exact Cws | exact Clbs | | ].
  - intros NE. replace (ds_sym_next s1 + 3 =? ds_sym_end s1) with false in KC by (symmetry; apply Z.eqb_neq; exact NE).
    rewrite st_bflush_false, fst_prf, snd_prf in KC. exact (KC eq_refl).
  - intros EQ. replace (ds_sym_next s1 + 3 =? ds_sym_end s1) with true in RM, KC, KR, FOK, FE3 by (symmetry; apply Z.eqb_eq; exact EQ).
    specialize (FOK eq_refl). apply fblk_ok_flush_ok in FOK. specialize (FE3 eq_refl).
    rewrite st_bflush_true'' in RM, KC, KR. rewrite fst_prf in RM, KC, KR. rewrite snd_prf in KC, KR.
    apply huff_siteA; [exact C7| exact FOK| exact FE3| exact RM| |].
    + intros A0. replace (cs_avail_out (ds_strm (flush_block_only X7 0)) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; exact A0). exact (KR need_more eq_refl).
    + intros A0. replace (cs_avail_out (ds_strm (flush_block_only X7 0)) =? 0) with false in KC by (symmetry; apply Z.eqb_neq; exact A0).
      exact (KC eq_refl).
Qed.

Lemma huff_tripg : forall (Q : machine_state -> Prop) (X : deflate_state),
  SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp X -> hf_trip_ok fb_safe X flush -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 -> htrip_fe X flush -> ROOM (fst (hf_body X flush)) ->
  (snd (hf_body X flush) = LCont -> HKq Q Z_HUFF_HEAD (fst (hf_body X flush))) ->
  (snd (hf_body X flush) = LBreak -> HKq Q Z_HUFF_TAIL (fst (hf_body X flush))) ->
  (forall bs, snd (hf_body X flush) = LRet bs -> HKr Q (bs_code bs) (fst (hf_body X flush))) ->
  HKq Q Z_HUFF_HEAD X.
Proof using HFL HTFB HTFBLK HFW CTX.
  intros Q X C TOK RBS TFE RM KC KB KR. pose proof TOK as (DOKX & FW & HOK). unfold htrip_fe in TFE.
  destruct (hfill_frameg inp X flush C (fun E => proj1 (FW E))) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cwrap Cnraw Cwrng Cain Caout Ctie].
  apply (huff_fill L flush inp rest0 lo r fj F fc me CTX HFW Q X); [exact (ok_look _ DOKX) | | | exact HFL | exact Cwrap | exact Cain | exact Ctie | exact RBS | | | ].
  -
    intros NZ. assert (EF : hf_fill X flush = (X, None)).
    { unfold hf_fill. replace (ds_lookahead X =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). reflexivity. }
    rewrite EF, fst_prf, snd_prf in HOK. destruct (HOK eq_refl) as (DOK1 & _ & SL & _). pose proof (proj1 (ok_strstart _ DOK1)). rewrite Cws in SL. lia.
  - intros E0. destruct (FW E0) as (W & _). rewrite Cws, Chs in W. exact W.
  -
    intros X1 EF.
    assert (ES : hf_body X flush = (X1, LRet need_more)) by (rewrite hf_body_eq2, EF; reflexivity).
    rewrite ES in KR. rewrite fst_prf, snd_prf in KR. exact (KR need_more eq_refl).
  -
    intros X1 EF.
    assert (ES : hf_body X flush = (X1, LBreak)) by (rewrite hf_body_eq2, EF; reflexivity).
    rewrite ES in KB. rewrite fst_prf, snd_prf in KB. exact (KB eq_refl).
  -
    intros X1 EF LA.
    assert (ES : hf_body X flush = st_bflush (fst (hf_tally X1)) (snd (hf_tally X1))) by (rewrite hf_body_eq2, EF; reflexivity).
    rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1, TFE. rewrite fst_prf in CF1. rewrite fst_prf, snd_prf in HOK. rewrite fst_prf, snd_prf in TFE.
    exact (huff_tallyg Q X1 CF1 (HOK eq_refl) (TFE eq_refl) RM KC KR).
Qed.

Lemma huff_tailallg : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp X1 -> tail0_ok fb_safe X1 flush -> htail_fe1 X1 flush -> ROOM (fst (huff_tailres X1 flush)) ->
  HKr Q (bs_code (snd (huff_tailres X1 flush))) (fst (huff_tailres X1 flush)) ->
  HKq Q Z_HUFF_TAIL X1.
Proof using HFL HTFB HTFBLK CTX.
  intros Q X1 C TOK [FEB FEC] RM KR. unfold tail0_ok in TOK. cbv zeta in TOK. destruct TOK as (DOKT & FOK & FOKD).
  pose proof (SCFGg_set_insert inp X1 0 C) as CT.
  assert (CT3 : ds_lit_bufsize (set_insert X1 0) = dl_lb L /\ ds_w_size (set_insert X1 0) = dl_ws L /\ 0 <= cs_avail_out (ds_strm (set_insert X1 0)) < 2^31)
    by (split; [exact (g_lbs _ _ CT)| split; [exact (g_ws _ _ CT)| exact (g_aout _ _ CT)]]).
  destruct CT3 as (CT1 & CT2 & CT3).
  unfold huff_tailres in RM, KR.
  apply (huff_tail1 L flush inp rest0 lo r fj F fc me CTX Q X1); [exact HFL| |].
  -
    intros HF. specialize (FOK HF). apply fblk_ok_flush_ok in FOK. specialize (FEB HF).
    replace (deflate_tail (set_insert X1 0) flush) with (deflate_tail (set_insert X1 0) Z_FINISH) in RM, KR by (rewrite HF; reflexivity).
    rewrite deflate_tail_finish_eq'' in RM, KR. rewrite fst_prf in RM, KR. rewrite snd_prf in KR.
    unfold HK. intros until m'. intros SI.
    eapply (huff_fbB L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q); [exact SI| exact FOK| exact FEB| exact CT1| exact CT2| exact CT3| exact (room_OUTh _ RM)|].
    apply (huff_finB L flush inp rest0 lo r fj F fc me CTX Q); [| exact (g_wrng _ _ (SCFGg_fbo _ _ _ CT FOK)) | exact (g_nraw _ _ (SCFGg_fbo _ _ _ CT FOK)) |].
    2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 1)) =? 0); exact KR. }
    pose proof (fbo_avail_out (set_insert X1 0) 1 FOK CT1 CT3). lia.
  -
    intros NF. rewrite (deflate_tail_nf_eq (set_insert X1 0) flush NF) in RM, KR.
    apply (huff_symC L flush rest0 lo r fj F fc me Q); [exact (ok_sn _ DOKT)| |].
    + intros S0. replace (ds_sym_next (set_insert X1 0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; exact S0). cbn [negb] in KR.
      rewrite fst_prf, snd_prf in KR. exact KR.
    + intros S1. specialize (FOKD NF S1). apply fblk_ok_flush_ok in FOKD. specialize (FEC NF S1).
      replace (ds_sym_next (set_insert X1 0) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; exact S1). cbn [negb] in RM, KR.
      rewrite fst_prf in RM, KR. rewrite snd_prf in KR.
      unfold HK. intros until m'. intros SI.
      eapply (huff_fbC L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q); [exact SI| exact FOKD| exact FEC| exact CT1| exact CT2| exact CT3| exact (room_OUTh _ RM)|].
      apply (huff_finC L flush inp rest0 lo r fj F fc me CTX Q); [|].
      2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 0)) =? 0); exact KR. }
      pose proof (fbo_avail_out (set_insert X1 0) 0 FOKD CT1 CT3). lia.
Qed.

Lemma huff_loopg : forall (f : nat) (X : deflate_state),
  SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp X -> hf_loop_ok fb_safe f X flush -> htail_safe flush f X -> hbs_ok f X flush -> hloop_fe f X flush -> htail_fe flush f X ->
  ROOM (fst (huff_res flush f X)) ->
  HKq (slow_post_gen r F fc L (fst (huff_res flush f X)) (bs_code (snd (huff_res flush f X))) inp rest0 lo me) Z_HUFF_HEAD X.
Proof using HFL HTFB HTFBLK HFW CTX.
  induction f as [|f IH]; intros X C LOK TS HBS LFE TFE RM; [destruct LOK|].
  rewrite hf_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite htail_safe_S in TS.
  rewrite hbs_ok_S in HBS. destruct HBS as [RBS HBS]. rewrite hloop_fe_S in LFE. destruct LFE as [TRFE LFE]. rewrite htail_fe_S in TFE.
  destruct (hbody_frameg inp X flush C TOK) as [C' O'].
  rewrite huff_res_S in RM |- *.
  remember (snd (hf_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply huff_tripg; [exact C| exact TOK| exact RBS| exact TRFE| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_hres inp flush f _ C' LOK)| exact RM].
    + intros _. apply IH; assumption.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    apply huff_tripg; [exact C| exact TOK| exact RBS| exact TRFE| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_htailres| exact RM].
    + intros E'. rewrite ES in E'. discriminate.
    + intros _. apply huff_tailallg; [exact C'| exact TS| exact TFE| exact RM|]. apply (huff_epi L flush inp rest0 lo r fj F fc me CTX).
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    rewrite fst_prf, snd_prf. rewrite fst_prf in RM.
    apply huff_tripg; [exact C| exact TOK| exact RBS| exact TRFE| exact RM| | |].
    + intros E'. rewrite ES in E'. discriminate.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs' E'. rewrite ES in E'. injection E' as <-. apply (huff_epi L flush inp rest0 lo r fj F fc me CTX).
Qed.
End HUFFG.

Theorem deflate_huff_specg : fill_window_stmtg -> tr_flush_block_stmtE -> tr_flush_bits_stmt -> deflate_huff_stmtg.
Proof.
  intros HFW HTFBLK HTFB. unfold deflate_huff_stmtg.
  intros until m. intros DR DIN TIE DOUT MI RELRO STK LO SP16 BEL IO SAFE HFL WS HS LBS WRAP NRAW WRNG AIN RAO ROOM HBS [LFE TFE] -> ->.
  unfold Z_DEFLATE_HUFF.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (st_lay _ _ _ _ (proj2 DR)) as LAY.
  assert (CTX : slow_ctx L inp rest0 lo r m) by (constructor; unfold Z_SLOW_STACK; unfold Z_HUFF_STACK in LO; assumption).
  destruct (huff_safe_open d flush SAFE) as (DW & LOK & TSAFE & _ & _).
  assert (C : SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp d) by (constructor; assumption).
  rewrite deflate_huff_res in ROOM.

  lay_open LAY. pose proof BEL as BEL0. below_open BEL0. pose proof IO as I0. io_open I0. unfold Z_HUFF_STACK in LO.
  pose proof (lo_s _ LAY) as BKs. unfold blk_ok in BKs.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl (slow_W L rest0 lo r) m) as MU. unfold slow_W in MU. cbn [r_sp r] in MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf. pose proof (wmono_refl usegs m) as WMf.
  carve_frame 64%nat STK.
  do 8 zs.
  zs. zstep. al8 (dl_As L). gF.
  do 8 zs.
  rewrite ?(zb_lxor_ones (dl_As L + 212)) by lia.
  name_mem mP.
  lazymatch type of FR with rw_cells _ _ _ (CB 8 ?x :: _) => set (fj := x) in FR end.
  assert (RM0 : Box (OUT (fst (huff_res flush (lz_fuel d) d)) <= length rest0)%nat) by (constructor; exact ROOM).
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_hres inp flush (lz_fuel d) d C LOK)| exact ROOM]. }
  assert (SI : HINV L flush rest0 lo r fj m d mP).
  { split.
    { apply (DREP_agree m mP L d DR).
      - eapply ag_blocks_munch; [exact LAY| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
      - apply (agree_on_of_munch [(lo, bv_unsigned sp)]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
    split; [apply (dout_munch _ m mP L rest0 _ DOUT RMd MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact RMd|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  eapply evt_mono.
  { eapply (huff_loopg L flush inp rest0 lo r fj F fc m CTX HFW HTFBLK HTFB HFL (lz_fuel d) d C LOK TSAFE HBS LFE TFE RM0). exact SI. }
  intros ms' P. unfold deflate_huff_post, deflate_bfn_post. rewrite deflate_huff_res. exact P.
Qed.
