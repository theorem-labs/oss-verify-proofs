(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* w5u-carry (       ): U/Zg_slow.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_trees_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_frame OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_ukit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_fbC OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_adler32 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_adler32_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_readbuf OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_slow_frame OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_slow_fill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zgs_fbA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zgs_fbB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zgs_hash OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zgs_dist2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zgs_dist OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zgs_lit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zgs_litT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zgs_misc OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_slow_fbD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow5 RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_slow: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).










Lemma fst_pr : forall {A B} (a : A) (b : B), fst (a, b) = a.
Proof. reflexivity. Qed.

Lemma snd_pr : forall {A B} (a : A) (b : B), snd (a, b) = b.
Proof. reflexivity. Qed.

(* mmap-port             w14u's model states zlib 1.4's FLUSH_BLOCK (Z/DeflateBlk: a last block with no room answers
   finish_started only if output is pending or a wrapper follows). With a wrapper (ds_wrap <> 0, SCFGg's g_nraw) it
   is the 1.3.1 answer, so the lemma takes that premise. *)
Lemma deflate_tail_finish_eq : forall t, ds_wrap (flush_block_only t 1) <> 0 ->
  deflate_tail t Z_FINISH = (flush_block_only t 1, if cs_avail_out (ds_strm (flush_block_only t 1)) =? 0 then finish_started else finish_done).
Proof.
  intros t W. unfold deflate_tail, flush_block. change (Z_FINISH =? Z_FINISH) with true. change (1 =? 0) with false.
  cbv iota zeta.
  destruct (cs_avail_out (ds_strm (flush_block_only t 1)) =? 0); [|reflexivity].
  replace (ds_wrap (flush_block_only t 1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact W).
  destruct (negb (ds_pending (flush_block_only t 1) =? 0)); reflexivity.
Qed.

Lemma st_bflush_true_o : forall s,
  st_bflush s true = (flush_block_only s 0, if cs_avail_out (ds_strm (flush_block_only s 0)) =? 0 then LRet need_more else LCont).
Proof. intros s. unfold st_bflush, flush_block. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

Section SLOWG.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtg.
Hypothesis HTFBLK : tr_flush_block_stmtE.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HFL : 0 <= flush <= 5.

Local Notation SKq := (SK L flush rest0 lo r fj F fc me).
Local Notation SKr := (SKret L flush rest0 lo r fj F fc me).
Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).


















Lemma room_OUTg : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma slow_decg : forall (Q : machine_state -> Prop) (X4 : deflate_state),
  SCFGg inp X4 -> sdec_ok 32768 X4 -> sdec_fe X4 -> ROOM (fst (st_decide X4)) ->
  (snd (st_decide X4) = LCont -> SKq Q Z_SLOW_HEAD (fst (st_decide X4))) ->
  (forall bs, snd (st_decide X4) = LRet bs -> SKr Q (bs_code bs) (fst (st_decide X4))) ->
  KD L flush rest0 lo r fj F fc me Q X4.
Proof.
  intros Q X4 C (SV & RLA & D) FEd RM KC KR.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  pose proof C as [Cws Chs Clbs Cwrap Cwrap0 Cwrng Cain Caout Ctie].
  apply slow_decide; [exact HFL| exact Rpl| exact Rml| exact Rma| | |].
  -
    intros DC. rewrite DC in D. pose proof D as (PLLA & SL3 & DD & RLA' & FOK).
    pose proof (SCFGg_SF _ _ _ (SF_st_sdist' X4) C) as C'.
    assert (ED : st_decide X4 = st_bflush (fst (st_sdist X4)) (snd (st_sdist X4))) by (unfold st_decide; rewrite DC; reflexivity).
    rewrite ED in RM, KC, KR. clear ED.
    intros until m'. intros SI.
    eapply (slow_dist L flush inp rest0 lo r fj F fc me CTX HFL Q X4); [exact SI| exact SV| exact DC| exact D| lia| exact Cws| exact Chs| exact Clbs| |].
    + intros B. rewrite B in KC. rewrite st_bflush_false in KC. rewrite fst_pr, snd_pr in KC. exact (KC eq_refl).
    + intros B. specialize (FOK B). rewrite B in RM, KC, KR. rewrite st_bflush_true_o in RM, KC, KR. rewrite ?fst_pr, ?snd_pr in RM, KC, KR.
      pose proof (SCFGg_fbo _ _ _ C' FOK) as CF.
      unfold KA. intros until m'0. intros SI'.
      eapply (slow_fbA L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q); [exact SI'| exact FOK| exact (proj1 FEd DC B)| exact (g_lbs _ _ C')| exact (g_ws _ _ C')| exact (g_aout _ _ C')| exact (room_OUTg _ RM)|].
      apply (slow_aexit L flush inp rest0 lo r fj F fc me CTX); [exact (g_aout _ _ CF)| |].
      * intros A0. rewrite A0 in KR. exact (KR need_more eq_refl).
      * intros A0. replace (cs_avail_out (ds_strm (flush_block_only (fst (st_sdist X4)) 0)) =? 0) with false in KC by (symmetry; apply Z.eqb_neq; exact A0).
        exact (KC eq_refl).
  -
    intros DC MA. rewrite DC in D. replace (negb (ds_match_available X4 =? 0)) with true in D by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact MA).
    destruct D as (SS1 & FOK & S2).
    unfold st_decide in RM, KC, KR. rewrite DC in RM, KC, KR.
    replace (negb (ds_match_available X4 =? 0)) with true in RM, KC, KR by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact MA).
    rewrite st_slit_eq in RM, KC, KR. cbv zeta in RM, KC, KR, S2. cbn [fst snd] in RM, KC, KR.
    pose proof (SCFGg_SF _ _ _ (SF_slit1 X4) C) as C1.

    assert (LT : forall Y, SCFGg inp Y -> 0 <= ds_strstart Y -> 1 <= ds_lookahead Y -> ds_strstart Y + ds_lookahead Y <= 2 * 32768 ->
              ROOM (ltail_st Y) ->
              ((if cs_avail_out (ds_strm (ltail_st Y)) =? 0 then LRet need_more else LCont) = LCont -> SKq Q Z_SLOW_HEAD (ltail_st Y)) ->
              (forall bs, (if cs_avail_out (ds_strm (ltail_st Y)) =? 0 then LRet need_more else LCont) = LRet bs -> SKr Q (bs_code bs) (ltail_st Y)) ->
              SKq Q Z_SLOW_LTAIL Y).
    { intros Y CY Y1 Y2 Y3 RY KCY KRY. apply (slow_ltail L flush inp rest0 lo r fj F fc me CTX Q Y); [lia| lia| exact (g_aout _ _ CY)| |].
      - intros A0. replace (cs_avail_out (ds_strm (ltail_st Y))) with (cs_avail_out (ds_strm Y)) in KRY by reflexivity.
        rewrite A0 in KRY. exact (KRY need_more eq_refl).
      - intros A0. replace (cs_avail_out (ds_strm (ltail_st Y))) with (cs_avail_out (ds_strm Y)) in KCY by reflexivity.
        replace (cs_avail_out (ds_strm Y) =? 0) with false in KCY by (symmetry; apply Z.eqb_neq; exact A0). exact (KCY eq_refl). }
    intros until m'. intros SI.
    eapply (slow_tlit L flush inp rest0 lo r fj F fc me CTX Q X4); [exact SI| exact SV| exact SS1| lia| exact Cws| exact Clbs| |].
    + intros B. apply Z.eqb_neq in B. rewrite B in RM, KC, KR, S2. destruct S2 as (Y1 & Y2 & Y3).
      apply LT; [exact C1| exact Y1| exact Y2| exact Y3| exact RM| exact KC| exact KR].
    + intros B. pose proof (proj2 (Z.eqb_eq _ _) B) as BE. pose proof (proj2 FEd DC MA BE) as FBB. rewrite BE in RM, KC, KR, S2. destruct S2 as (Y1 & Y2 & Y3). specialize (FOK BE).
      pose proof (SCFGg_fbo _ _ _ C1 FOK) as CF.
      intros until m'0. intros SI'.
      eapply (slow_fbB L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q); [exact SI'| exact FOK| exact FBB| exact (g_lbs _ _ C1)| exact (g_ws _ _ C1)| exact (g_aout _ _ C1)| |].
      * apply room_OUTg. destruct RM as [RM]. constructor. rewrite (OUT_SF _ _ (SF_ltail_st _)) in RM. exact RM.
      * apply LT; [exact CF| exact Y1| exact Y2| exact Y3| exact RM| exact KC| exact KR].
  -
    intros DC MA. unfold st_decide in RM, KC, KR. rewrite DC in RM, KC, KR.
    replace (negb (ds_match_available X4 =? 0)) with false in RM, KC, KR by (symmetry; apply negb_false_iff; apply Z.eqb_eq; exact MA).
    rewrite st_avail_eq in RM, KC, KR. cbn [fst snd] in RM, KC, KR.
    apply (slow_avail L flush inp rest0 lo r fj F fc me CTX Q X4); [lia| lia| exact (KC eq_refl)].
Qed.

Lemma slow_tripg : forall (Q : machine_state -> Prop) (X : deflate_state),
  SCFGg inp X -> strip_ok 32768 32768 X flush -> strip_fe X flush -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 -> ROOM (fst (st_sbody X flush)) ->
  (snd (st_sbody X flush) = LCont -> SKq Q Z_SLOW_HEAD (fst (st_sbody X flush))) ->
  (snd (st_sbody X flush) = LBreak -> SKq Q Z_SLOW_TAIL (fst (st_sbody X flush))) ->
  (forall bs, snd (st_sbody X flush) = LRet bs -> SKr Q (bs_code bs) (fst (st_sbody X flush))) ->
  SKq Q Z_SLOW_HEAD X.
Proof.
  intros Q X C TOK SFE BS RM KC KB KR. pose proof TOK as (_ & FW & _ & HOK).
  destruct (fill_frameg inp X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cwrap Cwrap0 Cwrng Cain Caout Ctie].
  unfold SK. intros until m'. intros SI.
  eapply (slow_fillg L flush inp rest0 lo r fj F fc me CTX HFW Q X); [exact SI| exact TOK| exact HFL| exact Cwrap| exact Cain| exact Ctie| exact BS| | | |].
  -
    intros X1 EF.
    assert (ES : st_sbody X flush = (X1, LRet need_more)) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite ES in KR. rewrite fst_pr, snd_pr in KR. exact (KR need_more eq_refl).
  -
    intros X1 EF.
    assert (ES : st_sbody X flush = (X1, LBreak)) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite ES in KB. rewrite fst_pr, snd_pr in KB. exact (KB eq_refl).
  -
    intros X1 EF LA3.
    assert (ES : st_sbody X flush = st_srest X1) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite (st_srest_hi X1 LA3) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    assert (SHF : shash_fe X1) by (unfold strip_fe in SFE; rewrite EF in SFE; exact (SFE eq_refl)).
    pose proof (shash_fe_hi _ SHF LA3) as FEH.
    rewrite EF in HOK, CF1. rewrite fst_pr in CF1. rewrite fst_pr, snd_pr in HOK.
    destruct (shash_ok_hi _ _ (HOK eq_refl) LA3) as (SV1 & RLA1 & LMOK & DOK).
    pose proof SV1 as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
    pose proof (SCFGg_SF _ _ _ (SF_hash_st X1) CF1) as CH.
    assert (E4 : SF (st_lm (hash_st X1) (hash_hh X1)) = SF X1) by (rewrite SF_st_lm; apply SF_hash_st).
    apply (slow_hash L flush inp rest0 lo r fj F fc me CTX Q X1 SV1 LA3 (g_ws _ _ CF1) (g_hs _ _ CF1)).
    apply (slow_lm L flush inp rest0 lo r fj F fc me CTX Q (hash_st X1) (hash_hh X1)).
    + exact Rml.
    + exact Rlazy.
    + exact (g_ws _ _ CH).
    + rewrite (g_ws _ _ CF1) in Rsl. unfold hash_st, RefDeflSlow2.ins_str. dsred. lia.
    + reflexivity.
    + unfold hash_hh. rewrite (g_hs _ _ CF1) in Rhb, Rhm.
      pose proof (update_hash_range X1 (ds_ins_h X1) (arr_get (ds_window X1) (ds_strstart X1 + 2)) ltac:(lia)) as RH.
      pose proof (Rhb (update_hash X1 (ds_ins_h X1) (arr_get (ds_window X1) (ds_strstart X1 + 2))) ltac:(lia)) as RHH. lia.
    + exact Rstrat.
    + exact LMOK.
    + exact (proj1 DOK).
    + apply slow_decg; [exact (SCFGg_SF _ _ _ E4 CF1)| exact DOK| exact FEH| exact RM| exact KC| exact KR].
  -
    intros X1 EF LA3.
    assert (ES : st_sbody X flush = st_srest X1) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite (st_srest_lo X1 LA3) in ES. rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    assert (SHF : shash_fe X1) by (unfold strip_fe in SFE; rewrite EF in SFE; exact (SFE eq_refl)).
    pose proof (shash_fe_lo _ SHF LA3) as FEL. rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in FEL.
    rewrite EF in HOK, CF1. rewrite fst_pr in CF1. rewrite fst_pr, snd_pr in HOK.
    destruct (shash_ok_lo _ _ (HOK eq_refl) LA3) as (_ & _ & _ & DOK). rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in DOK.
    apply slow_decg; [exact (SCFGg_SF _ _ _ (SF_prev_st X1) CF1)| exact DOK| exact FEL| exact RM| exact KC| exact KR].
Qed.

Lemma slow_tail1 : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  0 <= ds_match_available X1 <= 1 ->
  (ds_match_available X1 = 0 -> SKq Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x7bc)%Z) X1) ->
  (ds_match_available X1 <> 0 -> SKq Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x6dc)%Z) X1) ->
  SKq Q Z_SLOW_TAIL X1.
Proof.
  intros Q X1 Rma K0 K1. unfold SK. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [_ ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA. unfold slowR, Z_SLOW_TAIL.
  zs. zstep. if_cases KM; zify_cond KM; rewrite ?unsigned_lit in KM by lia.
  - eapply (K0 KM). exact SI.
  - eapply (K1 KM). exact SI.
Qed.

Lemma slow_tail2g : forall (Q : machine_state -> Prop) (Y : deflate_state),
  0 <= ds_strstart Y <= 65536 ->
  (flush = Z_FINISH -> forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
     SINV L flush rest0 lo r fj me (tail_st Y) m' ->
     evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_strstart (tail_st Y))) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x7dc)%Z)) fc None m' (seg_rom usegs))) ->
  (flush <> Z_FINISH -> forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
     SINV L flush rest0 lo r fj me (tail_st Y) m' ->
     evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_strstart (tail_st Y))) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x81c)%Z)) fc None m' (seg_rom usegs))) ->
  SKq Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x7bc)%Z) Y.
Proof.
  intros Q Y Rss HK HKD. unfold SK. intros until m'. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold slowR. unfold slow_frame in FR. unfold slow_W in MU. unfold Z_FINISH in HK, HKD.
  name_mem mA.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zs. zs. zs. zstep.
  eapply (evt_cut usegs (fun ms' => ms' = MS (slowR L flush r y1 y5 y6 y7 (wz (ds_strstart Y)) (wz (if ds_strstart Y <? 2 then ds_strstart Y else 2)) (wz 4)
                                                  y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x7d4)%Z)) fc None mA (seg_rom usegs))).
  { if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    - zs. apply evt_done. unfold slowR. replace (ds_strstart Y <? 2) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
    - zs. zs. apply evt_done. unfold slowR. replace (ds_strstart Y <? 2) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
  intros ms' ->. unfold slowR.
  assert (Rins : 0 <= (if ds_strstart Y <? 2 then ds_strstart Y else 2) <= 2) by (destruct (Z.ltb_spec (ds_strstart Y) 2); lia).
  zs. name_mem mB. zstep.
  assert (SI : SINV L flush rest0 lo r fj me (tail_st Y) mB).
  { tr_groups MUf WMf.
    split; [split|].
    - exact ZS.
    - unfold tail_st. change (MIN_MATCH - 1) with 2. constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
    - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  - eapply (HKD ltac:(lia)). exact SI.
  - eapply (HK ltac:(lia)). exact SI.
Qed.

Lemma slow_symD : forall (Q : machine_state -> Prop) (Z1 : deflate_state),
  0 <= ds_sym_next Z1 < 2^31 ->
  (ds_sym_next Z1 = 0 -> SKr Q 1 Z1) ->
  (ds_sym_next Z1 <> 0 -> forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
     SINV L flush rest0 lo r fj me Z1 m' ->
     evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_strstart Z1)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x824)%Z)) fc None m' (seg_rom usegs))) ->
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r fj me Z1 m' ->
    evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_strstart Z1)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x81c)%Z)) fc None m' (seg_rom usegs)).
Proof.
  intros Q Z1 Rsn K0 KD. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [_ ST]. destruct ST as [GA _ _ GD _ _ _ _ _ _ _ _ _ _ _ LAY1]. open_D GD. unfold slowR.
  zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
  -
    zs. unfold SKret, Z_SLOW_EPI in K0. eapply (K0 ltac:(lia)). exact SI.
  - eapply (KD ltac:(lia)). exact SI.
Qed.

Lemma slow_finD : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  SKr Q (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1) Z0 ->
  SK L flush rest0 lo r fj F fc me Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x8fc)%Z) Z0.
Proof.
  intros Q Z0 RNG HK. unfold SK. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI.
  assert (BU : forall w : Z, bv_unsigned (wz w) = w mod 2^64).
  { intro w. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64)%Z. reflexivity. }
  pose proof (sc_lay _ _ _ _ _ _ CTX) as LAY. destruct LAY as [lo_s lo_w lo_p lo_S].
  pose proof SI as (DR & DOUT & BOX & FR & STK & MU & WM & MI).
  destruct DR as [ZS ST]. open_DST ST. open_A GA.
  destruct ZS as (p1 & p2 & p3 & resv & ZC).
  pose proof (rw_cells_read_at usegs m' (dl_As L) _ 0 (C8 (wz (dl_S L))) 8 (wa (dl_As L + 0)) GA ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RS.
  pose proof (rw_cells_read_at usegs m' (dl_S L) _ 32 (C4 (wz (cs_avail_out (ds_strm Z0)))) 4 (wa (dl_S L + 32)) ZC ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RA.
  unfold slowR.
  repeat zs.
  assert (NZ : bv_eqb (wz (dl_S L)) (wz 0) = false)
    by (unfold bv_eqb; rewrite !unsigned_lit by lia; cbn; apply Z.eqb_neq; lia).
  rewrite ?NZ. cbv beta iota.
  repeat zs.
  assert (AL : Z.land (dl_S L) 7 = 0) by (al8 (dl_S L); lia).
  rewrite AL.
  replace (bv_eqb (wz 0) (wz 0)) with true by reflexivity.
  cbn [negb]. cbv beta iota.
  repeat zs.
  destruct (Z.eq_dec (cs_avail_out (ds_strm Z0)) 0) as [EZ | NZ0].
  - rewrite EZ in *. replace (bv_eqb (wz 0) (wz 0)) with true by reflexivity. cbv beta iota.
    repeat zs.
    exact (HK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' SI).
  - assert (AV : bv_eqb (wz (cs_avail_out (ds_strm Z0))) (wz 0) = false)
      by (unfold bv_eqb; rewrite !unsigned_lit by lia; cbn; apply Z.eqb_neq; lia).
    rewrite AV. cbv beta iota.
    repeat zs.
    replace (cs_avail_out (ds_strm Z0) =? 0) with false in HK by (symmetry; apply Z.eqb_neq; exact NZ0).
    exact (HK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' SI).
Qed.

Lemma slow_tailallg : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  SCFGg inp X1 -> stail_ok 32768 X1 flush -> stail_fe X1 -> flush <> Z_NO_FLUSH -> ROOM (fst (slow_tailres X1 flush)) ->
  SKr Q (bs_code (snd (slow_tailres X1 flush))) (fst (slow_tailres X1 flush)) ->
  SKq Q Z_SLOW_TAIL X1.
Proof.
  intros Q X1 C (SV & RSS & MA1 & S2) FE HNF RM KR. unfold stail_fe in FE.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  pose proof C as [Cws Chs Clbs Cwrap Cwrap0 Cwrng Cain Caout Ctie].
  assert (ETL : slow_tailres X1 flush = deflate_tail (tail_st (if negb (ds_match_available X1 =? 0) then break1_st X1 else X1)) flush) by reflexivity.
  rewrite ETL in RM, KR. clear ETL. cbv zeta in S2.

  assert (T2 : forall s2, s2 = (if negb (ds_match_available X1 =? 0) then break1_st X1 else X1) -> SCFGg inp s2 -> SKq Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x7bc)%Z) s2).
  { intros s2 E2 C2. rewrite <- E2 in RM, KR, S2, FE. clear E2. destruct S2 as (RS2 & RSN & FOK & FOKD).
    assert (CT : ds_lit_bufsize (tail_st s2) = 16384 /\ ds_w_size (tail_st s2) = 32768 /\ 0 <= cs_avail_out (ds_strm (tail_st s2)) < 2^31)
      by (split; [exact (g_lbs _ _ C2)| split; [exact (g_ws _ _ C2)| exact (g_aout _ _ C2)]]).
    destruct CT as (CT1 & CT2 & CT3).
    apply (slow_tail2g Q s2); [lia| |].
    -
      intros HF. specialize (FOK HF). replace (deflate_tail (tail_st s2) flush) with (deflate_tail (tail_st s2) Z_FINISH) in RM, KR by (rewrite HF; reflexivity).
      assert (WR : ds_wrap (flush_block_only (tail_st s2) 1) <> 0).
      { assert (CTS0 : SCFGg inp (tail_st s2)) by (destruct C2; constructor; assumption).
        exact (g_nraw _ _ (SCFGg_fbo _ _ _ CTS0 FOK)). }
      rewrite (deflate_tail_finish_eq _ WR) in RM, KR. rewrite fst_pr in RM, KR. rewrite snd_pr in KR.
      intros until m'. intros SI.
      eapply (slow_fbC L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q); [exact SI| exact FOK| exact (FE 1 ltac:(lia))| exact CT1| exact CT2| exact CT3| exact (room_OUTg _ RM)|].
      assert (CTS : SCFGg inp (tail_st s2)) by (destruct C2; constructor; assumption).
      pose proof (SCFGg_fbo _ _ _ CTS FOK) as CF.
      apply (slow_fin L flush inp rest0 lo r fj F fc me CTX); [| exact (g_nraw _ _ CF)| pose proof (g_wrng _ _ CF); lia|].
      2:{ destruct (cs_avail_out (ds_strm (flush_block_only (tail_st s2) 1)) =? 0); exact KR. }
      pose proof (fbo_avail_out (tail_st s2) 1 FOK CT1 CT3). lia.
    -
      intros NF. specialize (FOKD NF). rewrite (deflate_tail_nf_eq (tail_st s2) flush NF) in RM, KR.
      apply slow_symD; [cbn [ds_sym_next tail_st set_insert]; clear - RSN; lia| |].
      + intros S0. replace (ds_sym_next (tail_st s2) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; exact S0). cbn [negb] in KR.
        rewrite fst_pr, snd_pr in KR. exact KR.
      + intros S1. specialize (FOKD S1). replace (ds_sym_next (tail_st s2) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; exact S1). cbn [negb] in RM, KR.
        rewrite fst_pr in RM, KR. rewrite snd_pr in KR.
        intros until m'. intros SI.
        eapply (slow_fbD L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q); [exact SI| exact FOKD| exact (FE 0 ltac:(lia))| exact CT1| exact CT2| exact CT3| exact (room_OUTg _ RM)|].
        apply slow_finD; [|].
        2:{ destruct (cs_avail_out (ds_strm (flush_block_only (tail_st s2) 0)) =? 0); exact KR. }
        pose proof (fbo_avail_out (tail_st s2) 0 FOKD CT1 CT3). lia. }
  apply slow_tail1; [exact Rma| |].
  - intros M0. apply T2; [|exact C]. replace (ds_match_available X1 =? 0) with true by (symmetry; apply Z.eqb_eq; exact M0). reflexivity.
  - intros M1. specialize (MA1 M1). rewrite Cws in Rsl.
    intros until m'. intros SI.
    eapply (slow_tlitT L flush inp rest0 lo r fj F fc me CTX Q X1); [exact SI| exact SV| exact MA1| lia| exact Cws| exact Clbs|].
    apply T2; [|exact (SCFGg_SF _ _ _ (SF_break1_st X1) C)].
    replace (ds_match_available X1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact M1). reflexivity.
Qed.

Lemma lm1_g : forall x, 0 <= x < 2^64 -> Z.lxor x 18446744073709551615 = 18446744073709551615 - x.
Proof.
  intros x Hx.
  pose proof (Z.add_lxor_2land x 18446744073709551615) as H.
  assert (HL : Z.land x 18446744073709551615 = x).
  { replace 18446744073709551615 with (Z.ones 64) by (rewrite Z.ones_equiv; reflexivity).
    rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  rewrite HL in H. lia.
Qed.

Lemma slow_loopg : forall (f : nat) (X : deflate_state),
  SCFGg inp X -> sloop_ok 32768 32768 f X flush -> tail_safe flush f X -> Z_defl_iface.sbs_ok f X flush ->
  sloop_fe f X flush -> tail_fe flush f X -> ROOM (fst (slow_res flush f X)) ->
  SKq (slow_post_gen r F fc L (fst (slow_res flush f X)) (bs_code (snd (slow_res flush f X))) inp rest0 lo me) Z_SLOW_HEAD X.
Proof using L flush inp rest0 lo r fj F fc me CTX HFW HTFBLK HTFB HFL.
  induction f as [|f IH]; intros X C LOK TS SBSo LFE TFE RM; [destruct LOK|].
  rewrite sloop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite tail_safe_S in TS.
  rewrite Z_defl_iface.sbs_ok_S in SBSo. destruct SBSo as [BS SBSo].
  rewrite sloop_fe_S in LFE. destruct LFE as [SFE LFE]. rewrite tail_fe_S in TFE.
  destruct (sbody_frameg inp X flush C TOK) as [C' O'].
  rewrite slow_res_S in RM |- *.
  remember (snd (st_sbody X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply slow_tripg; [exact C| exact TOK| exact SFE| exact BS| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_resg inp flush f _ C' LOK)| exact RM].
    + intros _. apply IH; assumption.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    pose proof (sbody_break_flush X flush ES) as HNF.
    apply slow_tripg; [exact C| exact TOK| exact SFE| exact BS| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_tailres| exact RM].
    + intros E'. rewrite ES in E'. discriminate.
    + intros _. apply slow_tailallg; [exact C'| exact TS| exact TFE| exact HNF| exact RM|]. apply (slow_epi L flush inp rest0 lo r fj F fc me CTX).
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    rewrite fst_pr, snd_pr. rewrite fst_pr in RM.
    apply slow_tripg; [exact C| exact TOK| exact SFE| exact BS| exact RM| | |].
    + intros E'. rewrite ES in E'. discriminate.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs' E'. rewrite ES in E'. injection E' as <-. apply (slow_epi L flush inp rest0 lo r fj F fc me CTX).
Qed.

End SLOWG.

Theorem deflate_slow_specg : fill_window_stmtg -> tr_flush_block_stmtE -> tr_flush_bits_stmt -> deflate_slow_stmtg.
Proof.
  intros HFW HTFBLK HTFB. unfold deflate_slow_stmtg.
  intros until m. intros DR DIN TIE DOUT MI RELRO STK LO SP16 BEL IO SAFE HFL WS HS LBS WRAP WRAP0 WRNG AIN RAO ROOM SBS FE -> ->.
  unfold Z_DEFLATE_SLOW.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (st_lay _ _ _ _ (proj2 DR)) as LAY.
  assert (CTX : slow_ctx L inp rest0 lo r m) by (constructor; assumption).
  destruct SAFE as (DW & LOK & TSAFE). destruct FE as (LFE & TFE). rewrite WS, HS in LOK. rewrite WS in TSAFE.
  assert (C : SCFGg inp d) by (constructor; assumption).
  rewrite deflate_slow_res in ROOM.

  lay_open LAY. pose proof BEL as BEL0. below_open BEL0. pose proof IO as I0. io_open I0. unfold Z_SLOW_STACK in LO.
  pose proof (munch_refl (slow_W L rest0 lo r) m) as MU. unfold slow_W in MU. cbn [r_sp r] in MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf. pose proof (wmono_refl usegs m) as WMf.
  carve_frame 128%nat STK.
  do 14 zs. zs.
  assert (NZA : bv_eqb (wz (dl_As L)) (wz 0) = false)
    by (unfold bv_eqb; rewrite !unsigned_lit by lia; cbn; apply Z.eqb_neq; lia).
  rewrite ?NZA. cbv beta iota.
  do 3 zs.
  destruct (lo_s L LAY) as (_ & M16 & _).
  assert (AL : Z.land (dl_As L) 7 = 0).
  { replace 7 with (Z.ones 3) by reflexivity. rewrite Z.land_ones by lia. change (2^3) with 8. lia. }
  rewrite AL.
  replace (bv_eqb (wz 0) (wz 0)) with true by reflexivity.
  cbn [negb]. cbv beta iota.
  do 20 zs. name_mem mP.
  assert (RM0 : Box (OUT (fst (slow_res flush (lz_fuel d) d)) <= length rest0)%nat) by (constructor; exact ROOM).
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_resg inp flush (lz_fuel d) d C LOK)| exact ROOM]. }
  assert (SI : exists fjv, SINV L flush rest0 lo r fjv m d mP).
  { eexists. split.
    { apply (DREP_agree m mP L d DR).
      - eapply ag_blocks_munch; [exact LAY| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
      - apply (agree_on_of_munch [(lo, bv_unsigned sp)]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
    split; [apply (dout_munch _ m mP L rest0 _ DOUT RMd MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact RMd|]. eexists. split; [exact (proj1 FR)| rewrite sframe_size; exact (proj2 FR)]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  destruct SI as [fjv SI].
  pose proof (slow_loopg L flush inp rest0 lo r fjv F fc m CTX HFW HTFBLK HTFB HFL (lz_fuel d) d C LOK TSAFE SBS LFE TFE RM0) as KL.
  unfold SK in KL. unfold slowR, mkR in KL.
  replace (18446744073709551615 - (dl_As L + 2504)) with (Z.lxor (dl_As L + 2504) 18446744073709551615) in KL
    by (apply lm1_g; lia).
  replace (18446744073709551615 - (dl_As L + 212)) with (Z.lxor (dl_As L + 212) 18446744073709551615) in KL
    by (apply lm1_g; lia).
  eapply evt_mono.
  { replace (wz (-1)) with (wz 18446744073709551615) by (apply Z_to_bv_eqm; reflexivity). exact (KL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI). }
  intros ms' P. unfold deflate_slow_post. rewrite deflate_slow_res. exact P.
Qed.
