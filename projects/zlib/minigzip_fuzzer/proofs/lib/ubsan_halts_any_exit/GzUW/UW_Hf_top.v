(** * GzUW.UW_Hf_top — deflate_huff (0x21490) on gzio_fuzzer's patched UBSan link (U-B2 row 15, port-design,
    2026-10-22)

    The U twin of the plain lineage's GzDA.Hf_top: [deflate_huff_specgU] proves learnings-courier's
    [GzUW.UW_DA_Stmt.deflate_huff_stmtg] from fill_window at any wrap ([UW_defl_iface.fill_window_stmtgW]),
    _tr_flush_block and _tr_flush_bits: the prologue (a 64-byte frame, s2 = 0xffffffff, s3 = s + 5888,
    s4 = s + 212, s5 = ~(s + 212)), then the loop by induction on the fuel ([huffU_loopg] over [huff_res]), each trip
    by [huffU_tripg] (fill, literal, flush site), the tail by [huffU_tailallg], and the epilogue [huffU_epi].  The
    statement's [hbs_ok] gives each trip's block_start bound, which fill_window_stmtgW asks; its [huff_fe]
    (GzUW.UW_Hf_fe) gives fb_entry at each flush site, which U's _tr_flush_block statement
    [U.Z_defl_iface.tr_flush_block_stmtE] asks. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model
  Z_slow_frame Z_slow_kit Zg_defl_iface Zg_slow_frame Zg_fast_model Z_ukit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 RefDeflSafeFB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import DA_Model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_defl_iface UW_DA_Stmt UW_Hf_defs UW_Hf_kit UW_Hf_model
  UW_Hf_safe UW_Hf_tail UW_Hf_fill UW_Hf_lit UW_Hf_fbA UW_Hf_fbB UW_Hf_fbC UW_Hf_fe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma hfU_bflush_true : forall s,
  st_bflush s true = (flush_block_only s 0, if cs_avail_out (ds_strm (flush_block_only s 0)) =? 0 then LRet need_more else LCont).
Proof. intros s. unfold st_bflush, flush_block. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

Lemma hfU_tail_finish_eq : forall t,
  deflate_tail t Z_FINISH = (flush_block_only t 1, if cs_avail_out (ds_strm (flush_block_only t 1)) =? 0 then finish_started else finish_done).
Proof. intros t. unfold deflate_tail, flush_block. change (Z_FINISH =? Z_FINISH) with true. cbv iota zeta. destruct (_ =? 0); reflexivity. Qed.

Lemma hfU_fst : forall {A B} (a : A) (b : B), fst (a, b) = a. Proof. reflexivity. Qed.
Lemma hfU_snd : forall {A B} (a : A) (b : B), snd (a, b) = b. Proof. reflexivity. Qed.

Lemma huU_fill_some : forall X flush X1 o, hu_fill X flush = (X1, Some o) ->
  o = if flush =? Z_NO_FLUSH then LRet need_more else LBreak.
Proof.
  intros X flush X1 o EF. unfold hu_fill in EF. destruct (ds_lookahead X =? 0); [|discriminate]. cbv zeta in EF.
  destruct (ds_lookahead (fill_window X) =? 0); [|discriminate].
  destruct (flush =? Z_NO_FLUSH); injection EF as _ E2; subst o; reflexivity.
Qed.

Section HUFFG.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtgW.
Hypothesis HTFBLK : tr_flush_block_stmtE.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HFL : 0 <= flush <= 5.

Local Notation HKq := (HKU L flush rest0 lo r fj F fc me).
Local Notation HKr := (HKretU L rest0 lo r fj F fc me).
Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).

Lemma room_OUThU : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof using. intros s [H]. exact H. Qed.

Lemma huffU_siteA : forall (Q : machine_state -> Prop) (X7 : deflate_state),
  SCFGg inp X7 -> flush_ok X7 0 -> fb_entry X7 0 -> ROOM (flush_block_only X7 0) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> HKr Q 0 (flush_block_only X7 0)) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> HKq Q UH_HEAD (flush_block_only X7 0)) ->
  HKAU L flush rest0 lo r fj F fc me Q X7.
Proof using HTFB HTFBLK CTX.
  intros Q X7 C FOK FE RM K0 K1. pose proof (SCFGg_fbo _ _ _ C FOK) as CF.
  apply (huffU_fbA L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q X7);
    [exact FOK| exact FE| exact (g_lbs _ _ C)| exact (g_ws _ _ C)| exact (g_aout _ _ C)| exact (room_OUThU _ RM)|].
  apply (huffU_aexit L flush inp rest0 lo r fj F fc me CTX); [exact (g_aout _ _ CF)| exact K0| exact K1].
Qed.

Lemma huffU_tripg : forall (Q : machine_state -> Prop) (X : deflate_state),
  SCFGg inp X -> huff_trip_ok 32768 32768 X flush -> htrip_fe X flush -> bs_rng X ->
  ROOM (fst (deflate_huff_body X flush)) ->
  (snd (deflate_huff_body X flush) = LCont -> HKq Q UH_HEAD (fst (deflate_huff_body X flush))) ->
  (snd (deflate_huff_body X flush) = LBreak -> flush <> Z_NO_FLUSH -> HKq Q UH_TAIL (fst (deflate_huff_body X flush))) ->
  (forall bs, snd (deflate_huff_body X flush) = LRet bs -> HKr Q (bs_code bs) (fst (deflate_huff_body X flush))) ->
  HKq Q UH_HEAD X.
Proof using HFL HTFB HTFBLK HFW CTX.
  intros Q X C TOK HFE BSB RM KC KB KR. pose proof TOK as (_ & FW & _ & HOK).
  destruct (hu_fill_frameg inp X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cwrap0 Cwrng Cain Caout Ctie].
  apply (huffU_fill L flush inp rest0 lo r fj F fc me CTX HFW Q X TOK HFL Cain Ctie BSB).
  -
    intros X1 o EF. pose proof (huU_fill_some X flush X1 o EF) as EO.
    assert (ES : deflate_huff_body X flush = (X1, o)) by (rewrite huff_body_eq, EF; reflexivity).
    rewrite ES in KR, KB. cbn [fst snd] in KR, KB.
    destruct (Z.eqb_spec flush Z_NO_FLUSH) as [F0|F0]; subst o.
    + apply (huffU_tail L flush inp rest0 lo r fj F fc me CTX Q X1 HFL).
      * intros _. exact (KR need_more eq_refl).
      * intros FF. exfalso. unfold Z_NO_FLUSH, Z_FINISH in *. lia.
      * intros NF. exfalso. unfold Z_NO_FLUSH in *. lia.
    + exact (KB eq_refl F0).
  -
    intros X1 EF.
    assert (ES : deflate_huff_body X flush = st_bflush (fst (st_lit (set_match_length X1 0))) (snd (st_lit (set_match_length X1 0))))
      by (rewrite huff_body_eq, EF; reflexivity).
    rewrite ES in RM, KC, KR. clear ES KB.
    unfold htrip_fe in HFE. rewrite EF in HOK, CF1, HFE. cbn [fst snd] in HOK, CF1, HFE. specialize (HOK eq_refl). specialize (HFE eq_refl).
    cbv zeta in HOK, HFE.
    destruct HOK as (SV1 & RLA1 & FOK).
    change (ds_lookahead (set_match_length X1 0)) with (ds_lookahead X1) in RLA1.
    pose proof (SCFGg_SF _ _ _ (SF_tlit1 _) (SCFGg_set_ml inp X1 0 CF1)) as C7.
    pose proof (tally_lit_eq (set_match_length X1 0)) as EL.
    remember (st_lit (set_match_length X1 0)) as P7 eqn:EP. destruct P7 as [Y7 b7]. injection EL as E7 Eb. subst b7. clear EP.
    cbn [fst snd] in RM, KC, KR, FOK, HFE. rewrite <- E7 in C7.
    change (ds_sym_next (set_match_length X1 0)) with (ds_sym_next X1) in RM, KC, KR, FOK, HFE.
    change (ds_sym_end (set_match_length X1 0)) with (ds_sym_end X1) in RM, KC, KR, FOK, HFE.
    apply (huffU_lit L flush inp rest0 lo r fj F fc me CTX Q X1 SV1 ltac:(lia) (g_ws _ _ CF1) (g_lbs _ _ CF1)).
    + intros NE. rewrite <- E7. replace (ds_sym_next X1 + 3 =? ds_sym_end X1) with false in KC by (symmetry; apply Z.eqb_neq; exact NE).
      exact (KC eq_refl).
    + intros EQ. rewrite <- E7. replace (ds_sym_next X1 + 3 =? ds_sym_end X1) with true in RM, KC, KR, FOK, HFE
        by (symmetry; apply Z.eqb_eq; exact EQ).
      specialize (FOK eq_refl). specialize (HFE eq_refl).
      rewrite hfU_bflush_true in RM, KC, KR. rewrite hfU_fst in RM, KC, KR. rewrite hfU_snd in KC, KR.
      apply huffU_siteA; [exact C7| exact FOK| exact HFE| exact RM| |].
      * intros A0. rewrite A0 in KR. exact (KR need_more eq_refl).
      * intros A0. replace (cs_avail_out (ds_strm (flush_block_only Y7 0)) =? 0) with false in KC
          by (symmetry; apply Z.eqb_neq; exact A0).
        exact (KC eq_refl).
Qed.

Lemma huffU_tailallg : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  SCFGg inp X1 -> flush <> Z_NO_FLUSH -> hr_tail_ok 32768 X1 flush -> htail_fe1 X1 flush ->
  ROOM (fst (huff_tailres X1 flush)) ->
  HKr Q (bs_code (snd (huff_tailres X1 flush))) (fst (huff_tailres X1 flush)) ->
  HKq Q UH_TAIL X1.
Proof using HFL HTFB HTFBLK CTX.
  intros Q X1 C NF0 (RSS & RSN & FOK & FOKD) (FE1 & FE0) RM KR.
  pose proof (SCFGg_set_insert inp X1 0 C) as CT.
  pose proof C as [_ _ _ CW1 CW2 _ _ _].
  assert (CT3 : ds_lit_bufsize (set_insert X1 0) = 16384 /\ ds_w_size (set_insert X1 0) = 32768
                /\ 0 <= cs_avail_out (ds_strm (set_insert X1 0)) < 2^31)
    by (split; [exact (g_lbs _ _ CT)| split; [exact (g_ws _ _ CT)| exact (g_aout _ _ CT)]]).
  destruct CT3 as (CT1 & CT2 & CT3).
  unfold huff_tailres in RM, KR.
  apply (huffU_tail L flush inp rest0 lo r fj F fc me CTX Q X1 HFL).
  - intros F0. exfalso. unfold Z_NO_FLUSH in NF0. lia.
  -
    intros HF. specialize (FOK HF). specialize (FE1 HF).
    replace (deflate_tail (set_insert X1 0) flush) with (deflate_tail (set_insert X1 0) Z_FINISH) in RM, KR by (rewrite HF; reflexivity).
    rewrite hfU_tail_finish_eq in RM, KR. rewrite hfU_fst in RM, KR. rewrite hfU_snd in KR.
    apply (huffU_fbB L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q);
      [exact FOK| exact FE1| exact CT1| exact CT2| exact CT3| exact (room_OUThU _ RM)|].
    apply (huffU_finB L flush inp rest0 lo r fj F fc me CTX); [|rewrite fbo_wrap; exact CW1 | rewrite fbo_wrap; exact CW2|].
    2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 1)) =? 0); exact KR. }
    pose proof (fbo_avail_out (set_insert X1 0) 1 FOK CT1 CT3). lia.
  -
    intros _ NF. rewrite (deflate_tail_nf_eq (set_insert X1 0) flush NF) in RM, KR.
    apply huffU_symC; [cbn [ds_sym_next set_insert]; clear - RSN; lia| |].
    + intros S0. replace (ds_sym_next (set_insert X1 0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; exact S0).
      cbn [negb] in KR. rewrite hfU_fst, hfU_snd in KR. exact KR.
    + intros S1. specialize (FOKD NF ltac:(cbn [ds_sym_next set_insert] in S1; exact S1)).
      specialize (FE0 NF ltac:(cbn [ds_sym_next set_insert] in S1; exact S1)).
      replace (ds_sym_next (set_insert X1 0) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; exact S1).
      cbn [negb] in RM, KR. rewrite hfU_fst in RM, KR. rewrite hfU_snd in KR.
      apply (huffU_fbC L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q);
        [exact FOKD| exact FE0| exact CT1| exact CT2| exact CT3| exact (room_OUThU _ RM)|].
      apply (huffU_finC L flush inp rest0 lo r fj F fc me CTX); [|].
      2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 0)) =? 0); exact KR. }
      pose proof (fbo_avail_out (set_insert X1 0) 0 FOKD CT1 CT3). lia.
Qed.

Lemma huffU_loopg : forall (f : nat) (X : deflate_state),
  SCFGg inp X -> huff_loop_ok 32768 32768 f X flush -> htail_safe flush f X -> hbs_ok f X flush ->
  hloop_fe f X flush -> htail_fe flush f X ->
  ROOM (fst (huff_res flush f X)) ->
  HKq (slow_post_gen r F fc L (fst (huff_res flush f X)) (bs_code (snd (huff_res flush f X))) inp rest0 lo me) UH_HEAD X.
Proof using HFL HTFB HTFBLK HFW CTX.
  induction f as [|f IH]; intros X C LOK TS HBS HFE TFE RM; [destruct LOK|].
  rewrite huff_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite htail_safe_S in TS.
  rewrite hloop_fe_S in HFE. destruct HFE as [HFE0 HFE]. rewrite htail_fe_S in TFE.
  cbn [hbs_ok] in HBS. destruct HBS as (BS0 & _ & HBS).
  destruct (hbody_frameg inp X flush C TOK) as [C' O'].
  rewrite huff_res_S in RM |- *.
  remember (snd (deflate_huff_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply huffU_tripg; [exact C| exact TOK| exact HFE0| exact BS0| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_hres inp flush f _ C' LOK)| exact RM].
    + intros _. apply IH; assumption.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    apply huffU_tripg; [exact C| exact TOK| exact HFE0| exact BS0| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_htailres| exact RM].
    + intros E'. rewrite ES in E'. discriminate.
    + intros _ NF. apply huffU_tailallg; [exact C'| exact NF| exact TS| exact TFE| exact RM|].
      apply (huffU_epi L inp rest0 lo r fj F fc me CTX).
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    rewrite hfU_fst, hfU_snd. rewrite hfU_fst in RM.
    apply huffU_tripg; [exact C| exact TOK| exact HFE0| exact BS0| exact RM| | |].
    + intros E'. rewrite ES in E'. discriminate.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs' E'. rewrite ES in E'. injection E' as <-. apply (huffU_epi L inp rest0 lo r fj F fc me CTX).
Qed.
End HUFFG.

Theorem deflate_huff_specgU : fill_window_stmtgW -> tr_flush_block_stmtE -> tr_flush_bits_stmt -> deflate_huff_stmtg.
Proof.
  intros HFW HTFBLK HTFB. unfold deflate_huff_stmtg.
  intros until m. intros DR DIN TIE DOUT MI RELRO STK LO SP16 BEL IO SAFE HFL WS HS LBS WRAP0 WRNG AIN RAO ROOM HBS HFEd -> ->.
  destruct HFEd as [HLF HTF].
  unfold Z_DEFLATE_HUFF.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (st_lay _ _ _ _ (proj2 DR)) as LAY.
  assert (CTX : slow_ctx L inp rest0 lo r m)
    by (constructor; first [assumption | unfold Z_SLOW_STACK, Z_HUFF_STACK in *; cbn [r_sp r]; lia]).
  destruct (huff_safe_open d flush SAFE WS HS) as (DW & LOK & TSAFE).
  assert (C : SCFGg inp d) by (constructor; assumption).
  rewrite deflate_huff_res in ROOM.
  assert (AS8 : dl_As L mod 8 = 0) by (pose proof (lo_s _ LAY) as BS; unfold blk_ok in BS; clear - BS; Z.div_mod_to_equations; lia).
  lay_open LAY. pose proof BEL as BEL0. below_open BEL0. pose proof IO as I0. io_open I0. unfold Z_HUFF_STACK in LO.
  pose proof (munch_refl (slow_W L rest0 lo r) m) as MU. unfold slow_W in MU. cbn [r_sp r] in MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf. pose proof (wmono_refl usegs m) as WMf.
  carve_frame 64%nat STK.
  uwalk UH_HEAD UH_TRAP. at_pc UH_HEAD.
  rewrite (zb_lxor_ones (dl_As L + 212)) by lia.
  name_mem mP.
  set (fj := firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))) in FR.
  assert (RM0 : Box (OUT (fst (huff_res flush (lz_fuel d) d)) <= length rest0)%nat) by (constructor; exact ROOM).
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_hres inp flush (lz_fuel d) d C LOK)| exact ROOM]. }
  assert (SI : HINVU L rest0 lo r fj m d mP).
  { split.
    { apply (DREP_agree m mP L d DR).
      - eapply ag_blocks_munch; [exact LAY| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
      - apply (agree_on_of_munch [(lo, bv_unsigned sp)]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
    split; [apply (dout_munch _ m mP L rest0 _ DOUT RMd MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact RMd|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  eapply evt_mono.
  { eapply (huffU_loopg L flush inp rest0 lo r fj F fc m CTX HFW HTFBLK HTFB HFL (lz_fuel d) d C LOK TSAFE HBS HLF HTF RM0).
    exact SI. }
  intros ms' P. unfold deflate_huff_post. rewrite deflate_huff_res. exact P.
Qed.
