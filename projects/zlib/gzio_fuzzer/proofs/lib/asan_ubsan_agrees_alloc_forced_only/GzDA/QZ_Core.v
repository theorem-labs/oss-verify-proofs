(* SPDX-License-Identifier: MIT *)
(** * GzDA.QZ_Core: deflate() keeps [QZ] (K3's composition)

    [core_QZ] follows [RefDeflSafeI4.core_result]'s walk (as [GzDA.AI_Core.core_ai] does) and carries [QZ]. Every
    step outside the block functions keeps the fields QZ reads ([QF]: mode, prev / match lengths, matches, the hash
    chains, strstart, block_start, match_available, sym_next, lookahead); deflate sets last_flush to the flush
    value before any block function runs, so [qz_pri] holds vacuously from there on.  The block functions are K3's
    five arms ([QZ_St], [QZ_Hf], [QZ_Rl], [QZ_Lz]).  A Z_FULL_FLUSH block end clears the hash head (so every chain
    fact holds) and, with no lookahead, resets strstart and block_start to 0, which PQ allows since the arm left no
    pending symbol or literal ([QZ_bdone]).  [core_QZ_call] states it in [GzDA.Br_qz]'s Section Call shape. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe FillWinModel FlushBlockModel RefDeflateRel RefDeflSafeL1 RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3
  RefDeflSafeI4 RefDeflSafeI5b RefDeflSafeI6 RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL3 RefDeflSafeL4 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_pat Br_qzd QZ_Arm QZ_St QZ_Hf QZ_Rl QZ_Lz AI_Gen AI_Lf.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The fields QZ reads *)

Definition QF (s : deflate_state) :=
  (ds_level s, ds_strategy s, ds_prev_length s, ds_match_length s, ds_matches s, ds_head s, ds_prev s, ds_hash_size s,
   ds_w_mask s, ds_w_size s, ds_strstart s, ds_block_start s, ds_match_available s, ds_sym_next s, ds_lookahead s).

Lemma QZ_QF : forall s s', QF s' = QF s -> (ds_last_flush s' = ds_last_flush s \/ ds_last_flush s' <> -2) -> QZ s -> QZ s'.
Proof.
  intros s s' E L Q. unfold QF in E.
  injection E as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15.
  assert (Ed : dmode s' = dmode s) by (unfold dmode; rewrite E1, E2; reflexivity).
  assert (Ch : forall BH BP, CHAIN s BH BP -> CHAIN s' BH BP) by (intros BH BP; apply CHAIN_same; assumption).
  constructor.
  - intros Hm. rewrite Ed in Hm. destruct (qz_st _ Q Hm) as (A & B & C & D').
    rewrite E3, E4, E5, E10, E11. split; [exact A|]. split; [exact B|].
    split; [intros M; apply Ch; exact (C M) | intros M; apply Ch; exact (D' M)].
  - intros Hm. rewrite Ed in Hm. rewrite E3, E4. exact (qz_hr _ Q Hm).
  - intros Hm Hl. rewrite Ed in Hm. rewrite E15 in Hl. rewrite E3, E4. exact (qz_sl _ Q Hm Hl).
  - unfold PQ. rewrite E11, E12, E13, E14. exact (qz_pq _ Q).
  - intros Hlf. destruct L as [L|L]; [| exfalso; exact (L Hlf)].
    rewrite L in Hlf. unfold PRI. rewrite E15, E11, E12, E14, E13, E4. exact (qz_pri _ Q Hlf).
Qed.

(** with the hash head cleared, the chain facts hold whatever the rest of the state *)
Lemma QZ_heads0 : forall s s',
  (forall h, 0 <= h < ds_hash_size s' -> arr_get (ds_head s') h = 0) ->
  dmode s' = dmode s -> ds_prev_length s' = ds_prev_length s -> ds_match_length s' = ds_match_length s ->
  ds_lookahead s' = ds_lookahead s -> PQ s' -> ds_last_flush s' <> -2 -> QZ s -> QZ s'.
Proof.
  intros s s' H0 Ed Ep Em El P L Q. constructor.
  - intros Hm. rewrite Ed in Hm. destruct (qz_st _ Q Hm) as (A & B & _ & _). rewrite Ep, Em.
    split; [exact A|]. split; [exact B|]. split; intros _; apply CHAIN_heads0; exact H0.
  - intros Hm. rewrite Ed in Hm. rewrite Ep, Em. exact (qz_hr _ Q Hm).
  - intros Hm Hl. rewrite Ed in Hm. rewrite El in Hl. rewrite Ep, Em. exact (qz_sl _ Q Hm Hl).
  - exact P.
  - intros L'. exfalso. exact (L L').
Qed.

Lemma keeps_QF : keeps QF true false.
Proof.
  constructor; intros; try discriminate; try match goal with tt : tree_id |- _ => destruct tt end;
    match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Lemma QF_flush_pending : forall s, QF (flush_pending s) = QF s.
Proof.
  intros s. unfold flush_pending. cbv zeta. unfold tr_flush_bits.
  rewrite <- (k_bi_flush QF true false keeps_QF eq_refl s). generalize (bi_flush s). intros b.
  match goal with |- QF (if ?c then _ else _) = _ => destruct c end; [reflexivity|].
  match goal with |- QF (if ?c then _ else _) = _ => destruct c end; reflexivity.
Qed.

Lemma QF_put_byte : forall s c, QF (put_byte s c) = QF s.
Proof. intros s c. exact (k_put_byte QF true false keeps_QF eq_refl s c). Qed.

Lemma QF_tr_stored_block : forall s b l t, QF (tr_stored_block s b l t) = QF s.
Proof. intros s b l t. exact (k_tr_stored_block QF true false keeps_QF eq_refl s b l t). Qed.

Lemma QF_tr_align : forall s, QF (tr_align s) = QF s.
Proof.
  intros s. unfold tr_align, send_code. cbv zeta.
  rewrite (k_bi_flush QF true false keeps_QF eq_refl), !(k_send_bits QF true false keeps_QF eq_refl). reflexivity.
Qed.

Lemma QF_set_status : forall s v, QF (set_status s v) = QF s. Proof. reflexivity. Qed.
Lemma QF_set_strm : forall s c, QF (set_strm s c) = QF s. Proof. reflexivity. Qed.
Lemma lf_set_status : forall s v, ds_last_flush (set_status s v) = ds_last_flush s. Proof. reflexivity. Qed.
Lemma lf_set_strm : forall s c, ds_last_flush (set_strm s c) = ds_last_flush s. Proof. reflexivity. Qed.

(* rewrites only: a [change] across the inlined header writes sends unification into a long search *)
Lemma QF_zhdr_st : forall s, QF (zhdr_st s) = QF s.
Proof.
  intros s. unfold zhdr_st. cbv zeta. rewrite QF_set_status, QF_set_strm.
  match goal with |- QF (if ?c then _ else _) = _ => destruct c end; unfold putShortMSB; rewrite ?QF_put_byte; reflexivity.
Qed.

Lemma QF_gzhdr_st : forall s, QF (gzhdr_st s) = QF s.
Proof. intros s. unfold gzhdr_st. cbv zeta. rewrite QF_set_status, ?QF_put_byte, QF_set_strm. reflexivity. Qed.

Lemma QF_trailer_st : forall s, QF (trailer_st s) = QF s.
Proof.
  intros s. unfold trailer_st, putShortMSB. cbv zeta. destruct (ds_wrap s =? 2); rewrite ?QF_put_byte; reflexivity.
Qed.

Lemma lf_put_byte : forall s c, ds_last_flush (put_byte s c) = ds_last_flush s.
Proof. intros s c. exact (k_put_byte ds_last_flush true true keeps_ds_last_flush eq_refl s c). Qed.

Lemma lf_tr_align : forall s, ds_last_flush (tr_align s) = ds_last_flush s.
Proof.
  intros s. unfold tr_align, send_code. cbv zeta.
  rewrite (k_bi_flush ds_last_flush true true keeps_ds_last_flush eq_refl),
    !(k_send_bits ds_last_flush true true keeps_ds_last_flush eq_refl).
  reflexivity.
Qed.

Lemma lf_zhdr_st : forall s, ds_last_flush (zhdr_st s) = ds_last_flush s.
Proof.
  intros s. unfold zhdr_st. cbv zeta. rewrite lf_set_status, lf_set_strm.
  match goal with |- ds_last_flush (if ?c then _ else _) = _ => destruct c end;
    unfold putShortMSB; rewrite ?lf_put_byte; reflexivity.
Qed.

Lemma lf_gzhdr_st : forall s, ds_last_flush (gzhdr_st s) = ds_last_flush s.
Proof. intros s. unfold gzhdr_st. cbv zeta. rewrite lf_set_status, ?lf_put_byte, lf_set_strm. reflexivity. Qed.

Lemma lf_trailer_st : forall s, ds_last_flush (trailer_st s) = ds_last_flush s.
Proof.
  intros s. unfold trailer_st, putShortMSB. cbv zeta. destruct (ds_wrap s =? 2); rewrite ?lf_put_byte; reflexivity.
Qed.

(** ** The steps around the block functions keep QZ *)

Lemma QZ_strm : forall s c, QZ s -> QZ (set_strm s c).
Proof. intros s c Q. apply (QZ_QF s); [reflexivity | left; reflexivity | exact Q]. Qed.

Lemma QZ_status : forall s v, QZ s -> QZ (set_status s v).
Proof. intros s v Q. apply (QZ_QF s); [reflexivity | left; reflexivity | exact Q]. Qed.

Lemma QZ_wrap : forall s v, QZ s -> QZ (set_wrap s v).
Proof. intros s v Q. apply (QZ_QF s); [reflexivity | left; reflexivity | exact Q]. Qed.

Lemma QZ_slf : forall s v, v <> -2 -> QZ s -> QZ (set_last_flush s v).
Proof. intros s v L Q. apply (QZ_QF s); [reflexivity | right; exact L | exact Q]. Qed.

Lemma QZ_fp : forall s, QZ s -> QZ (flush_pending s).
Proof. intros s Q. apply (QZ_QF s); [apply QF_flush_pending | left; apply lf_flush_pending | exact Q]. Qed.

Lemma QZ_trailer : forall s, QZ s -> QZ (fst (deflate_trailer s)).
Proof.
  intros s Q. rewrite deflate_trailer_eq. cbv zeta. cbn [fst].
  assert (Q1 : QZ (flush_pending (trailer_st s)))
    by (apply QZ_fp; apply (QZ_QF s); [apply QF_trailer_st | left; apply lf_trailer_st | exact Q]).
  revert Q1. generalize (flush_pending (trailer_st s)). intros F Q1.
  destruct (0 <? ds_wrap F); [apply QZ_wrap|]; exact Q1.
Qed.

(** a block end: Z_FULL_FLUSH clears the hash head; with no lookahead it resets strstart and block_start *)
Lemma QZ_bdone : forall s flush, arr_len (ds_head s) = ds_hash_size s -> QZ s -> ds_match_available s = 0 ->
  ds_sym_next s = 0 -> ds_last_flush s <> -2 -> QZ (bdone_st s flush).
Proof.
  intros s flush Hhl Q Hma Hsn Hlf. unfold bdone_st.
  destruct (flush =? Z_PARTIAL_FLUSH).
  { apply (QZ_QF s); [apply QF_tr_align | left; apply lf_tr_align | exact Q]. }
  destruct (negb (flush =? Z_BLOCK)); [| exact Q]. cbv zeta.
  pose proof (QF_tr_stored_block s None 0 0) as QT.
  pose proof (lf_tr_stored_block s None 0 0) as LT.
  revert QT LT. generalize (tr_stored_block s None 0 0). intros T QT LT.
  assert (QZT : QZ T) by (apply (QZ_QF s); [exact QT | left; exact LT | exact Q]).
  destruct (flush =? Z_FULL_FLUSH); [| exact QZT].
  unfold QF in QT. injection QT as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15.
  assert (LTn : ds_last_flush T <> -2) by (rewrite LT; exact Hlf).
  assert (Hc : forall h, 0 <= h < ds_hash_size (clear_hash T) -> arr_get (ds_head (clear_hash T)) h = 0).
  { intros h Hh. change (0 <= h < ds_hash_size T) in Hh.
    change (arr_get (arr_fill (arr_set (ds_head T) (ds_hash_size T - 1) NIL) 0 (ds_hash_size T - 1) 0) h = 0).
    apply cleared_get; [rewrite E6, E8; exact Hhl | exact Hh]. }
  pose proof (QZ_heads0 T (clear_hash T) Hc eq_refl eq_refl eq_refl eq_refl (qz_pq _ QZT) LTn QZT) as QZC.
  destruct (ds_lookahead (clear_hash T) =? 0); [| exact QZC].
  apply (QZ_heads0 (clear_hash T)); [exact Hc | reflexivity | reflexivity | reflexivity | reflexivity | | exact LTn | exact QZC].
  left. split; [change (ds_match_available T = 0); rewrite E13; exact Hma | change (ds_sym_next T = 0); rewrite E14; exact Hsn].
Qed.

(** ** deflate_core keeps QZ *)

Section Core.
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Hypothesis Hw0 : ds_w_size s0 = 32768.
  Hypothesis Hh0 : ds_hash_size s0 = 32768.
  Hypothesis Hlb0 : ds_lit_bufsize s0 = 16384.
  Local Notation ST := (RefDeflSafeI4.ST c0 s0).
  Local Notation Hst := stored_bf_spec.
  Local Notation Hhf := (huff_bf_spec FB_CALL_ok).
  Local Notation Hrl := (rle_bf_spec FB_CALL_ok).
  Local Notation Hfa := (fast_bf_spec FB_CALL_ok).
  Local Notation Hsl := (slow_bf_spec FB_CALL_ok).

  Lemma ST_sz : forall s, ST s -> ds_w_size s = 32768 /\ ds_hash_size s = 32768 /\ ds_lit_bufsize s = 16384.
  Proof. intros s [_ K]. destruct (KV_fields _ _ K) as (Ew & Eh & El & _). lia. Qed.

  (** the five block functions: K3's arms *)
  Lemma rcf_QZ : forall s flush, ST s -> ds_pending s = 0 -> ds_status s <> FINISH_STATE -> 0 <= flush <= 5 ->
    QZ s -> ds_last_flush s <> -2 ->
    QZ (fst (run_compress_func s flush))
    /\ (snd (run_compress_func s flush) = block_done -> ds_sym_next (fst (run_compress_func s flush)) = 0).
  Proof.
    intros s flush HS Hp Hst0 Hfl Q L. pose proof HS as [H _]. destruct (ST_sz s HS) as (Hw & Hh & Hlb).
    assert (PRE : BFPRE c0 s flush).
    { split; [exact HC0|]. split; [exact H|]. split; [exact Hp|]. split; [exact Hst0 | exact Hfl]. }
    rewrite run_compress_func_dmode. pose proof (dmode_range s) as R.
    assert (C : dmode s = 0 \/ dmode s = 1 \/ dmode s = 2 \/ dmode s = 3 \/ dmode s = 4) by lia.
    destruct C as [C|[C|[C|[C|C]]]]; rewrite C.
    - exact (stored_QZ c0 s flush PRE C Q L Hw Hh Hlb).
    - exact (huff_QZ c0 s flush PRE C Q L Hw Hh Hlb).
    - exact (rle_QZ c0 s flush PRE C Q L Hw Hh Hlb).
    - exact (fast_QZ c0 s flush PRE C Q L Hw Hh Hlb).
    - exact (slow_QZ c0 s flush PRE C Q L Hw Hh Hlb).
  Qed.

  (** deflate_blocks: [RefDeflSafeI4.blocks_stage]'s walk *)
  Lemma blocks_QZ : forall s flush, ST s -> ds_pending s = 0 -> 0 <= flush <= 5 ->
    (ds_status s = FINISH_STATE -> cs_avail_in (ds_strm s) = 0) -> QZ s -> ds_last_flush s <> -2 ->
    QZ (fst (deflate_blocks s flush)).
  Proof.
    intros s flush HS Hp Hfl Hfin Q L. pose proof HS as [H K]. pose proof H as [[D X] V].
    unfold deflate_blocks.
    match goal with |- context [if ?c then _ else (s, None)] => destruct c eqn:Hcond end.
    2:{ cbn [fst]. exact Q. }
    assert (Hst0 : ds_status s <> FINISH_STATE).
    { intros Ef. rewrite (Hfin Ef), (dx_fin _ X Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    destruct (bf_call _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s0 HC0 s flush HS Hp Hst0 Hfl) as [_ HPOST].
    pose proof (rcf_QZ s flush HS Hp Hst0 Hfl Q L) as RQ.
    pose proof (rcf_ds_last_flush s flush) as LF.
    destruct (run_compress_func s flush) as [s1 bst]. cbv beta iota zeta. cbn [fst snd] in RQ, LF.
    unfold BFPOST in HPOST. cbn [fst snd] in HPOST. destruct HPOST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    destruct RQ as [Q1 SN1].
    assert (L1 : ds_last_flush s1 <> -2) by (rewrite LF; exact L).
    set (s2 := if block_state_eqb bst finish_started || block_state_eqb bst finish_done then set_status s1 FINISH_STATE else s1) in *.
    assert (E2 : QZ s2 /\ (block_state_eqb bst finish_started || block_state_eqb bst finish_done = false -> s2 = s1)).
    { subst s2. destruct (block_state_eqb bst finish_started || block_state_eqb bst finish_done) eqn:Eb.
      - split; [apply QZ_status; exact Q1 | intros HH; discriminate HH].
      - split; [exact Q1 | intros _; reflexivity]. }
    clearbody s2. destruct E2 as (Q2 & NFin2).
    destruct (block_state_eqb bst need_more || block_state_eqb bst finish_started) eqn:Enm.
    { destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst]; [apply QZ_slf; [lia | exact Q2] | exact Q2]. }
    destruct (block_state_eqb bst block_done) eqn:Ebd.
    - assert (Eb : bst = block_done) by (destruct bst; cbn in Ebd; try discriminate Ebd; reflexivity). subst bst.
      destruct (Pbd eq_refl) as (Hp1 & Hnf & Hma1). cbn in NFin2. rewrite (NFin2 eq_refl) in *.
      pose proof H1 as [[D1 _] _].
      match goal with |- context [flush_pending ?b] => replace b with (bdone_st s1 flush) by (unfold bdone_st; reflexivity) end.
      pose proof (QZ_fp _ (QZ_bdone s1 flush (df_hl _ D1) Q1 Hma1 (SN1 eq_refl) L1)) as QF1.
      set (F := flush_pending (bdone_st s1 flush)) in *. clearbody F.
      destruct (cs_avail_out (ds_strm F) =? 0); cbn [fst]; [apply QZ_slf; [lia | exact QF1] | exact QF1].
    - cbn [fst]. exact Q2.
  Qed.

  (** deflate_core: [RefDeflSafeI4.core_result]'s walk *)
  Theorem core_QZ : forall flush, ST s0 -> 0 <= flush <= 5 -> QZ s0 -> QZ (fst (deflate_core s0 flush)).
  Proof.
    intros flush HS0 Hfl Q0. pose proof HS0 as [H K]. pose proof H as [[D X] V].
    unfold deflate_core. rewrite (df_status _ D).
    replace (Z_BLOCK <? flush) with false by (symmetry; apply Z.ltb_ge; unfold Z_BLOCK; lia).
    replace (flush <? 0) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
    destruct ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)) eqn:Esf.
    { rewrite err_return_fst. apply QZ_strm. exact Q0. }
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s0)) 0) as [Hao|Hao].
    { rewrite err_return_fst. apply QZ_strm. exact Q0. }
    cbv zeta.
    pose proof (ST_set_last_flush c0 s0 s0 flush HS0 ltac:(lia)) as HS1.
    pose proof (QZ_slf s0 flush ltac:(lia) Q0) as Q1.
    assert (E1 : ds_status (set_last_flush s0 flush) = ds_status s0 /\ ds_last_flush (set_last_flush s0 flush) <> -2)
      by (dsred; split; [reflexivity | lia]).
    set (s1 := set_last_flush s0 flush) in *. clearbody s1. destruct E1 as (Ss1 & L1).
    match goal with |- QZ (fst (let '(s, r) := ?head in _)) => destruct head as [s2 r2] eqn:Ehead end.
    assert (H2 : QZ s2 /\ ds_last_flush s2 <> -2 /\ ST s2 /\ (r2 = None -> ds_pending s2 = 0) /\ ds_status s2 = ds_status s0).
    { destruct (negb (ds_pending s1 =? 0)) eqn:Ep.
      - destruct (ST_flush_pending c0 s0 HC0 s1 HS1) as (HSf & _ & Hor & _ & Stf & _ & _ & _).
        pose proof (QZ_fp s1 Q1) as QF1.
        assert (LF1 : ds_last_flush (flush_pending s1) <> -2) by (rewrite lf_flush_pending; exact L1).
        destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending s1))) 0) as [Ea|Ea]; inversion Ehead; try subst s2; try subst r2.
        + split; [apply QZ_slf; [lia | exact QF1]|]. split; [dsred; lia|].
          split; [apply ST_set_last_flush; [exact HSf | lia]|]. split; [intros HH; discriminate HH|].
          dsred. rewrite Stf. exact Ss1.
        + split; [exact QF1|]. split; [exact LF1|]. split; [exact HSf|].
          split; [intros _; destruct Hor as [Hor|Hor]; [exact Hor | exfalso; exact (Ea Hor)]|].
          rewrite Stf. exact Ss1.
      - destruct ((cs_avail_in (ds_strm s1) =? 0) && (RANK flush <=? RANK (ds_last_flush s0)) && negb (flush =? Z_FINISH)) eqn:Er.
        + unfold err_return in Ehead. inversion Ehead; try subst s2; try subst r2.
          split; [apply QZ_strm; exact Q1|]. split; [exact L1|].
          split; [exact (ST_err_return c0 s0 s1 Z_BUF_ERROR HS1)|]. split; [intros HH; discriminate HH|]. exact Ss1.
        + inversion Ehead; try subst s2; try subst r2. split; [exact Q1|]. split; [exact L1|]. split; [exact HS1|].
          split; [intros _; destruct (Z.eqb_spec (ds_pending s1) 0); [assumption | discriminate Ep]|]. exact Ss1. }
    clear Ehead. destruct H2 as (Q2 & L2 & HS2 & Hp2 & Ss2).
    destruct r2 as [rc|].
    { cbn [fst]. exact Q2. }
    specialize (Hp2 eq_refl).
    destruct ((ds_status s2 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s2) =? 0)) eqn:Efa.
    { rewrite err_return_fst. apply QZ_strm. exact Q2. }
    set (s4 := if (ds_status s2 =? INIT_STATE) && (ds_wrap s2 =? 0) then set_status s2 BUSY_STATE else s2).
    assert (HS4 : QZ s4 /\ ds_last_flush s4 <> -2 /\ ST s4 /\ ds_pending s4 = 0
                  /\ cs_avail_in (ds_strm s4) = cs_avail_in (ds_strm s2)
                  /\ (ds_status s4 = FINISH_STATE -> ds_status s2 = FINISH_STATE)).
    { subst s4. destruct ((ds_status s2 =? INIT_STATE) && (ds_wrap s2 =? 0)) eqn:E.
      - split; [apply QZ_status; exact Q2|]. split; [exact L2|].
        apply andb_prop in E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. pose proof HS2 as [H2' _].
        destruct (DC_set_status c0 s2 BUSY_STATE H2' ltac:(unfold BUSY_STATE; lia) ltac:(intros; exfalso; lia)
                    ltac:(unfold BUSY_STATE, FINISH_STATE; intros; lia)) as (H4 & K4 & S4).
        split; [split; [exact H4 | rewrite K4; exact (proj2 HS2)]|]. unfold set_status; dsred. split; [exact Hp2|].
        split; [reflexivity|]. unfold BUSY_STATE, FINISH_STATE. intros; lia.
      - split; [exact Q2|]. split; [exact L2|]. split; [exact HS2|]. split; [exact Hp2|]. split; [reflexivity | intros E'; exact E']. }
    clearbody s4. destruct HS4 as (Q4 & L4 & HS4 & Hp4 & Ai4 & Fin4).
    rewrite deflate_zlib_header_eq.
    match goal with |- QZ (fst (let '(s, r) := ?head in _)) => destruct head as [s5 r5] eqn:Ehead end.
    assert (H5 : QZ s5 /\ ds_last_flush s5 <> -2 /\ ST s5
                 /\ (r5 = None -> ds_pending s5 = 0 /\ cs_avail_in (ds_strm s5) = cs_avail_in (ds_strm s2)
                                  /\ (ds_status s5 = FINISH_STATE -> ds_status s2 = FINISH_STATE))).
    { destruct (Z.eqb_spec (ds_status s4) INIT_STATE) as [E|E].
      - destruct (hdr_zlib c0 s0 HC0 Hs0 D0 s4 HS4 Hp4 E) as (_ & HSz & Stz & _ & Aiz & _).
        assert (QZz : QZ (flush_pending (zhdr_st s4)))
          by (apply QZ_fp; apply (QZ_QF s4); [apply QF_zhdr_st | left; apply lf_zhdr_st | exact Q4]).
        assert (Lz : ds_last_flush (flush_pending (zhdr_st s4)) <> -2) by (rewrite lf_flush_pending, lf_zhdr_st; exact L4).
        cbv zeta in Ehead. set (F := flush_pending (zhdr_st s4)) in *. clearbody F.
        destruct (negb (ds_pending F =? 0)) eqn:Ep; inversion Ehead; try subst s5; try subst r5.
        + split; [apply QZ_slf; [lia | exact QZz]|]. split; [dsred; lia|].
          split; [apply ST_set_last_flush; [exact HSz | lia]|]. intros HH; discriminate HH.
        + split; [exact QZz|]. split; [exact Lz|]. split; [exact HSz|]. intros _. rewrite Aiz, Stz.
          split; [destruct (Z.eqb_spec (ds_pending F) 0); [assumption | discriminate Ep]|].
          split; [exact Ai4 | unfold BUSY_STATE, FINISH_STATE; intros; lia].
      - inversion Ehead; try subst s5; try subst r5. split; [exact Q4|]. split; [exact L4|]. split; [exact HS4|].
        intros _. split; [exact Hp4|]. split; [exact Ai4 | exact Fin4]. }
    clear Ehead. destruct H5 as (Q5 & L5 & HS5 & Hn5).
    destruct r5 as [rc|].
    { cbn [fst]. exact Q5. }
    destruct (Hn5 eq_refl) as (Hp5 & Ai5 & Fin5).
    rewrite deflate_gzip_header_eq.
    match goal with |- QZ (fst (let '(s, r) := ?head in _)) => destruct head as [s6 r6] eqn:Ehead end.
    assert (H6 : QZ s6 /\ ds_last_flush s6 <> -2 /\ ST s6
                 /\ (r6 = None -> ds_pending s6 = 0 /\ cs_avail_in (ds_strm s6) = cs_avail_in (ds_strm s2)
                                  /\ (ds_status s6 = FINISH_STATE -> ds_status s2 = FINISH_STATE))).
    { destruct (Z.eqb_spec (ds_status s5) GZIP_STATE) as [E|E].
      - destruct (hdr_gzip c0 s0 HC0 Hs0 D0 s5 HS5 Hp5 E) as (_ & HSz & Stz & _ & Aiz & _).
        assert (QZz : QZ (flush_pending (gzhdr_st s5)))
          by (apply QZ_fp; apply (QZ_QF s5); [apply QF_gzhdr_st | left; apply lf_gzhdr_st | exact Q5]).
        assert (Lz : ds_last_flush (flush_pending (gzhdr_st s5)) <> -2) by (rewrite lf_flush_pending, lf_gzhdr_st; exact L5).
        cbv zeta in Ehead. set (F := flush_pending (gzhdr_st s5)) in *. clearbody F.
        destruct (negb (ds_pending F =? 0)) eqn:Ep; inversion Ehead; try subst s6; try subst r6.
        + split; [apply QZ_slf; [lia | exact QZz]|]. split; [dsred; lia|].
          split; [apply ST_set_last_flush; [exact HSz | lia]|]. intros HH; discriminate HH.
        + split; [exact QZz|]. split; [exact Lz|]. split; [exact HSz|]. intros _. rewrite Aiz, Stz.
          split; [destruct (Z.eqb_spec (ds_pending F) 0); [assumption | discriminate Ep]|].
          split; [exact Ai5 | unfold BUSY_STATE, FINISH_STATE; intros; lia].
      - inversion Ehead; try subst s6; try subst r6. split; [exact Q5|]. split; [exact L5|]. split; [exact HS5|].
        intros _. split; [exact Hp5|]. split; [exact Ai5 | exact Fin5]. }
    clear Ehead. destruct H6 as (Q6 & L6 & HS6 & Hn6).
    destruct r6 as [rc|].
    { cbn [fst]. exact Q6. }
    destruct (Hn6 eq_refl) as (Hp6 & Ai6 & Fin6).
    assert (Hfin6 : ds_status s6 = FINISH_STATE -> cs_avail_in (ds_strm s6) = 0).
    { intros E. rewrite Ai6. pose proof (Fin6 E) as E2. rewrite E2 in Efa. cbn in Efa.
      destruct (Z.eqb_spec (cs_avail_in (ds_strm s2)) 0); [assumption | discriminate Efa]. }
    pose proof (blocks_QZ s6 flush HS6 Hp6 Hfl Hfin6 Q6 L6) as QB.
    destruct (deflate_blocks s6 flush) as [s7 r7]. cbn [fst] in QB.
    destruct r7 as [rc|].
    { cbn [fst]. exact QB. }
    destruct (negb (flush =? Z_FINISH)) eqn:Ef.
    { cbn [fst]. exact QB. }
    destruct (Z.leb_spec (ds_wrap s7) 0) as [W|W].
    { cbn [fst]. exact QB. }
    exact (QZ_trailer s7 QB).
  Qed.
End Core.

(** ** In [GzDA.Br_qz]'s Section Call shape *)
Section Call.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HINV : dinv ds.
  Hypothesis HQZ : QZ ds.
  Hypothesis HZC : dcall_wf zc.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  Let d0 := set_strm ds (cstrm_of_call zc).

  (** K3: [Br_qz.deflate_core_QZ] is [core_QZ_call ds zc flush HINV HQZ HZC HFL HIL HAO] *)
  Theorem core_QZ_call : QZ (fst (deflate_core d0 flush)).
  Proof using HINV HQZ HZC HFL HIL HAO.
    pose proof (C0OK'_of_call zc HZC) as HC0.
    assert (HS : RefDeflSafeI4.ST (cstrm_of_call zc) d0 d0).
    { split; [| reflexivity]. split; [apply DD_set_strm; exact (proj1 HINV) | subst d0; apply SV_entry; exact HZC]. }
    assert (D0 : dwf d0) by exact (proj1 (proj1 (proj1 HS))).
    assert (Hs0 : ds_strm d0 = cstrm_of_call zc) by reflexivity.
    assert (Hw : ds_w_size d0 = 32768) by exact (proj1 (proj2 (proj2 HINV))).
    assert (Hh : ds_hash_size d0 = 32768) by exact (proj1 (proj2 (proj2 (proj2 HINV)))).
    assert (Hlb : ds_lit_bufsize d0 = 16384) by exact (proj1 (proj2 (proj2 (proj2 (proj2 HINV))))).
    assert (Q0 : QZ d0) by (apply QZ_strm; exact HQZ).
    unfold Z_BLOCK in HFL.
    exact (core_QZ (cstrm_of_call zc) d0 HC0 Hs0 D0 Hw Hh Hlb flush HS HFL Q0).
  Qed.
End Call.
