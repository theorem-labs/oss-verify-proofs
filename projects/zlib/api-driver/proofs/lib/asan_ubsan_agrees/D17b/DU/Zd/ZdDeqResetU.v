(*         (Part D unit E, cell E17,           ): the DEQ congruence of deflateReset / deflateResetKeep / deflatePrime
   (ledger DEQ_deflateSmall's reset pair, DEQ_deflatePrime). The cores take the single-state facts they need as premises
   on the first state; the rows at the end take them in ZdLiftU r2's form (the twin's shape from srep_def0:
   dsizesU / tree_lens / dsk_inv of ds2) and move them to ds1 through DREL ([shape_twin]).
   r3 (ZdDeqU r3's DEQs): no lookahead premise on deflateResetKeep; the new conjuncts dcells / strstart <= high_water are
   kept (reset zeroes head, the rest leaves the cells alone). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters DeflateApi2 TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqSend
  DeflateDeqFbo DeflateDeqLz2 DeflateDeqTrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
Import ListNotations.
Local Open Scope Z_scope.

(** ** deflateResetKeep *)

Lemma resetkeep_rel : forall s1 s2, DREL s1 s2 ->
  L_CODES <= arr_len (ds_dyn_ltree_fc s1) -> D_CODES <= arr_len (ds_dyn_dtree_fc s1) -> BL_CODES <= arr_len (ds_bl_tree_fc s1) ->
  snd (deflateResetKeep s1) = snd (deflateResetKeep s2) /\ DREL (fst (deflateResetKeep s1)) (fst (deflateResetKeep s2)).
Proof.
  intros s1 s2 DR L1 L2 L3. unfold deflateResetKeep. rewrite (deflateStateCheck_rel _ _ _ DR).
  destruct (deflateStateCheck s1); [split; [reflexivity | exact DR]|].
  cbv zeta. pj.
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  replace (ds_strm s2) with (ds_strm s1) by congruence.
  replace (ds_wrap s2) with (ds_wrap s1) by congruence.
  destruct (ds_wrap s1 <? 0); pj; try replace (ds_wrap s2) with (ds_wrap s1) by congruence;
    cbn [fst snd]; (split; [reflexivity|]); unfold tr_init;
    (apply init_block_rel; [| pj; exact L1 | pj; exact L2 | pj; exact L3]);
    apply set_bi_valid_relh, set_bi_buf_relh, set_last_flush_relh, set_strm_relh, set_status_relh;
    [apply set_wrap_relh|]; apply pend0_relh, set_strm_relh; exact DR.
Qed.

(** the fields deflateResetKeep leaves alone *)
Definition sfk (s : deflate_state) :=
  (ds_level s, ds_strstart s, ds_w_size s, ds_head s, ds_prev s, ds_hash_size s, ds_lookahead s, ds_high_water s,
   ds_window s, ds_block_start s).

Lemma resetkeep_sfk : forall s, sfk (fst (deflateResetKeep s)) = sfk s.
Proof.
  intros s. unfold deflateResetKeep. destruct (deflateStateCheck s); [reflexivity|].
  cbv zeta. destruct (ds_wrap _ <? 0); reflexivity.
Qed.

Lemma resetkeep_prev : forall s, ds_prev (fst (deflateResetKeep s)) = ds_prev s.
Proof. intros s. pose proof (resetkeep_sfk s) as E. unfold sfk in E. congruence. Qed.

Lemma resetkeep_out : forall s, deflateStateCheck s = false ->
  ds_matches (fst (deflateResetKeep s)) = 0 /\ ds_pending_out (fst (deflateResetKeep s)) = 0
  /\ ds_pending (fst (deflateResetKeep s)) = 0 /\ snd (deflateResetKeep s) = Z_OK
  /\ ds_last_flush (fst (deflateResetKeep s)) = -2.
Proof.
  intros s Ck. unfold deflateResetKeep. rewrite Ck. cbv zeta. destruct (ds_wrap _ <? 0); repeat split; reflexivity.
Qed.

(** ** lm_init (deflateReset's second half) *)

(** SPEED (                    ,     , for       's w2 base; statements unchanged): the level of the cleared state, with
    clear_hash FOLDED. The 11-15 proof below unfolded clear_hash / set_head / set_slid in the goal (to reach ds_level), so the
    goal held record literals while DR2 / Z2 state clear_hash folded: `apply set_strstart_clear_relh ..` 38.5 s, `apply Z2`
    61.0 s and the Qed 124.0 s u went into unifying / re-checking the two forms. Now the goal keeps clear_hash folded and the two
    head facts reduce only the setters' ds_head projections. *)
Lemma lvl_clear22 : forall s w, ds_level (clear_hash (set_window_size s w)) = ds_level s.
Proof. intros s w. reflexivity. Qed.

(** ... and lm_init's setter chains keep the head, stated over a VARIABLE state, so that the kernel's conversion never
    compares the chain with clear_hash's body (which is what kept the Qed at 106 s u after the first fix) *)
Lemma head_set4_22 : forall t a b c d,
  ds_head (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match t a) b) c) d) = ds_head t.
Proof. intros. reflexivity. Qed.
Lemma head_set12_22 : forall t a b c d e f g h i j k l,
  ds_head (set_ins_h (set_match_available (set_match_length (set_prev_length (set_insert (set_lookahead (set_block_start
    (set_strstart (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match t a) b) c) d) e) f) g) h) i) j) k) l)
  = ds_head t.
Proof. intros. reflexivity. Qed.

Lemma lm_init_rel : forall s1 s2, DREL s1 s2 -> arr_len (ds_head s1) = ds_hash_size s1 ->
  DREL (lm_init s1) (lm_init s2) /\ (forall h, 0 <= h < ds_hash_size s1 -> arr_get (ds_head (lm_init s1)) h = 0).
Proof.
  intros s1 s2 DR Lh. destruct (core_eqs _ _ _ DR) as (Lv & _ & Hs & Ws & _).
  assert (DR1 : DREL (set_window_size s1 (2 * ds_w_size s1)) (set_window_size s2 (2 * ds_w_size s1)))
    by (apply set_window_size_relh; exact DR).
  destruct (clear_hash_relh 0 _ _ DR1 Lh) as (DR2 & Z2).
  unfold lm_init. cbv zeta. rewrite Ws.
  rewrite (lvl_clear22 s1), (lvl_clear22 s2), Lv.   (* zlib 1.4: clear_hash ends set_slid .. 0; the level is kept *)
  destruct (configuration_table (ds_level s1)) as [[[g l] n] c]. cbv beta iota.
  split.
  - apply set_ins_h_relh, set_matchav_relh.
    apply set_match_length_small_relh; [| unfold MIN_MATCH; lia].
    apply set_prev_length_small_relh; [| unfold MIN_MATCH; lia].
    apply set_insert_relh, set_lookahead_relh, set_block_start_relh.
    apply set_strstart_clear_relh; [| intros h Hh; rewrite head_set4_22; exact (Z2 h Hh)].
    apply set_max_chain_length_relh, set_nice_match_relh, set_good_match_relh, set_max_lazy_match_relh.
    exact DR2.
  - intros h Hh. rewrite head_set12_22. exact (Z2 h Hh).
Qed.

Lemma lm_init_fields : forall s,
  ds_strstart (lm_init s) = 0 /\ ds_lookahead (lm_init s) = 0 /\ ds_high_water (lm_init s) = ds_high_water s
  /\ ds_level (lm_init s) = ds_level s /\ ds_matches (lm_init s) = ds_matches s /\ ds_hash_size (lm_init s) = ds_hash_size s
  /\ ds_w_size (lm_init s) = ds_w_size s /\ ds_pending_out (lm_init s) = ds_pending_out s /\ ds_strm (lm_init s) = ds_strm s
  /\ ds_block_start (lm_init s) = 0 /\ ds_window (lm_init s) = ds_window s /\ ds_prev (lm_init s) = ds_prev s.
Proof.
  intros s. unfold lm_init. cbv zeta.
  match goal with |- context [configuration_table ?x] => destruct (configuration_table x) as [[[g l] n] c] end.
  repeat split; reflexivity.
Qed.

(** ** zlib 1.4 (                 , the HZ restatement): the pair ZdHzNewU.HZ14 through a keep-reset and lm_init *)
Lemma resetkeep_insert : forall s, ds_insert (fst (deflateResetKeep s)) = ds_insert s.
Proof.
  intros s. unfold deflateResetKeep. destruct (deflateStateCheck s); [reflexivity|].
  cbv zeta. destruct (ds_wrap _ <? 0); reflexivity.
Qed.

(** a keep-reset (the 1.3.1 model): the hash, strstart, lookahead and insert stay; matches is zeroed, which at level 0
    the call's guard already had *)
Lemma resetkeep_hz14 : forall x1 x2, HZ14 x1 x2 -> deflateStateCheck x1 = false ->
  (ds_level x1 = 0 -> ds_matches x1 = 0) ->
  HZ14 (fst (deflateResetKeep x1)) (fst (deflateResetKeep x2)).
Proof.
  intros x1 x2 H Ck MZ.
  destruct (resetkeep_out x1 Ck) as (M0 & _).
  pose proof (resetkeep_sfk x1) as SK. unfold sfk in SK. injection SK as SKl SKs SKw SKh SKp SKhs SKla SKhw SKwn SKbs.
  apply (HZ14_keep x1 x2); [exact H | | | | exact (resetkeep_prev x2)].
  - unfold hz14g. rewrite SKl, SKs, SKw, SKh, SKp, SKhs, SKla, (resetkeep_insert x1). reflexivity.
  - intros L. rewrite M0. symmetry. exact (MZ L).
  - intros _. exact M0.
Qed.

(** lm_init after a keep-reset (matches = 0): the head is cleared, nothing is buffered *)
Lemma reset_hz14 : forall k1 k2, ds_matches k1 = 0 ->
  (forall h, 0 <= h < ds_hash_size k1 -> arr_get (ds_head (lm_init k1)) h = 0) ->
  HZ14 (lm_init k1) (lm_init k2).
Proof.
  intros k1 k2 M0 ZL.
  destruct (lm_init_fields k1) as (_ & F2 & _ & _ & F5 & F6 & _).
  apply HZ14_empty0; [rewrite F5; exact M0 | | exact F2].
  intros h Hh. apply ZL. rewrite <- F6. exact Hh.
Qed.

(** r16 (GZE, DEQs' 8th conjunct): a passed reset leaves status INIT or GZIP, outside the header continuation states;
    lm_init keeps status *)
Lemma resetkeep_status : forall s, deflateStateCheck s = false ->
  ds_status (fst (deflateResetKeep s)) = GZIP_STATE \/ ds_status (fst (deflateResetKeep s)) = INIT_STATE.
Proof.
  intros s Ck. unfold deflateResetKeep. rewrite Ck. cbv zeta.
  destruct (ds_wrap _ <? 0);
    match goal with |- context [if ?b then GZIP_STATE else INIT_STATE] => destruct b end; [left | right | left | right]; reflexivity.
Qed.
Lemma lm_init_status : forall s, ds_status (lm_init s) = ds_status s.
Proof.
  intros s. unfold lm_init. cbv zeta.
  match goal with |- context [configuration_table ?x] => destruct (configuration_table x) as [[[g l] n] c] end.
  reflexivity.
Qed.
Lemma gze_reset_vac : forall t1 t2, ds_status t1 = GZIP_STATE \/ ds_status t1 = INIT_STATE -> deq_gze t1 t2.
Proof.
  intros t1 t2 ST. apply deq_gze_vac; destruct ST as [E|E]; rewrite E;
    unfold GZIP_STATE, INIT_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE; lia.
Qed.

(** deflateReset_m: equal codes, twins again. The single-state facts: head's length (clear_hash), the tree lengths
    (init_block), 0 <= high_water (strstart <= high_water after strstart = 0). *)
Theorem deq_reset_core : forall ds1 ds2 zc, DEQs ds1 ds2 ->
  arr_len (ds_head ds1) = ds_hash_size ds1 ->
  L_CODES <= arr_len (ds_dyn_ltree_fc ds1) -> D_CODES <= arr_len (ds_dyn_dtree_fc ds1) -> BL_CODES <= arr_len (ds_bl_tree_fc ds1) ->
  0 <= ds_high_water ds1 ->
  snd (deflateReset_m ds1 zc) = snd (deflateReset_m ds2 zc)
  /\ DEQs (fst (deflateReset_m ds1 zc)) (fst (deflateReset_m ds2 zc)).
Proof.
  intros ds1 ds2 zc DQ Lh L1 L2 L3 HW0.
  pose proof DQ as (DR & _ & _ & _ & _ & DC & _).
  unfold deflateReset_m, deflateReset.
  set (x1 := set_strm ds1 (cstrm_of_call zc)). set (x2 := set_strm ds2 (cstrm_of_call zc)).
  assert (DX : DREL x1 x2) by (apply set_strm_relh; exact DR).
  destruct (resetkeep_rel x1 x2 DX L1 L2 L3) as (R & DK).
  pose proof (resetkeep_sfk x1) as SK.
  assert (Ck2 : deflateStateCheck x2 = deflateStateCheck x1) by exact (deflateStateCheck_rel _ _ _ DX).
  destruct (deflateStateCheck x1) eqn:Ck.
  - (* the state check fails: nothing changes but the stream *)
    assert (E1 : deflateResetKeep x1 = (x1, Z_STREAM_ERROR)) by (unfold deflateResetKeep; rewrite Ck; reflexivity).
    assert (E2 : deflateResetKeep x2 = (x2, Z_STREAM_ERROR)) by (unfold deflateResetKeep; rewrite Ck2; reflexivity).
    rewrite E1, E2. cbn [fst snd Z.eqb]. unfold Z_STREAM_ERROR, Z_OK. cbn -[zret_of_cs].
    split; [try rewrite (strm_eq _ _ _ DX); reflexivity|].
    apply (DEQs_by ds1 ds2 x1 x2 DQ DX); try reflexivity.
    pose proof DQ as (_ & _ & _ & _ & _ & _ & _ & GZ0). apply (deq_gze_keep _ _ _ _ GZ0); reflexivity.
  - destruct (resetkeep_out x1 Ck) as (M0 & PO0 & _ & RO & _). pose proof (resetkeep_status x1 Ck) as ST.
    destruct (deflateResetKeep x1) as [k1 r1] eqn:E1, (deflateResetKeep x2) as [k2 r2] eqn:E2.
    cbn [fst snd] in R, DK, M0, PO0, RO, SK, ST. subst r1 r2.
    unfold sfk in SK. injection SK as SKl SKs SKw SKh SKp SKhs SKla SKhw SKwn SKbs.
    destruct (lm_init_rel k1 k2 DK ltac:(rewrite SKh, SKhs; exact Lh)) as (DL & ZL).
    rewrite Z.eqb_refl. cbv beta iota. cbn [fst snd].
    split; [rewrite (strm_eq _ _ _ DL); reflexivity|].
    destruct (lm_init_fields k1) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & _ & F10 & F11 & F12).
    split; [exact DL|]. split; [| split; [| split; [| split; [| split]]]].
    + exact (reset_hz14 k1 k2 M0 ZL).
    + intros _. rewrite F8. exact PO0.
    + rewrite F10, F1. lia.
    + rewrite F2. lia.
    + split; [| split].
      * destruct DC as (DW & _ & _). rewrite F11, F7, SKwn, SKw. exact DW.
      * destruct DC as (_ & DP & _). rewrite F12, F7, SKp, SKw. exact DP.
      * intros i Hi. rewrite F6 in Hi. rewrite (ZL i Hi). lia.
    + split; [rewrite F1, F3, SKhw; lia|]. apply gze_reset_vac. rewrite lm_init_status. exact ST.
Qed.

(** deflateResetKeep_m: as Reset, with no lm_init. One premise, from the call's guard (patch 17's check): a pending
    slide or clear (matches 1 / 2 at level 0) would be lost (               section 3, reproduced by                  ).
    ZdDeqU r3 dropped the lookahead facts, so a keep-reset with lookahead <> 0 needs no premise. *)
Theorem deq_resetkeep_core : forall ds1 ds2 zc, DEQs ds1 ds2 ->
  L_CODES <= arr_len (ds_dyn_ltree_fc ds1) -> D_CODES <= arr_len (ds_dyn_dtree_fc ds1) -> BL_CODES <= arr_len (ds_bl_tree_fc ds1) ->
  (ds_level ds1 = 0 -> ds_matches ds1 = 0) ->
  snd (deflateResetKeep_m ds1 zc) = snd (deflateResetKeep_m ds2 zc)
  /\ DEQs (fst (deflateResetKeep_m ds1 zc)) (fst (deflateResetKeep_m ds2 zc)).
Proof.
  intros ds1 ds2 zc DQ L1 L2 L3 MZ.
  pose proof DQ as (DR & HZ0 & PZ & BS & LA & DC & SH & _).
  unfold deflateResetKeep_m.
  set (x1 := set_strm ds1 (cstrm_of_call zc)). set (x2 := set_strm ds2 (cstrm_of_call zc)).
  assert (DX : DREL x1 x2) by (apply set_strm_relh; exact DR).
  destruct (resetkeep_rel x1 x2 DX L1 L2 L3) as (R & DK).
  pose proof (resetkeep_sfk x1) as SK.
  assert (Ck2 : deflateStateCheck x2 = deflateStateCheck x1) by exact (deflateStateCheck_rel _ _ _ DX).
  destruct (deflateStateCheck x1) eqn:Ck.
  - assert (E1 : deflateResetKeep x1 = (x1, Z_STREAM_ERROR)) by (unfold deflateResetKeep; rewrite Ck; reflexivity).
    assert (E2 : deflateResetKeep x2 = (x2, Z_STREAM_ERROR)) by (unfold deflateResetKeep; rewrite Ck2; reflexivity).
    rewrite E1, E2. cbn -[zret_of_cs].
    split; [try rewrite (strm_eq _ _ _ DX); reflexivity|].
    apply (DEQs_by ds1 ds2 x1 x2 DQ DX); try reflexivity.
    pose proof DQ as (_ & _ & _ & _ & _ & _ & _ & GZ0). apply (deq_gze_keep _ _ _ _ GZ0); reflexivity.
  - destruct (resetkeep_out x1 Ck) as (M0 & PO0 & _ & RO & _). pose proof (resetkeep_status x1 Ck) as ST.
    pose proof (resetkeep_prev x2) as PV2.
    (* zlib 1.4 (the HZ restatement): the pair through the keep-reset, on the pair with the call's stream *)
    assert (HZX : HZ14 x1 x2) by (apply (HZ14_by ds1 ds2); [exact HZ0 | reflexivity | reflexivity]).
    pose proof (resetkeep_hz14 x1 x2 HZX Ck MZ) as HZK.
    destruct (deflateResetKeep x1) as [k1 r1] eqn:E1, (deflateResetKeep x2) as [k2 r2] eqn:E2.
    cbn [fst snd] in R, DK, M0, PO0, RO, SK, PV2, ST, HZK. subst r1 r2.
    unfold sfk in SK. injection SK as SKl SKs SKw SKh SKp SKhs SKla SKhw SKwn SKbs.
    cbn [fst snd].
    split; [rewrite (strm_eq _ _ _ DK); reflexivity|].
    split; [exact DK|]. split; [| split; [| split; [| split; [| split]]]].
    + exact HZK.
    + intros _. exact PO0.
    + rewrite SKbs, SKs. exact BS.
    + rewrite SKla. exact LA.
    + unfold dcells in *. rewrite SKwn, SKw, SKp, SKh, SKhs. exact DC.
    + split; [rewrite SKs, SKhw; exact SH|]. apply gze_reset_vac. exact ST.
Qed.

(** ** deflatePrime *)

Lemma bi_flush_facts : forall s,
  ds_pending s <= ds_pending (bi_flush s) <= ds_pending s + 2 /\ ds_pending_out (bi_flush s) = ds_pending_out s
  /\ arr_len (ds_pending_buf (bi_flush s)) = arr_len (ds_pending_buf s) /\ sfs (bi_flush s) = (ds_level s, ds_matches s,
     ds_strstart s, ds_w_size s, ds_head s, ds_prev s, ds_hash_size s, ds_lookahead s, ds_pending (bi_flush s),
     ds_pending_out s, ds_high_water s, ds_window s, ds_block_start s, ds_insert s)
  /\ ds_prev (bi_flush s) = ds_prev s.
Proof.
  intros s. unfold bi_flush, put_short.
  destruct (ds_bi_valid s =? 16); [| destruct (8 <=? ds_bi_valid s)]; cbv zeta; unfold put_byte; pj;
    rewrite ?arr_len_set2; repeat split; lia.
Qed.

(** the fields deflatePrime leaves alone (all of [sfs] but pending, and pending_buf's length) *)
Definition pfields (s : deflate_state) :=
  (ds_level s, ds_matches s, ds_strstart s, ds_w_size s, ds_head s, ds_prev s, ds_hash_size s, ds_lookahead s,
   ds_pending_out s, ds_high_water s, ds_window s, arr_len (ds_pending_buf s), ds_block_start s,
   ds_insert s).   (* zlib 1.4 (the HZ restatement): the pair HZ14 reads insert *)

Lemma prime_step_rel : forall s1 s2 b v, DREL s1 s2 -> PO s1 -> ds_pending s1 + 2 <= arr_len (ds_pending_buf s1) ->
  DREL (tr_flush_bits (set_bi_valid (set_bi_buf s1 b) v)) (tr_flush_bits (set_bi_valid (set_bi_buf s2 b) v))
  /\ PO (tr_flush_bits (set_bi_valid (set_bi_buf s1 b) v))
  /\ ds_pending (tr_flush_bits (set_bi_valid (set_bi_buf s1 b) v)) <= ds_pending s1 + 2
  /\ pfields (tr_flush_bits (set_bi_valid (set_bi_buf s1 b) v)) = pfields s1
  /\ ds_prev (tr_flush_bits (set_bi_valid (set_bi_buf s2 b) v)) = ds_prev s2.
Proof.
  intros s1 s2 b v DR [P0 P1] Room. unfold tr_flush_bits.
  destruct (bi_flush_facts (set_bi_valid (set_bi_buf s1 b) v)) as ((A1 & A2) & B1 & B2 & B3 & _).
  destruct (bi_flush_facts (set_bi_valid (set_bi_buf s2 b) v)) as (_ & _ & _ & C3 & C4).
  pj. pj_in A1. pj_in A2. pj_in B1. pj_in B2. pj_in B3. pj_in C4.
  split; [| split; [| split; [| split]]].
  - apply bi_flush_pm.
    + apply set_bi_valid_relh, set_bi_buf_relh. exact DR.
    + unfold PO. pj. split; [exact P0 | exact P1].
    + pj. lia.
  - unfold PO. rewrite B1. split; [exact P0 | lia].
  - exact A2.
  - unfold sfs in B3. injection B3; intros. unfold pfields. rewrite B1, B2. congruence.
  - exact C4.
Qed.

Lemma prime_loop_rel : forall f s1 s2 bits value, DREL s1 s2 -> PO s1 ->
  ds_pending s1 + 2 * Z.of_nat f <= arr_len (ds_pending_buf s1) ->
  DREL (deflatePrime_loop f s1 bits value) (deflatePrime_loop f s2 bits value)
  /\ PO (deflatePrime_loop f s1 bits value)
  /\ pfields (deflatePrime_loop f s1 bits value) = pfields s1
  /\ ds_prev (deflatePrime_loop f s2 bits value) = ds_prev s2.
Proof.
  induction f as [| f IH]; intros s1 s2 bits value DR PO1 Room.
  - cbn [deflatePrime_loop]. split; [exact DR|]. split; [exact PO1|]. split; reflexivity.
  - cbn [deflatePrime_loop]. cbv zeta. pj.
    pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
    replace (ds_bi_valid s2) with (ds_bi_valid s1) by congruence.
    replace (ds_bi_buf s2) with (ds_bi_buf s1) by congruence.
    match goal with |- context [tr_flush_bits (set_bi_valid (set_bi_buf s1 ?B) ?V)] =>
      destruct (prime_step_rel s1 s2 B V DR PO1 ltac:(lia)) as (DR' & PO' & Pe & PF & PV);
      set (u1 := tr_flush_bits (set_bi_valid (set_bi_buf s1 B) V)) in *;
      set (u2 := tr_flush_bits (set_bi_valid (set_bi_buf s2 B) V)) in * end.
    assert (Lb : arr_len (ds_pending_buf u1) = arr_len (ds_pending_buf s1)) by (unfold pfields in PF; congruence).
    match goal with |- context [if (?x =? 0) then _ else _] => destruct (x =? 0) end.
    + split; [exact DR'|]. split; [exact PO'|]. split; [exact PF | exact PV].
    + match goal with |- context [deflatePrime_loop f u1 ?b ?v] =>
        destruct (IH u1 u2 b v DR' PO' ltac:(lia)) as (DR'' & PO'' & PF'' & PV'') end.
      split; [exact DR''|]. split; [exact PO''|]. split; [congruence | congruence].
Qed.

(** r16 (GZE): the prime loop keeps status and gzindex *)
Lemma bi_flush_sgz : forall s, ds_status (bi_flush s) = ds_status s /\ ds_gzindex (bi_flush s) = ds_gzindex s.
Proof.
  intros s. unfold bi_flush, put_short.
  destruct (ds_bi_valid s =? 16); [| destruct (8 <=? ds_bi_valid s)]; cbv zeta; unfold put_byte; pj; split; reflexivity.
Qed.
Lemma prime_loop_sgz : forall f s bits value,
  ds_status (deflatePrime_loop f s bits value) = ds_status s /\ ds_gzindex (deflatePrime_loop f s bits value) = ds_gzindex s.
Proof.
  induction f as [| f IH]; intros s bits value; cbn [deflatePrime_loop]; [split; reflexivity|]. cbv zeta. unfold tr_flush_bits.
  match goal with |- context [bi_flush (set_bi_valid (set_bi_buf s ?B) ?V)] =>
    destruct (bi_flush_sgz (set_bi_valid (set_bi_buf s B) V)) as (E1 & E2);
    set (u := bi_flush (set_bi_valid (set_bi_buf s B) V)) in * end.
  match goal with |- context [if (?x =? 0) then _ else _] => destruct (x =? 0) end.
  - split; [exact E1 | exact E2].
  - match goal with |- context [deflatePrime_loop f u ?b ?v] => destruct (IH u b v) as (F1 & F2) end.
    split; [rewrite F1; exact E1 | rewrite F2; exact E2].
Qed.

(** DEQs of a new pair whose pending count moved, pending_out staying 0 *)
Lemma DEQs_by_p : forall s1 s2 t1 t2, DEQs s1 s2 -> DREL t1 t2 -> pfields t1 = pfields s1 -> ds_pending_out s1 = 0 ->
  ds_prev t2 = ds_prev s2 -> deq_gze t1 t2 -> DEQs t1 t2.
Proof.
  intros s1 s2 t1 t2 (DR & HZ0 & P0 & BS & LA & DC & SH & _) DR' E PO1 P2 GZ.
  unfold pfields in E. injection E; intros.
  unfold DEQs, HZ14, HZn, PH, FWQ14, dcells in *.
  repeat match goal with H : ?a = ?b |- _ => match a with context [t1] => rewrite H; clear H end end.
  rewrite ?P2.
  split; [exact DR'|]. split; [exact HZ0|].
  split; [intros _; exact PO1 | split; [exact BS | split; [exact LA | split; [exact DC | split; [exact SH | exact GZ]]]]].
Qed.

(** deflatePrime_m under r6f's guard (pending = 0 once the state check passes). The single-state fact: room for the
    loop's at most 2 bytes per trip (20 trips) in pending_buf. *)
Theorem deq_prime_core : forall ds1 ds2 bits value, (deflateStateCheck ds1 = false -> ds_pending ds1 = 0) -> DEQs ds1 ds2 ->
  40 <= arr_len (ds_pending_buf ds1) ->
  snd (deflatePrime_m ds1 bits value) = snd (deflatePrime_m ds2 bits value)
  /\ DEQs (fst (deflatePrime_m ds1 bits value)) (fst (deflatePrime_m ds2 bits value)).
Proof.
  intros ds1 ds2 bits value G DQ Room.
  pose proof DQ as (DR & _ & PZ & _).
  unfold deflatePrime_m. rewrite (deflateStateCheck_rel _ _ _ DR).
  destruct (deflateStateCheck ds1) eqn:Ck; [split; [reflexivity | exact DQ]|].
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  replace (ds_lit_bufsize ds2) with (ds_lit_bufsize ds1) by congruence.
  replace (ds_pending_out ds2) with (ds_pending_out ds1) by congruence.
  destruct (_ || _); [split; [reflexivity | exact DQ]|].
  cbn [fst snd]. split; [reflexivity|].
  assert (P0 : ds_pending ds1 = 0) by exact (G eq_refl).
  assert (PO1 : PO ds1) by (unfold PO; split; [exact (PZ P0) | lia]).
  destruct (prime_loop_rel 20 ds1 ds2 bits value DR PO1 ltac:(cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia))
    as (DR' & _ & PF & PV).
  pose proof DQ as (_ & _ & _ & _ & _ & _ & _ & GZ0).
  destruct (prime_loop_sgz 20 ds1 bits value) as (S1 & G1). destruct (prime_loop_sgz 20 ds2 bits value) as (_ & G2).
  exact (DEQs_by_p _ _ _ _ DQ DR' PF (PZ P0) PV (deq_gze_keep _ _ _ _ GZ0 S1 G1 G2)).
Qed.

(** ** the rows in ZdLiftU r2's form *)

(** the twin's shape (srep_def0's model facts) gives the first state's: lengths through DREL, scalars through dcoreq *)
Lemma shape_twin : forall ds1 ds2, DREL ds1 ds2 ->
  ZdRepU.dsizesU ds2 -> tree_lens ds2 -> (exists S p, ZdRepU.dsk_inv ds2 S p) ->
  arr_len (ds_head ds1) = ds_hash_size ds1 /\ arr_len (ds_prev ds1) = ds_w_size ds1 /\ 0 < ds_w_size ds1
  /\ 0 <= ds_hash_size ds1 /\ 0 <= ds_strstart ds1 <= 65536
  /\ L_CODES <= arr_len (ds_dyn_ltree_fc ds1) /\ D_CODES <= arr_len (ds_dyn_dtree_fc ds1)
  /\ BL_CODES <= arr_len (ds_bl_tree_fc ds1) /\ 0 <= ds_high_water ds1 /\ 40 <= arr_len (ds_pending_buf ds1).
Proof.
  intros ds1 ds2 DR SZ TL (S & p & IV).
  destruct SZ as (Wb & Hb & Ws & _ & Hs & _ & _ & Lbs & Wsz & _ & Pl & Hl & Pbl & _).
  destruct IV as (_ & _ & _ & _ & _ & _ & Ss & La & Sl & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hw).
  destruct TL as (T1 & _ & T2 & _ & T3 & _).
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  destruct DR as (_ & _ & _ & (Lw & Lp & Lh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp) & _).
  assert (P9 : 2 ^ 9 <= 2 ^ ds_w_bits ds2 <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (P8 : 2 ^ 8 <= 2 ^ ds_hash_bits ds2) by (apply Z.pow_le_mono_r; lia).
  assert (P7 : 2 ^ 7 <= 2 ^ (ds_hash_bits ds2 - 1)) by (apply Z.pow_le_mono_r; lia).
  unfold L_CODES, D_CODES, BL_CODES.
  repeat split; try lia.
Qed.

Theorem deq_reset_ok : forall ds1 ds2 zc,
  ZdRepU.dsizesU ds2 -> tree_lens ds2 -> (exists S p, ZdRepU.dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
  snd (deflateReset_m ds1 zc) = snd (deflateReset_m ds2 zc)
  /\ DEQs (fst (deflateReset_m ds1 zc)) (fst (deflateReset_m ds2 zc)).
Proof.
  intros ds1 ds2 zc SZ TL IV DQ.
  destruct (shape_twin ds1 ds2 (proj1 DQ) SZ TL IV) as (Lh & _ & _ & _ & _ & L1 & L2 & L3 & Hw & _).
  exact (deq_reset_core ds1 ds2 zc DQ Lh L1 L2 L3 Hw).
Qed.

Theorem deq_prime_ok : forall ds1 ds2 bits value, (deflateStateCheck ds1 = false -> ds_pending ds1 = 0) ->
  ZdRepU.dsizesU ds2 -> tree_lens ds2 -> (exists S p, ZdRepU.dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
  snd (deflatePrime_m ds1 bits value) = snd (deflatePrime_m ds2 bits value)
  /\ DEQs (fst (deflatePrime_m ds1 bits value)) (fst (deflatePrime_m ds2 bits value)).
Proof.
  intros ds1 ds2 bits value G SZ TL IV DQ.
  destruct (shape_twin ds1 ds2 (proj1 DQ) SZ TL IV) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Rm).
  exact (deq_prime_core ds1 ds2 bits value G DQ Rm).
Qed.

(** ZdLiftU's DEQ_RESETKEEP with ZdDeqU r3 (            's              form): the guard premise first *)
Theorem deq_resetkeep_ok : forall ds1 ds2 zc, (ds_level ds1 = 0 -> ds_matches ds1 = 0) ->
  ZdRepU.dsizesU ds2 -> tree_lens ds2 -> (exists S p, ZdRepU.dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
  snd (deflateResetKeep_m ds1 zc) = snd (deflateResetKeep_m ds2 zc)
  /\ DEQs (fst (deflateResetKeep_m ds1 zc)) (fst (deflateResetKeep_m ds2 zc)).
Proof.
  intros ds1 ds2 zc MZ SZ TL IV DQ.
  destruct (shape_twin ds1 ds2 (proj1 DQ) SZ TL IV) as (_ & _ & _ & _ & _ & L1 & L2 & L3 & _ & _).
  exact (deq_resetkeep_core ds1 ds2 zc DQ L1 L2 L3 MZ).
Qed.
