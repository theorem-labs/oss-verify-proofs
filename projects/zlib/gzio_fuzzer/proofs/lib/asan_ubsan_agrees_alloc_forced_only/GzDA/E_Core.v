(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/Z/DeflateParamsZ4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 308 of its 353 lines of code are new or changed and 217 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/E_Core.v of this fuzz target, with its module paths changed. *)
(** * GzDA.E_Core: piece E1 on the model: one deflate call keeps [olen + ebud - 12 * next_in] from growing, except
    by [echarge flush] (5 at Z_PARTIAL_FLUSH / Z_SYNC_FLUSH / Z_FULL_FLUSH)

    [core_E] follows [GzDA.AI_Core.core_ai]'s walk through deflate_core.  Outside the block functions: the error
    returns, last_flush and flush_pending change nothing [EG] reads; the gzip header writes 10 bytes and leaves
    GZIP_STATE (-10 in [Rres]); the trailer writes 8 bytes and makes wrap negative (-8).  deflate_blocks
    ([blocks_E]): the block function ([rcf_E], the five arms) does not raise [EG] except by 5 when it ends the
    stream, and then FINISH_STATE takes 5 off [Rres]; a block_done flush marker ([EG_bdone]) adds at most 5 and
    happens only at flush 1, 2, 3 (5, Z_BLOCK, adds nothing). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe FillWinModel FlushBlockModel TrSmallModel SendModel RefDeflateRel RefDeflSafeG RefDeflSafeI1 RefDeflSafeI2
  RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6 RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL3 RefDeflSafeL4 RefDeflSafeL5
  RefDeflSafeLF RefDeflSafeS RefDeflStored2 DeflateOverlay BoundArith BoundTfb BoundMc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import AI_Gen E_Pot E_Fb E_Hf E_Rl E_Lf E_Ls E_St.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the per-call allowance: a flush marker at Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH *)
Definition echarge (fl : Z) : Z := if (fl =? Z_PARTIAL_FLUSH) || (fl =? Z_SYNC_FLUSH) || (fl =? Z_FULL_FLUSH) then 5 else 0.

Lemma echarge_range : forall fl, 0 <= echarge fl <= 5.
Proof. intros fl. unfold echarge. destruct (_ || _); lia. Qed.

(** the five block functions *)
Lemma rcf_E : forall c0 s fl, BFPRE c0 s fl ->
  EG (fst (run_compress_func s fl)) <= EG s + (if efin (snd (run_compress_func s fl)) then 5 else 0)
  /\ (fl = Z_NO_FLUSH -> snd (run_compress_func s fl) = need_more).
Proof.
  intros c0 s fl HP. rewrite run_compress_func_dmode. pose proof (dmode_range s) as R.
  assert (C : dmode s = 0 \/ dmode s = 1 \/ dmode s = 2 \/ dmode s = 3 \/ dmode s = 4) by lia.
  destruct C as [C|[C|[C|[C|C]]]]; rewrite C.
  - exact (stored_E c0 s fl HP C).
  - exact (huff_E c0 s fl HP C).
  - exact (rle_E c0 s fl HP C).
  - exact (fast_E c0 s fl HP C).
  - exact (slow_E c0 s fl HP C).
Qed.

(** ** the steps around the block functions *)

Lemma EG_err : forall s e, EG (fst (err_return s e)) = EG s.
Proof. intros s e. reflexivity. Qed.

Lemma EG_slf : forall s v, EG (set_last_flush s v) = EG s.
Proof. intros s v. reflexivity. Qed.

Lemma EG_fp : forall s, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 -> 0 <= ds_pending s <= 2 ^ 30 ->
  0 <= cs_avail_out (ds_strm s) -> EG (flush_pending s) = EG s.
Proof.
  intros s Hbv Hbb Hp Ha. destruct (tr_flush_bits_shape s Hbv Hbb) as (A & P & B & V & E & HP & _).
  apply EG_flush_pending; [exact Hbv | rewrite E; unfold upd4; dsred; lia | rewrite E; unfold upd4; dsred; exact Ha].
Qed.

Lemma EG_fp_DC : forall c0 s, C0OK c0 -> DC c0 s -> EG (flush_pending s) = EG s.
Proof.
  intros c0 s HC HD. pose proof (DC_DOK c0 s HC HD) as OK. pose proof HD as [[D _] _].
  pose proof (dwf_sizes s D) as (_ & _ & Sl & _). pose proof (ok_pend _ OK) as Pd. pose proof (ok_bi _ OK) as [Bv Bb].
  apply EG_fp; [exact Bv | exact Bb | lia | exact (proj1 (ok_aout _ OK))].
Qed.

Lemma EG_set_status_fin : forall s, ds_status s <> FINISH_STATE -> EG (set_status s FINISH_STATE) <= EG s - 5.
Proof.
  intros s H. unfold EG, ebud, Rres, Mloc, olen, nsym. dsred.
  replace (ds_status s =? FINISH_STATE) with false by (symmetry; apply Z.eqb_neq; exact H).
  replace (FINISH_STATE =? GZIP_STATE) with false by reflexivity.
  replace (FINISH_STATE =? FINISH_STATE) with true by reflexivity.
  destruct (ds_status s =? GZIP_STATE); lia.
Qed.

(** the fields [EG] reads that the bit writer leaves alone *)
Definition EKV (s : deflate_state) :=
  (ds_status s, ds_wrap s, ds_strstart s, ds_block_start s, ds_lookahead s, ds_match_available s, ds_sym_next s, ds_strm s).

Lemma keeps_EKV : keeps EKV true false.
Proof.
  constructor; intros; try discriminate;
    try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Lemma keeps_ss : keeps ds_strstart true false.
Proof.
  constructor; intros; try discriminate;
    try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Lemma keeps_bs : keeps ds_block_start true false.
Proof.
  constructor; intros; try discriminate;
    try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Lemma EG_EKV : forall a b, EKV b = EKV a -> EG b = EG a + Mloc b - Mloc a.
Proof.
  intros a b E. unfold EKV in E. injection E as E1 E2 E3 E4 E5 E6 E7 E8.
  unfold EG, ebud, Rres, olen, nsym. rewrite E1, E2, E3, E4, E5, E6, E7, E8. lia.
Qed.

(** the four block_done ends, as equations *)
Lemma bdone_partial_eq : forall s, bdone_st s Z_PARTIAL_FLUSH = tr_align s.
Proof. intros s. unfold bdone_st. change (Z_PARTIAL_FLUSH =? Z_PARTIAL_FLUSH) with true. reflexivity. Qed.
Lemma bdone_sync_eq : forall s, bdone_st s Z_SYNC_FLUSH = tr_stored_block s None 0 0.
Proof.
  intros s. unfold bdone_st. generalize (tr_stored_block s None 0 0). intros t.
  change (Z_SYNC_FLUSH =? Z_PARTIAL_FLUSH) with false. change (Z_SYNC_FLUSH =? Z_BLOCK) with false.
  change (Z_SYNC_FLUSH =? Z_FULL_FLUSH) with false. reflexivity.
Qed.
(** Z_FULL_FLUSH's end after the marker *)
Definition bfull_rest (t : deflate_state) : deflate_state :=
  let s := clear_hash t in if Z.eqb (ds_lookahead s) 0 then set_insert (set_block_start (set_strstart s 0) 0) 0 else s.

(** on a variable flush, rewritten test by test, with [bfull_rest] unfolded first: the two sides then meet by
    iota and zeta alone.  Any comparison that needs a delta step here may unfold [tr_stored_block] (the
    conversion's choice of which side to unfold first decides it): a [change] version hung the Qed, and a version
    with [bfull_rest] folded hung [reflexivity], each for 15 minutes. *)
Lemma bdone_full_gen : forall s fl, (fl =? Z_PARTIAL_FLUSH) = false -> negb (fl =? Z_BLOCK) = true ->
  (fl =? Z_FULL_FLUSH) = true -> bdone_st s fl = bfull_rest (tr_stored_block s None 0 0).
Proof. intros s fl E1 E2 E3. unfold bdone_st, bfull_rest. rewrite E1, E2, E3. reflexivity. Qed.
Lemma bdone_block_eq : forall s, bdone_st s Z_BLOCK = s.
Proof.
  intros s. unfold bdone_st. change (Z_BLOCK =? Z_PARTIAL_FLUSH) with false. change (Z_BLOCK =? Z_BLOCK) with true.
  reflexivity.
Qed.

(** a stored marker: its header, net of the bits *)
Lemma EG_tsb0 : forall c0 s, DC c0 s -> ds_pending s = 0 -> EG (tr_stored_block s None 0 0) <= EG s + 5.
Proof.
  intros c0 s HD Hp. pose proof HD as [[D X] V].
  pose proof (df_bi _ D) as [Hbv Hbb]. pose proof (dx_biv _ X) as Hbv7.
  pose proof (tsb_facts s None 0 0 Hbv Hbb) as T. cbv zeta in T. destruct T as (F1 & F2 & _).
  pose proof (k_tr_stored_block EKV true false keeps_EKV eq_refl s None 0 0) as K.
  pose proof (EG_EKV _ _ K) as E. set (t := tr_stored_block s None 0 0) in *. clearbody t.
  rewrite E. unfold Mloc. rewrite F1, F2, Hp.
  pose proof (sb_hdr_eq s Hbv) as [Eh _]. rewrite Eh. change (2 ^ 3) with 8. unfold cdiv8.
  Z.to_euclidean_division_equations. lia.
Qed.

(** _tr_align: 10 bits *)
Lemma EG_align : forall c0 s, DC c0 s -> ds_pending s = 0 -> EG (tr_align s) <= EG s + 5.
Proof.
  intros c0 s HD Hp. pose proof HD as [[D X] V]. pose proof (df_bi _ D) as [Hbv _].
  destruct (tr_align_facts c0 s HD Hp) as (A1 & _ & _ & A4 & _).
  assert (K : EKV (tr_align s) = EKV s).
  { unfold tr_align, send_code. cbv zeta.
    rewrite (k_bi_flush EKV true false keeps_EKV eq_refl), !(k_send_bits EKV true false keeps_EKV eq_refl). reflexivity. }
  pose proof (EG_EKV _ _ K) as E. pose proof A1 as [[D1 X1] _]. pose proof (dx_biv _ X1) as B1. pose proof (df_bi _ D1) as [B1' _].
  set (t := tr_align s) in *. clearbody t.
  rewrite E. unfold Mloc. rewrite Hp. unfold cdiv8. Z.to_euclidean_division_equations. lia.
Qed.

(** Z_FULL_FLUSH's end after the marker: the hash cleared, and block_start and strstart back to 0 with no lookahead *)
Lemma EG_full_rest : forall t, 0 <= ds_strstart t - ds_block_start t -> EG (bfull_rest t) <= EG t.
Proof.
  intros t Hst. unfold bfull_rest. cbv zeta.
  assert (Ec : EG (clear_hash t) = EG t) by reflexivity.
  destruct (ds_lookahead (clear_hash t) =? 0); [| lia].
  assert (Ez : EG (set_insert (set_block_start (set_strstart (clear_hash t) 0) 0) 0)
               = EG (clear_hash t) - 6 * (ds_strstart t - ds_block_start t)).
  { unfold EG, ebud, Rres, Mloc, olen, nsym, clear_hash. dsred. lia. }
  rewrite Ez, Ec. lia.
Qed.

(** a block_done end: the flush marker *)
Lemma EG_bdone : forall c0 s fl, DC c0 s -> ds_pending s = 0 -> ds_match_available s = 0 ->
  (fl = Z_PARTIAL_FLUSH \/ fl = Z_SYNC_FLUSH \/ fl = Z_FULL_FLUSH \/ fl = Z_BLOCK) ->
  EG (bdone_st s fl) <= EG s + echarge fl.
Proof.
  intros c0 s fl HD Hp Hma Hfl. pose proof HD as [[D X] V].
  assert (Hsb : 0 <= ds_strstart s - ds_block_start s).
  { destruct (Z.eq_dec (dmode s) 0) as [M0|M0]; [pose proof (dx_st0 _ X M0) | pose proof (dx_ext _ X M0)]; lia. }
  destruct Hfl as [F|[F|[F|F]]]; subst fl.
  - rewrite bdone_partial_eq. replace (echarge Z_PARTIAL_FLUSH) with 5 by reflexivity. exact (EG_align c0 s HD Hp).
  - rewrite bdone_sync_eq. replace (echarge Z_SYNC_FLUSH) with 5 by reflexivity. exact (EG_tsb0 c0 s HD Hp).
  - rewrite (bdone_full_gen s Z_FULL_FLUSH eq_refl eq_refl eq_refl).
    replace (echarge Z_FULL_FLUSH) with 5 by reflexivity.
    pose proof (EG_tsb0 c0 s HD Hp) as T.
    pose proof (k_tr_stored_block ds_strstart true false keeps_ss eq_refl s None 0 0) as Estr.
    pose proof (k_tr_stored_block ds_block_start true false keeps_bs eq_refl s None 0 0) as Ebs.
    revert T Estr Ebs. generalize (tr_stored_block s None 0 0). intros t T Estr Ebs.
    pose proof (EG_full_rest t ltac:(rewrite Estr, Ebs; exact Hsb)). lia.
  - rewrite bdone_block_eq. replace (echarge Z_BLOCK) with 0 by reflexivity. lia.
Qed.

(** ** the gzip header and the trailer *)

Lemma ss_put_byte : forall x b, ds_status (put_byte x b) = ds_status x. Proof. reflexivity. Qed.
Lemma bv_put_byte : forall x b, ds_bi_valid (put_byte x b) = ds_bi_valid x. Proof. reflexivity. Qed.
Lemma bb_put_byte : forall x b, ds_bi_buf (put_byte x b) = ds_bi_buf x. Proof. reflexivity. Qed.
Lemma pd_put_byte : forall x b, ds_pending (put_byte x b) = ds_pending x + 1. Proof. reflexivity. Qed.
Lemma strm_put_byte : forall x b, ds_strm (put_byte x b) = ds_strm x. Proof. reflexivity. Qed.
Lemma wr_put_byte : forall x b, ds_wrap (put_byte x b) = ds_wrap x. Proof. reflexivity. Qed.

Lemma EG_busy : forall x, ds_status x = GZIP_STATE -> EG (set_status x BUSY_STATE) = EG x - 10.
Proof.
  intros x H. unfold EG, ebud, Rres, Mloc, olen, nsym. dsred. rewrite H.
  replace (BUSY_STATE =? GZIP_STATE) with false by reflexivity.
  replace (BUSY_STATE =? FINISH_STATE) with false by reflexivity.
  replace (GZIP_STATE =? GZIP_STATE) with true by reflexivity.
  replace (GZIP_STATE =? FINISH_STATE) with false by reflexivity. lia.
Qed.

Lemma EG_set_adler : forall x a, EG (set_strm x (cset_adler (ds_strm x) a)) = EG x. Proof. reflexivity. Qed.
Lemma ss_set_adler : forall x a, ds_status (set_strm x (cset_adler (ds_strm x) a)) = ds_status x. Proof. reflexivity. Qed.
Lemma bv_set_status : forall x v, ds_bi_valid (set_status x v) = ds_bi_valid x. Proof. reflexivity. Qed.
Lemma bb_set_status : forall x v, ds_bi_buf (set_status x v) = ds_bi_buf x. Proof. reflexivity. Qed.
Lemma pd_set_status : forall x v, ds_pending (set_status x v) = ds_pending x. Proof. reflexivity. Qed.
Lemma strm_set_status : forall x v, ds_strm (set_status x v) = ds_strm x. Proof. reflexivity. Qed.
Lemma bv_set_adler : forall x a, ds_bi_valid (set_strm x (cset_adler (ds_strm x) a)) = ds_bi_valid x. Proof. reflexivity. Qed.
Lemma bb_set_adler : forall x a, ds_bi_buf (set_strm x (cset_adler (ds_strm x) a)) = ds_bi_buf x. Proof. reflexivity. Qed.
Lemma pd_set_adler : forall x a, ds_pending (set_strm x (cset_adler (ds_strm x) a)) = ds_pending x. Proof. reflexivity. Qed.
Lemma ao_set_adler : forall x a, cs_avail_out (ds_strm (set_strm x (cset_adler (ds_strm x) a))) = cs_avail_out (ds_strm x).
Proof. reflexivity. Qed.

Lemma EG_gzhdr : forall s, ds_status s = GZIP_STATE -> EG (gzhdr_st s) = EG s.
Proof.
  intros s H. unfold gzhdr_st. cbv zeta.
  rewrite EG_busy by (rewrite !ss_put_byte, ss_set_adler; exact H).
  rewrite !EG_put_byte, EG_set_adler. lia.
Qed.

Lemma gzhdr_bits : forall s, ds_bi_valid (gzhdr_st s) = ds_bi_valid s /\ ds_bi_buf (gzhdr_st s) = ds_bi_buf s
  /\ ds_pending (gzhdr_st s) = ds_pending s + 10 /\ cs_avail_out (ds_strm (gzhdr_st s)) = cs_avail_out (ds_strm s).
Proof.
  intros s. unfold gzhdr_st. cbv zeta.
  rewrite bv_set_status, bb_set_status, pd_set_status, strm_set_status.
  rewrite !bv_put_byte, !bb_put_byte, !pd_put_byte, !strm_put_byte.
  rewrite bv_set_adler, bb_set_adler, pd_set_adler, ao_set_adler.
  split; [reflexivity|]. split; [reflexivity|]. split; [lia | reflexivity].
Qed.

Lemma EG_putShortMSB : forall x w, EG (putShortMSB x w) = EG x + 2.
Proof. intros x w. unfold putShortMSB. cbv zeta. rewrite !EG_put_byte. lia. Qed.

Lemma trailer_fields : forall s, EG (trailer_st s) = EG s + (if ds_wrap s =? 2 then 8 else 4)
  /\ ds_bi_valid (trailer_st s) = ds_bi_valid s /\ ds_bi_buf (trailer_st s) = ds_bi_buf s
  /\ ds_pending (trailer_st s) = ds_pending s + (if ds_wrap s =? 2 then 8 else 4)
  /\ ds_strm (trailer_st s) = ds_strm s /\ ds_wrap (trailer_st s) = ds_wrap s.
Proof.
  intros s. unfold trailer_st. cbv zeta. destruct (ds_wrap s =? 2).
  - rewrite !EG_put_byte, !bv_put_byte, !bb_put_byte, !pd_put_byte, !strm_put_byte, !wr_put_byte.
    repeat split; lia.
  - unfold putShortMSB. cbv zeta.
    rewrite !EG_put_byte, !bv_put_byte, !bb_put_byte, !pd_put_byte, !strm_put_byte, !wr_put_byte.
    repeat split; lia.
Qed.

Lemma EG_trailer : forall s, 0 < ds_wrap s <= 2 -> 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  0 <= ds_pending s <= 2 ^ 29 -> 0 <= cs_avail_out (ds_strm s) -> EG (fst (deflate_trailer s)) <= EG s.
Proof.
  intros s Hw Hbv Hbb Hp Ha. rewrite deflate_trailer_eq. cbv zeta. cbn [fst].
  destruct (trailer_fields s) as (ET & Bv & Bb & Pd & St & Wr).
  assert (EF : EG (flush_pending (trailer_st s)) = EG (trailer_st s)).
  { apply EG_fp; [rewrite Bv; exact Hbv | rewrite Bb; exact Hbb | rewrite Pd; destruct (_ =? 2); lia | rewrite St; exact Ha]. }
  pose proof (EV_fields _ _ (EV_flush_pending (trailer_st s))) as (_ & _ & _ & _ & _ & _ & Wf & _).
  set (F := flush_pending (trailer_st s)) in *. clearbody F.
  rewrite Wf, Wr. destruct (Z.ltb_spec 0 (ds_wrap s)) as [W|W]; [| lia].
  assert (Ew : EG (set_wrap F (- ds_wrap s)) = EG F - 8).
  { unfold EG, ebud, Rres, Mloc, olen, nsym. dsred. rewrite Wf, Wr.
    replace (0 <? ds_wrap s) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (0 <? - ds_wrap s) with false by (symmetry; apply Z.ltb_ge; lia). lia. }
  rewrite Ew, EF, ET. destruct (ds_wrap s =? 2); lia.
Qed.

Section Core.
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Notation ST := (RefDeflSafeI4.ST c0 s0).
  Local Notation Hst := stored_bf_spec.
  Local Notation Hhf := (huff_bf_spec FB_CALL_ok).
  Local Notation Hrl := (rle_bf_spec FB_CALL_ok).
  Local Notation Hfa := (fast_bf_spec FB_CALL_ok).
  Local Notation Hsl := (slow_bf_spec FB_CALL_ok).

  (** deflate_blocks: [AI_Core.blocks_ai]'s walk with [EG] *)
  Lemma blocks_E : forall s flush, ST s -> ds_pending s = 0 -> 0 <= flush <= 5 ->
    (ds_status s = FINISH_STATE -> cs_avail_in (ds_strm s) = 0) ->
    EG (fst (deflate_blocks s flush)) <= EG s + echarge flush.
  Proof.
    intros s flush HS Hp Hfl Hfin. pose proof HS as [H K]. pose proof H as [[D X] V].
    pose proof (echarge_range flush) as Hech.
    unfold deflate_blocks.
    match goal with |- context [if ?c then _ else (s, None)] => destruct c eqn:Hcond end.
    2:{ cbn [fst]. lia. }
    assert (Hst0 : ds_status s <> FINISH_STATE).
    { intros Ef. rewrite (Hfin Ef), (dx_fin _ X Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    destruct (bf_call _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s0 HC0 s flush HS Hp Hst0 Hfl) as [_ HPOST].
    destruct (rcf_E c0 s flush (conj HC0 (conj H (conj Hp (conj Hst0 Hfl))))) as [RE1 RE2].
    pose proof (rcf_status s flush) as SS.
    destruct (run_compress_func s flush) as [s1 bst]. cbv beta iota zeta. cbn [fst snd] in RE1, RE2, SS, HPOST.
    unfold BFPOST in HPOST. cbn [fst snd] in HPOST. destruct HPOST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    destruct bst; cbn [efin block_state_eqb orb] in RE1 |- *.
    - (* need_more *)
      destruct (cs_avail_out (ds_strm s1) =? 0); cbn [fst]; rewrite ?EG_slf; lia.
    - (* block_done *)
      destruct (Pbd eq_refl) as (Hp1 & Hnf & Hma1).
      assert (Fl : flush = Z_PARTIAL_FLUSH \/ flush = Z_SYNC_FLUSH \/ flush = Z_FULL_FLUSH \/ flush = Z_BLOCK).
      { assert (N0 : flush <> Z_NO_FLUSH) by (intros E; specialize (RE2 E); discriminate RE2).
        unfold Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_BLOCK, Z_NO_FLUSH, Z_FINISH in *. lia. }
      destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & _).
      pose proof (EG_bdone c0 s1 flush H1 Hp1 Hma1 Fl) as EB.
      match goal with |- context [flush_pending ?b] => replace b with (bdone_st s1 flush) by (unfold bdone_st; reflexivity) end.
      pose proof (EG_fp_DC c0 _ HC0w B1) as EF.
      set (F := flush_pending (bdone_st s1 flush)) in *. clearbody F.
      destruct (cs_avail_out (ds_strm F) =? 0); cbn [fst]; rewrite ?EG_slf; lia.
    - (* finish_started *)
      pose proof (EG_set_status_fin s1 ltac:(rewrite SS; exact Hst0)) as EF.
      set (F := set_status s1 FINISH_STATE) in *. clearbody F.
      destruct (cs_avail_out (ds_strm F) =? 0); cbn [fst]; rewrite ?EG_slf; lia.
    - (* finish_done *)
      pose proof (EG_set_status_fin s1 ltac:(rewrite SS; exact Hst0)) as EF. cbn [fst]. lia.
  Qed.

  (** deflate_core: [AI_Core.core_ai]'s walk with [EG], for a stream past INIT_STATE (gzio's pattern) *)
  Theorem core_E : forall flush, ST s0 -> 0 <= flush <= 5 -> ds_status s0 <> INIT_STATE ->
    EG (fst (deflate_core s0 flush)) <= EG s0 + echarge flush.
  Proof.
    intros flush HS0 Hfl Hni. pose proof HS0 as [H K]. pose proof H as [[D X] V].
    pose proof (echarge_range flush) as Hech.
    unfold deflate_core. rewrite (df_status _ D).
    replace (Z_BLOCK <? flush) with false by (symmetry; apply Z.ltb_ge; unfold Z_BLOCK; lia).
    replace (flush <? 0) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
    destruct ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)) eqn:Esf.
    { cbn [fst]. rewrite EG_err. lia. }
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s0)) 0) as [Hao|Hao].
    { cbn [fst]. rewrite EG_err. lia. }
    cbv zeta.
    pose proof (ST_set_last_flush c0 s0 s0 flush HS0 ltac:(lia)) as HS1.
    assert (E1 : ds_strm (set_last_flush s0 flush) = c0 /\ ds_status (set_last_flush s0 flush) = ds_status s0
                 /\ ds_pending (set_last_flush s0 flush) = ds_pending s0 /\ EG (set_last_flush s0 flush) = EG s0)
      by (split; [exact Hs0 | split; [reflexivity | split; reflexivity]]).
    set (s1 := set_last_flush s0 flush) in *. clearbody s1. destruct E1 as (Es1 & Ss1 & Ps1 & G1).
    match goal with |- EG (fst (let '(s, r) := ?head in _)) <= _ => destruct head as [s2 r2] eqn:Ehead end.
    assert (H2 : ST s2 /\ (r2 = None -> ds_pending s2 = 0) /\ ds_status s2 = ds_status s0
                 /\ cs_avail_in (ds_strm s2) = cs_avail_in c0 /\ EG s2 = EG s0).
    { destruct (negb (ds_pending s1 =? 0)) eqn:Ep.
      - destruct (ST_flush_pending c0 s0 HC0 s1 HS1) as (HSf & _ & Hor & _ & Stf & _ & _ & Aif).
        pose proof (EG_fp_DC c0 s1 HC0w (proj1 HS1)) as GF.
        destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending s1))) 0) as [Ea|Ea]; inversion Ehead; try subst s2; try subst r2.
        + split; [apply ST_set_last_flush; [exact HSf | lia]|]. split; [intros HH; discriminate HH|].
          split; [change (ds_status (flush_pending s1) = ds_status s0); rewrite Stf; exact Ss1|].
          split; [change (cs_avail_in (ds_strm (flush_pending s1)) = cs_avail_in c0); rewrite Aif, Es1; reflexivity|].
          rewrite EG_slf. lia.
        + split; [exact HSf|]. split; [intros _; destruct Hor as [Hor|Hor]; [exact Hor | exfalso; exact (Ea Hor)]|].
          split; [rewrite Stf; exact Ss1|]. split; [rewrite Aif, Es1; reflexivity|]. lia.
      - destruct ((cs_avail_in (ds_strm s1) =? 0) && (RANK flush <=? RANK (ds_last_flush s0)) && negb (flush =? Z_FINISH)) eqn:Er.
        + unfold err_return in Ehead. inversion Ehead; try subst s2; try subst r2.
          split; [exact (ST_err_return c0 s0 s1 Z_BUF_ERROR HS1)|].
          split; [intros HH; discriminate HH|]. split; [exact Ss1|]. split; [cbn; rewrite Es1; reflexivity|].
          change (EG s1 = EG s0). exact G1.
        + inversion Ehead; try subst s2; try subst r2. split; [exact HS1|].
          split; [intros _; destruct (Z.eqb_spec (ds_pending s1) 0); [assumption | discriminate Ep]|].
          split; [exact Ss1|]. split; [rewrite Es1; reflexivity | exact G1]. }
    clear Ehead. destruct H2 as (HS2 & Hp2 & Ss2 & Ai2 & G2).
    destruct r2 as [rc|].
    { cbn [fst]. lia. }
    specialize (Hp2 eq_refl).
    destruct ((ds_status s2 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s2) =? 0)) eqn:Efa.
    { cbn [fst]. rewrite EG_err. lia. }
    assert (HI2 : (ds_status s2 =? INIT_STATE) = false) by (apply Z.eqb_neq; rewrite Ss2; exact Hni).
    rewrite HI2. cbn [andb]. rewrite HI2. cbn [andb].
    rewrite deflate_gzip_header_eq.
    match goal with |- EG (fst (let '(s, r) := ?head in _)) <= _ => destruct head as [s6 r6] eqn:Ehead end.
    assert (H6 : ST s6 /\ (r6 = None -> ds_pending s6 = 0 /\ cs_avail_in (ds_strm s6) = cs_avail_in (ds_strm s2)
                                        /\ (ds_status s6 = FINISH_STATE -> ds_status s2 = FINISH_STATE))
                 /\ EG s6 = EG s2).
    { destruct (Z.eqb_spec (ds_status s2) GZIP_STATE) as [E|E].
      - destruct (hdr_gzip c0 s0 HC0 Hs0 D0 s2 HS2 Hp2 E) as (HOK & HSz & Stz & Horz & Aiz & _).
        destruct HOK as (_ & Hroom & _).
        pose proof HS2 as [[[D2 _] _] _]. pose proof (dwf_sizes s2 D2) as (_ & _ & Sl2 & _).
        pose proof (df_bi _ D2) as [Bv2 Bb2]. pose proof (DC_DOK c0 s2 HC0w (proj1 HS2)) as OK2.
        destruct (gzhdr_bits s2) as (Bvz & Bbz & Pdz & Aoz).
        assert (GZ : EG (flush_pending (gzhdr_st s2)) = EG s2).
        { rewrite EG_fp; [exact (EG_gzhdr s2 E) | rewrite Bvz; exact Bv2 | rewrite Bbz; exact Bb2 | rewrite Pdz; lia |
                          rewrite Aoz; exact (proj1 (ok_aout _ OK2))]. }
        cbv zeta in Ehead. set (F := flush_pending (gzhdr_st s2)) in *. clearbody F.
        destruct (negb (ds_pending F =? 0)) eqn:Ep; inversion Ehead; try subst s6; try subst r6.
        + split; [apply ST_set_last_flush; [exact HSz | lia]|].
          split; [intros HH; discriminate HH|]. rewrite EG_slf. exact GZ.
        + split; [exact HSz|]. split; [| exact GZ]. intros _. rewrite Aiz, Stz.
          split; [destruct (Z.eqb_spec (ds_pending F) 0); [assumption | discriminate Ep]|].
          split; [reflexivity | unfold BUSY_STATE, FINISH_STATE; intros; lia].
      - inversion Ehead; try subst s6; try subst r6. split; [exact HS2|].
        split; [intros _; split; [exact Hp2 | split; [reflexivity | intros E'; exact E']] | reflexivity]. }
    clear Ehead. destruct H6 as (HS6 & Hn6 & G6).
    destruct r6 as [rc|].
    { cbn [fst]. lia. }
    destruct (Hn6 eq_refl) as (Hp6 & Ai6 & Fin6).
    assert (Hfin6 : ds_status s6 = FINISH_STATE -> cs_avail_in (ds_strm s6) = 0).
    { intros E. rewrite Ai6. pose proof (Fin6 E) as E2. rewrite E2 in Efa. cbn in Efa.
      destruct (Z.eqb_spec (cs_avail_in (ds_strm s2)) 0); [assumption | discriminate Efa]. }
    destruct (blocks_stage _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s0 HC0 Hs0 D0 s6 flush HS6 Hp6 ltac:(lia) Hfin6) as (_ & HSr & Hr).
    pose proof (blocks_E s6 flush HS6 Hp6 Hfl Hfin6) as BE.
    destruct (deflate_blocks s6 flush) as [s7 r7]. cbn [fst snd] in HSr, Hr, BE.
    destruct r7 as [rc|].
    { cbn [fst]. lia. }
    destruct (Hr eq_refl) as [Hp7 _].
    destruct (negb (flush =? Z_FINISH)) eqn:Ef.
    { cbn [fst]. lia. }
    destruct (Z.leb_spec (ds_wrap s7) 0) as [W|W].
    { cbn [fst]. lia. }
    pose proof HSr as [[[D7 _] _] _]. pose proof (DC_DOK c0 s7 HC0w (proj1 HSr)) as OK7.
    pose proof (df_bi _ D7) as [Bv7 Bb7].
    pose proof (EG_trailer s7 ltac:(pose proof (ok_wrap _ OK7); lia) Bv7 Bb7 ltac:(lia) (proj1 (ok_aout _ OK7))) as ET.
    cbn [fst]. lia.
  Qed.
End Core.
