(** * GzEq.DJFlush — deflate's taint relation through every flush (E0's DEFL_JUNK, part J2; learnings-courier,
              )

    Z/DeflateTaintCore proves [deflate_m_rel] for flush NO_FLUSH and FINISH.  The other flushes differ only in
    deflate_blocks' block_done branch ([DeflateSafe.bdone_st]): PARTIAL emits [tr_align]; SYNC and FULL emit an
    empty stored block, and FULL then forgets the hash ([clear_hash]) and, with no lookahead, restarts the window
    position; BLOCK emits nothing.  This file proves that branch related for every flush ([bdone_rel]) and re-runs
    DeflateTaintCore's composition over 0 <= flush <= 5 ([core_rel5], [deflate_m_rel5]). *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeE1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeI3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeI4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeLF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeL2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeL3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeL4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeL5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeI6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintTrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintTally.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintSlow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintStored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Local Notation Hst := stored_bf_spec.
Local Notation Hhf := (huff_bf_spec FB_CALL_ok).
Local Notation Hrl := (rle_bf_spec FB_CALL_ok).
Local Notation Hfa := (fast_bf_spec FB_CALL_ok).
Local Notation Hsl := (slow_bf_spec FB_CALL_ok).

(* ------------------------------------------------------------------------- *)
(* PARTIAL_FLUSH: tr_align                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma tr_align_pending_range s : ds_pending s <= ds_pending (tr_align s) <= ds_pending s + 6.
Proof.
  rewrite tr_align_unfold.
  pose proof (send_bits_pending_mono s 2 3) as A.
  pose proof (send_bits_pending_mono (send_bits s 2 3) 0 7) as B0.
  pose proof (bi_flush_pending_le (send_bits (send_bits s 2 3) 0 7)) as C0. lia.
Qed.

Lemma k_tr_align {A} (g : deflate_state -> A) wi : keeps g true wi -> forall s, g (tr_align s) = g s.
Proof.
  intros K s. rewrite tr_align_unfold, (k_bi_flush g true wi K eq_refl), !(k_send_bits g true wi K eq_refl). reflexivity.
Qed.

Lemma WRUN_tr_align s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 -> WRUN s1 (tr_align s1) (tr_align s2).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH) I1 Hp. pose proof (iv_po s1 I1 Hp) as Hpo.
  pose proof (send_bits_rel W C B bnd ms pm s1 s2 2 3 R) as R1.
  pose proof (send_bits_rel _ _ _ _ _ _ _ _ 0 7 R1) as R2.
  pose proof (bi_flush_rel _ _ _ _ _ _ _ _ R2) as R3.
  pose proof (send_bits_pending_mono s1 2 3) as M1.
  pose proof (send_bits_pending_mono (send_bits s1 2 3) 0 7) as M2.
  pose proof (bi_flush_pending_le (send_bits (send_bits s1 2 3) 0 7)) as M3.
  apply rel_Bx_merge in R3; [|lia]. apply rel_Bx_merge in R3; [|lia]. rewrite Hp in R3.
  rewrite <- !tr_align_unfold in R3.
  pose proof (k_tr_align lzv true keeps_lzv s1) as L.
  pose proof (k_tr_align ds_sym_next false keeps_sym_next s1) as Esn.
  pose proof (k_tr_align ds_strm true keeps_strm s1) as Est.
  pose proof (tr_align_pending_range s1) as PR.
  pose proof (lzv_fields _ _ L) as F. destruct F as (_ & _ & Epo & _).
  exists W, C, B, bnd, ms, pm. split; [exact R3|].
  split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
  split; [exact (lzm_of_lzv _ _ L)|]. split; [exact Esn|]. split; [rewrite Epo; exact Hpo|]. split; [lia|].
  rewrite Est. split; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* FULL_FLUSH: clear_hash, and the window position restarted                 *)
(* ------------------------------------------------------------------------- *)

Lemma clear_hash_eq s :
  clear_hash s = set_head s (arr_fill (arr_set (ds_head s) (ds_hash_size s - 1) NIL) 0 (ds_hash_size s - 1) 0).
Proof. destruct s; reflexivity. Qed.

(** After [clear_hash] every head is 0, so no chain reads prev: the relation forgets prev ([C] = False). *)
Lemma rel_clear_hash W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 ->
  REL W (fun _ => False) B 0 ms pm (clear_hash s1) (clear_hash s2).
Proof.
  intros R I1. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC.
  assert (Ehs : ds_hash_size s2 = ds_hash_size s1)
    by (symmetry; apply (clean_eq_fieldT ds_hash_size s1 s2 EC); intros; reflexivity).
  rewrite !clear_hash_eq, Ehs.
  pose proof (r_head _ _ _ _ _ _ _ _ R) as [LH _].
  pose proof (r_prev _ _ _ _ _ _ _ _ R) as [LP _].
  pose proof (iv_hsize s1 I1) as HS. pose proof (iv_hl s1 I1) as HL.
  apply rel_set_head with (C := C) (bnd := bnd); [exact R| | |].
  - split; [rewrite !arr_len_fill, !arr_len_set; exact LH|].
    intros i Hi _. rewrite arr_len_fill, arr_len_set in Hi.
    rewrite (cleared_get (ds_head s1) (ds_hash_size s1) i) by lia.
    rewrite (cleared_get (ds_head s2) (ds_hash_size s1) i) by lia. reflexivity.
  - split; [exact LP | intros i _ []].
  - unfold chain. split.
    + intros h Hh. cbn [ds_head set_head].
      rewrite (cleared_get (ds_head s1) (ds_hash_size s1) h) by lia. unfold cv. split; [lia|left; reflexivity].
    + intros p [].
Qed.

Lemma INV_clear_hash s : INV s -> INV (clear_hash s).
Proof.
  intros I. pose proof (iv_hl s I) as HL. rewrite clear_hash_eq.
  destruct I; constructor; cbn [ds_head set_head] in *; try assumption.
  rewrite arr_len_fill, arr_len_set. exact HL.
Qed.

(** FULL_FLUSH's tail after the stored block ([bdone_st]'s own text). *)
Definition full_tail (u : deflate_state) : deflate_state :=
  let s := clear_hash u in
  if Z.eqb (ds_lookahead s) 0 then set_insert (set_block_start (set_strstart s 0) 0) 0 else s.

Lemma lookahead_clear_hash u : ds_lookahead (clear_hash u) = ds_lookahead u.
Proof. destruct u; reflexivity. Qed.

Lemma full_tail_eq u : full_tail u =
  if Z.eqb (ds_lookahead u) 0 then set_insert (set_block_start (set_strstart (clear_hash u) 0) 0) 0 else clear_hash u.
Proof. unfold full_tail. cbv zeta. rewrite lookahead_clear_hash. reflexivity. Qed.

(** [bdone_st] with the stored block abstracted.  At a concrete flush, the kernel's check of [bdone_st s 3 =
    full_tail (tr_stored_block s None 0 0)] by conversion reduces the inner test on [ds_lookahead] through
    [tr_stored_block]'s nested lets and does not finish; at a variable flush and a variable block it is cheap. *)
Definition bdone_from (s u : deflate_state) (flush : Z) : deflate_state :=
  if Z.eqb flush Z_PARTIAL_FLUSH then tr_align s
  else if negb (Z.eqb flush Z_BLOCK) then (if Z.eqb flush Z_FULL_FLUSH then full_tail u else u)
  else s.

(** (A bare [reflexivity] here does not finish either; split on the three tests first.) *)
Lemma bdone_st_from s flush : bdone_st s flush = bdone_from s (tr_stored_block s None 0 0) flush.
Proof.
  unfold bdone_st, bdone_from.
  destruct (Z.eqb flush Z_PARTIAL_FLUSH); [reflexivity|].
  destruct (negb (Z.eqb flush Z_BLOCK)); [|reflexivity].
  destruct (Z.eqb flush Z_FULL_FLUSH); [|reflexivity].
  unfold full_tail; reflexivity.
Qed.

Lemma bdone_from_full s u : bdone_from s u Z_FULL_FLUSH = full_tail u.
Proof. reflexivity. Qed.

Lemma bdone_st_full s : bdone_st s Z_FULL_FLUSH = full_tail (tr_stored_block s None 0 0).
Proof. rewrite bdone_st_from. apply bdone_from_full. Qed.

Lemma bdone_st_block s : bdone_st s Z_BLOCK = s.
Proof. reflexivity. Qed.

Lemma bdone_st_partial s : bdone_st s Z_PARTIAL_FLUSH = tr_align s.
Proof. reflexivity. Qed.

Lemma bdone_st_stored s flush : flush <> Z_PARTIAL_FLUSH -> flush <> Z_BLOCK -> flush <> Z_FULL_FLUSH ->
  bdone_st s flush = tr_stored_block s None 0 0.
Proof.
  intros N1 N2 N3. unfold bdone_st.
  destruct (Z.eqb_spec flush Z_PARTIAL_FLUSH); [contradiction|].
  destruct (Z.eqb_spec flush Z_BLOCK); [contradiction|]. cbn [negb].
  destruct (Z.eqb_spec flush Z_FULL_FLUSH); [contradiction|]. reflexivity.
Qed.

(** [deflate_blocks] with its block_done branch as [bdone_st]. *)
Lemma deflate_blocks_bdone s flush : deflate_blocks s flush =
  (if negb (Z.eqb (cs_avail_in (ds_strm s)) 0) || negb (Z.eqb (ds_lookahead s) 0)
      || (negb (Z.eqb flush Z_NO_FLUSH) && negb (Z.eqb (ds_status s) FINISH_STATE))
   then
     let '(s, bstate) := run_compress_func s flush in
     let s := if block_state_eqb bstate finish_started || block_state_eqb bstate finish_done
              then set_status s FINISH_STATE else s in
     if block_state_eqb bstate need_more || block_state_eqb bstate finish_started then
       let s := if Z.eqb (cs_avail_out (ds_strm s)) 0 then set_last_flush s (-1) else s in
       (s, Some Z_OK)
     else if block_state_eqb bstate block_done then
       let s := flush_pending (bdone_st s flush) in
       if Z.eqb (cs_avail_out (ds_strm s)) 0 then (set_last_flush s (-1), Some Z_OK) else (s, None)
     else (s, None)
   else (s, None)).
Proof. reflexivity. Qed.

Lemma full_tail_fields u :
  ds_pending (full_tail u) = ds_pending u /\ ds_pending_out (full_tail u) = ds_pending_out u
  /\ ds_sym_next (full_tail u) = ds_sym_next u /\ ds_lit_bufsize (full_tail u) = ds_lit_bufsize u
  /\ ds_level (full_tail u) = ds_level u /\ ds_high_water (full_tail u) = ds_high_water u
  /\ ds_lookahead (full_tail u) = ds_lookahead u
  /\ (ds_lookahead u = 0 -> ds_strstart (full_tail u) = 0)
  /\ (ds_lookahead u <> 0 -> ds_strstart (full_tail u) = ds_strstart u).
Proof.
  rewrite full_tail_eq. destruct (Z.eqb_spec (ds_lookahead u) 0) as [Z0|Z0]; destruct u; cbn in *;
    repeat split; try reflexivity; intros; try lia.
Qed.

Section Core5.
  Variable c0 : cstrm.
  Variable s01 : deflate_state.
  Variable s02 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs01 : ds_strm s01 = c0.
  Hypothesis Hs02 : ds_strm s02 = c0.
  Hypothesis D01 : dwf s01.
  Hypothesis D02 : dwf s02.

  Local Notation ST1 := (ST c0 s01).
  Local Notation ST2 := (ST c0 s02).

  Lemma bdone_partial_rel s1 s2 :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> ds_match_available s1 = 0 ->
    let t1 := flush_pending (tr_align s1) in let t2 := flush_pending (tr_align s2) in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros [H1 K1] [H2 K2] D I1 I2 Hp Hma. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hma2 : ds_match_available s2 = 0)
      by (rewrite <- (clean_eq_fieldT ds_match_available _ _ EC ltac:(reflexivity)); exact Hma).
    pose proof (bdone_facts c0 s1 Z_PARTIAL_FLUSH H1 Hp Hma) as X1.
    pose proof (bdone_facts c0 s2 Z_PARTIAL_FLUSH H2 Hp2 Hma2) as X2.
    cbv zeta in X1, X2. rewrite !bdone_st_partial in X1, X2.
    destruct X1 as (G1 & _ & _ & P1 & _). destruct X2 as (G2 & _).
    pose proof (WRUN_tr_align s1 s2 D I1 Hp) as WR.
    pose proof (k_tr_align lzv true keeps_lzv s1) as L1.
    pose proof (k_tr_align lzv true keeps_lzv s2) as L2.
    assert (J1 : INV (tr_align s1))
      by (apply (INV_of_DC c0); [exact G1|apply (CFG_lzv s1); [exact L1|exact (CFG_of_INV _ I1)]]).
    assert (J2 : INV (tr_align s2))
      by (apply (INV_of_DC c0); [exact G2|apply (CFG_lzv s2); [exact L2|exact (CFG_of_INV _ I2)]]).
    pose proof (dx_biv _ (proj2 (proj1 G1))) as BV.
    pose proof (WRUN_flush s1 _ _ WR J1 J2 BV ltac:(lia)) as (DR & Q1 & Q2 & _).
    cbv zeta. split; [exact DR|]. split; [exact Q1|exact Q2].
  Qed.

  Lemma bdone_block_rel s1 s2 :
    ST1 s1 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 ->
    let t1 := flush_pending s1 in let t2 := flush_pending s2 in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros [H1 K1] D I1 I2 Hp. pose proof (WRUN_start s1 s2 D I1 Hp) as WR.
    pose proof (dx_biv _ (proj2 (proj1 H1))) as BV.
    pose proof (WRUN_flush s1 _ _ WR I1 I2 BV ltac:(lia)) as (DR & Q1 & Q2 & _).
    cbv zeta. split; [exact DR|]. split; [exact Q1|exact Q2].
  Qed.

  Lemma bdone_full_rel s1 s2 :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> ds_match_available s1 = 0 ->
    let t1 := flush_pending (full_tail (tr_stored_block s1 None 0 0)) in
    let t2 := flush_pending (full_tail (tr_stored_block s2 None 0 0)) in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros [H1 K1] [H2 K2] D I1 I2 Hp Hma. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hma2 : ds_match_available s2 = 0)
      by (rewrite <- (clean_eq_fieldT ds_match_available _ _ EC ltac:(reflexivity)); exact Hma).
    pose proof (bdone_facts c0 s1 Z_FULL_FLUSH H1 Hp Hma) as X1.
    pose proof (bdone_facts c0 s2 Z_FULL_FLUSH H2 Hp2 Hma2) as X2.
    pose proof (bdone_facts c0 s1 0 H1 Hp Hma) as X0.
    cbv zeta in X0, X1, X2. rewrite !bdone_st_full in X1, X2. rewrite bdone_st_0 in X0.
    destruct X1 as (G1 & _ & _ & P1 & _). destruct X2 as (G2 & _). destruct X0 as (G0 & _).
    pose proof (WRUN_tsb0 s1 s2 D I1 Hp) as WR.
    pose proof (k_tr_stored_block lzv true true keeps_lzv eq_refl s1 None 0 0) as L1.
    pose proof (k_tr_stored_block lzv true true keeps_lzv eq_refl s2 None 0 0) as L2.
    assert (CF1 : CFG (tr_stored_block s1 None 0 0)) by (apply (CFG_lzv s1); [exact L1|exact (CFG_of_INV _ I1)]).
    assert (CF2 : CFG (tr_stored_block s2 None 0 0)) by (apply (CFG_lzv s2); [exact L2|exact (CFG_of_INV _ I2)]).
    assert (Iu1 : INV (tr_stored_block s1 None 0 0)) by (apply (INV_of_DC c0); [exact G0|exact CF1]).
    set (u1 := tr_stored_block s1 None 0 0) in *. set (u2 := tr_stored_block s2 None 0 0) in *.
    destruct WR as (W & C & B & bnd & ms & pm & R & HW & Hb & HS & HH & Lm & Esn & Hpo & Hpp & Eai & Eao).
    pose proof (lzm_fields _ _ Lm) as (E1 & E2 & E3 & E4 & _ & _ & _ & _ & _ & E10).
    pose proof (r_clean _ _ _ _ _ _ _ _ R) as ECu.
    assert (Elk : ds_lookahead u2 = ds_lookahead u1)
      by (symmetry; apply (clean_eq_fieldT ds_lookahead u1 u2 ECu); intros; reflexivity).
    assert (CFr : forall u, CFG u -> CFG (full_tail u)).
    { intros u (C1 & C2 & C3). rewrite full_tail_eq.
      destruct (ds_lookahead u =? 0); destruct u; cbn in *; (split; [assumption|split; [assumption|assumption]]). }
    assert (J1 : INV (full_tail u1)) by (apply (INV_of_DC c0); [exact G1|apply CFr; exact CF1]).
    assert (J2 : INV (full_tail u2)) by (apply (INV_of_DC c0); [exact G2|apply CFr; exact CF2]).
    pose proof (rel_clear_hash _ _ _ _ _ _ u1 u2 R Iu1) as Rc.
    assert (RR : REL W (fun _ => False) (Bx B 0 (ds_pending u1)) 0 ms pm (full_tail u1) (full_tail u2)).
    { rewrite !full_tail_eq, Elk. destruct (ds_lookahead u1 =? 0).
      - apply rel_set_insert, rel_set_block_start, rel_set_strstart. exact Rc.
      - exact Rc. }
    destruct (full_tail_fields u1) as (Fp & Fpo & Fsn & Flb & Flv & Fhw & Flk & Fs0 & Fs1).
    pose proof (bi_flush_pending_le (full_tail u1)) as BFL.
    pose proof (iv_ss s1 I1) as SS1.
    assert (HW' : forall i, i < WHI (full_tail u1) -> W i).
    { intros i Hi. apply HW. unfold WHI in *. rewrite Fhw, Flk in Hi.
      destruct (Z.eq_dec (ds_lookahead u1) 0) as [Z0|Z0]; [rewrite (Fs0 Z0) in Hi|rewrite (Fs1 Z0) in Hi]; lia. }
    assert (Hb' : ds_level (full_tail u1) <> 0 -> 0 <= ds_strstart (full_tail u1)) by (intros _; exact (iv_ss _ J1)).
    assert (HS' : SYMB (Bx B 0 (ds_pending u1)) (full_tail u1)).
    { intros i Hi. left. apply HS. rewrite Flb, Fsn, E10, Esn in Hi. exact Hi. }
    assert (HH' : HWI (full_tail u1)).
    { unfold HWI, HWI4 in *. rewrite Flv, Flk, Fhw.
      destruct (Z.eq_dec (ds_lookahead u1) 0) as [Z0|Z0]; [right; left; exact Z0|].
      rewrite (Fs1 Z0), E1, E2, E3, E4. exact HH. }
    assert (PO0 : 0 <= ds_pending_out (full_tail u1)) by (rewrite Fpo, Hpo; lia).
    assert (PB : forall i, ds_pending_out (full_tail u1) <= i < ds_pending_out (full_tail u1) + ds_pending (full_tail u1) ->
                 Bx B 0 (ds_pending u1) i).
    { intros i Hi. right. rewrite Fpo, Hpo, Fp in Hi. lia. }
    assert (PZ : ds_pending_out (full_tail u1) = 0 \/ ds_pending (bi_flush (full_tail u1)) = ds_pending (full_tail u1))
      by (left; rewrite Fpo; exact Hpo).
    assert (HL : ds_pending_out (full_tail u1) + ds_pending (bi_flush (full_tail u1)) <= 65536)
      by (rewrite Fpo, Hpo; lia).
    destruct (flush_pending_DREL _ _ _ _ _ _ _ _ RR J1 J2 HW' Hb' HS' HH' PO0 PB PZ HL) as (DR & Q1 & Q2 & _).
    cbv zeta. split; [exact DR|]. split; [exact Q1|exact Q2].
  Qed.

  (** The block_done branch, for every flush. *)
  Lemma bdone_rel s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> ds_match_available s1 = 0 ->
    let t1 := flush_pending (bdone_st s1 flush) in let t2 := flush_pending (bdone_st s2 flush) in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros HS1 HS2 D I1 I2 Hp Hma.
    destruct (Z.eq_dec flush Z_PARTIAL_FLUSH) as [->|N1].
    { rewrite !bdone_st_partial. exact (bdone_partial_rel s1 s2 HS1 HS2 D I1 I2 Hp Hma). }
    destruct (Z.eq_dec flush Z_BLOCK) as [->|N2].
    { rewrite !bdone_st_block. exact (bdone_block_rel s1 s2 HS1 D I1 I2 Hp). }
    destruct (Z.eq_dec flush Z_FULL_FLUSH) as [->|N3].
    { rewrite !bdone_st_full. exact (bdone_full_rel s1 s2 HS1 HS2 D I1 I2 Hp Hma). }
    rewrite !(bdone_st_stored _ flush N1 N2 N3). exact (bdone0_rel c0 s01 s02 s1 s2 HS1 HS2 D I1 I2 Hp Hma).
  Qed.

  Lemma blocks_rel5 s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> 0 <= flush <= 5 ->
    (ds_status s1 = FINISH_STATE -> cs_avail_in (ds_strm s1) = 0) ->
    snd (deflate_blocks s1 flush) = snd (deflate_blocks s2 flush)
    /\ DQ (fst (deflate_blocks s1 flush)) (fst (deflate_blocks s2 flush))
    /\ INV (fst (deflate_blocks s1 flush)) /\ INV (fst (deflate_blocks s2 flush)).
  Proof.
    intros HS1 HS2 D I1 I2 Hp Hfl Hfin. pose proof HS1 as [H1 K1]. pose proof HS2 as [H2 K2].
    pose proof H1 as [[DW1 X1] V1].
    pose proof (DREL_clean _ _ D) as EC.
    rewrite !deflate_blocks_bdone. eqc_fields EC.
    match goal with |- context [if ?c then _ else (s1, None)] => destruct c eqn:Hcond end.
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [exact (DREL_DQ _ _ D)|]. split; [exact I1|exact I2]. }
    assert (Hst0 : ds_status s1 <> FINISH_STATE).
    { intros Ef. rewrite (Hfin Ef), (dx_fin _ X1 Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond.
      discriminate Hcond. }
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hst2 : ds_status s2 <> FINISH_STATE)
      by (rewrite <- (clean_eq_fieldT ds_status _ _ EC ltac:(reflexivity)); exact Hst0).
    pose proof (rcf_rel c0 s01 s02 HC0 s1 s2 flush HS1 HS2 D I1 I2 Hp Hst0 ltac:(lia)) as (Eb & Dr & J1 & J2).
    destruct (bf_call _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s01 HC0 s1 flush HS1 Hp Hst0 ltac:(lia)) as [_ P1].
    destruct (bf_call _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s02 HC0 s2 flush HS2 Hp2 Hst2 ltac:(lia)) as [_ P2].
    destruct (run_compress_func s1 flush) as [t1 b1]. destruct (run_compress_func s2 flush) as [t2 b2].
    cbn [fst snd] in Eb, Dr, J1, J2, P1, P2. subst b2.
    unfold BFPOST in P1, P2. cbn [fst snd] in P1, P2.
    destruct P1 as (Ht1 & Kt1 & _ & Pbd1 & Pfin1 & Pfd1). destruct P2 as (Ht2 & Kt2 & _ & Pbd2 & Pfin2 & Pfd2).
    cbv zeta.
    set (u1 := if block_state_eqb b1 finish_started || block_state_eqb b1 finish_done then set_status t1 FINISH_STATE else t1).
    set (u2 := if block_state_eqb b1 finish_started || block_state_eqb b1 finish_done then set_status t2 FINISH_STATE else t2).
    assert (HU : DREL u1 u2 /\ INV u1 /\ INV u2
                 /\ (block_state_eqb b1 finish_started || block_state_eqb b1 finish_done = false -> u1 = t1 /\ u2 = t2)).
    { subst u1 u2. destruct (block_state_eqb b1 finish_started || block_state_eqb b1 finish_done).
      - split; [apply DREL_set_status; exact Dr|]. split; [apply INV_set_status; exact J1|].
        split; [apply INV_set_status; exact J2|]. intros X; discriminate X.
      - split; [exact Dr|]. split; [exact J1|]. split; [exact J2|]. intros _; split; reflexivity. }
    clearbody u1 u2. destruct HU as (Du & Ku1 & Ku2 & Eu). pose proof (DREL_clean _ _ Du) as ECu.
    rewrite <- (clean_eq_fieldT ds_strm _ _ ECu ltac:(reflexivity)).
    destruct (block_state_eqb b1 need_more || block_state_eqb b1 finish_started) eqn:Enm.
    { cbn [fst snd]. split; [reflexivity|]. destruct (cs_avail_out (ds_strm u1) =? 0).
      - split; [apply DREL_DQ, DREL_set_last_flush; exact Du|]. split; apply INV_set_last_flush; assumption.
      - split; [apply DREL_DQ; exact Du|]. split; assumption. }
    destruct (block_state_eqb b1 block_done) eqn:Ebd.
    - assert (Eb1 : b1 = block_done) by (destruct b1; cbn in Ebd; try discriminate Ebd; reflexivity). subst b1.
      destruct (Pbd1 eq_refl) as (Hpt1 & _ & Hma1). cbn in Eu. destruct (Eu eq_refl) as [-> ->].
      assert (St1 : ST1 t1) by (split; [exact Ht1|rewrite Kt1; exact K1]).
      assert (St2 : ST2 t2) by (split; [exact Ht2|rewrite Kt2; exact K2]).
      pose proof (bdone_rel t1 t2 flush St1 St2 Du Ku1 Ku2 Hpt1 Hma1) as (Df & Kf1 & Kf2). cbv zeta in Df, Kf1, Kf2.
      set (f1 := flush_pending (bdone_st t1 flush)) in *. set (f2 := flush_pending (bdone_st t2 flush)) in *.
      clearbody f1 f2.
      rewrite <- (clean_eq_fieldT ds_strm _ _ (DREL_clean _ _ Df) ltac:(reflexivity)).
      destruct (cs_avail_out (ds_strm f1) =? 0); cbn [fst snd].
      + split; [reflexivity|]. split; [apply DREL_DQ, DREL_set_last_flush; exact Df|].
        split; apply INV_set_last_flush; assumption.
      + split; [reflexivity|]. split; [apply DREL_DQ; exact Df|]. split; assumption.
    - cbn [fst snd]. split; [reflexivity|]. split; [apply DREL_DQ; exact Du|]. split; assumption.
  Qed.

  Lemma fin_rel5 s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> 0 <= flush <= 5 ->
    (ds_status s1 = FINISH_STATE -> cs_avail_in (ds_strm s1) = 0) ->
    RQ (core_fin s1 flush) (core_fin s2 flush).
  Proof.
    intros HS1 HS2 D I1 I2 Hp Hfl Hfin. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hfin2 : ds_status s2 = FINISH_STATE -> cs_avail_in (ds_strm s2) = 0).
    { rewrite <- (clean_eq_fieldT ds_status _ _ EC ltac:(reflexivity)), <- (clean_eq_fieldT ds_strm _ _ EC ltac:(reflexivity)).
      exact Hfin. }
    pose proof (blocks_rel5 s1 s2 flush HS1 HS2 D I1 I2 Hp Hfl Hfin) as (Eb & Db & Jb1 & Jb2).
    destruct (blocks_stage _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s01 HC0 Hs01 D01 s1 flush HS1 Hp ltac:(lia) Hfin) as (_ & HSr1 & Hr1).
    destruct (blocks_stage _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s02 HC0 Hs02 D02 s2 flush HS2 Hp2 ltac:(lia) Hfin2) as (_ & HSr2 & Hr2).
    unfold core_fin.
    destruct (deflate_blocks s1 flush) as [b1 r1]. destruct (deflate_blocks s2 flush) as [b2 r2].
    cbn [fst snd] in Eb, Db, Jb1, Jb2, HSr1, Hr1, HSr2, Hr2. subst r2.
    destruct r1 as [rc|]; [apply RQ_I; assumption|].
    destruct (Hr1 eq_refl) as [Hpb1 _].
    pose proof (DQ_clean _ _ Db) as ECb. eqc_fields ECb.
    destruct (negb (flush =? Z_FINISH)); [apply RQ_I; assumption|].
    destruct (ds_wrap b1 <=? 0); [apply RQ_I; assumption|].
    pose proof HSr1 as [[[_ Xb1] _] _].
    apply (trailer_rel c0 s01); [exact HSr1|apply DQ_DREL; [exact Db|exact Hpb1|exact (dx_pout0 _ Xb1 Hpb1)]|exact Jb1|exact Jb2|exact Hpb1].
  Qed.

  Lemma core_tail_rel5 s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> 0 <= flush <= 5 ->
    RQ (core_tail s1 flush) (core_tail s2 flush).
  Proof.
    intros HS1 HS2 D I1 I2 Hp Hfl. pose proof HS1 as [H1 K1]. pose proof HS2 as [H2 K2]. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    unfold core_tail. eqc_fields EC.
    destruct ((ds_status s1 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s1) =? 0)) eqn:Efa;
      [apply RQ_err; [apply DREL_DQ; exact D|exact I1|exact I2]|].
    assert (Hnf : ~ (ds_status s1 = FINISH_STATE /\ cs_avail_in (ds_strm s1) <> 0)).
    { intros [A1 A2]. rewrite A1 in Efa. cbn in Efa.
      destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0); [exact (A2 ltac:(assumption))|discriminate Efa]. }
    cbv zeta.
    set (v1 := if (ds_status s1 =? INIT_STATE) && (ds_wrap s1 =? 0) then set_status s1 BUSY_STATE else s1).
    set (v2 := if (ds_status s1 =? INIT_STATE) && (ds_wrap s1 =? 0) then set_status s2 BUSY_STATE else s2).
    assert (HV : ST1 v1 /\ ST2 v2 /\ DREL v1 v2 /\ INV v1 /\ INV v2 /\ ds_pending v1 = 0
                 /\ cs_avail_in (ds_strm v1) = cs_avail_in (ds_strm s1)
                 /\ (ds_status v1 = FINISH_STATE -> ds_status s1 = FINISH_STATE)).
    { subst v1 v2. destruct ((ds_status s1 =? INIT_STATE) && (ds_wrap s1 =? 0)) eqn:E.
      - apply andb_prop in E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2.
        assert (E1' : ds_status s2 = INIT_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ EC ltac:(reflexivity)); exact E1).
        assert (E2' : ds_wrap s2 = 0) by (rewrite <- (clean_eq_fieldT ds_wrap _ _ EC ltac:(reflexivity)); exact E2).
        destruct (DC_set_status c0 s1 BUSY_STATE H1 ltac:(unfold BUSY_STATE; lia) ltac:(intros; exfalso; lia)
                    ltac:(unfold BUSY_STATE, FINISH_STATE; intros; lia)) as (G1 & KG1 & _).
        destruct (DC_set_status c0 s2 BUSY_STATE H2 ltac:(unfold BUSY_STATE; lia) ltac:(intros; exfalso; lia)
                    ltac:(unfold BUSY_STATE, FINISH_STATE; intros; lia)) as (G2 & KG2 & _).
        split; [split; [exact G1|rewrite KG1; exact K1]|]. split; [split; [exact G2|rewrite KG2; exact K2]|].
        split; [apply DREL_set_status; exact D|]. split; [apply INV_set_status; exact I1|].
        split; [apply INV_set_status; exact I2|].
        dsr. split; [exact Hp|]. split; [reflexivity|]. unfold BUSY_STATE, FINISH_STATE. intros; lia.
      - split; [exact HS1|]. split; [exact HS2|]. split; [exact D|]. split; [exact I1|]. split; [exact I2|].
        split; [exact Hp|]. split; [reflexivity|]. intros X; exact X. }
    clearbody v1 v2. destruct HV as (HSv1 & HSv2 & Dv & Iv1 & Iv2 & Hpv & Aiv & Finv).
    pose proof (DREL_clean _ _ Dv) as ECv. eqc_fields ECv.
    assert (Hpv2 : ds_pending v2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ ECv ltac:(reflexivity)); exact Hpv).
    destruct (Z.eqb_spec (ds_status v1) INIT_STATE) as [Ei|Ei].
    - assert (Ei2 : ds_status v2 = INIT_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ ECv ltac:(reflexivity)); exact Ei).
      rewrite !deflate_zlib_header_eq. cbv zeta.
      pose proof (zhdr_rel c0 s01 v1 v2 HSv1 Dv Iv1 Iv2 Hpv Ei) as (Dz & Kz1 & Kz2). cbv zeta in Dz, Kz1, Kz2.
      destruct (hdr_zlib c0 s01 HC0 Hs01 D01 v1 HSv1 Hpv Ei) as (_ & HSz1 & Stz1 & Horz1 & Aiz1 & _).
      destruct (hdr_zlib c0 s02 HC0 Hs02 D02 v2 HSv2 Hpv2 Ei2) as (_ & HSz2 & _).
      set (z1 := flush_pending (zhdr_st v1)) in *. set (z2 := flush_pending (zhdr_st v2)) in *. clearbody z1 z2.
      pose proof (DREL_clean _ _ Dz) as ECz. eqc_fields ECz.
      destruct (Z.eqb_spec (ds_pending z1) 0) as [Pz|Pz]; cbn [negb]; eqc_fields ECz.
      + rewrite Stz1. change (BUSY_STATE =? GZIP_STATE) with false. cbn [negb].
        apply fin_rel5; [exact HSz1|exact HSz2|exact Dz|exact Kz1|exact Kz2|exact Pz|exact Hfl|].
        rewrite Stz1. unfold BUSY_STATE, FINISH_STATE. intros; lia.
      + apply RQ_I; [apply DREL_DQ, DREL_set_last_flush; exact Dz|apply INV_set_last_flush; exact Kz1
                    |apply INV_set_last_flush; exact Kz2].
    - cbn [negb]. eqc_fields ECv.
      destruct (Z.eqb_spec (ds_status v1) GZIP_STATE) as [Eg|Eg].
      + assert (Eg2 : ds_status v2 = GZIP_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ ECv ltac:(reflexivity)); exact Eg).
        rewrite !deflate_gzip_header_eq. cbv zeta.
        pose proof (gzhdr_rel c0 s01 v1 v2 HSv1 Dv Iv1 Iv2 Hpv Eg) as (Dz & Kz1 & Kz2). cbv zeta in Dz, Kz1, Kz2.
        destruct (hdr_gzip c0 s01 HC0 Hs01 D01 v1 HSv1 Hpv Eg) as (_ & HSz1 & Stz1 & Horz1 & Aiz1 & _).
        destruct (hdr_gzip c0 s02 HC0 Hs02 D02 v2 HSv2 Hpv2 Eg2) as (_ & HSz2 & _).
        set (z1 := flush_pending (gzhdr_st v1)) in *. set (z2 := flush_pending (gzhdr_st v2)) in *. clearbody z1 z2.
        pose proof (DREL_clean _ _ Dz) as ECz. eqc_fields ECz.
        destruct (Z.eqb_spec (ds_pending z1) 0) as [Pz|Pz]; cbn [negb]; eqc_fields ECz.
        * apply fin_rel5; [exact HSz1|exact HSz2|exact Dz|exact Kz1|exact Kz2|exact Pz|exact Hfl|].
          rewrite Stz1. unfold BUSY_STATE, FINISH_STATE. intros; lia.
        * apply RQ_I; [apply DREL_DQ, DREL_set_last_flush; exact Dz|apply INV_set_last_flush; exact Kz1
                      |apply INV_set_last_flush; exact Kz2].
      + cbn [negb]. apply fin_rel5; [exact HSv1|exact HSv2|exact Dv|exact Iv1|exact Iv2|exact Hpv|exact Hfl|].
        intros Ef. rewrite Aiv. destruct (Z.eq_dec (cs_avail_in (ds_strm s1)) 0) as [A|A]; [exact A|].
        exfalso. apply Hnf. split; [exact (Finv Ef)|exact A].
  Qed.

  Lemma core_rel5 flush :
    ST1 s01 -> ST2 s02 -> DQ s01 s02 -> INV s01 -> INV s02 -> 0 <= flush <= 5 ->
    RQ (deflate_core s01 flush) (deflate_core s02 flush).
  Proof using c0 s01 s02 HC0 Hs01 Hs02 D01 D02.
    intros HS1 HS2 D I1 I2 Hfl. pose proof HS1 as [H1 K1]. pose proof HS2 as [H2 K2].
    pose proof (DQ_clean _ _ D) as EC.
    unfold deflate_core. rewrite <- (clean_eq_fieldT deflateStateCheck _ _ EC ltac:(intros; reflexivity)). eqc_goal EC.
    destruct (deflateStateCheck s01 || (Z_BLOCK <? flush) || (flush <? 0)) eqn:Echk; [apply RQ_I; assumption|].
    destruct ((ds_status s01 =? FINISH_STATE) && negb (flush =? Z_FINISH)); [apply RQ_err; assumption|].
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s01)) 0) as [Hao|Hao]; [apply RQ_err; assumption|].
    cbv zeta.
    pose proof (ST_set_last_flush c0 s01 s01 flush HS1 ltac:(lia)) as HSu1.
    pose proof (ST_set_last_flush c0 s02 s02 flush HS2 ltac:(lia)) as HSu2.
    pose proof (DQ_set_last_flush _ _ flush D) as Du.
    pose proof (INV_set_last_flush s01 flush I1) as Iu1. pose proof (INV_set_last_flush s02 flush I2) as Iu2.
    set (u1 := set_last_flush s01 flush) in *. set (u2 := set_last_flush s02 flush) in *. clearbody u1 u2.
    pose proof HSu1 as [Hu1 Ku1]. pose proof Hu1 as [[DWu1 Xu1] Vu1].
    pose proof (DQ_clean _ _ Du) as ECu. eqc_fields ECu.
    destruct (Z.eqb_spec (ds_pending u1) 0) as [Ep|Ep]; cbn [negb].
    - destruct ((cs_avail_in (ds_strm u1) =? 0) && (RANK flush <=? RANK (ds_last_flush s01)) && negb (flush =? Z_FINISH)).
      + unfold err_return. cbn [negb]. apply RQ_err; assumption.
      + apply core_tail_rel5; [exact HSu1|exact HSu2|apply DQ_DREL; [exact Du|exact Ep|exact (dx_pout0 _ Xu1 Ep)]
                              |exact Iu1|exact Iu2|exact Ep|exact Hfl].
    - destruct Du as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
      pose proof (df_pend _ DWu1) as (PO0 & _ & PLE). rewrite (iv_lbs _ Iu1) in PLE.
      pose proof (bi_flush_noop u1 (dx_biv _ Xu1)) as NB.
      pose proof (flush_pending_DREL W C B bnd ms pm u1 u2 R Iu1 Iu2 HW Hb HS HH PO0 HP (or_intror NB) ltac:(rewrite NB; lia))
        as (Df & Jf1 & Jf2 & _).
      destruct (ST_flush_pending c0 s01 HC0 u1 HSu1) as (HSf1 & _ & Hor1 & _).
      destruct (ST_flush_pending c0 s02 HC0 u2 HSu2) as (HSf2 & _).
      set (f1 := flush_pending u1) in *. set (f2 := flush_pending u2) in *. clearbody f1 f2.
      pose proof (DREL_clean _ _ Df) as ECf. eqc_fields ECf.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm f1)) 0) as [Ea|Ea]; cbn [negb].
      + apply RQ_I; [apply DREL_DQ, DREL_set_last_flush; exact Df|apply INV_set_last_flush; exact Jf1
                    |apply INV_set_last_flush; exact Jf2].
      + assert (Hpf : ds_pending f1 = 0) by (destruct Hor1 as [X|X]; [exact X|exfalso; exact (Ea X)]).
        apply core_tail_rel5; [exact HSf1|exact HSf2|exact Df|exact Jf1|exact Jf2|exact Hpf|exact Hfl].
  Qed.
End Core5.

(** [DeflateTaintCall.DEFLATE_M_REL] over every flush 0-5. *)
Definition DEFLATE_M_REL5 : Prop :=
  forall s1 s2 zc flush,
    DCALL s1 s2 -> dcall_wf zc -> 0 <= flush <= Z_BLOCK ->
    snd (deflate_m s1 zc flush) = snd (deflate_m s2 zc flush)
    /\ DCALL (fst (deflate_m s1 zc flush)) (fst (deflate_m s2 zc flush)).

Theorem deflate_m_rel5 : DEFLATE_M_REL5.
Proof.
  intros s1 s2 zc flush (D & I1 & I2 & R1 & R2) Hzc Hfl. unfold Z_BLOCK in Hfl.
  pose proof (DR_deflate s1 zc flush (fst (deflate_m s1 zc flush)) (snd (deflate_m s1 zc flush)) R1 Hzc ltac:(lia)
                (surjective_pairing _)) as R1'.
  pose proof (DR_deflate s2 zc flush (fst (deflate_m s2 zc flush)) (snd (deflate_m s2 zc flush)) R2 Hzc ltac:(lia)
                (surjective_pairing _)) as R2'.
  revert R1' R2'. unfold deflate_m.
  set (c0 := cstrm_of_call zc).
  pose proof (C0OK'_of_call zc Hzc) as HC0. fold c0 in HC0.
  pose proof (dreach_DD _ R1) as DD1. pose proof (dreach_DD _ R2) as DD2.
  assert (G1 : DC c0 (set_strm s1 c0)) by (split; [apply DD_set_strm; exact DD1 | subst c0; apply SV_entry; exact Hzc]).
  assert (G2 : DC c0 (set_strm s2 c0)) by (split; [apply DD_set_strm; exact DD2 | subst c0; apply SV_entry; exact Hzc]).
  assert (HS1 : ST c0 (set_strm s1 c0) (set_strm s1 c0)) by (split; [exact G1|reflexivity]).
  assert (HS2 : ST c0 (set_strm s2 c0) (set_strm s2 c0)) by (split; [exact G2|reflexivity]).
  pose proof (DQ_set_strm s1 s2 c0 D) as Du.
  assert (Ain : 0 <= cs_avail_in c0) by (subst c0; rewrite cstrm_of_call_avail_in; unfold zlength; lia).
  assert (Aout : 0 <= cs_avail_out c0)
    by (subst c0; rewrite cstrm_of_call_avail_out; destruct Hzc as (_ & Hao & _); lia).
  pose proof (INV_set_strm s1 c0 Ain Aout I1) as Iu1. pose proof (INV_set_strm s2 c0 Ain Aout I2) as Iu2.
  pose proof (core_rel5 c0 (set_strm s1 c0) (set_strm s2 c0) HC0 eq_refl eq_refl (proj1 (proj1 G1)) (proj1 (proj1 G2))
                flush HS1 HS2 Du Iu1 Iu2 Hfl) as (E & Dq & J1 & J2).
  destruct (deflate_core (set_strm s1 c0) flush) as [t1 rc1]. destruct (deflate_core (set_strm s2 c0) flush) as [t2 rc2].
  cbn [fst snd] in E, Dq, J1, J2 |- *. subst rc2. intros R1' R2'.
  split; [rewrite (clean_eq_fieldT ds_strm _ _ (DQ_clean _ _ Dq) ltac:(reflexivity)); reflexivity|].
  split; [exact Dq|]. split; [exact J1|]. split; [exact J2|]. split; [exact R1'|exact R2'].
Qed.
