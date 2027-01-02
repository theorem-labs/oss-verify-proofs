(*              (Part D E2a,           ): what srep_def r11's twin (ZdDeqU.DEQs) gives for free: DREL's core fields are
   EQUAL in the two states (efl's DREL_core), so every scalar a walk reads, the block ids and the z_stream scalars move
   from the twin ds' (what memory holds) to the model state ds. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateDeq DeflateDeqBits.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU.
Import ListNotations.
Open Scope Z_scope.

Lemma DEQs_core : forall s1 s2, DEQs s1 s2 -> dcoreq s2 = dcoreq s1.
Proof. intros s1 s2 (DR & _). exact (DREL_core 0 _ _ DR). Qed.   (* DREL_core carries DeflateDeqBits' Section hb *)

(** the 45 core fields, in dcoreq's order; take one with [deq_eq] *)
Lemma DEQs_f : forall s1 s2, DEQs s1 s2 ->
  ds_status s2 = ds_status s1 /\ ds_pending_buf_size s2 = ds_pending_buf_size s1 /\ ds_pending_out s2 = ds_pending_out s1
  /\ ds_pending s2 = ds_pending s1 /\ ds_wrap s2 = ds_wrap s1 /\ ds_gzhead s2 = ds_gzhead s1 /\ ds_method s2 = ds_method s1
  /\ ds_last_flush s2 = ds_last_flush s1 /\ ds_w_size s2 = ds_w_size s1 /\ ds_w_bits s2 = ds_w_bits s1
  /\ ds_w_mask s2 = ds_w_mask s1 /\ ds_window_size s2 = ds_window_size s1 /\ ds_ins_h s2 = ds_ins_h s1
  /\ ds_hash_size s2 = ds_hash_size s1 /\ ds_hash_bits s2 = ds_hash_bits s1 /\ ds_hash_mask s2 = ds_hash_mask s1
  /\ ds_hash_shift s2 = ds_hash_shift s1 /\ ds_block_start s2 = ds_block_start s1 /\ ds_match_length s2 = ds_match_length s1
  /\ ds_match_available s2 = ds_match_available s1 /\ ds_strstart s2 = ds_strstart s1 /\ ds_lookahead s2 = ds_lookahead s1
  /\ ds_prev_length s2 = ds_prev_length s1 /\ ds_max_chain_length s2 = ds_max_chain_length s1
  /\ ds_max_lazy_match s2 = ds_max_lazy_match s1 /\ ds_level s2 = ds_level s1 /\ ds_strategy s2 = ds_strategy s1
  /\ ds_good_match s2 = ds_good_match s1 /\ ds_nice_match s2 = ds_nice_match s1 /\ ds_lit_bufsize s2 = ds_lit_bufsize s1
  /\ ds_sym_next s2 = ds_sym_next s1 /\ ds_sym_end s2 = ds_sym_end s1 /\ ds_opt_len s2 = ds_opt_len s1
  /\ ds_static_len s2 = ds_static_len s1 /\ ds_matches s2 = ds_matches s1 /\ ds_insert s2 = ds_insert s1
  /\ ds_bi_buf s2 = ds_bi_buf s1 /\ ds_bi_valid s2 = ds_bi_valid s1 /\ ds_high_water s2 = ds_high_water s1
  /\ ds_self_blk s2 = ds_self_blk s1 /\ ds_window_blk s2 = ds_window_blk s1 /\ ds_prev_blk s2 = ds_prev_blk s1
  /\ ds_head_blk s2 = ds_head_blk s1 /\ ds_pending_buf_blk s2 = ds_pending_buf_blk s1 /\ ds_strm s2 = ds_strm s1.
Proof.
  intros s1 s2 DQ. pose proof (DEQs_core _ _ DQ) as C. unfold dcoreq in C. injection C. intros.
  repeat split; assumption.
Qed.

(** one core field's equality: [deq_eq DQ] proves [ds_f s2 = ds_f s1] (or its symmetric) for a core field f *)
Ltac deq_eq DQ := let H := fresh "DQf" in pose proof (DEQs_f _ _ DQ) as H; first [tauto | symmetry; tauto].

(** every core field of the twin s2 in hypothesis H, rewritten to the model state s1's *)
Ltac deq_rw_in DQ H :=
  let D := fresh "D" in pose proof (DEQs_f _ _ DQ) as D;
  destruct D as (q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & q15 & q16 & q17 & q18 & q19
                 & q20 & q21 & q22 & q23 & q24 & q25 & q26 & q27 & q28 & q29 & q30 & q31 & q32 & q33 & q34 & q35 & q36 & q37
                 & q38 & q39 & q40 & q41 & q42 & q43 & q44 & q45);
  rewrite ?q1, ?q2, ?q3, ?q4, ?q5, ?q6, ?q7, ?q8, ?q9, ?q10, ?q11, ?q12, ?q13, ?q14, ?q15, ?q16, ?q17, ?q18, ?q19, ?q20,
    ?q21, ?q22, ?q23, ?q24, ?q25, ?q26, ?q27, ?q28, ?q29, ?q30, ?q31, ?q32, ?q33, ?q34, ?q35, ?q36, ?q37, ?q38, ?q39,
    ?q40, ?q41, ?q42, ?q43, ?q44, ?q45 in H;
  clear q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30
    q31 q32 q33 q34 q35 q36 q37 q38 q39 q40 q41 q42 q43 q44 q45.

Lemma DEQs_def_blks : forall s1 s2, DEQs s1 s2 -> LibInvD.def_blks s2 = LibInvD.def_blks s1.
Proof.
  intros s1 s2 DQ. unfold LibInvD.def_blks.
  assert (E1 : ds_self_blk s2 = ds_self_blk s1) by deq_eq DQ.
  assert (E2 : ds_window_blk s2 = ds_window_blk s1) by deq_eq DQ.
  assert (E3 : ds_prev_blk s2 = ds_prev_blk s1) by deq_eq DQ.
  assert (E4 : ds_head_blk s2 = ds_head_blk s1) by deq_eq DQ.
  assert (E5 : ds_pending_buf_blk s2 = ds_pending_buf_blk s1) by deq_eq DQ.
  rewrite E1, E2, E3, E4, E5. reflexivity.
Qed.
