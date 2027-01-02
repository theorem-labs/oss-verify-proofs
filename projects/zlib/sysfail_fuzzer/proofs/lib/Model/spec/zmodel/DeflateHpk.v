(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflateHpk to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/DeflInvBk.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import RefDeflatePost.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition hpk (s : deflate_state) := (ds_status s, ds_wrap s, ds_gzhead s, ds_gzindex s).

Lemma hpk_kp : forall a b, kproj a = kproj b -> hpk a = hpk b.
Proof.
  intros a b K. unfold hpk.
  rewrite (kp_status _ _ K), (kp_wrap _ _ K), (kp_gzhead _ _ K), (kp_gzindex _ _ K). reflexivity.
Qed.
 

 
Lemma hpk_tr_tally_lit : forall s c, hpk (fst (tr_tally_lit s c)) = hpk s.
Proof. intros s c. rewrite (hpk_kp _ _ (kp_tr_tally_lit s c)). reflexivity. Qed.
Lemma hpk_tr_tally_dist : forall s d l, hpk (fst (tr_tally_dist s d l)) = hpk s.
Proof. intros s d l. rewrite (hpk_kp _ _ (kp_tr_tally_dist s d l)). reflexivity. Qed.
Lemma hpk_tr_flush_block : forall s buf len last, hpk (tr_flush_block s buf len last) = hpk s.
Proof. intros. exact (hpk_kp _ _ (kp_tr_flush_block s buf len last)). Qed.
Lemma hpk_tr_stored_block : forall s buf len last, hpk (tr_stored_block s buf len last) = hpk s.
Proof. intros. exact (hpk_kp _ _ (kp_tr_stored_block s buf len last)). Qed.
Lemma hpk_tr_align : forall s, hpk (tr_align s) = hpk s.
Proof. intros. exact (hpk_kp _ _ (kp_tr_align s)). Qed.
Lemma hpk_bi_flush : forall s, hpk (bi_flush s) = hpk s.
Proof. intros. unfold bi_flush, put_short. destruct (_ =? _); [reflexivity|]. destruct (_ <=? _); reflexivity. Qed.
Lemma hpk_flush_pending : forall s, hpk (flush_pending s) = hpk s.
Proof.
  intros. unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (_ =? 0); [apply hpk_bi_flush|]. rewrite <- (hpk_bi_flush s). destruct (_ =? 0); reflexivity.
Qed.


Ltac hpkgoA1 :=
  lazymatch goal with
  | |- hpk ?x = hpk ?x => reflexivity
  | |- hpk (let x := ?t in @?E x) = hpk ?s0 =>
      first [ is_var t; change (hpk (E t) = hpk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hhpk" in assert (H : hpk t = hpk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hpk (fst (let x := ?t in @?E x)) = hpk ?s0 =>
      first [ is_var t; change (hpk (fst (E t)) = hpk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hhpk" in assert (H : hpk t = hpk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hpk (fst (?a, ?b)) = _ => change (hpk (fst (a, b))) with (hpk a)
  | |- hpk (set_bi_buf ?a ?v) = _ => change (hpk (set_bi_buf a v)) with (hpk a)
  | |- hpk (set_bi_valid ?a ?v) = _ => change (hpk (set_bi_valid a v)) with (hpk a)
  | |- hpk (set_bl_count ?a ?v) = _ => change (hpk (set_bl_count a v)) with (hpk a)
  | |- hpk (set_bl_max_code ?a ?v) = _ => change (hpk (set_bl_max_code a v)) with (hpk a)
  | |- hpk (set_bl_tree_dl ?a ?v) = _ => change (hpk (set_bl_tree_dl a v)) with (hpk a)
  | |- hpk (set_bl_tree_fc ?a ?v) = _ => change (hpk (set_bl_tree_fc a v)) with (hpk a)
  | |- hpk (set_block_start ?a ?v) = _ => change (hpk (set_block_start a v)) with (hpk a)
  | |- hpk (set_d_max_code ?a ?v) = _ => change (hpk (set_d_max_code a v)) with (hpk a)
  | |- hpk (set_depth ?a ?v) = _ => change (hpk (set_depth a v)) with (hpk a)
  | |- hpk (set_dyn_dtree_dl ?a ?v) = _ => change (hpk (set_dyn_dtree_dl a v)) with (hpk a)
  | |- hpk (set_dyn_dtree_fc ?a ?v) = _ => change (hpk (set_dyn_dtree_fc a v)) with (hpk a)
  | |- hpk (set_dyn_ltree_dl ?a ?v) = _ => change (hpk (set_dyn_ltree_dl a v)) with (hpk a)
  | |- hpk (set_dyn_ltree_fc ?a ?v) = _ => change (hpk (set_dyn_ltree_fc a v)) with (hpk a)
  | |- hpk (set_good_match ?a ?v) = _ => change (hpk (set_good_match a v)) with (hpk a)
  | |- hpk (set_hash_bits ?a ?v) = _ => change (hpk (set_hash_bits a v)) with (hpk a)
  | |- hpk (set_hash_mask ?a ?v) = _ => change (hpk (set_hash_mask a v)) with (hpk a)
  | |- hpk (set_hash_shift ?a ?v) = _ => change (hpk (set_hash_shift a v)) with (hpk a)
  | |- hpk (set_head ?a ?v) = _ => change (hpk (set_head a v)) with (hpk a)
  | |- hpk (set_heap ?a ?v) = _ => change (hpk (set_heap a v)) with (hpk a)
  | |- hpk (set_heap_len ?a ?v) = _ => change (hpk (set_heap_len a v)) with (hpk a)
  | |- hpk (set_heap_max ?a ?v) = _ => change (hpk (set_heap_max a v)) with (hpk a)
  | |- hpk (set_high_water ?a ?v) = _ => change (hpk (set_high_water a v)) with (hpk a)
  | |- hpk (set_ins_h ?a ?v) = _ => change (hpk (set_ins_h a v)) with (hpk a)
  | |- hpk (set_insert ?a ?v) = _ => change (hpk (set_insert a v)) with (hpk a)
  | |- hpk (set_l_max_code ?a ?v) = _ => change (hpk (set_l_max_code a v)) with (hpk a)
  | |- hpk (set_last_flush ?a ?v) = _ => change (hpk (set_last_flush a v)) with (hpk a)
  | |- hpk (set_level ?a ?v) = _ => change (hpk (set_level a v)) with (hpk a)
  | |- hpk (set_lookahead ?a ?v) = _ => change (hpk (set_lookahead a v)) with (hpk a)
  | |- hpk (set_match_available ?a ?v) = _ => change (hpk (set_match_available a v)) with (hpk a)
  | |- hpk (set_match_length ?a ?v) = _ => change (hpk (set_match_length a v)) with (hpk a)
  | |- hpk (set_match_start ?a ?v) = _ => change (hpk (set_match_start a v)) with (hpk a)
  | |- hpk (set_matches ?a ?v) = _ => change (hpk (set_matches a v)) with (hpk a)
  | |- hpk (set_max_chain_length ?a ?v) = _ => change (hpk (set_max_chain_length a v)) with (hpk a)
  | |- hpk (set_max_lazy_match ?a ?v) = _ => change (hpk (set_max_lazy_match a v)) with (hpk a)
  | |- hpk (set_method ?a ?v) = _ => change (hpk (set_method a v)) with (hpk a)
  | |- hpk (set_nice_match ?a ?v) = _ => change (hpk (set_nice_match a v)) with (hpk a)
  | |- hpk (set_opt_len ?a ?v) = _ => change (hpk (set_opt_len a v)) with (hpk a)
  | |- hpk (set_pending ?a ?v) = _ => change (hpk (set_pending a v)) with (hpk a)
  | |- hpk (set_pending_buf ?a ?v) = _ => change (hpk (set_pending_buf a v)) with (hpk a)
  | |- hpk (set_pending_buf_size ?a ?v) = _ => change (hpk (set_pending_buf_size a v)) with (hpk a)
  | |- hpk (set_pending_out ?a ?v) = _ => change (hpk (set_pending_out a v)) with (hpk a)
  | |- hpk (set_prev ?a ?v) = _ => change (hpk (set_prev a v)) with (hpk a)
  | |- hpk (set_slid ?a ?v) = _ => change (hpk (set_slid a v)) with (hpk a)
  | |- hpk (set_prev_length ?a ?v) = _ => change (hpk (set_prev_length a v)) with (hpk a)
  | |- hpk (set_prev_match ?a ?v) = _ => change (hpk (set_prev_match a v)) with (hpk a)
  | |- hpk (set_static_len ?a ?v) = _ => change (hpk (set_static_len a v)) with (hpk a)
  | |- hpk (set_strategy ?a ?v) = _ => change (hpk (set_strategy a v)) with (hpk a)
  | |- hpk (set_strm ?a ?v) = _ => change (hpk (set_strm a v)) with (hpk a)
  | |- hpk (set_strstart ?a ?v) = _ => change (hpk (set_strstart a v)) with (hpk a)
  | |- hpk (set_sym_end ?a ?v) = _ => change (hpk (set_sym_end a v)) with (hpk a)
  | |- hpk (set_sym_next ?a ?v) = _ => change (hpk (set_sym_next a v)) with (hpk a)
  | |- hpk (set_w_bits ?a ?v) = _ => change (hpk (set_w_bits a v)) with (hpk a)
  | |- hpk (set_w_mask ?a ?v) = _ => change (hpk (set_w_mask a v)) with (hpk a)
  | |- hpk (set_window ?a ?v) = _ => change (hpk (set_window a v)) with (hpk a)
  | |- hpk (set_window_size ?a ?v) = _ => change (hpk (set_window_size a v)) with (hpk a)
  | |- hpk (put_byte ?a ?v) = _ => change (hpk (put_byte a v)) with (hpk a)
  | |- hpk (putShortMSB ?a ?v) = _ => change (hpk (putShortMSB a v)) with (hpk a)
  | |- hpk (set_tree_fc ?a ?v ?w) = _ => change (hpk (set_tree_fc a v w)) with (hpk a)
  | |- hpk (set_tree_dl ?a ?v ?w) = _ => change (hpk (set_tree_dl a v w)) with (hpk a)
  | |- hpk (set_max_code ?a ?v ?w) = _ => change (hpk (set_max_code a v w)) with (hpk a)
  | |- hpk (sym_buf_set ?a ?v ?w) = _ => change (hpk (sym_buf_set a v w)) with (hpk a)
  | |- hpk (set_Freq ?a ?v ?w ?x) = _ => change (hpk (set_Freq a v w x)) with (hpk a)
  | |- hpk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hpk_tr_flush_block a x0 x1 x2))
  | |- hpk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hpk_tr_stored_block a x0 x1 x2))
  | |- hpk (tr_align ?a ) = _ => apply (eq_trans (hpk_tr_align a ))
  | |- hpk (flush_pending ?a ) = _ => apply (eq_trans (hpk_flush_pending a ))
  | |- hpk (bi_flush ?a ) = _ => apply (eq_trans (hpk_bi_flush a ))
  | |- hpk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (hpk_tr_tally_lit a x0))
  | |- hpk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_tr_tally_dist a x0 x1))
  | |- hpk (match ?t with pair _ _ => _ end) = hpk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hhpk" in assert (H : hpk (fst t) = hpk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hpk (fst (match ?t with pair _ _ => _ end)) = hpk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hhpk" in assert (H : hpk (fst t) = hpk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hpk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (if ?c then _ else _) = _ => destruct c
  | |- hpk (fst (if ?c then _ else _)) = _ => destruct c
  | |- hpk ?y = hpk _ => is_var y; assumption
  end.
Ltac hpkgoA := repeat hpkgoA1.

 
 
 

Lemma hpk_insert_string : forall s str, hpk (fst (insert_string s str)) = hpk s.
Proof. intros. cbv beta delta [insert_string]. hpkgoA. Qed.
Lemma hpk_clear_hash : forall s, hpk (clear_hash s) = hpk s.
Proof. intros. cbv beta delta [clear_hash]. hpkgoA. Qed.
Lemma hpk_slide_hash : forall s, hpk (slide_hash s) = hpk s.
Proof. intros. cbv beta delta [slide_hash]. hpkgoA. Qed.
Lemma hpk_read_buf : forall s dst size, hpk (fst (read_buf s dst size)) = hpk s.
Proof. intros. cbv beta delta [read_buf]. hpkgoA. Qed.
Lemma hpk_fill_window_insert : forall f s str, hpk (fill_window_insert f s str) = hpk s.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|]. cbn [fill_window_insert].
  hpkgoA; apply (eq_trans (IH _ _)); hpkgoA.
Qed.

Ltac hpkgoB1 :=
  lazymatch goal with
  | |- hpk ?x = hpk ?x => reflexivity
  | |- hpk (let x := ?t in @?E x) = hpk ?s0 =>
      first [ is_var t; change (hpk (E t) = hpk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hhpk" in assert (H : hpk t = hpk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hpk (fst (let x := ?t in @?E x)) = hpk ?s0 =>
      first [ is_var t; change (hpk (fst (E t)) = hpk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hhpk" in assert (H : hpk t = hpk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hpk (fst (?a, ?b)) = _ => change (hpk (fst (a, b))) with (hpk a)
  | |- hpk (set_bi_buf ?a ?v) = _ => change (hpk (set_bi_buf a v)) with (hpk a)
  | |- hpk (set_bi_valid ?a ?v) = _ => change (hpk (set_bi_valid a v)) with (hpk a)
  | |- hpk (set_bl_count ?a ?v) = _ => change (hpk (set_bl_count a v)) with (hpk a)
  | |- hpk (set_bl_max_code ?a ?v) = _ => change (hpk (set_bl_max_code a v)) with (hpk a)
  | |- hpk (set_bl_tree_dl ?a ?v) = _ => change (hpk (set_bl_tree_dl a v)) with (hpk a)
  | |- hpk (set_bl_tree_fc ?a ?v) = _ => change (hpk (set_bl_tree_fc a v)) with (hpk a)
  | |- hpk (set_block_start ?a ?v) = _ => change (hpk (set_block_start a v)) with (hpk a)
  | |- hpk (set_d_max_code ?a ?v) = _ => change (hpk (set_d_max_code a v)) with (hpk a)
  | |- hpk (set_depth ?a ?v) = _ => change (hpk (set_depth a v)) with (hpk a)
  | |- hpk (set_dyn_dtree_dl ?a ?v) = _ => change (hpk (set_dyn_dtree_dl a v)) with (hpk a)
  | |- hpk (set_dyn_dtree_fc ?a ?v) = _ => change (hpk (set_dyn_dtree_fc a v)) with (hpk a)
  | |- hpk (set_dyn_ltree_dl ?a ?v) = _ => change (hpk (set_dyn_ltree_dl a v)) with (hpk a)
  | |- hpk (set_dyn_ltree_fc ?a ?v) = _ => change (hpk (set_dyn_ltree_fc a v)) with (hpk a)
  | |- hpk (set_good_match ?a ?v) = _ => change (hpk (set_good_match a v)) with (hpk a)
  | |- hpk (set_hash_bits ?a ?v) = _ => change (hpk (set_hash_bits a v)) with (hpk a)
  | |- hpk (set_hash_mask ?a ?v) = _ => change (hpk (set_hash_mask a v)) with (hpk a)
  | |- hpk (set_hash_shift ?a ?v) = _ => change (hpk (set_hash_shift a v)) with (hpk a)
  | |- hpk (set_head ?a ?v) = _ => change (hpk (set_head a v)) with (hpk a)
  | |- hpk (set_heap ?a ?v) = _ => change (hpk (set_heap a v)) with (hpk a)
  | |- hpk (set_heap_len ?a ?v) = _ => change (hpk (set_heap_len a v)) with (hpk a)
  | |- hpk (set_heap_max ?a ?v) = _ => change (hpk (set_heap_max a v)) with (hpk a)
  | |- hpk (set_high_water ?a ?v) = _ => change (hpk (set_high_water a v)) with (hpk a)
  | |- hpk (set_ins_h ?a ?v) = _ => change (hpk (set_ins_h a v)) with (hpk a)
  | |- hpk (set_insert ?a ?v) = _ => change (hpk (set_insert a v)) with (hpk a)
  | |- hpk (set_l_max_code ?a ?v) = _ => change (hpk (set_l_max_code a v)) with (hpk a)
  | |- hpk (set_last_flush ?a ?v) = _ => change (hpk (set_last_flush a v)) with (hpk a)
  | |- hpk (set_level ?a ?v) = _ => change (hpk (set_level a v)) with (hpk a)
  | |- hpk (set_lookahead ?a ?v) = _ => change (hpk (set_lookahead a v)) with (hpk a)
  | |- hpk (set_match_available ?a ?v) = _ => change (hpk (set_match_available a v)) with (hpk a)
  | |- hpk (set_match_length ?a ?v) = _ => change (hpk (set_match_length a v)) with (hpk a)
  | |- hpk (set_match_start ?a ?v) = _ => change (hpk (set_match_start a v)) with (hpk a)
  | |- hpk (set_matches ?a ?v) = _ => change (hpk (set_matches a v)) with (hpk a)
  | |- hpk (set_max_chain_length ?a ?v) = _ => change (hpk (set_max_chain_length a v)) with (hpk a)
  | |- hpk (set_max_lazy_match ?a ?v) = _ => change (hpk (set_max_lazy_match a v)) with (hpk a)
  | |- hpk (set_method ?a ?v) = _ => change (hpk (set_method a v)) with (hpk a)
  | |- hpk (set_nice_match ?a ?v) = _ => change (hpk (set_nice_match a v)) with (hpk a)
  | |- hpk (set_opt_len ?a ?v) = _ => change (hpk (set_opt_len a v)) with (hpk a)
  | |- hpk (set_pending ?a ?v) = _ => change (hpk (set_pending a v)) with (hpk a)
  | |- hpk (set_pending_buf ?a ?v) = _ => change (hpk (set_pending_buf a v)) with (hpk a)
  | |- hpk (set_pending_buf_size ?a ?v) = _ => change (hpk (set_pending_buf_size a v)) with (hpk a)
  | |- hpk (set_pending_out ?a ?v) = _ => change (hpk (set_pending_out a v)) with (hpk a)
  | |- hpk (set_prev ?a ?v) = _ => change (hpk (set_prev a v)) with (hpk a)
  | |- hpk (set_slid ?a ?v) = _ => change (hpk (set_slid a v)) with (hpk a)
  | |- hpk (set_prev_length ?a ?v) = _ => change (hpk (set_prev_length a v)) with (hpk a)
  | |- hpk (set_prev_match ?a ?v) = _ => change (hpk (set_prev_match a v)) with (hpk a)
  | |- hpk (set_static_len ?a ?v) = _ => change (hpk (set_static_len a v)) with (hpk a)
  | |- hpk (set_strategy ?a ?v) = _ => change (hpk (set_strategy a v)) with (hpk a)
  | |- hpk (set_strm ?a ?v) = _ => change (hpk (set_strm a v)) with (hpk a)
  | |- hpk (set_strstart ?a ?v) = _ => change (hpk (set_strstart a v)) with (hpk a)
  | |- hpk (set_sym_end ?a ?v) = _ => change (hpk (set_sym_end a v)) with (hpk a)
  | |- hpk (set_sym_next ?a ?v) = _ => change (hpk (set_sym_next a v)) with (hpk a)
  | |- hpk (set_w_bits ?a ?v) = _ => change (hpk (set_w_bits a v)) with (hpk a)
  | |- hpk (set_w_mask ?a ?v) = _ => change (hpk (set_w_mask a v)) with (hpk a)
  | |- hpk (set_window ?a ?v) = _ => change (hpk (set_window a v)) with (hpk a)
  | |- hpk (set_window_size ?a ?v) = _ => change (hpk (set_window_size a v)) with (hpk a)
  | |- hpk (put_byte ?a ?v) = _ => change (hpk (put_byte a v)) with (hpk a)
  | |- hpk (putShortMSB ?a ?v) = _ => change (hpk (putShortMSB a v)) with (hpk a)
  | |- hpk (set_tree_fc ?a ?v ?w) = _ => change (hpk (set_tree_fc a v w)) with (hpk a)
  | |- hpk (set_tree_dl ?a ?v ?w) = _ => change (hpk (set_tree_dl a v w)) with (hpk a)
  | |- hpk (set_max_code ?a ?v ?w) = _ => change (hpk (set_max_code a v w)) with (hpk a)
  | |- hpk (sym_buf_set ?a ?v ?w) = _ => change (hpk (sym_buf_set a v w)) with (hpk a)
  | |- hpk (set_Freq ?a ?v ?w ?x) = _ => change (hpk (set_Freq a v w x)) with (hpk a)
  | |- hpk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hpk_tr_flush_block a x0 x1 x2))
  | |- hpk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hpk_tr_stored_block a x0 x1 x2))
  | |- hpk (tr_align ?a ) = _ => apply (eq_trans (hpk_tr_align a ))
  | |- hpk (flush_pending ?a ) = _ => apply (eq_trans (hpk_flush_pending a ))
  | |- hpk (bi_flush ?a ) = _ => apply (eq_trans (hpk_bi_flush a ))
  | |- hpk (clear_hash ?a ) = _ => apply (eq_trans (hpk_clear_hash a ))
  | |- hpk (slide_hash ?a ) = _ => apply (eq_trans (hpk_slide_hash a ))
  | |- hpk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (hpk_tr_tally_lit a x0))
  | |- hpk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_tr_tally_dist a x0 x1))
  | |- hpk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (hpk_insert_string a x0))
  | |- hpk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_read_buf a x0 x1))
  | |- hpk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (hpk_fill_window_insert fu a x0))
  | |- hpk (match ?t with pair _ _ => _ end) = hpk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hhpk" in assert (H : hpk (fst t) = hpk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hpk (fst (match ?t with pair _ _ => _ end)) = hpk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hhpk" in assert (H : hpk (fst t) = hpk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hpk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (if ?c then _ else _) = _ => destruct c
  | |- hpk (fst (if ?c then _ else _)) = _ => destruct c
  | |- hpk ?y = hpk _ => is_var y; assumption
  end.
Ltac hpkgoB := repeat hpkgoB1.

Lemma hpk_fill_window_body : forall s wsize, hpk (fst (fill_window_body s wsize)) = hpk s.
Proof. intros. cbv beta delta [fill_window_body]. hpkgoB. Qed.
Lemma hpk_fill_window_loop : forall f s wsize, hpk (fill_window_loop f s wsize) = hpk s.
Proof.
  induction f as [|f IH]; intros s wsize; [reflexivity|]. cbn [fill_window_loop].
  pose proof (hpk_fill_window_body s wsize) as X. destruct (fill_window_body s wsize) as [s1 b]. cbn [fst] in X.
  destruct b; [exact X|]. destruct (_ && _); [rewrite IH|]; exact X.
Qed.
Lemma hpk_fill_window_high : forall s, hpk (fill_window_high s) = hpk s.
Proof. intros. cbv beta delta [fill_window_high]. hpkgoB. Qed.
Lemma hpk_fill_window : forall s, hpk (fill_window s) = hpk s.
Proof. intros. cbv beta delta [fill_window]. cbv zeta. rewrite hpk_fill_window_high. apply hpk_fill_window_loop. Qed.
Lemma hpk_longest_match_body : forall s a b c d e f g,
  hpk (fst (fst (fst (fst (fst (fst (longest_match_body s a b c d e f g))))))) = hpk s.
Proof.
  intros. cbv beta delta [longest_match_body]. cbv zeta.
  repeat (first [ reflexivity | match goal with |- context [if ?c then _ else _] => destruct c end ]; cbn [fst snd]).
Qed.
Lemma hpk_longest_match_loop : forall fuel s a b c d e f g, hpk (fst (longest_match_loop fuel s a b c d e f g)) = hpk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [longest_match_loop].
  pose proof (hpk_longest_match_body s a b c d e f g) as X.
  destruct (longest_match_body s a b c d e f g) as [[[[[[s1 x1] x2] x3] x4] x5] cont]. cbn [fst] in X.
  destruct cont; [rewrite IH|]; exact X.
Qed.
Lemma hpk_longest_match : forall s cur, hpk (fst (longest_match s cur)) = hpk s.
Proof.
  intros. cbv beta delta [longest_match]. cbv zeta.
  match goal with |- context [lm_trips ?m s cur ?a ?b ?c ?d ?e ?f] => destruct (lm_trips_loop m s cur a b c d e f) as [?fuel ->] end.
  match goal with |- context [longest_match_loop ?n s cur ?a ?b ?c ?d ?e ?f] =>
    pose proof (hpk_longest_match_loop n s cur a b c d e f) as X; destruct (longest_match_loop n s cur a b c d e f) as [s1 bl] end.
  cbn [fst] in X. destruct (_ <=? _); exact X.
Qed.
Lemma hpk_flush_block_only : forall s last, hpk (flush_block_only s last) = hpk s.
Proof. intros. cbv beta delta [flush_block_only]. hpkgoB. Qed.

Ltac hpkgoC1 :=
  lazymatch goal with
  | |- hpk ?x = hpk ?x => reflexivity
  | |- hpk (let x := ?t in @?E x) = hpk ?s0 =>
      first [ is_var t; change (hpk (E t) = hpk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hhpk" in assert (H : hpk t = hpk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hpk (fst (let x := ?t in @?E x)) = hpk ?s0 =>
      first [ is_var t; change (hpk (fst (E t)) = hpk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hhpk" in assert (H : hpk t = hpk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hpk (fst (?a, ?b)) = _ => change (hpk (fst (a, b))) with (hpk a)
  | |- hpk (set_bi_buf ?a ?v) = _ => change (hpk (set_bi_buf a v)) with (hpk a)
  | |- hpk (set_bi_valid ?a ?v) = _ => change (hpk (set_bi_valid a v)) with (hpk a)
  | |- hpk (set_bl_count ?a ?v) = _ => change (hpk (set_bl_count a v)) with (hpk a)
  | |- hpk (set_bl_max_code ?a ?v) = _ => change (hpk (set_bl_max_code a v)) with (hpk a)
  | |- hpk (set_bl_tree_dl ?a ?v) = _ => change (hpk (set_bl_tree_dl a v)) with (hpk a)
  | |- hpk (set_bl_tree_fc ?a ?v) = _ => change (hpk (set_bl_tree_fc a v)) with (hpk a)
  | |- hpk (set_block_start ?a ?v) = _ => change (hpk (set_block_start a v)) with (hpk a)
  | |- hpk (set_d_max_code ?a ?v) = _ => change (hpk (set_d_max_code a v)) with (hpk a)
  | |- hpk (set_depth ?a ?v) = _ => change (hpk (set_depth a v)) with (hpk a)
  | |- hpk (set_dyn_dtree_dl ?a ?v) = _ => change (hpk (set_dyn_dtree_dl a v)) with (hpk a)
  | |- hpk (set_dyn_dtree_fc ?a ?v) = _ => change (hpk (set_dyn_dtree_fc a v)) with (hpk a)
  | |- hpk (set_dyn_ltree_dl ?a ?v) = _ => change (hpk (set_dyn_ltree_dl a v)) with (hpk a)
  | |- hpk (set_dyn_ltree_fc ?a ?v) = _ => change (hpk (set_dyn_ltree_fc a v)) with (hpk a)
  | |- hpk (set_good_match ?a ?v) = _ => change (hpk (set_good_match a v)) with (hpk a)
  | |- hpk (set_hash_bits ?a ?v) = _ => change (hpk (set_hash_bits a v)) with (hpk a)
  | |- hpk (set_hash_mask ?a ?v) = _ => change (hpk (set_hash_mask a v)) with (hpk a)
  | |- hpk (set_hash_shift ?a ?v) = _ => change (hpk (set_hash_shift a v)) with (hpk a)
  | |- hpk (set_head ?a ?v) = _ => change (hpk (set_head a v)) with (hpk a)
  | |- hpk (set_heap ?a ?v) = _ => change (hpk (set_heap a v)) with (hpk a)
  | |- hpk (set_heap_len ?a ?v) = _ => change (hpk (set_heap_len a v)) with (hpk a)
  | |- hpk (set_heap_max ?a ?v) = _ => change (hpk (set_heap_max a v)) with (hpk a)
  | |- hpk (set_high_water ?a ?v) = _ => change (hpk (set_high_water a v)) with (hpk a)
  | |- hpk (set_ins_h ?a ?v) = _ => change (hpk (set_ins_h a v)) with (hpk a)
  | |- hpk (set_insert ?a ?v) = _ => change (hpk (set_insert a v)) with (hpk a)
  | |- hpk (set_l_max_code ?a ?v) = _ => change (hpk (set_l_max_code a v)) with (hpk a)
  | |- hpk (set_last_flush ?a ?v) = _ => change (hpk (set_last_flush a v)) with (hpk a)
  | |- hpk (set_level ?a ?v) = _ => change (hpk (set_level a v)) with (hpk a)
  | |- hpk (set_lookahead ?a ?v) = _ => change (hpk (set_lookahead a v)) with (hpk a)
  | |- hpk (set_match_available ?a ?v) = _ => change (hpk (set_match_available a v)) with (hpk a)
  | |- hpk (set_match_length ?a ?v) = _ => change (hpk (set_match_length a v)) with (hpk a)
  | |- hpk (set_match_start ?a ?v) = _ => change (hpk (set_match_start a v)) with (hpk a)
  | |- hpk (set_matches ?a ?v) = _ => change (hpk (set_matches a v)) with (hpk a)
  | |- hpk (set_max_chain_length ?a ?v) = _ => change (hpk (set_max_chain_length a v)) with (hpk a)
  | |- hpk (set_max_lazy_match ?a ?v) = _ => change (hpk (set_max_lazy_match a v)) with (hpk a)
  | |- hpk (set_method ?a ?v) = _ => change (hpk (set_method a v)) with (hpk a)
  | |- hpk (set_nice_match ?a ?v) = _ => change (hpk (set_nice_match a v)) with (hpk a)
  | |- hpk (set_opt_len ?a ?v) = _ => change (hpk (set_opt_len a v)) with (hpk a)
  | |- hpk (set_pending ?a ?v) = _ => change (hpk (set_pending a v)) with (hpk a)
  | |- hpk (set_pending_buf ?a ?v) = _ => change (hpk (set_pending_buf a v)) with (hpk a)
  | |- hpk (set_pending_buf_size ?a ?v) = _ => change (hpk (set_pending_buf_size a v)) with (hpk a)
  | |- hpk (set_pending_out ?a ?v) = _ => change (hpk (set_pending_out a v)) with (hpk a)
  | |- hpk (set_prev ?a ?v) = _ => change (hpk (set_prev a v)) with (hpk a)
  | |- hpk (set_slid ?a ?v) = _ => change (hpk (set_slid a v)) with (hpk a)
  | |- hpk (set_prev_length ?a ?v) = _ => change (hpk (set_prev_length a v)) with (hpk a)
  | |- hpk (set_prev_match ?a ?v) = _ => change (hpk (set_prev_match a v)) with (hpk a)
  | |- hpk (set_static_len ?a ?v) = _ => change (hpk (set_static_len a v)) with (hpk a)
  | |- hpk (set_strategy ?a ?v) = _ => change (hpk (set_strategy a v)) with (hpk a)
  | |- hpk (set_strm ?a ?v) = _ => change (hpk (set_strm a v)) with (hpk a)
  | |- hpk (set_strstart ?a ?v) = _ => change (hpk (set_strstart a v)) with (hpk a)
  | |- hpk (set_sym_end ?a ?v) = _ => change (hpk (set_sym_end a v)) with (hpk a)
  | |- hpk (set_sym_next ?a ?v) = _ => change (hpk (set_sym_next a v)) with (hpk a)
  | |- hpk (set_w_bits ?a ?v) = _ => change (hpk (set_w_bits a v)) with (hpk a)
  | |- hpk (set_w_mask ?a ?v) = _ => change (hpk (set_w_mask a v)) with (hpk a)
  | |- hpk (set_window ?a ?v) = _ => change (hpk (set_window a v)) with (hpk a)
  | |- hpk (set_window_size ?a ?v) = _ => change (hpk (set_window_size a v)) with (hpk a)
  | |- hpk (put_byte ?a ?v) = _ => change (hpk (put_byte a v)) with (hpk a)
  | |- hpk (putShortMSB ?a ?v) = _ => change (hpk (putShortMSB a v)) with (hpk a)
  | |- hpk (set_tree_fc ?a ?v ?w) = _ => change (hpk (set_tree_fc a v w)) with (hpk a)
  | |- hpk (set_tree_dl ?a ?v ?w) = _ => change (hpk (set_tree_dl a v w)) with (hpk a)
  | |- hpk (set_max_code ?a ?v ?w) = _ => change (hpk (set_max_code a v w)) with (hpk a)
  | |- hpk (sym_buf_set ?a ?v ?w) = _ => change (hpk (sym_buf_set a v w)) with (hpk a)
  | |- hpk (set_Freq ?a ?v ?w ?x) = _ => change (hpk (set_Freq a v w x)) with (hpk a)
  | |- hpk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hpk_tr_flush_block a x0 x1 x2))
  | |- hpk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hpk_tr_stored_block a x0 x1 x2))
  | |- hpk (tr_align ?a ) = _ => apply (eq_trans (hpk_tr_align a ))
  | |- hpk (flush_pending ?a ) = _ => apply (eq_trans (hpk_flush_pending a ))
  | |- hpk (bi_flush ?a ) = _ => apply (eq_trans (hpk_bi_flush a ))
  | |- hpk (clear_hash ?a ) = _ => apply (eq_trans (hpk_clear_hash a ))
  | |- hpk (slide_hash ?a ) = _ => apply (eq_trans (hpk_slide_hash a ))
  | |- hpk (fill_window ?a ) = _ => apply (eq_trans (hpk_fill_window a ))
  | |- hpk (flush_block_only ?a ?x0) = _ => apply (eq_trans (hpk_flush_block_only a x0))
  | |- hpk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (hpk_tr_tally_lit a x0))
  | |- hpk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_tr_tally_dist a x0 x1))
  | |- hpk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (hpk_insert_string a x0))
  | |- hpk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_read_buf a x0 x1))
  | |- hpk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (hpk_longest_match a x0))
  | |- hpk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (hpk_fill_window_insert fu a x0))
  | |- hpk (match ?t with pair _ _ => _ end) = hpk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hhpk" in assert (H : hpk (fst t) = hpk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hpk (fst (match ?t with pair _ _ => _ end)) = hpk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hhpk" in assert (H : hpk (fst t) = hpk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hpk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (if ?c then _ else _) = _ => destruct c
  | |- hpk (fst (if ?c then _ else _)) = _ => destruct c
  | |- hpk ?y = hpk _ => is_var y; assumption
  end.
Ltac hpkgoC := repeat hpkgoC1.

Lemma hpk_flush_block : forall s last, hpk (fst (flush_block s last)) = hpk s.
Proof. intros. cbv beta delta [flush_block]. hpkgoC. Qed.
Lemma hpk_deflate_tail : forall s flush, hpk (fst (deflate_tail s flush)) = hpk s.
Proof. intros. cbv beta delta [deflate_tail]. hpkgoC; apply (eq_trans (hpk_flush_block _ _)); hpkgoC. Qed.

Ltac hpkgoD1 :=
  lazymatch goal with
  | |- hpk ?x = hpk ?x => reflexivity
  | |- hpk (let x := ?t in @?E x) = hpk ?s0 =>
      first [ is_var t; change (hpk (E t) = hpk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hhpk" in assert (H : hpk t = hpk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hpk (fst (let x := ?t in @?E x)) = hpk ?s0 =>
      first [ is_var t; change (hpk (fst (E t)) = hpk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hhpk" in assert (H : hpk t = hpk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hpk (fst (?a, ?b)) = _ => change (hpk (fst (a, b))) with (hpk a)
  | |- hpk (set_bi_buf ?a ?v) = _ => change (hpk (set_bi_buf a v)) with (hpk a)
  | |- hpk (set_bi_valid ?a ?v) = _ => change (hpk (set_bi_valid a v)) with (hpk a)
  | |- hpk (set_bl_count ?a ?v) = _ => change (hpk (set_bl_count a v)) with (hpk a)
  | |- hpk (set_bl_max_code ?a ?v) = _ => change (hpk (set_bl_max_code a v)) with (hpk a)
  | |- hpk (set_bl_tree_dl ?a ?v) = _ => change (hpk (set_bl_tree_dl a v)) with (hpk a)
  | |- hpk (set_bl_tree_fc ?a ?v) = _ => change (hpk (set_bl_tree_fc a v)) with (hpk a)
  | |- hpk (set_block_start ?a ?v) = _ => change (hpk (set_block_start a v)) with (hpk a)
  | |- hpk (set_d_max_code ?a ?v) = _ => change (hpk (set_d_max_code a v)) with (hpk a)
  | |- hpk (set_depth ?a ?v) = _ => change (hpk (set_depth a v)) with (hpk a)
  | |- hpk (set_dyn_dtree_dl ?a ?v) = _ => change (hpk (set_dyn_dtree_dl a v)) with (hpk a)
  | |- hpk (set_dyn_dtree_fc ?a ?v) = _ => change (hpk (set_dyn_dtree_fc a v)) with (hpk a)
  | |- hpk (set_dyn_ltree_dl ?a ?v) = _ => change (hpk (set_dyn_ltree_dl a v)) with (hpk a)
  | |- hpk (set_dyn_ltree_fc ?a ?v) = _ => change (hpk (set_dyn_ltree_fc a v)) with (hpk a)
  | |- hpk (set_good_match ?a ?v) = _ => change (hpk (set_good_match a v)) with (hpk a)
  | |- hpk (set_hash_bits ?a ?v) = _ => change (hpk (set_hash_bits a v)) with (hpk a)
  | |- hpk (set_hash_mask ?a ?v) = _ => change (hpk (set_hash_mask a v)) with (hpk a)
  | |- hpk (set_hash_shift ?a ?v) = _ => change (hpk (set_hash_shift a v)) with (hpk a)
  | |- hpk (set_head ?a ?v) = _ => change (hpk (set_head a v)) with (hpk a)
  | |- hpk (set_heap ?a ?v) = _ => change (hpk (set_heap a v)) with (hpk a)
  | |- hpk (set_heap_len ?a ?v) = _ => change (hpk (set_heap_len a v)) with (hpk a)
  | |- hpk (set_heap_max ?a ?v) = _ => change (hpk (set_heap_max a v)) with (hpk a)
  | |- hpk (set_high_water ?a ?v) = _ => change (hpk (set_high_water a v)) with (hpk a)
  | |- hpk (set_ins_h ?a ?v) = _ => change (hpk (set_ins_h a v)) with (hpk a)
  | |- hpk (set_insert ?a ?v) = _ => change (hpk (set_insert a v)) with (hpk a)
  | |- hpk (set_l_max_code ?a ?v) = _ => change (hpk (set_l_max_code a v)) with (hpk a)
  | |- hpk (set_last_flush ?a ?v) = _ => change (hpk (set_last_flush a v)) with (hpk a)
  | |- hpk (set_level ?a ?v) = _ => change (hpk (set_level a v)) with (hpk a)
  | |- hpk (set_lookahead ?a ?v) = _ => change (hpk (set_lookahead a v)) with (hpk a)
  | |- hpk (set_match_available ?a ?v) = _ => change (hpk (set_match_available a v)) with (hpk a)
  | |- hpk (set_match_length ?a ?v) = _ => change (hpk (set_match_length a v)) with (hpk a)
  | |- hpk (set_match_start ?a ?v) = _ => change (hpk (set_match_start a v)) with (hpk a)
  | |- hpk (set_matches ?a ?v) = _ => change (hpk (set_matches a v)) with (hpk a)
  | |- hpk (set_max_chain_length ?a ?v) = _ => change (hpk (set_max_chain_length a v)) with (hpk a)
  | |- hpk (set_max_lazy_match ?a ?v) = _ => change (hpk (set_max_lazy_match a v)) with (hpk a)
  | |- hpk (set_method ?a ?v) = _ => change (hpk (set_method a v)) with (hpk a)
  | |- hpk (set_nice_match ?a ?v) = _ => change (hpk (set_nice_match a v)) with (hpk a)
  | |- hpk (set_opt_len ?a ?v) = _ => change (hpk (set_opt_len a v)) with (hpk a)
  | |- hpk (set_pending ?a ?v) = _ => change (hpk (set_pending a v)) with (hpk a)
  | |- hpk (set_pending_buf ?a ?v) = _ => change (hpk (set_pending_buf a v)) with (hpk a)
  | |- hpk (set_pending_buf_size ?a ?v) = _ => change (hpk (set_pending_buf_size a v)) with (hpk a)
  | |- hpk (set_pending_out ?a ?v) = _ => change (hpk (set_pending_out a v)) with (hpk a)
  | |- hpk (set_prev ?a ?v) = _ => change (hpk (set_prev a v)) with (hpk a)
  | |- hpk (set_slid ?a ?v) = _ => change (hpk (set_slid a v)) with (hpk a)
  | |- hpk (set_prev_length ?a ?v) = _ => change (hpk (set_prev_length a v)) with (hpk a)
  | |- hpk (set_prev_match ?a ?v) = _ => change (hpk (set_prev_match a v)) with (hpk a)
  | |- hpk (set_static_len ?a ?v) = _ => change (hpk (set_static_len a v)) with (hpk a)
  | |- hpk (set_strategy ?a ?v) = _ => change (hpk (set_strategy a v)) with (hpk a)
  | |- hpk (set_strm ?a ?v) = _ => change (hpk (set_strm a v)) with (hpk a)
  | |- hpk (set_strstart ?a ?v) = _ => change (hpk (set_strstart a v)) with (hpk a)
  | |- hpk (set_sym_end ?a ?v) = _ => change (hpk (set_sym_end a v)) with (hpk a)
  | |- hpk (set_sym_next ?a ?v) = _ => change (hpk (set_sym_next a v)) with (hpk a)
  | |- hpk (set_w_bits ?a ?v) = _ => change (hpk (set_w_bits a v)) with (hpk a)
  | |- hpk (set_w_mask ?a ?v) = _ => change (hpk (set_w_mask a v)) with (hpk a)
  | |- hpk (set_window ?a ?v) = _ => change (hpk (set_window a v)) with (hpk a)
  | |- hpk (set_window_size ?a ?v) = _ => change (hpk (set_window_size a v)) with (hpk a)
  | |- hpk (put_byte ?a ?v) = _ => change (hpk (put_byte a v)) with (hpk a)
  | |- hpk (putShortMSB ?a ?v) = _ => change (hpk (putShortMSB a v)) with (hpk a)
  | |- hpk (set_tree_fc ?a ?v ?w) = _ => change (hpk (set_tree_fc a v w)) with (hpk a)
  | |- hpk (set_tree_dl ?a ?v ?w) = _ => change (hpk (set_tree_dl a v w)) with (hpk a)
  | |- hpk (set_max_code ?a ?v ?w) = _ => change (hpk (set_max_code a v w)) with (hpk a)
  | |- hpk (sym_buf_set ?a ?v ?w) = _ => change (hpk (sym_buf_set a v w)) with (hpk a)
  | |- hpk (set_Freq ?a ?v ?w ?x) = _ => change (hpk (set_Freq a v w x)) with (hpk a)
  | |- hpk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hpk_tr_flush_block a x0 x1 x2))
  | |- hpk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hpk_tr_stored_block a x0 x1 x2))
  | |- hpk (tr_align ?a ) = _ => apply (eq_trans (hpk_tr_align a ))
  | |- hpk (flush_pending ?a ) = _ => apply (eq_trans (hpk_flush_pending a ))
  | |- hpk (bi_flush ?a ) = _ => apply (eq_trans (hpk_bi_flush a ))
  | |- hpk (clear_hash ?a ) = _ => apply (eq_trans (hpk_clear_hash a ))
  | |- hpk (slide_hash ?a ) = _ => apply (eq_trans (hpk_slide_hash a ))
  | |- hpk (fill_window ?a ) = _ => apply (eq_trans (hpk_fill_window a ))
  | |- hpk (flush_block_only ?a ?x0) = _ => apply (eq_trans (hpk_flush_block_only a x0))
  | |- hpk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (hpk_tr_tally_lit a x0))
  | |- hpk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_tr_tally_dist a x0 x1))
  | |- hpk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (hpk_insert_string a x0))
  | |- hpk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_read_buf a x0 x1))
  | |- hpk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (hpk_longest_match a x0))
  | |- hpk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (hpk_fill_window_insert fu a x0))
  | |- hpk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (hpk_flush_block a x0))
  | |- hpk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (hpk_deflate_tail a x0))
  | |- hpk (match ?t with pair _ _ => _ end) = hpk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hhpk" in assert (H : hpk (fst t) = hpk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hpk (fst (match ?t with pair _ _ => _ end)) = hpk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hhpk" in assert (H : hpk (fst t) = hpk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hpk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (if ?c then _ else _) = _ => destruct c
  | |- hpk (fst (if ?c then _ else _)) = _ => destruct c
  | |- hpk ?y = hpk _ => is_var y; assumption
  end.
Ltac hpkgoD := repeat hpkgoD1.

 
 
 

Lemma hpk_deflate_stored_body : forall s flush mb, hpk (fst (fst (deflate_stored_body s flush mb))) = hpk s.
Proof.
  intros. cbv beta delta [deflate_stored_body].
   
  repeat (hpkgoD1
          || lazymatch goal with
             | |- hpk (fst (fst (?a, ?b, ?c))) = _ => change (hpk (fst (fst (a, b, c)))) with (hpk a)
             | |- hpk (fst (fst (if ?c then _ else _))) = _ => destruct c
             | |- hpk (fst (fst (let x := ?t in @?E x))) = hpk ?s0 =>
                 first [ is_var t; change (hpk (fst (fst (E t))) = hpk s0); cbv beta
                       | lazymatch type of t with
                         | deflate_state => let H := fresh "Hhpk" in assert (H : hpk t = hpk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
                         | _ => generalize t; let y := fresh "v" in intros y
                         end ]
             | |- hpk (fst (fst (match ?t with pair _ _ => _ end))) = hpk ?s0 =>
                 let H := fresh "Hhpk" in assert (H : hpk (fst t) = hpk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
             end).
Qed.
Lemma hpk_deflate_stored_loop : forall fuel s flush mb, hpk (fst (deflate_stored_loop fuel s flush mb)) = hpk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_stored_loop].
  pose proof (hpk_deflate_stored_body s flush mb) as X. destruct (deflate_stored_body s flush mb) as [[s1 last] broke]. cbn [fst] in X.
  destruct broke; [exact X|]. destruct (last =? 0); [rewrite IH|]; exact X.
Qed.
Lemma hpk_deflate_stored_used : forall s used, hpk (deflate_stored_used s used) = hpk s.
Proof. intros. cbv beta delta [deflate_stored_used]. hpkgoD. Qed.
Lemma hpk_deflate_stored_fin : forall s flush, hpk (fst (deflate_stored_fin s flush)) = hpk s.
Proof. intros. cbv beta delta [deflate_stored_fin]. hpkgoD. Qed.
Lemma hpk_deflate_stored_slide : forall s hv, hpk (fst (deflate_stored_slide s hv)) = hpk s.
Proof. intros. cbv beta delta [deflate_stored_slide]. hpkgoD. Qed.

Ltac hpkgoE1 :=
  lazymatch goal with
  | |- hpk ?x = hpk ?x => reflexivity
  | |- hpk (let x := ?t in @?E x) = hpk ?s0 =>
      first [ is_var t; change (hpk (E t) = hpk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hhpk" in assert (H : hpk t = hpk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hpk (fst (let x := ?t in @?E x)) = hpk ?s0 =>
      first [ is_var t; change (hpk (fst (E t)) = hpk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hhpk" in assert (H : hpk t = hpk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hpk (fst (?a, ?b)) = _ => change (hpk (fst (a, b))) with (hpk a)
  | |- hpk (set_bi_buf ?a ?v) = _ => change (hpk (set_bi_buf a v)) with (hpk a)
  | |- hpk (set_bi_valid ?a ?v) = _ => change (hpk (set_bi_valid a v)) with (hpk a)
  | |- hpk (set_bl_count ?a ?v) = _ => change (hpk (set_bl_count a v)) with (hpk a)
  | |- hpk (set_bl_max_code ?a ?v) = _ => change (hpk (set_bl_max_code a v)) with (hpk a)
  | |- hpk (set_bl_tree_dl ?a ?v) = _ => change (hpk (set_bl_tree_dl a v)) with (hpk a)
  | |- hpk (set_bl_tree_fc ?a ?v) = _ => change (hpk (set_bl_tree_fc a v)) with (hpk a)
  | |- hpk (set_block_start ?a ?v) = _ => change (hpk (set_block_start a v)) with (hpk a)
  | |- hpk (set_d_max_code ?a ?v) = _ => change (hpk (set_d_max_code a v)) with (hpk a)
  | |- hpk (set_depth ?a ?v) = _ => change (hpk (set_depth a v)) with (hpk a)
  | |- hpk (set_dyn_dtree_dl ?a ?v) = _ => change (hpk (set_dyn_dtree_dl a v)) with (hpk a)
  | |- hpk (set_dyn_dtree_fc ?a ?v) = _ => change (hpk (set_dyn_dtree_fc a v)) with (hpk a)
  | |- hpk (set_dyn_ltree_dl ?a ?v) = _ => change (hpk (set_dyn_ltree_dl a v)) with (hpk a)
  | |- hpk (set_dyn_ltree_fc ?a ?v) = _ => change (hpk (set_dyn_ltree_fc a v)) with (hpk a)
  | |- hpk (set_good_match ?a ?v) = _ => change (hpk (set_good_match a v)) with (hpk a)
  | |- hpk (set_hash_bits ?a ?v) = _ => change (hpk (set_hash_bits a v)) with (hpk a)
  | |- hpk (set_hash_mask ?a ?v) = _ => change (hpk (set_hash_mask a v)) with (hpk a)
  | |- hpk (set_hash_shift ?a ?v) = _ => change (hpk (set_hash_shift a v)) with (hpk a)
  | |- hpk (set_head ?a ?v) = _ => change (hpk (set_head a v)) with (hpk a)
  | |- hpk (set_heap ?a ?v) = _ => change (hpk (set_heap a v)) with (hpk a)
  | |- hpk (set_heap_len ?a ?v) = _ => change (hpk (set_heap_len a v)) with (hpk a)
  | |- hpk (set_heap_max ?a ?v) = _ => change (hpk (set_heap_max a v)) with (hpk a)
  | |- hpk (set_high_water ?a ?v) = _ => change (hpk (set_high_water a v)) with (hpk a)
  | |- hpk (set_ins_h ?a ?v) = _ => change (hpk (set_ins_h a v)) with (hpk a)
  | |- hpk (set_insert ?a ?v) = _ => change (hpk (set_insert a v)) with (hpk a)
  | |- hpk (set_l_max_code ?a ?v) = _ => change (hpk (set_l_max_code a v)) with (hpk a)
  | |- hpk (set_last_flush ?a ?v) = _ => change (hpk (set_last_flush a v)) with (hpk a)
  | |- hpk (set_level ?a ?v) = _ => change (hpk (set_level a v)) with (hpk a)
  | |- hpk (set_lookahead ?a ?v) = _ => change (hpk (set_lookahead a v)) with (hpk a)
  | |- hpk (set_match_available ?a ?v) = _ => change (hpk (set_match_available a v)) with (hpk a)
  | |- hpk (set_match_length ?a ?v) = _ => change (hpk (set_match_length a v)) with (hpk a)
  | |- hpk (set_match_start ?a ?v) = _ => change (hpk (set_match_start a v)) with (hpk a)
  | |- hpk (set_matches ?a ?v) = _ => change (hpk (set_matches a v)) with (hpk a)
  | |- hpk (set_max_chain_length ?a ?v) = _ => change (hpk (set_max_chain_length a v)) with (hpk a)
  | |- hpk (set_max_lazy_match ?a ?v) = _ => change (hpk (set_max_lazy_match a v)) with (hpk a)
  | |- hpk (set_method ?a ?v) = _ => change (hpk (set_method a v)) with (hpk a)
  | |- hpk (set_nice_match ?a ?v) = _ => change (hpk (set_nice_match a v)) with (hpk a)
  | |- hpk (set_opt_len ?a ?v) = _ => change (hpk (set_opt_len a v)) with (hpk a)
  | |- hpk (set_pending ?a ?v) = _ => change (hpk (set_pending a v)) with (hpk a)
  | |- hpk (set_pending_buf ?a ?v) = _ => change (hpk (set_pending_buf a v)) with (hpk a)
  | |- hpk (set_pending_buf_size ?a ?v) = _ => change (hpk (set_pending_buf_size a v)) with (hpk a)
  | |- hpk (set_pending_out ?a ?v) = _ => change (hpk (set_pending_out a v)) with (hpk a)
  | |- hpk (set_prev ?a ?v) = _ => change (hpk (set_prev a v)) with (hpk a)
  | |- hpk (set_slid ?a ?v) = _ => change (hpk (set_slid a v)) with (hpk a)
  | |- hpk (set_prev_length ?a ?v) = _ => change (hpk (set_prev_length a v)) with (hpk a)
  | |- hpk (set_prev_match ?a ?v) = _ => change (hpk (set_prev_match a v)) with (hpk a)
  | |- hpk (set_static_len ?a ?v) = _ => change (hpk (set_static_len a v)) with (hpk a)
  | |- hpk (set_strategy ?a ?v) = _ => change (hpk (set_strategy a v)) with (hpk a)
  | |- hpk (set_strm ?a ?v) = _ => change (hpk (set_strm a v)) with (hpk a)
  | |- hpk (set_strstart ?a ?v) = _ => change (hpk (set_strstart a v)) with (hpk a)
  | |- hpk (set_sym_end ?a ?v) = _ => change (hpk (set_sym_end a v)) with (hpk a)
  | |- hpk (set_sym_next ?a ?v) = _ => change (hpk (set_sym_next a v)) with (hpk a)
  | |- hpk (set_w_bits ?a ?v) = _ => change (hpk (set_w_bits a v)) with (hpk a)
  | |- hpk (set_w_mask ?a ?v) = _ => change (hpk (set_w_mask a v)) with (hpk a)
  | |- hpk (set_window ?a ?v) = _ => change (hpk (set_window a v)) with (hpk a)
  | |- hpk (set_window_size ?a ?v) = _ => change (hpk (set_window_size a v)) with (hpk a)
  | |- hpk (put_byte ?a ?v) = _ => change (hpk (put_byte a v)) with (hpk a)
  | |- hpk (putShortMSB ?a ?v) = _ => change (hpk (putShortMSB a v)) with (hpk a)
  | |- hpk (set_tree_fc ?a ?v ?w) = _ => change (hpk (set_tree_fc a v w)) with (hpk a)
  | |- hpk (set_tree_dl ?a ?v ?w) = _ => change (hpk (set_tree_dl a v w)) with (hpk a)
  | |- hpk (set_max_code ?a ?v ?w) = _ => change (hpk (set_max_code a v w)) with (hpk a)
  | |- hpk (sym_buf_set ?a ?v ?w) = _ => change (hpk (sym_buf_set a v w)) with (hpk a)
  | |- hpk (set_Freq ?a ?v ?w ?x) = _ => change (hpk (set_Freq a v w x)) with (hpk a)
  | |- hpk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hpk_tr_flush_block a x0 x1 x2))
  | |- hpk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hpk_tr_stored_block a x0 x1 x2))
  | |- hpk (tr_align ?a ) = _ => apply (eq_trans (hpk_tr_align a ))
  | |- hpk (flush_pending ?a ) = _ => apply (eq_trans (hpk_flush_pending a ))
  | |- hpk (bi_flush ?a ) = _ => apply (eq_trans (hpk_bi_flush a ))
  | |- hpk (clear_hash ?a ) = _ => apply (eq_trans (hpk_clear_hash a ))
  | |- hpk (slide_hash ?a ) = _ => apply (eq_trans (hpk_slide_hash a ))
  | |- hpk (fill_window ?a ) = _ => apply (eq_trans (hpk_fill_window a ))
  | |- hpk (flush_block_only ?a ?x0) = _ => apply (eq_trans (hpk_flush_block_only a x0))
  | |- hpk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (hpk_tr_tally_lit a x0))
  | |- hpk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_tr_tally_dist a x0 x1))
  | |- hpk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (hpk_insert_string a x0))
  | |- hpk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_read_buf a x0 x1))
  | |- hpk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (hpk_longest_match a x0))
  | |- hpk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (hpk_fill_window_insert fu a x0))
  | |- hpk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (hpk_flush_block a x0))
  | |- hpk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (hpk_deflate_tail a x0))
  | |- hpk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (hpk_deflate_stored_used a x0))
  | |- hpk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (hpk_deflate_stored_fin a x0))
  | |- hpk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (hpk_deflate_stored_slide a x0))
  | |- hpk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_deflate_stored_loop fu a x0 x1))
  | |- hpk (match ?t with pair _ _ => _ end) = hpk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hhpk" in assert (H : hpk (fst t) = hpk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hpk (fst (match ?t with pair _ _ => _ end)) = hpk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hhpk" in assert (H : hpk (fst t) = hpk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hpk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (if ?c then _ else _) = _ => destruct c
  | |- hpk (fst (if ?c then _ else _)) = _ => destruct c
  | |- hpk ?y = hpk _ => is_var y; assumption
  end.
Ltac hpkgoE := repeat hpkgoE1.

Lemma hpk_deflate_stored_mid : forall s flush, hpk (fst (deflate_stored_mid s flush)) = hpk s.
Proof. intros. cbv beta delta [deflate_stored_mid]. hpkgoE. Qed.
Lemma hpk_deflate_stored : forall s flush, hpk (fst (deflate_stored s flush)) = hpk s.
Proof.
  intros. cbv beta delta [deflate_stored]. hpkgoE; apply (eq_trans (hpk_deflate_stored_mid _ _)); hpkgoE.
Qed.

Lemma hpk_deflate_fast_insert : forall f s, hpk (deflate_fast_insert f s) = hpk s.
Proof.
  induction f as [|f IH]; intros s; [reflexivity|]. cbn [deflate_fast_insert].
  hpkgoE; apply (eq_trans (IH _)); hpkgoE.
Qed.
Lemma hpk_deflate_slow_insert : forall f s mi, hpk (deflate_slow_insert f s mi) = hpk s.
Proof.
  induction f as [|f IH]; intros s mi; [reflexivity|]. cbn [deflate_slow_insert].
  hpkgoE; apply (eq_trans (IH _ _)); hpkgoE.
Qed.

Ltac hpkgoF1 :=
  lazymatch goal with
  | |- hpk ?x = hpk ?x => reflexivity
  | |- hpk (let x := ?t in @?E x) = hpk ?s0 =>
      first [ is_var t; change (hpk (E t) = hpk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hhpk" in assert (H : hpk t = hpk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hpk (fst (let x := ?t in @?E x)) = hpk ?s0 =>
      first [ is_var t; change (hpk (fst (E t)) = hpk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hhpk" in assert (H : hpk t = hpk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hpk (fst (?a, ?b)) = _ => change (hpk (fst (a, b))) with (hpk a)
  | |- hpk (set_bi_buf ?a ?v) = _ => change (hpk (set_bi_buf a v)) with (hpk a)
  | |- hpk (set_bi_valid ?a ?v) = _ => change (hpk (set_bi_valid a v)) with (hpk a)
  | |- hpk (set_bl_count ?a ?v) = _ => change (hpk (set_bl_count a v)) with (hpk a)
  | |- hpk (set_bl_max_code ?a ?v) = _ => change (hpk (set_bl_max_code a v)) with (hpk a)
  | |- hpk (set_bl_tree_dl ?a ?v) = _ => change (hpk (set_bl_tree_dl a v)) with (hpk a)
  | |- hpk (set_bl_tree_fc ?a ?v) = _ => change (hpk (set_bl_tree_fc a v)) with (hpk a)
  | |- hpk (set_block_start ?a ?v) = _ => change (hpk (set_block_start a v)) with (hpk a)
  | |- hpk (set_d_max_code ?a ?v) = _ => change (hpk (set_d_max_code a v)) with (hpk a)
  | |- hpk (set_depth ?a ?v) = _ => change (hpk (set_depth a v)) with (hpk a)
  | |- hpk (set_dyn_dtree_dl ?a ?v) = _ => change (hpk (set_dyn_dtree_dl a v)) with (hpk a)
  | |- hpk (set_dyn_dtree_fc ?a ?v) = _ => change (hpk (set_dyn_dtree_fc a v)) with (hpk a)
  | |- hpk (set_dyn_ltree_dl ?a ?v) = _ => change (hpk (set_dyn_ltree_dl a v)) with (hpk a)
  | |- hpk (set_dyn_ltree_fc ?a ?v) = _ => change (hpk (set_dyn_ltree_fc a v)) with (hpk a)
  | |- hpk (set_good_match ?a ?v) = _ => change (hpk (set_good_match a v)) with (hpk a)
  | |- hpk (set_hash_bits ?a ?v) = _ => change (hpk (set_hash_bits a v)) with (hpk a)
  | |- hpk (set_hash_mask ?a ?v) = _ => change (hpk (set_hash_mask a v)) with (hpk a)
  | |- hpk (set_hash_shift ?a ?v) = _ => change (hpk (set_hash_shift a v)) with (hpk a)
  | |- hpk (set_head ?a ?v) = _ => change (hpk (set_head a v)) with (hpk a)
  | |- hpk (set_heap ?a ?v) = _ => change (hpk (set_heap a v)) with (hpk a)
  | |- hpk (set_heap_len ?a ?v) = _ => change (hpk (set_heap_len a v)) with (hpk a)
  | |- hpk (set_heap_max ?a ?v) = _ => change (hpk (set_heap_max a v)) with (hpk a)
  | |- hpk (set_high_water ?a ?v) = _ => change (hpk (set_high_water a v)) with (hpk a)
  | |- hpk (set_ins_h ?a ?v) = _ => change (hpk (set_ins_h a v)) with (hpk a)
  | |- hpk (set_insert ?a ?v) = _ => change (hpk (set_insert a v)) with (hpk a)
  | |- hpk (set_l_max_code ?a ?v) = _ => change (hpk (set_l_max_code a v)) with (hpk a)
  | |- hpk (set_last_flush ?a ?v) = _ => change (hpk (set_last_flush a v)) with (hpk a)
  | |- hpk (set_level ?a ?v) = _ => change (hpk (set_level a v)) with (hpk a)
  | |- hpk (set_lookahead ?a ?v) = _ => change (hpk (set_lookahead a v)) with (hpk a)
  | |- hpk (set_match_available ?a ?v) = _ => change (hpk (set_match_available a v)) with (hpk a)
  | |- hpk (set_match_length ?a ?v) = _ => change (hpk (set_match_length a v)) with (hpk a)
  | |- hpk (set_match_start ?a ?v) = _ => change (hpk (set_match_start a v)) with (hpk a)
  | |- hpk (set_matches ?a ?v) = _ => change (hpk (set_matches a v)) with (hpk a)
  | |- hpk (set_max_chain_length ?a ?v) = _ => change (hpk (set_max_chain_length a v)) with (hpk a)
  | |- hpk (set_max_lazy_match ?a ?v) = _ => change (hpk (set_max_lazy_match a v)) with (hpk a)
  | |- hpk (set_method ?a ?v) = _ => change (hpk (set_method a v)) with (hpk a)
  | |- hpk (set_nice_match ?a ?v) = _ => change (hpk (set_nice_match a v)) with (hpk a)
  | |- hpk (set_opt_len ?a ?v) = _ => change (hpk (set_opt_len a v)) with (hpk a)
  | |- hpk (set_pending ?a ?v) = _ => change (hpk (set_pending a v)) with (hpk a)
  | |- hpk (set_pending_buf ?a ?v) = _ => change (hpk (set_pending_buf a v)) with (hpk a)
  | |- hpk (set_pending_buf_size ?a ?v) = _ => change (hpk (set_pending_buf_size a v)) with (hpk a)
  | |- hpk (set_pending_out ?a ?v) = _ => change (hpk (set_pending_out a v)) with (hpk a)
  | |- hpk (set_prev ?a ?v) = _ => change (hpk (set_prev a v)) with (hpk a)
  | |- hpk (set_slid ?a ?v) = _ => change (hpk (set_slid a v)) with (hpk a)
  | |- hpk (set_prev_length ?a ?v) = _ => change (hpk (set_prev_length a v)) with (hpk a)
  | |- hpk (set_prev_match ?a ?v) = _ => change (hpk (set_prev_match a v)) with (hpk a)
  | |- hpk (set_static_len ?a ?v) = _ => change (hpk (set_static_len a v)) with (hpk a)
  | |- hpk (set_strategy ?a ?v) = _ => change (hpk (set_strategy a v)) with (hpk a)
  | |- hpk (set_strm ?a ?v) = _ => change (hpk (set_strm a v)) with (hpk a)
  | |- hpk (set_strstart ?a ?v) = _ => change (hpk (set_strstart a v)) with (hpk a)
  | |- hpk (set_sym_end ?a ?v) = _ => change (hpk (set_sym_end a v)) with (hpk a)
  | |- hpk (set_sym_next ?a ?v) = _ => change (hpk (set_sym_next a v)) with (hpk a)
  | |- hpk (set_w_bits ?a ?v) = _ => change (hpk (set_w_bits a v)) with (hpk a)
  | |- hpk (set_w_mask ?a ?v) = _ => change (hpk (set_w_mask a v)) with (hpk a)
  | |- hpk (set_window ?a ?v) = _ => change (hpk (set_window a v)) with (hpk a)
  | |- hpk (set_window_size ?a ?v) = _ => change (hpk (set_window_size a v)) with (hpk a)
  | |- hpk (put_byte ?a ?v) = _ => change (hpk (put_byte a v)) with (hpk a)
  | |- hpk (putShortMSB ?a ?v) = _ => change (hpk (putShortMSB a v)) with (hpk a)
  | |- hpk (set_tree_fc ?a ?v ?w) = _ => change (hpk (set_tree_fc a v w)) with (hpk a)
  | |- hpk (set_tree_dl ?a ?v ?w) = _ => change (hpk (set_tree_dl a v w)) with (hpk a)
  | |- hpk (set_max_code ?a ?v ?w) = _ => change (hpk (set_max_code a v w)) with (hpk a)
  | |- hpk (sym_buf_set ?a ?v ?w) = _ => change (hpk (sym_buf_set a v w)) with (hpk a)
  | |- hpk (set_Freq ?a ?v ?w ?x) = _ => change (hpk (set_Freq a v w x)) with (hpk a)
  | |- hpk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hpk_tr_flush_block a x0 x1 x2))
  | |- hpk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hpk_tr_stored_block a x0 x1 x2))
  | |- hpk (tr_align ?a ) = _ => apply (eq_trans (hpk_tr_align a ))
  | |- hpk (flush_pending ?a ) = _ => apply (eq_trans (hpk_flush_pending a ))
  | |- hpk (bi_flush ?a ) = _ => apply (eq_trans (hpk_bi_flush a ))
  | |- hpk (clear_hash ?a ) = _ => apply (eq_trans (hpk_clear_hash a ))
  | |- hpk (slide_hash ?a ) = _ => apply (eq_trans (hpk_slide_hash a ))
  | |- hpk (fill_window ?a ) = _ => apply (eq_trans (hpk_fill_window a ))
  | |- hpk (flush_block_only ?a ?x0) = _ => apply (eq_trans (hpk_flush_block_only a x0))
  | |- hpk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (hpk_tr_tally_lit a x0))
  | |- hpk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_tr_tally_dist a x0 x1))
  | |- hpk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (hpk_insert_string a x0))
  | |- hpk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_read_buf a x0 x1))
  | |- hpk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (hpk_longest_match a x0))
  | |- hpk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (hpk_fill_window_insert fu a x0))
  | |- hpk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (hpk_flush_block a x0))
  | |- hpk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (hpk_deflate_tail a x0))
  | |- hpk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (hpk_deflate_stored_used a x0))
  | |- hpk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (hpk_deflate_stored_fin a x0))
  | |- hpk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (hpk_deflate_stored_slide a x0))
  | |- hpk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_deflate_stored_loop fu a x0 x1))
  | |- hpk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (hpk_deflate_fast_insert fu a))
  | |- hpk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (hpk_deflate_slow_insert fu a x0))
  | |- hpk (match ?t with pair _ _ => _ end) = hpk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hhpk" in assert (H : hpk (fst t) = hpk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hpk (fst (match ?t with pair _ _ => _ end)) = hpk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hhpk" in assert (H : hpk (fst t) = hpk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hpk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (if ?c then _ else _) = _ => destruct c
  | |- hpk (fst (if ?c then _ else _)) = _ => destruct c
  | |- hpk ?y = hpk _ => is_var y; assumption
  end.
Ltac hpkgoF := repeat hpkgoF1.

Lemma hpk_deflate_fast_body : forall s flush, hpk (fst (deflate_fast_body s flush)) = hpk s.
Proof. intros. cbv beta delta [deflate_fast_body]. hpkgoF. Qed.
Lemma hpk_deflate_slow_body : forall s flush, hpk (fst (deflate_slow_body s flush)) = hpk s.
Proof. intros. cbv beta delta [deflate_slow_body]. hpkgoF. Qed.
Lemma hpk_deflate_huff_body : forall s flush, hpk (fst (deflate_huff_body s flush)) = hpk s.
Proof. intros. cbv beta delta [deflate_huff_body]. hpkgoF. Qed.
Lemma hpk_deflate_rle_body : forall s flush, hpk (fst (deflate_rle_body s flush)) = hpk s.
Proof. intros. cbv beta delta [deflate_rle_body]. hpkgoF. Qed.

Lemma hpk_deflate_fast_loop : forall fuel s flush, hpk (fst (deflate_fast_loop fuel s flush)) = hpk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_fast_loop].
  pose proof (hpk_deflate_fast_body s flush) as X. destruct (deflate_fast_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma hpk_deflate_slow_loop : forall fuel s flush, hpk (fst (deflate_slow_loop fuel s flush)) = hpk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_slow_loop].
  pose proof (hpk_deflate_slow_body s flush) as X. destruct (deflate_slow_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma hpk_deflate_huff_loop : forall fuel s flush, hpk (fst (deflate_huff_loop fuel s flush)) = hpk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_huff_loop].
  pose proof (hpk_deflate_huff_body s flush) as X. destruct (deflate_huff_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma hpk_deflate_rle_loop : forall fuel s flush, hpk (fst (deflate_rle_loop fuel s flush)) = hpk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_rle_loop].
  pose proof (hpk_deflate_rle_body s flush) as X. destruct (deflate_rle_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.

Ltac hpkgoG1 :=
  lazymatch goal with
  | |- hpk ?x = hpk ?x => reflexivity
  | |- hpk (let x := ?t in @?E x) = hpk ?s0 =>
      first [ is_var t; change (hpk (E t) = hpk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hhpk" in assert (H : hpk t = hpk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hpk (fst (let x := ?t in @?E x)) = hpk ?s0 =>
      first [ is_var t; change (hpk (fst (E t)) = hpk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hhpk" in assert (H : hpk t = hpk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hpk (fst (?a, ?b)) = _ => change (hpk (fst (a, b))) with (hpk a)
  | |- hpk (set_bi_buf ?a ?v) = _ => change (hpk (set_bi_buf a v)) with (hpk a)
  | |- hpk (set_bi_valid ?a ?v) = _ => change (hpk (set_bi_valid a v)) with (hpk a)
  | |- hpk (set_bl_count ?a ?v) = _ => change (hpk (set_bl_count a v)) with (hpk a)
  | |- hpk (set_bl_max_code ?a ?v) = _ => change (hpk (set_bl_max_code a v)) with (hpk a)
  | |- hpk (set_bl_tree_dl ?a ?v) = _ => change (hpk (set_bl_tree_dl a v)) with (hpk a)
  | |- hpk (set_bl_tree_fc ?a ?v) = _ => change (hpk (set_bl_tree_fc a v)) with (hpk a)
  | |- hpk (set_block_start ?a ?v) = _ => change (hpk (set_block_start a v)) with (hpk a)
  | |- hpk (set_d_max_code ?a ?v) = _ => change (hpk (set_d_max_code a v)) with (hpk a)
  | |- hpk (set_depth ?a ?v) = _ => change (hpk (set_depth a v)) with (hpk a)
  | |- hpk (set_dyn_dtree_dl ?a ?v) = _ => change (hpk (set_dyn_dtree_dl a v)) with (hpk a)
  | |- hpk (set_dyn_dtree_fc ?a ?v) = _ => change (hpk (set_dyn_dtree_fc a v)) with (hpk a)
  | |- hpk (set_dyn_ltree_dl ?a ?v) = _ => change (hpk (set_dyn_ltree_dl a v)) with (hpk a)
  | |- hpk (set_dyn_ltree_fc ?a ?v) = _ => change (hpk (set_dyn_ltree_fc a v)) with (hpk a)
  | |- hpk (set_good_match ?a ?v) = _ => change (hpk (set_good_match a v)) with (hpk a)
  | |- hpk (set_hash_bits ?a ?v) = _ => change (hpk (set_hash_bits a v)) with (hpk a)
  | |- hpk (set_hash_mask ?a ?v) = _ => change (hpk (set_hash_mask a v)) with (hpk a)
  | |- hpk (set_hash_shift ?a ?v) = _ => change (hpk (set_hash_shift a v)) with (hpk a)
  | |- hpk (set_head ?a ?v) = _ => change (hpk (set_head a v)) with (hpk a)
  | |- hpk (set_heap ?a ?v) = _ => change (hpk (set_heap a v)) with (hpk a)
  | |- hpk (set_heap_len ?a ?v) = _ => change (hpk (set_heap_len a v)) with (hpk a)
  | |- hpk (set_heap_max ?a ?v) = _ => change (hpk (set_heap_max a v)) with (hpk a)
  | |- hpk (set_high_water ?a ?v) = _ => change (hpk (set_high_water a v)) with (hpk a)
  | |- hpk (set_ins_h ?a ?v) = _ => change (hpk (set_ins_h a v)) with (hpk a)
  | |- hpk (set_insert ?a ?v) = _ => change (hpk (set_insert a v)) with (hpk a)
  | |- hpk (set_l_max_code ?a ?v) = _ => change (hpk (set_l_max_code a v)) with (hpk a)
  | |- hpk (set_last_flush ?a ?v) = _ => change (hpk (set_last_flush a v)) with (hpk a)
  | |- hpk (set_level ?a ?v) = _ => change (hpk (set_level a v)) with (hpk a)
  | |- hpk (set_lookahead ?a ?v) = _ => change (hpk (set_lookahead a v)) with (hpk a)
  | |- hpk (set_match_available ?a ?v) = _ => change (hpk (set_match_available a v)) with (hpk a)
  | |- hpk (set_match_length ?a ?v) = _ => change (hpk (set_match_length a v)) with (hpk a)
  | |- hpk (set_match_start ?a ?v) = _ => change (hpk (set_match_start a v)) with (hpk a)
  | |- hpk (set_matches ?a ?v) = _ => change (hpk (set_matches a v)) with (hpk a)
  | |- hpk (set_max_chain_length ?a ?v) = _ => change (hpk (set_max_chain_length a v)) with (hpk a)
  | |- hpk (set_max_lazy_match ?a ?v) = _ => change (hpk (set_max_lazy_match a v)) with (hpk a)
  | |- hpk (set_method ?a ?v) = _ => change (hpk (set_method a v)) with (hpk a)
  | |- hpk (set_nice_match ?a ?v) = _ => change (hpk (set_nice_match a v)) with (hpk a)
  | |- hpk (set_opt_len ?a ?v) = _ => change (hpk (set_opt_len a v)) with (hpk a)
  | |- hpk (set_pending ?a ?v) = _ => change (hpk (set_pending a v)) with (hpk a)
  | |- hpk (set_pending_buf ?a ?v) = _ => change (hpk (set_pending_buf a v)) with (hpk a)
  | |- hpk (set_pending_buf_size ?a ?v) = _ => change (hpk (set_pending_buf_size a v)) with (hpk a)
  | |- hpk (set_pending_out ?a ?v) = _ => change (hpk (set_pending_out a v)) with (hpk a)
  | |- hpk (set_prev ?a ?v) = _ => change (hpk (set_prev a v)) with (hpk a)
  | |- hpk (set_slid ?a ?v) = _ => change (hpk (set_slid a v)) with (hpk a)
  | |- hpk (set_prev_length ?a ?v) = _ => change (hpk (set_prev_length a v)) with (hpk a)
  | |- hpk (set_prev_match ?a ?v) = _ => change (hpk (set_prev_match a v)) with (hpk a)
  | |- hpk (set_static_len ?a ?v) = _ => change (hpk (set_static_len a v)) with (hpk a)
  | |- hpk (set_strategy ?a ?v) = _ => change (hpk (set_strategy a v)) with (hpk a)
  | |- hpk (set_strm ?a ?v) = _ => change (hpk (set_strm a v)) with (hpk a)
  | |- hpk (set_strstart ?a ?v) = _ => change (hpk (set_strstart a v)) with (hpk a)
  | |- hpk (set_sym_end ?a ?v) = _ => change (hpk (set_sym_end a v)) with (hpk a)
  | |- hpk (set_sym_next ?a ?v) = _ => change (hpk (set_sym_next a v)) with (hpk a)
  | |- hpk (set_w_bits ?a ?v) = _ => change (hpk (set_w_bits a v)) with (hpk a)
  | |- hpk (set_w_mask ?a ?v) = _ => change (hpk (set_w_mask a v)) with (hpk a)
  | |- hpk (set_window ?a ?v) = _ => change (hpk (set_window a v)) with (hpk a)
  | |- hpk (set_window_size ?a ?v) = _ => change (hpk (set_window_size a v)) with (hpk a)
  | |- hpk (put_byte ?a ?v) = _ => change (hpk (put_byte a v)) with (hpk a)
  | |- hpk (putShortMSB ?a ?v) = _ => change (hpk (putShortMSB a v)) with (hpk a)
  | |- hpk (set_tree_fc ?a ?v ?w) = _ => change (hpk (set_tree_fc a v w)) with (hpk a)
  | |- hpk (set_tree_dl ?a ?v ?w) = _ => change (hpk (set_tree_dl a v w)) with (hpk a)
  | |- hpk (set_max_code ?a ?v ?w) = _ => change (hpk (set_max_code a v w)) with (hpk a)
  | |- hpk (sym_buf_set ?a ?v ?w) = _ => change (hpk (sym_buf_set a v w)) with (hpk a)
  | |- hpk (set_Freq ?a ?v ?w ?x) = _ => change (hpk (set_Freq a v w x)) with (hpk a)
  | |- hpk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hpk_tr_flush_block a x0 x1 x2))
  | |- hpk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hpk_tr_stored_block a x0 x1 x2))
  | |- hpk (tr_align ?a ) = _ => apply (eq_trans (hpk_tr_align a ))
  | |- hpk (flush_pending ?a ) = _ => apply (eq_trans (hpk_flush_pending a ))
  | |- hpk (bi_flush ?a ) = _ => apply (eq_trans (hpk_bi_flush a ))
  | |- hpk (clear_hash ?a ) = _ => apply (eq_trans (hpk_clear_hash a ))
  | |- hpk (slide_hash ?a ) = _ => apply (eq_trans (hpk_slide_hash a ))
  | |- hpk (fill_window ?a ) = _ => apply (eq_trans (hpk_fill_window a ))
  | |- hpk (flush_block_only ?a ?x0) = _ => apply (eq_trans (hpk_flush_block_only a x0))
  | |- hpk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (hpk_tr_tally_lit a x0))
  | |- hpk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_tr_tally_dist a x0 x1))
  | |- hpk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (hpk_insert_string a x0))
  | |- hpk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_read_buf a x0 x1))
  | |- hpk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (hpk_longest_match a x0))
  | |- hpk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (hpk_fill_window_insert fu a x0))
  | |- hpk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (hpk_flush_block a x0))
  | |- hpk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (hpk_deflate_tail a x0))
  | |- hpk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (hpk_deflate_stored_used a x0))
  | |- hpk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (hpk_deflate_stored_fin a x0))
  | |- hpk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (hpk_deflate_stored_slide a x0))
  | |- hpk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (hpk_deflate_stored_loop fu a x0 x1))
  | |- hpk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (hpk_deflate_fast_insert fu a))
  | |- hpk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (hpk_deflate_slow_insert fu a x0))
  | |- hpk (fst (deflate_fast_loop ?fu ?a ?x0)) = _ => apply (eq_trans (hpk_deflate_fast_loop fu a x0))
  | |- hpk (fst (deflate_slow_loop ?fu ?a ?x0)) = _ => apply (eq_trans (hpk_deflate_slow_loop fu a x0))
  | |- hpk (fst (deflate_huff_loop ?fu ?a ?x0)) = _ => apply (eq_trans (hpk_deflate_huff_loop fu a x0))
  | |- hpk (fst (deflate_rle_loop ?fu ?a ?x0)) = _ => apply (eq_trans (hpk_deflate_rle_loop fu a x0))
  | |- hpk (fst (deflate_stored ?a ?x0)) = _ => apply (eq_trans (hpk_deflate_stored a x0))
  | |- hpk (match ?t with pair _ _ => _ end) = hpk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hhpk" in assert (H : hpk (fst t) = hpk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hpk (fst (match ?t with pair _ _ => _ end)) = hpk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hhpk" in assert (H : hpk (fst t) = hpk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hpk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- hpk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- hpk (if ?c then _ else _) = _ => destruct c
  | |- hpk (fst (if ?c then _ else _)) = _ => destruct c
  | |- hpk ?y = hpk _ => is_var y; assumption
  end.
Ltac hpkgoG := repeat hpkgoG1.

Lemma hpk_deflate_fast : forall s flush, hpk (fst (deflate_fast s flush)) = hpk s.
Proof. intros. cbv beta delta [deflate_fast]. hpkgoG. Qed.
Lemma hpk_deflate_slow : forall s flush, hpk (fst (deflate_slow s flush)) = hpk s.
Proof. intros. cbv beta delta [deflate_slow]. hpkgoG. Qed.
Lemma hpk_deflate_huff : forall s flush, hpk (fst (deflate_huff s flush)) = hpk s.
Proof. intros. cbv beta delta [deflate_huff]. hpkgoG. Qed.
Lemma hpk_deflate_rle : forall s flush, hpk (fst (deflate_rle s flush)) = hpk s.
Proof. intros. cbv beta delta [deflate_rle]. hpkgoG. Qed.
Lemma hpk_run_compress_func : forall s flush, hpk (fst (run_compress_func s flush)) = hpk s.
Proof.
  intros. cbv beta delta [run_compress_func].
  destruct (_ =? 0); [apply hpk_deflate_stored|]. destruct (_ =? _); [apply hpk_deflate_huff|].
  destruct (_ =? _); [apply hpk_deflate_rle|]. destruct (_ <=? _); [apply hpk_deflate_fast | apply hpk_deflate_slow].
Qed.
Lemma hpk_err_return : forall s e, hpk (fst (err_return s e)) = hpk s.
Proof. reflexivity. Qed.
