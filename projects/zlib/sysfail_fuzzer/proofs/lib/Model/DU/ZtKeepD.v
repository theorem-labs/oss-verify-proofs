(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate ZtKeepD to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/DeflInvWk.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import RefDeflatePost.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition gzk (s : deflate_state) : Z := ds_gzhead s.

Lemma gzk_kp : forall a b, kproj a = kproj b -> gzk a = gzk b.
Proof. intros a b K. unfold gzk. exact (kp_gzhead b a K). Qed.
 

 
Lemma gzk_tr_tally_lit : forall s c, gzk (fst (tr_tally_lit s c)) = gzk s.
Proof. intros s c. rewrite (gzk_kp _ _ (kp_tr_tally_lit s c)). reflexivity. Qed.
Lemma gzk_tr_tally_dist : forall s d l, gzk (fst (tr_tally_dist s d l)) = gzk s.
Proof. intros s d l. rewrite (gzk_kp _ _ (kp_tr_tally_dist s d l)). reflexivity. Qed.
Lemma gzk_tr_flush_block : forall s buf len last, gzk (tr_flush_block s buf len last) = gzk s.
Proof. intros. exact (gzk_kp _ _ (kp_tr_flush_block s buf len last)). Qed.
Lemma gzk_tr_stored_block : forall s buf len last, gzk (tr_stored_block s buf len last) = gzk s.
Proof. intros. exact (gzk_kp _ _ (kp_tr_stored_block s buf len last)). Qed.
Lemma gzk_tr_align : forall s, gzk (tr_align s) = gzk s.
Proof. intros. exact (gzk_kp _ _ (kp_tr_align s)). Qed.
Lemma gzk_bi_flush : forall s, gzk (bi_flush s) = gzk s.
Proof. intros. unfold bi_flush, put_short. destruct (_ =? _); [reflexivity|]. destruct (_ <=? _); reflexivity. Qed.
Lemma gzk_flush_pending : forall s, gzk (flush_pending s) = gzk s.
Proof.
  intros. unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (_ =? 0); [apply gzk_bi_flush|]. rewrite <- (gzk_bi_flush s). destruct (_ =? 0); reflexivity.
Qed.


Ltac gzkgoA1 :=
  lazymatch goal with
  | |- gzk ?x = gzk ?x => reflexivity
  | |- gzk (let x := ?t in @?E x) = gzk ?s0 =>
      first [ is_var t; change (gzk (E t) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (let x := ?t in @?E x)) = gzk ?s0 =>
      first [ is_var t; change (gzk (fst (E t)) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (?a, ?b)) = _ => change (gzk (fst (a, b))) with (gzk a)
  | |- gzk (set_bi_buf ?a ?v) = _ => change (gzk (set_bi_buf a v)) with (gzk a)
  | |- gzk (set_bi_valid ?a ?v) = _ => change (gzk (set_bi_valid a v)) with (gzk a)
  | |- gzk (set_bl_count ?a ?v) = _ => change (gzk (set_bl_count a v)) with (gzk a)
  | |- gzk (set_bl_max_code ?a ?v) = _ => change (gzk (set_bl_max_code a v)) with (gzk a)
  | |- gzk (set_bl_tree_dl ?a ?v) = _ => change (gzk (set_bl_tree_dl a v)) with (gzk a)
  | |- gzk (set_bl_tree_fc ?a ?v) = _ => change (gzk (set_bl_tree_fc a v)) with (gzk a)
  | |- gzk (set_block_start ?a ?v) = _ => change (gzk (set_block_start a v)) with (gzk a)
  | |- gzk (set_d_max_code ?a ?v) = _ => change (gzk (set_d_max_code a v)) with (gzk a)
  | |- gzk (set_depth ?a ?v) = _ => change (gzk (set_depth a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_dl ?a ?v) = _ => change (gzk (set_dyn_dtree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_fc ?a ?v) = _ => change (gzk (set_dyn_dtree_fc a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_dl ?a ?v) = _ => change (gzk (set_dyn_ltree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_fc ?a ?v) = _ => change (gzk (set_dyn_ltree_fc a v)) with (gzk a)
  | |- gzk (set_good_match ?a ?v) = _ => change (gzk (set_good_match a v)) with (gzk a)
  | |- gzk (set_gzindex ?a ?v) = _ => change (gzk (set_gzindex a v)) with (gzk a)
  | |- gzk (set_hash_bits ?a ?v) = _ => change (gzk (set_hash_bits a v)) with (gzk a)
  | |- gzk (set_hash_mask ?a ?v) = _ => change (gzk (set_hash_mask a v)) with (gzk a)
  | |- gzk (set_hash_shift ?a ?v) = _ => change (gzk (set_hash_shift a v)) with (gzk a)
  | |- gzk (set_head ?a ?v) = _ => change (gzk (set_head a v)) with (gzk a)
  | |- gzk (set_heap ?a ?v) = _ => change (gzk (set_heap a v)) with (gzk a)
  | |- gzk (set_heap_len ?a ?v) = _ => change (gzk (set_heap_len a v)) with (gzk a)
  | |- gzk (set_heap_max ?a ?v) = _ => change (gzk (set_heap_max a v)) with (gzk a)
  | |- gzk (set_high_water ?a ?v) = _ => change (gzk (set_high_water a v)) with (gzk a)
  | |- gzk (set_ins_h ?a ?v) = _ => change (gzk (set_ins_h a v)) with (gzk a)
  | |- gzk (set_insert ?a ?v) = _ => change (gzk (set_insert a v)) with (gzk a)
  | |- gzk (set_l_max_code ?a ?v) = _ => change (gzk (set_l_max_code a v)) with (gzk a)
  | |- gzk (set_last_flush ?a ?v) = _ => change (gzk (set_last_flush a v)) with (gzk a)
  | |- gzk (set_level ?a ?v) = _ => change (gzk (set_level a v)) with (gzk a)
  | |- gzk (set_lookahead ?a ?v) = _ => change (gzk (set_lookahead a v)) with (gzk a)
  | |- gzk (set_match_available ?a ?v) = _ => change (gzk (set_match_available a v)) with (gzk a)
  | |- gzk (set_match_length ?a ?v) = _ => change (gzk (set_match_length a v)) with (gzk a)
  | |- gzk (set_match_start ?a ?v) = _ => change (gzk (set_match_start a v)) with (gzk a)
  | |- gzk (set_matches ?a ?v) = _ => change (gzk (set_matches a v)) with (gzk a)
  | |- gzk (set_max_chain_length ?a ?v) = _ => change (gzk (set_max_chain_length a v)) with (gzk a)
  | |- gzk (set_max_lazy_match ?a ?v) = _ => change (gzk (set_max_lazy_match a v)) with (gzk a)
  | |- gzk (set_method ?a ?v) = _ => change (gzk (set_method a v)) with (gzk a)
  | |- gzk (set_nice_match ?a ?v) = _ => change (gzk (set_nice_match a v)) with (gzk a)
  | |- gzk (set_opt_len ?a ?v) = _ => change (gzk (set_opt_len a v)) with (gzk a)
  | |- gzk (set_pending ?a ?v) = _ => change (gzk (set_pending a v)) with (gzk a)
  | |- gzk (set_pending_buf ?a ?v) = _ => change (gzk (set_pending_buf a v)) with (gzk a)
  | |- gzk (set_pending_buf_size ?a ?v) = _ => change (gzk (set_pending_buf_size a v)) with (gzk a)
  | |- gzk (set_pending_out ?a ?v) = _ => change (gzk (set_pending_out a v)) with (gzk a)
  | |- gzk (set_prev ?a ?v) = _ => change (gzk (set_prev a v)) with (gzk a)
  | |- gzk (set_slid ?a ?v) = _ => change (gzk (set_slid a v)) with (gzk a)
  | |- gzk (set_prev_length ?a ?v) = _ => change (gzk (set_prev_length a v)) with (gzk a)
  | |- gzk (set_prev_match ?a ?v) = _ => change (gzk (set_prev_match a v)) with (gzk a)
  | |- gzk (set_static_len ?a ?v) = _ => change (gzk (set_static_len a v)) with (gzk a)
  | |- gzk (set_status ?a ?v) = _ => change (gzk (set_status a v)) with (gzk a)
  | |- gzk (set_strategy ?a ?v) = _ => change (gzk (set_strategy a v)) with (gzk a)
  | |- gzk (set_strm ?a ?v) = _ => change (gzk (set_strm a v)) with (gzk a)
  | |- gzk (set_strstart ?a ?v) = _ => change (gzk (set_strstart a v)) with (gzk a)
  | |- gzk (set_sym_end ?a ?v) = _ => change (gzk (set_sym_end a v)) with (gzk a)
  | |- gzk (set_sym_next ?a ?v) = _ => change (gzk (set_sym_next a v)) with (gzk a)
  | |- gzk (set_w_bits ?a ?v) = _ => change (gzk (set_w_bits a v)) with (gzk a)
  | |- gzk (set_w_mask ?a ?v) = _ => change (gzk (set_w_mask a v)) with (gzk a)
  | |- gzk (set_window ?a ?v) = _ => change (gzk (set_window a v)) with (gzk a)
  | |- gzk (set_window_size ?a ?v) = _ => change (gzk (set_window_size a v)) with (gzk a)
  | |- gzk (set_wrap ?a ?v) = _ => change (gzk (set_wrap a v)) with (gzk a)
  | |- gzk (put_byte ?a ?v) = _ => change (gzk (put_byte a v)) with (gzk a)
  | |- gzk (putShortMSB ?a ?v) = _ => change (gzk (putShortMSB a v)) with (gzk a)
  | |- gzk (set_tree_fc ?a ?v ?w) = _ => change (gzk (set_tree_fc a v w)) with (gzk a)
  | |- gzk (set_tree_dl ?a ?v ?w) = _ => change (gzk (set_tree_dl a v w)) with (gzk a)
  | |- gzk (set_max_code ?a ?v ?w) = _ => change (gzk (set_max_code a v w)) with (gzk a)
  | |- gzk (sym_buf_set ?a ?v ?w) = _ => change (gzk (sym_buf_set a v w)) with (gzk a)
  | |- gzk (set_Freq ?a ?v ?w ?x) = _ => change (gzk (set_Freq a v w x)) with (gzk a)
  | |- gzk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_flush_block a x0 x1 x2))
  | |- gzk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_stored_block a x0 x1 x2))
  | |- gzk (tr_align ?a ) = _ => apply (eq_trans (gzk_tr_align a ))
  | |- gzk (flush_pending ?a ) = _ => apply (eq_trans (gzk_flush_pending a ))
  | |- gzk (bi_flush ?a ) = _ => apply (eq_trans (gzk_bi_flush a ))
  | |- gzk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (gzk_tr_tally_lit a x0))
  | |- gzk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_tr_tally_dist a x0 x1))
  | |- gzk (match ?t with pair _ _ => _ end) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (fst (match ?t with pair _ _ => _ end)) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (if ?c then _ else _) = _ => destruct c
  | |- gzk (fst (if ?c then _ else _)) = _ => destruct c
  | |- gzk ?y = gzk _ => is_var y; assumption
  end.
Ltac gzkgoA := repeat gzkgoA1.

 
 
 

Lemma gzk_insert_string : forall s str, gzk (fst (insert_string s str)) = gzk s.
Proof. intros. cbv beta delta [insert_string]. gzkgoA. Qed.
Lemma gzk_clear_hash : forall s, gzk (clear_hash s) = gzk s.
Proof. intros. cbv beta delta [clear_hash]. gzkgoA. Qed.
Lemma gzk_slide_hash : forall s, gzk (slide_hash s) = gzk s.
Proof. intros. cbv beta delta [slide_hash]. gzkgoA. Qed.
Lemma gzk_read_buf : forall s dst size, gzk (fst (read_buf s dst size)) = gzk s.
Proof. intros. cbv beta delta [read_buf]. gzkgoA. Qed.
Lemma gzk_fill_window_insert : forall f s str, gzk (fill_window_insert f s str) = gzk s.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|]. cbn [fill_window_insert].
  gzkgoA; apply (eq_trans (IH _ _)); gzkgoA.
Qed.

Ltac gzkgoB1 :=
  lazymatch goal with
  | |- gzk ?x = gzk ?x => reflexivity
  | |- gzk (let x := ?t in @?E x) = gzk ?s0 =>
      first [ is_var t; change (gzk (E t) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (let x := ?t in @?E x)) = gzk ?s0 =>
      first [ is_var t; change (gzk (fst (E t)) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (?a, ?b)) = _ => change (gzk (fst (a, b))) with (gzk a)
  | |- gzk (set_bi_buf ?a ?v) = _ => change (gzk (set_bi_buf a v)) with (gzk a)
  | |- gzk (set_bi_valid ?a ?v) = _ => change (gzk (set_bi_valid a v)) with (gzk a)
  | |- gzk (set_bl_count ?a ?v) = _ => change (gzk (set_bl_count a v)) with (gzk a)
  | |- gzk (set_bl_max_code ?a ?v) = _ => change (gzk (set_bl_max_code a v)) with (gzk a)
  | |- gzk (set_bl_tree_dl ?a ?v) = _ => change (gzk (set_bl_tree_dl a v)) with (gzk a)
  | |- gzk (set_bl_tree_fc ?a ?v) = _ => change (gzk (set_bl_tree_fc a v)) with (gzk a)
  | |- gzk (set_block_start ?a ?v) = _ => change (gzk (set_block_start a v)) with (gzk a)
  | |- gzk (set_d_max_code ?a ?v) = _ => change (gzk (set_d_max_code a v)) with (gzk a)
  | |- gzk (set_depth ?a ?v) = _ => change (gzk (set_depth a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_dl ?a ?v) = _ => change (gzk (set_dyn_dtree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_fc ?a ?v) = _ => change (gzk (set_dyn_dtree_fc a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_dl ?a ?v) = _ => change (gzk (set_dyn_ltree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_fc ?a ?v) = _ => change (gzk (set_dyn_ltree_fc a v)) with (gzk a)
  | |- gzk (set_good_match ?a ?v) = _ => change (gzk (set_good_match a v)) with (gzk a)
  | |- gzk (set_gzindex ?a ?v) = _ => change (gzk (set_gzindex a v)) with (gzk a)
  | |- gzk (set_hash_bits ?a ?v) = _ => change (gzk (set_hash_bits a v)) with (gzk a)
  | |- gzk (set_hash_mask ?a ?v) = _ => change (gzk (set_hash_mask a v)) with (gzk a)
  | |- gzk (set_hash_shift ?a ?v) = _ => change (gzk (set_hash_shift a v)) with (gzk a)
  | |- gzk (set_head ?a ?v) = _ => change (gzk (set_head a v)) with (gzk a)
  | |- gzk (set_heap ?a ?v) = _ => change (gzk (set_heap a v)) with (gzk a)
  | |- gzk (set_heap_len ?a ?v) = _ => change (gzk (set_heap_len a v)) with (gzk a)
  | |- gzk (set_heap_max ?a ?v) = _ => change (gzk (set_heap_max a v)) with (gzk a)
  | |- gzk (set_high_water ?a ?v) = _ => change (gzk (set_high_water a v)) with (gzk a)
  | |- gzk (set_ins_h ?a ?v) = _ => change (gzk (set_ins_h a v)) with (gzk a)
  | |- gzk (set_insert ?a ?v) = _ => change (gzk (set_insert a v)) with (gzk a)
  | |- gzk (set_l_max_code ?a ?v) = _ => change (gzk (set_l_max_code a v)) with (gzk a)
  | |- gzk (set_last_flush ?a ?v) = _ => change (gzk (set_last_flush a v)) with (gzk a)
  | |- gzk (set_level ?a ?v) = _ => change (gzk (set_level a v)) with (gzk a)
  | |- gzk (set_lookahead ?a ?v) = _ => change (gzk (set_lookahead a v)) with (gzk a)
  | |- gzk (set_match_available ?a ?v) = _ => change (gzk (set_match_available a v)) with (gzk a)
  | |- gzk (set_match_length ?a ?v) = _ => change (gzk (set_match_length a v)) with (gzk a)
  | |- gzk (set_match_start ?a ?v) = _ => change (gzk (set_match_start a v)) with (gzk a)
  | |- gzk (set_matches ?a ?v) = _ => change (gzk (set_matches a v)) with (gzk a)
  | |- gzk (set_max_chain_length ?a ?v) = _ => change (gzk (set_max_chain_length a v)) with (gzk a)
  | |- gzk (set_max_lazy_match ?a ?v) = _ => change (gzk (set_max_lazy_match a v)) with (gzk a)
  | |- gzk (set_method ?a ?v) = _ => change (gzk (set_method a v)) with (gzk a)
  | |- gzk (set_nice_match ?a ?v) = _ => change (gzk (set_nice_match a v)) with (gzk a)
  | |- gzk (set_opt_len ?a ?v) = _ => change (gzk (set_opt_len a v)) with (gzk a)
  | |- gzk (set_pending ?a ?v) = _ => change (gzk (set_pending a v)) with (gzk a)
  | |- gzk (set_pending_buf ?a ?v) = _ => change (gzk (set_pending_buf a v)) with (gzk a)
  | |- gzk (set_pending_buf_size ?a ?v) = _ => change (gzk (set_pending_buf_size a v)) with (gzk a)
  | |- gzk (set_pending_out ?a ?v) = _ => change (gzk (set_pending_out a v)) with (gzk a)
  | |- gzk (set_prev ?a ?v) = _ => change (gzk (set_prev a v)) with (gzk a)
  | |- gzk (set_slid ?a ?v) = _ => change (gzk (set_slid a v)) with (gzk a)
  | |- gzk (set_prev_length ?a ?v) = _ => change (gzk (set_prev_length a v)) with (gzk a)
  | |- gzk (set_prev_match ?a ?v) = _ => change (gzk (set_prev_match a v)) with (gzk a)
  | |- gzk (set_static_len ?a ?v) = _ => change (gzk (set_static_len a v)) with (gzk a)
  | |- gzk (set_status ?a ?v) = _ => change (gzk (set_status a v)) with (gzk a)
  | |- gzk (set_strategy ?a ?v) = _ => change (gzk (set_strategy a v)) with (gzk a)
  | |- gzk (set_strm ?a ?v) = _ => change (gzk (set_strm a v)) with (gzk a)
  | |- gzk (set_strstart ?a ?v) = _ => change (gzk (set_strstart a v)) with (gzk a)
  | |- gzk (set_sym_end ?a ?v) = _ => change (gzk (set_sym_end a v)) with (gzk a)
  | |- gzk (set_sym_next ?a ?v) = _ => change (gzk (set_sym_next a v)) with (gzk a)
  | |- gzk (set_w_bits ?a ?v) = _ => change (gzk (set_w_bits a v)) with (gzk a)
  | |- gzk (set_w_mask ?a ?v) = _ => change (gzk (set_w_mask a v)) with (gzk a)
  | |- gzk (set_window ?a ?v) = _ => change (gzk (set_window a v)) with (gzk a)
  | |- gzk (set_window_size ?a ?v) = _ => change (gzk (set_window_size a v)) with (gzk a)
  | |- gzk (set_wrap ?a ?v) = _ => change (gzk (set_wrap a v)) with (gzk a)
  | |- gzk (put_byte ?a ?v) = _ => change (gzk (put_byte a v)) with (gzk a)
  | |- gzk (putShortMSB ?a ?v) = _ => change (gzk (putShortMSB a v)) with (gzk a)
  | |- gzk (set_tree_fc ?a ?v ?w) = _ => change (gzk (set_tree_fc a v w)) with (gzk a)
  | |- gzk (set_tree_dl ?a ?v ?w) = _ => change (gzk (set_tree_dl a v w)) with (gzk a)
  | |- gzk (set_max_code ?a ?v ?w) = _ => change (gzk (set_max_code a v w)) with (gzk a)
  | |- gzk (sym_buf_set ?a ?v ?w) = _ => change (gzk (sym_buf_set a v w)) with (gzk a)
  | |- gzk (set_Freq ?a ?v ?w ?x) = _ => change (gzk (set_Freq a v w x)) with (gzk a)
  | |- gzk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_flush_block a x0 x1 x2))
  | |- gzk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_stored_block a x0 x1 x2))
  | |- gzk (tr_align ?a ) = _ => apply (eq_trans (gzk_tr_align a ))
  | |- gzk (flush_pending ?a ) = _ => apply (eq_trans (gzk_flush_pending a ))
  | |- gzk (bi_flush ?a ) = _ => apply (eq_trans (gzk_bi_flush a ))
  | |- gzk (clear_hash ?a ) = _ => apply (eq_trans (gzk_clear_hash a ))
  | |- gzk (slide_hash ?a ) = _ => apply (eq_trans (gzk_slide_hash a ))
  | |- gzk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (gzk_tr_tally_lit a x0))
  | |- gzk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_tr_tally_dist a x0 x1))
  | |- gzk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (gzk_insert_string a x0))
  | |- gzk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_read_buf a x0 x1))
  | |- gzk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (gzk_fill_window_insert fu a x0))
  | |- gzk (match ?t with pair _ _ => _ end) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (fst (match ?t with pair _ _ => _ end)) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (if ?c then _ else _) = _ => destruct c
  | |- gzk (fst (if ?c then _ else _)) = _ => destruct c
  | |- gzk ?y = gzk _ => is_var y; assumption
  end.
Ltac gzkgoB := repeat gzkgoB1.

Lemma gzk_fill_window_body : forall s wsize, gzk (fst (fill_window_body s wsize)) = gzk s.
Proof. intros. cbv beta delta [fill_window_body]. gzkgoB. Qed.
Lemma gzk_fill_window_loop : forall f s wsize, gzk (fill_window_loop f s wsize) = gzk s.
Proof.
  induction f as [|f IH]; intros s wsize; [reflexivity|]. cbn [fill_window_loop].
  pose proof (gzk_fill_window_body s wsize) as X. destruct (fill_window_body s wsize) as [s1 b]. cbn [fst] in X.
  destruct b; [exact X|]. destruct (_ && _); [rewrite IH|]; exact X.
Qed.
Lemma gzk_fill_window_high : forall s, gzk (fill_window_high s) = gzk s.
Proof. intros. cbv beta delta [fill_window_high]. gzkgoB. Qed.
Lemma gzk_fill_window : forall s, gzk (fill_window s) = gzk s.
Proof. intros. cbv beta delta [fill_window]. cbv zeta. rewrite gzk_fill_window_high. apply gzk_fill_window_loop. Qed.
Lemma gzk_longest_match_body : forall s a b c d e f g,
  gzk (fst (fst (fst (fst (fst (fst (longest_match_body s a b c d e f g))))))) = gzk s.
Proof.
  intros. cbv beta delta [longest_match_body]. cbv zeta.
  repeat (first [ reflexivity | match goal with |- context [if ?c then _ else _] => destruct c end ]; cbn [fst snd]).
Qed.
Lemma gzk_longest_match_loop : forall fuel s a b c d e f g, gzk (fst (longest_match_loop fuel s a b c d e f g)) = gzk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [longest_match_loop].
  pose proof (gzk_longest_match_body s a b c d e f g) as X.
  destruct (longest_match_body s a b c d e f g) as [[[[[[s1 x1] x2] x3] x4] x5] cont]. cbn [fst] in X.
  destruct cont; [rewrite IH|]; exact X.
Qed.
Lemma gzk_longest_match : forall s cur, gzk (fst (longest_match s cur)) = gzk s.
Proof.
  intros. cbv beta delta [longest_match]. cbv zeta.
  match goal with |- context [lm_trips ?m s cur ?a ?b ?c ?d ?e ?f] => destruct (lm_trips_loop m s cur a b c d e f) as [?fuel ->] end.
  match goal with |- context [longest_match_loop ?n s cur ?a ?b ?c ?d ?e ?f] =>
    pose proof (gzk_longest_match_loop n s cur a b c d e f) as X; destruct (longest_match_loop n s cur a b c d e f) as [s1 bl] end.
  cbn [fst] in X. destruct (_ <=? _); exact X.
Qed.
Lemma gzk_flush_block_only : forall s last, gzk (flush_block_only s last) = gzk s.
Proof. intros. cbv beta delta [flush_block_only]. gzkgoB. Qed.

Ltac gzkgoC1 :=
  lazymatch goal with
  | |- gzk ?x = gzk ?x => reflexivity
  | |- gzk (let x := ?t in @?E x) = gzk ?s0 =>
      first [ is_var t; change (gzk (E t) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (let x := ?t in @?E x)) = gzk ?s0 =>
      first [ is_var t; change (gzk (fst (E t)) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (?a, ?b)) = _ => change (gzk (fst (a, b))) with (gzk a)
  | |- gzk (set_bi_buf ?a ?v) = _ => change (gzk (set_bi_buf a v)) with (gzk a)
  | |- gzk (set_bi_valid ?a ?v) = _ => change (gzk (set_bi_valid a v)) with (gzk a)
  | |- gzk (set_bl_count ?a ?v) = _ => change (gzk (set_bl_count a v)) with (gzk a)
  | |- gzk (set_bl_max_code ?a ?v) = _ => change (gzk (set_bl_max_code a v)) with (gzk a)
  | |- gzk (set_bl_tree_dl ?a ?v) = _ => change (gzk (set_bl_tree_dl a v)) with (gzk a)
  | |- gzk (set_bl_tree_fc ?a ?v) = _ => change (gzk (set_bl_tree_fc a v)) with (gzk a)
  | |- gzk (set_block_start ?a ?v) = _ => change (gzk (set_block_start a v)) with (gzk a)
  | |- gzk (set_d_max_code ?a ?v) = _ => change (gzk (set_d_max_code a v)) with (gzk a)
  | |- gzk (set_depth ?a ?v) = _ => change (gzk (set_depth a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_dl ?a ?v) = _ => change (gzk (set_dyn_dtree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_fc ?a ?v) = _ => change (gzk (set_dyn_dtree_fc a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_dl ?a ?v) = _ => change (gzk (set_dyn_ltree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_fc ?a ?v) = _ => change (gzk (set_dyn_ltree_fc a v)) with (gzk a)
  | |- gzk (set_good_match ?a ?v) = _ => change (gzk (set_good_match a v)) with (gzk a)
  | |- gzk (set_gzindex ?a ?v) = _ => change (gzk (set_gzindex a v)) with (gzk a)
  | |- gzk (set_hash_bits ?a ?v) = _ => change (gzk (set_hash_bits a v)) with (gzk a)
  | |- gzk (set_hash_mask ?a ?v) = _ => change (gzk (set_hash_mask a v)) with (gzk a)
  | |- gzk (set_hash_shift ?a ?v) = _ => change (gzk (set_hash_shift a v)) with (gzk a)
  | |- gzk (set_head ?a ?v) = _ => change (gzk (set_head a v)) with (gzk a)
  | |- gzk (set_heap ?a ?v) = _ => change (gzk (set_heap a v)) with (gzk a)
  | |- gzk (set_heap_len ?a ?v) = _ => change (gzk (set_heap_len a v)) with (gzk a)
  | |- gzk (set_heap_max ?a ?v) = _ => change (gzk (set_heap_max a v)) with (gzk a)
  | |- gzk (set_high_water ?a ?v) = _ => change (gzk (set_high_water a v)) with (gzk a)
  | |- gzk (set_ins_h ?a ?v) = _ => change (gzk (set_ins_h a v)) with (gzk a)
  | |- gzk (set_insert ?a ?v) = _ => change (gzk (set_insert a v)) with (gzk a)
  | |- gzk (set_l_max_code ?a ?v) = _ => change (gzk (set_l_max_code a v)) with (gzk a)
  | |- gzk (set_last_flush ?a ?v) = _ => change (gzk (set_last_flush a v)) with (gzk a)
  | |- gzk (set_level ?a ?v) = _ => change (gzk (set_level a v)) with (gzk a)
  | |- gzk (set_lookahead ?a ?v) = _ => change (gzk (set_lookahead a v)) with (gzk a)
  | |- gzk (set_match_available ?a ?v) = _ => change (gzk (set_match_available a v)) with (gzk a)
  | |- gzk (set_match_length ?a ?v) = _ => change (gzk (set_match_length a v)) with (gzk a)
  | |- gzk (set_match_start ?a ?v) = _ => change (gzk (set_match_start a v)) with (gzk a)
  | |- gzk (set_matches ?a ?v) = _ => change (gzk (set_matches a v)) with (gzk a)
  | |- gzk (set_max_chain_length ?a ?v) = _ => change (gzk (set_max_chain_length a v)) with (gzk a)
  | |- gzk (set_max_lazy_match ?a ?v) = _ => change (gzk (set_max_lazy_match a v)) with (gzk a)
  | |- gzk (set_method ?a ?v) = _ => change (gzk (set_method a v)) with (gzk a)
  | |- gzk (set_nice_match ?a ?v) = _ => change (gzk (set_nice_match a v)) with (gzk a)
  | |- gzk (set_opt_len ?a ?v) = _ => change (gzk (set_opt_len a v)) with (gzk a)
  | |- gzk (set_pending ?a ?v) = _ => change (gzk (set_pending a v)) with (gzk a)
  | |- gzk (set_pending_buf ?a ?v) = _ => change (gzk (set_pending_buf a v)) with (gzk a)
  | |- gzk (set_pending_buf_size ?a ?v) = _ => change (gzk (set_pending_buf_size a v)) with (gzk a)
  | |- gzk (set_pending_out ?a ?v) = _ => change (gzk (set_pending_out a v)) with (gzk a)
  | |- gzk (set_prev ?a ?v) = _ => change (gzk (set_prev a v)) with (gzk a)
  | |- gzk (set_slid ?a ?v) = _ => change (gzk (set_slid a v)) with (gzk a)
  | |- gzk (set_prev_length ?a ?v) = _ => change (gzk (set_prev_length a v)) with (gzk a)
  | |- gzk (set_prev_match ?a ?v) = _ => change (gzk (set_prev_match a v)) with (gzk a)
  | |- gzk (set_static_len ?a ?v) = _ => change (gzk (set_static_len a v)) with (gzk a)
  | |- gzk (set_status ?a ?v) = _ => change (gzk (set_status a v)) with (gzk a)
  | |- gzk (set_strategy ?a ?v) = _ => change (gzk (set_strategy a v)) with (gzk a)
  | |- gzk (set_strm ?a ?v) = _ => change (gzk (set_strm a v)) with (gzk a)
  | |- gzk (set_strstart ?a ?v) = _ => change (gzk (set_strstart a v)) with (gzk a)
  | |- gzk (set_sym_end ?a ?v) = _ => change (gzk (set_sym_end a v)) with (gzk a)
  | |- gzk (set_sym_next ?a ?v) = _ => change (gzk (set_sym_next a v)) with (gzk a)
  | |- gzk (set_w_bits ?a ?v) = _ => change (gzk (set_w_bits a v)) with (gzk a)
  | |- gzk (set_w_mask ?a ?v) = _ => change (gzk (set_w_mask a v)) with (gzk a)
  | |- gzk (set_window ?a ?v) = _ => change (gzk (set_window a v)) with (gzk a)
  | |- gzk (set_window_size ?a ?v) = _ => change (gzk (set_window_size a v)) with (gzk a)
  | |- gzk (set_wrap ?a ?v) = _ => change (gzk (set_wrap a v)) with (gzk a)
  | |- gzk (put_byte ?a ?v) = _ => change (gzk (put_byte a v)) with (gzk a)
  | |- gzk (putShortMSB ?a ?v) = _ => change (gzk (putShortMSB a v)) with (gzk a)
  | |- gzk (set_tree_fc ?a ?v ?w) = _ => change (gzk (set_tree_fc a v w)) with (gzk a)
  | |- gzk (set_tree_dl ?a ?v ?w) = _ => change (gzk (set_tree_dl a v w)) with (gzk a)
  | |- gzk (set_max_code ?a ?v ?w) = _ => change (gzk (set_max_code a v w)) with (gzk a)
  | |- gzk (sym_buf_set ?a ?v ?w) = _ => change (gzk (sym_buf_set a v w)) with (gzk a)
  | |- gzk (set_Freq ?a ?v ?w ?x) = _ => change (gzk (set_Freq a v w x)) with (gzk a)
  | |- gzk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_flush_block a x0 x1 x2))
  | |- gzk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_stored_block a x0 x1 x2))
  | |- gzk (tr_align ?a ) = _ => apply (eq_trans (gzk_tr_align a ))
  | |- gzk (flush_pending ?a ) = _ => apply (eq_trans (gzk_flush_pending a ))
  | |- gzk (bi_flush ?a ) = _ => apply (eq_trans (gzk_bi_flush a ))
  | |- gzk (clear_hash ?a ) = _ => apply (eq_trans (gzk_clear_hash a ))
  | |- gzk (slide_hash ?a ) = _ => apply (eq_trans (gzk_slide_hash a ))
  | |- gzk (fill_window ?a ) = _ => apply (eq_trans (gzk_fill_window a ))
  | |- gzk (flush_block_only ?a ?x0) = _ => apply (eq_trans (gzk_flush_block_only a x0))
  | |- gzk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (gzk_tr_tally_lit a x0))
  | |- gzk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_tr_tally_dist a x0 x1))
  | |- gzk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (gzk_insert_string a x0))
  | |- gzk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_read_buf a x0 x1))
  | |- gzk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (gzk_longest_match a x0))
  | |- gzk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (gzk_fill_window_insert fu a x0))
  | |- gzk (match ?t with pair _ _ => _ end) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (fst (match ?t with pair _ _ => _ end)) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (if ?c then _ else _) = _ => destruct c
  | |- gzk (fst (if ?c then _ else _)) = _ => destruct c
  | |- gzk ?y = gzk _ => is_var y; assumption
  end.
Ltac gzkgoC := repeat gzkgoC1.

Lemma gzk_flush_block : forall s last, gzk (fst (flush_block s last)) = gzk s.
Proof. intros. cbv beta delta [flush_block]. gzkgoC. Qed.
Lemma gzk_deflate_tail : forall s flush, gzk (fst (deflate_tail s flush)) = gzk s.
Proof. intros. cbv beta delta [deflate_tail]. gzkgoC; apply (eq_trans (gzk_flush_block _ _)); gzkgoC. Qed.

Ltac gzkgoD1 :=
  lazymatch goal with
  | |- gzk ?x = gzk ?x => reflexivity
  | |- gzk (let x := ?t in @?E x) = gzk ?s0 =>
      first [ is_var t; change (gzk (E t) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (let x := ?t in @?E x)) = gzk ?s0 =>
      first [ is_var t; change (gzk (fst (E t)) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (?a, ?b)) = _ => change (gzk (fst (a, b))) with (gzk a)
  | |- gzk (set_bi_buf ?a ?v) = _ => change (gzk (set_bi_buf a v)) with (gzk a)
  | |- gzk (set_bi_valid ?a ?v) = _ => change (gzk (set_bi_valid a v)) with (gzk a)
  | |- gzk (set_bl_count ?a ?v) = _ => change (gzk (set_bl_count a v)) with (gzk a)
  | |- gzk (set_bl_max_code ?a ?v) = _ => change (gzk (set_bl_max_code a v)) with (gzk a)
  | |- gzk (set_bl_tree_dl ?a ?v) = _ => change (gzk (set_bl_tree_dl a v)) with (gzk a)
  | |- gzk (set_bl_tree_fc ?a ?v) = _ => change (gzk (set_bl_tree_fc a v)) with (gzk a)
  | |- gzk (set_block_start ?a ?v) = _ => change (gzk (set_block_start a v)) with (gzk a)
  | |- gzk (set_d_max_code ?a ?v) = _ => change (gzk (set_d_max_code a v)) with (gzk a)
  | |- gzk (set_depth ?a ?v) = _ => change (gzk (set_depth a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_dl ?a ?v) = _ => change (gzk (set_dyn_dtree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_fc ?a ?v) = _ => change (gzk (set_dyn_dtree_fc a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_dl ?a ?v) = _ => change (gzk (set_dyn_ltree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_fc ?a ?v) = _ => change (gzk (set_dyn_ltree_fc a v)) with (gzk a)
  | |- gzk (set_good_match ?a ?v) = _ => change (gzk (set_good_match a v)) with (gzk a)
  | |- gzk (set_gzindex ?a ?v) = _ => change (gzk (set_gzindex a v)) with (gzk a)
  | |- gzk (set_hash_bits ?a ?v) = _ => change (gzk (set_hash_bits a v)) with (gzk a)
  | |- gzk (set_hash_mask ?a ?v) = _ => change (gzk (set_hash_mask a v)) with (gzk a)
  | |- gzk (set_hash_shift ?a ?v) = _ => change (gzk (set_hash_shift a v)) with (gzk a)
  | |- gzk (set_head ?a ?v) = _ => change (gzk (set_head a v)) with (gzk a)
  | |- gzk (set_heap ?a ?v) = _ => change (gzk (set_heap a v)) with (gzk a)
  | |- gzk (set_heap_len ?a ?v) = _ => change (gzk (set_heap_len a v)) with (gzk a)
  | |- gzk (set_heap_max ?a ?v) = _ => change (gzk (set_heap_max a v)) with (gzk a)
  | |- gzk (set_high_water ?a ?v) = _ => change (gzk (set_high_water a v)) with (gzk a)
  | |- gzk (set_ins_h ?a ?v) = _ => change (gzk (set_ins_h a v)) with (gzk a)
  | |- gzk (set_insert ?a ?v) = _ => change (gzk (set_insert a v)) with (gzk a)
  | |- gzk (set_l_max_code ?a ?v) = _ => change (gzk (set_l_max_code a v)) with (gzk a)
  | |- gzk (set_last_flush ?a ?v) = _ => change (gzk (set_last_flush a v)) with (gzk a)
  | |- gzk (set_level ?a ?v) = _ => change (gzk (set_level a v)) with (gzk a)
  | |- gzk (set_lookahead ?a ?v) = _ => change (gzk (set_lookahead a v)) with (gzk a)
  | |- gzk (set_match_available ?a ?v) = _ => change (gzk (set_match_available a v)) with (gzk a)
  | |- gzk (set_match_length ?a ?v) = _ => change (gzk (set_match_length a v)) with (gzk a)
  | |- gzk (set_match_start ?a ?v) = _ => change (gzk (set_match_start a v)) with (gzk a)
  | |- gzk (set_matches ?a ?v) = _ => change (gzk (set_matches a v)) with (gzk a)
  | |- gzk (set_max_chain_length ?a ?v) = _ => change (gzk (set_max_chain_length a v)) with (gzk a)
  | |- gzk (set_max_lazy_match ?a ?v) = _ => change (gzk (set_max_lazy_match a v)) with (gzk a)
  | |- gzk (set_method ?a ?v) = _ => change (gzk (set_method a v)) with (gzk a)
  | |- gzk (set_nice_match ?a ?v) = _ => change (gzk (set_nice_match a v)) with (gzk a)
  | |- gzk (set_opt_len ?a ?v) = _ => change (gzk (set_opt_len a v)) with (gzk a)
  | |- gzk (set_pending ?a ?v) = _ => change (gzk (set_pending a v)) with (gzk a)
  | |- gzk (set_pending_buf ?a ?v) = _ => change (gzk (set_pending_buf a v)) with (gzk a)
  | |- gzk (set_pending_buf_size ?a ?v) = _ => change (gzk (set_pending_buf_size a v)) with (gzk a)
  | |- gzk (set_pending_out ?a ?v) = _ => change (gzk (set_pending_out a v)) with (gzk a)
  | |- gzk (set_prev ?a ?v) = _ => change (gzk (set_prev a v)) with (gzk a)
  | |- gzk (set_slid ?a ?v) = _ => change (gzk (set_slid a v)) with (gzk a)
  | |- gzk (set_prev_length ?a ?v) = _ => change (gzk (set_prev_length a v)) with (gzk a)
  | |- gzk (set_prev_match ?a ?v) = _ => change (gzk (set_prev_match a v)) with (gzk a)
  | |- gzk (set_static_len ?a ?v) = _ => change (gzk (set_static_len a v)) with (gzk a)
  | |- gzk (set_status ?a ?v) = _ => change (gzk (set_status a v)) with (gzk a)
  | |- gzk (set_strategy ?a ?v) = _ => change (gzk (set_strategy a v)) with (gzk a)
  | |- gzk (set_strm ?a ?v) = _ => change (gzk (set_strm a v)) with (gzk a)
  | |- gzk (set_strstart ?a ?v) = _ => change (gzk (set_strstart a v)) with (gzk a)
  | |- gzk (set_sym_end ?a ?v) = _ => change (gzk (set_sym_end a v)) with (gzk a)
  | |- gzk (set_sym_next ?a ?v) = _ => change (gzk (set_sym_next a v)) with (gzk a)
  | |- gzk (set_w_bits ?a ?v) = _ => change (gzk (set_w_bits a v)) with (gzk a)
  | |- gzk (set_w_mask ?a ?v) = _ => change (gzk (set_w_mask a v)) with (gzk a)
  | |- gzk (set_window ?a ?v) = _ => change (gzk (set_window a v)) with (gzk a)
  | |- gzk (set_window_size ?a ?v) = _ => change (gzk (set_window_size a v)) with (gzk a)
  | |- gzk (set_wrap ?a ?v) = _ => change (gzk (set_wrap a v)) with (gzk a)
  | |- gzk (put_byte ?a ?v) = _ => change (gzk (put_byte a v)) with (gzk a)
  | |- gzk (putShortMSB ?a ?v) = _ => change (gzk (putShortMSB a v)) with (gzk a)
  | |- gzk (set_tree_fc ?a ?v ?w) = _ => change (gzk (set_tree_fc a v w)) with (gzk a)
  | |- gzk (set_tree_dl ?a ?v ?w) = _ => change (gzk (set_tree_dl a v w)) with (gzk a)
  | |- gzk (set_max_code ?a ?v ?w) = _ => change (gzk (set_max_code a v w)) with (gzk a)
  | |- gzk (sym_buf_set ?a ?v ?w) = _ => change (gzk (sym_buf_set a v w)) with (gzk a)
  | |- gzk (set_Freq ?a ?v ?w ?x) = _ => change (gzk (set_Freq a v w x)) with (gzk a)
  | |- gzk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_flush_block a x0 x1 x2))
  | |- gzk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_stored_block a x0 x1 x2))
  | |- gzk (tr_align ?a ) = _ => apply (eq_trans (gzk_tr_align a ))
  | |- gzk (flush_pending ?a ) = _ => apply (eq_trans (gzk_flush_pending a ))
  | |- gzk (bi_flush ?a ) = _ => apply (eq_trans (gzk_bi_flush a ))
  | |- gzk (clear_hash ?a ) = _ => apply (eq_trans (gzk_clear_hash a ))
  | |- gzk (slide_hash ?a ) = _ => apply (eq_trans (gzk_slide_hash a ))
  | |- gzk (fill_window ?a ) = _ => apply (eq_trans (gzk_fill_window a ))
  | |- gzk (flush_block_only ?a ?x0) = _ => apply (eq_trans (gzk_flush_block_only a x0))
  | |- gzk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (gzk_tr_tally_lit a x0))
  | |- gzk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_tr_tally_dist a x0 x1))
  | |- gzk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (gzk_insert_string a x0))
  | |- gzk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_read_buf a x0 x1))
  | |- gzk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (gzk_longest_match a x0))
  | |- gzk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (gzk_fill_window_insert fu a x0))
  | |- gzk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (gzk_flush_block a x0))
  | |- gzk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_tail a x0))
  | |- gzk (match ?t with pair _ _ => _ end) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (fst (match ?t with pair _ _ => _ end)) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (if ?c then _ else _) = _ => destruct c
  | |- gzk (fst (if ?c then _ else _)) = _ => destruct c
  | |- gzk ?y = gzk _ => is_var y; assumption
  end.
Ltac gzkgoD := repeat gzkgoD1.

 
 
 

Lemma gzk_deflate_stored_body : forall s flush mb, gzk (fst (fst (deflate_stored_body s flush mb))) = gzk s.
Proof.
  intros. cbv beta delta [deflate_stored_body].
   
  repeat (gzkgoD1
          || lazymatch goal with
             | |- gzk (fst (fst (?a, ?b, ?c))) = _ => change (gzk (fst (fst (a, b, c)))) with (gzk a)
             | |- gzk (fst (fst (if ?c then _ else _))) = _ => destruct c
             | |- gzk (fst (fst (let x := ?t in @?E x))) = gzk ?s0 =>
                 first [ is_var t; change (gzk (fst (fst (E t))) = gzk s0); cbv beta
                       | lazymatch type of t with
                         | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
                         | _ => generalize t; let y := fresh "v" in intros y
                         end ]
             | |- gzk (fst (fst (match ?t with pair _ _ => _ end))) = gzk ?s0 =>
                 let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
             end).
Qed.
Lemma gzk_deflate_stored_loop : forall fuel s flush mb, gzk (fst (deflate_stored_loop fuel s flush mb)) = gzk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_stored_loop].
  pose proof (gzk_deflate_stored_body s flush mb) as X. destruct (deflate_stored_body s flush mb) as [[s1 last] broke]. cbn [fst] in X.
  destruct broke; [exact X|]. destruct (last =? 0); [rewrite IH|]; exact X.
Qed.
Lemma gzk_deflate_stored_used : forall s used, gzk (deflate_stored_used s used) = gzk s.
Proof. intros. cbv beta delta [deflate_stored_used]. gzkgoD. Qed.
Lemma gzk_deflate_stored_fin : forall s flush, gzk (fst (deflate_stored_fin s flush)) = gzk s.
Proof. intros. cbv beta delta [deflate_stored_fin]. gzkgoD. Qed.
Lemma gzk_deflate_stored_slide : forall s hv, gzk (fst (deflate_stored_slide s hv)) = gzk s.
Proof. intros. cbv beta delta [deflate_stored_slide]. gzkgoD. Qed.

Ltac gzkgoE1 :=
  lazymatch goal with
  | |- gzk ?x = gzk ?x => reflexivity
  | |- gzk (let x := ?t in @?E x) = gzk ?s0 =>
      first [ is_var t; change (gzk (E t) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (let x := ?t in @?E x)) = gzk ?s0 =>
      first [ is_var t; change (gzk (fst (E t)) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (?a, ?b)) = _ => change (gzk (fst (a, b))) with (gzk a)
  | |- gzk (set_bi_buf ?a ?v) = _ => change (gzk (set_bi_buf a v)) with (gzk a)
  | |- gzk (set_bi_valid ?a ?v) = _ => change (gzk (set_bi_valid a v)) with (gzk a)
  | |- gzk (set_bl_count ?a ?v) = _ => change (gzk (set_bl_count a v)) with (gzk a)
  | |- gzk (set_bl_max_code ?a ?v) = _ => change (gzk (set_bl_max_code a v)) with (gzk a)
  | |- gzk (set_bl_tree_dl ?a ?v) = _ => change (gzk (set_bl_tree_dl a v)) with (gzk a)
  | |- gzk (set_bl_tree_fc ?a ?v) = _ => change (gzk (set_bl_tree_fc a v)) with (gzk a)
  | |- gzk (set_block_start ?a ?v) = _ => change (gzk (set_block_start a v)) with (gzk a)
  | |- gzk (set_d_max_code ?a ?v) = _ => change (gzk (set_d_max_code a v)) with (gzk a)
  | |- gzk (set_depth ?a ?v) = _ => change (gzk (set_depth a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_dl ?a ?v) = _ => change (gzk (set_dyn_dtree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_fc ?a ?v) = _ => change (gzk (set_dyn_dtree_fc a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_dl ?a ?v) = _ => change (gzk (set_dyn_ltree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_fc ?a ?v) = _ => change (gzk (set_dyn_ltree_fc a v)) with (gzk a)
  | |- gzk (set_good_match ?a ?v) = _ => change (gzk (set_good_match a v)) with (gzk a)
  | |- gzk (set_gzindex ?a ?v) = _ => change (gzk (set_gzindex a v)) with (gzk a)
  | |- gzk (set_hash_bits ?a ?v) = _ => change (gzk (set_hash_bits a v)) with (gzk a)
  | |- gzk (set_hash_mask ?a ?v) = _ => change (gzk (set_hash_mask a v)) with (gzk a)
  | |- gzk (set_hash_shift ?a ?v) = _ => change (gzk (set_hash_shift a v)) with (gzk a)
  | |- gzk (set_head ?a ?v) = _ => change (gzk (set_head a v)) with (gzk a)
  | |- gzk (set_heap ?a ?v) = _ => change (gzk (set_heap a v)) with (gzk a)
  | |- gzk (set_heap_len ?a ?v) = _ => change (gzk (set_heap_len a v)) with (gzk a)
  | |- gzk (set_heap_max ?a ?v) = _ => change (gzk (set_heap_max a v)) with (gzk a)
  | |- gzk (set_high_water ?a ?v) = _ => change (gzk (set_high_water a v)) with (gzk a)
  | |- gzk (set_ins_h ?a ?v) = _ => change (gzk (set_ins_h a v)) with (gzk a)
  | |- gzk (set_insert ?a ?v) = _ => change (gzk (set_insert a v)) with (gzk a)
  | |- gzk (set_l_max_code ?a ?v) = _ => change (gzk (set_l_max_code a v)) with (gzk a)
  | |- gzk (set_last_flush ?a ?v) = _ => change (gzk (set_last_flush a v)) with (gzk a)
  | |- gzk (set_level ?a ?v) = _ => change (gzk (set_level a v)) with (gzk a)
  | |- gzk (set_lookahead ?a ?v) = _ => change (gzk (set_lookahead a v)) with (gzk a)
  | |- gzk (set_match_available ?a ?v) = _ => change (gzk (set_match_available a v)) with (gzk a)
  | |- gzk (set_match_length ?a ?v) = _ => change (gzk (set_match_length a v)) with (gzk a)
  | |- gzk (set_match_start ?a ?v) = _ => change (gzk (set_match_start a v)) with (gzk a)
  | |- gzk (set_matches ?a ?v) = _ => change (gzk (set_matches a v)) with (gzk a)
  | |- gzk (set_max_chain_length ?a ?v) = _ => change (gzk (set_max_chain_length a v)) with (gzk a)
  | |- gzk (set_max_lazy_match ?a ?v) = _ => change (gzk (set_max_lazy_match a v)) with (gzk a)
  | |- gzk (set_method ?a ?v) = _ => change (gzk (set_method a v)) with (gzk a)
  | |- gzk (set_nice_match ?a ?v) = _ => change (gzk (set_nice_match a v)) with (gzk a)
  | |- gzk (set_opt_len ?a ?v) = _ => change (gzk (set_opt_len a v)) with (gzk a)
  | |- gzk (set_pending ?a ?v) = _ => change (gzk (set_pending a v)) with (gzk a)
  | |- gzk (set_pending_buf ?a ?v) = _ => change (gzk (set_pending_buf a v)) with (gzk a)
  | |- gzk (set_pending_buf_size ?a ?v) = _ => change (gzk (set_pending_buf_size a v)) with (gzk a)
  | |- gzk (set_pending_out ?a ?v) = _ => change (gzk (set_pending_out a v)) with (gzk a)
  | |- gzk (set_prev ?a ?v) = _ => change (gzk (set_prev a v)) with (gzk a)
  | |- gzk (set_slid ?a ?v) = _ => change (gzk (set_slid a v)) with (gzk a)
  | |- gzk (set_prev_length ?a ?v) = _ => change (gzk (set_prev_length a v)) with (gzk a)
  | |- gzk (set_prev_match ?a ?v) = _ => change (gzk (set_prev_match a v)) with (gzk a)
  | |- gzk (set_static_len ?a ?v) = _ => change (gzk (set_static_len a v)) with (gzk a)
  | |- gzk (set_status ?a ?v) = _ => change (gzk (set_status a v)) with (gzk a)
  | |- gzk (set_strategy ?a ?v) = _ => change (gzk (set_strategy a v)) with (gzk a)
  | |- gzk (set_strm ?a ?v) = _ => change (gzk (set_strm a v)) with (gzk a)
  | |- gzk (set_strstart ?a ?v) = _ => change (gzk (set_strstart a v)) with (gzk a)
  | |- gzk (set_sym_end ?a ?v) = _ => change (gzk (set_sym_end a v)) with (gzk a)
  | |- gzk (set_sym_next ?a ?v) = _ => change (gzk (set_sym_next a v)) with (gzk a)
  | |- gzk (set_w_bits ?a ?v) = _ => change (gzk (set_w_bits a v)) with (gzk a)
  | |- gzk (set_w_mask ?a ?v) = _ => change (gzk (set_w_mask a v)) with (gzk a)
  | |- gzk (set_window ?a ?v) = _ => change (gzk (set_window a v)) with (gzk a)
  | |- gzk (set_window_size ?a ?v) = _ => change (gzk (set_window_size a v)) with (gzk a)
  | |- gzk (set_wrap ?a ?v) = _ => change (gzk (set_wrap a v)) with (gzk a)
  | |- gzk (put_byte ?a ?v) = _ => change (gzk (put_byte a v)) with (gzk a)
  | |- gzk (putShortMSB ?a ?v) = _ => change (gzk (putShortMSB a v)) with (gzk a)
  | |- gzk (set_tree_fc ?a ?v ?w) = _ => change (gzk (set_tree_fc a v w)) with (gzk a)
  | |- gzk (set_tree_dl ?a ?v ?w) = _ => change (gzk (set_tree_dl a v w)) with (gzk a)
  | |- gzk (set_max_code ?a ?v ?w) = _ => change (gzk (set_max_code a v w)) with (gzk a)
  | |- gzk (sym_buf_set ?a ?v ?w) = _ => change (gzk (sym_buf_set a v w)) with (gzk a)
  | |- gzk (set_Freq ?a ?v ?w ?x) = _ => change (gzk (set_Freq a v w x)) with (gzk a)
  | |- gzk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_flush_block a x0 x1 x2))
  | |- gzk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_stored_block a x0 x1 x2))
  | |- gzk (tr_align ?a ) = _ => apply (eq_trans (gzk_tr_align a ))
  | |- gzk (flush_pending ?a ) = _ => apply (eq_trans (gzk_flush_pending a ))
  | |- gzk (bi_flush ?a ) = _ => apply (eq_trans (gzk_bi_flush a ))
  | |- gzk (clear_hash ?a ) = _ => apply (eq_trans (gzk_clear_hash a ))
  | |- gzk (slide_hash ?a ) = _ => apply (eq_trans (gzk_slide_hash a ))
  | |- gzk (fill_window ?a ) = _ => apply (eq_trans (gzk_fill_window a ))
  | |- gzk (flush_block_only ?a ?x0) = _ => apply (eq_trans (gzk_flush_block_only a x0))
  | |- gzk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (gzk_tr_tally_lit a x0))
  | |- gzk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_tr_tally_dist a x0 x1))
  | |- gzk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (gzk_insert_string a x0))
  | |- gzk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_read_buf a x0 x1))
  | |- gzk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (gzk_longest_match a x0))
  | |- gzk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (gzk_fill_window_insert fu a x0))
  | |- gzk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (gzk_flush_block a x0))
  | |- gzk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_tail a x0))
  | |- gzk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (gzk_deflate_stored_used a x0))
  | |- gzk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_stored_fin a x0))
  | |- gzk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_stored_slide a x0))
  | |- gzk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_deflate_stored_loop fu a x0 x1))
  | |- gzk (match ?t with pair _ _ => _ end) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (fst (match ?t with pair _ _ => _ end)) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (if ?c then _ else _) = _ => destruct c
  | |- gzk (fst (if ?c then _ else _)) = _ => destruct c
  | |- gzk ?y = gzk _ => is_var y; assumption
  end.
Ltac gzkgoE := repeat gzkgoE1.

Lemma gzk_deflate_stored_mid : forall s flush, gzk (fst (deflate_stored_mid s flush)) = gzk s.
Proof. intros. cbv beta delta [deflate_stored_mid]. gzkgoE. Qed.
Lemma gzk_deflate_stored : forall s flush, gzk (fst (deflate_stored s flush)) = gzk s.
Proof.
  intros. cbv beta delta [deflate_stored]. gzkgoE; apply (eq_trans (gzk_deflate_stored_mid _ _)); gzkgoE.
Qed.

Lemma gzk_deflate_fast_insert : forall f s, gzk (deflate_fast_insert f s) = gzk s.
Proof.
  induction f as [|f IH]; intros s; [reflexivity|]. cbn [deflate_fast_insert].
  gzkgoE; apply (eq_trans (IH _)); gzkgoE.
Qed.
Lemma gzk_deflate_slow_insert : forall f s mi, gzk (deflate_slow_insert f s mi) = gzk s.
Proof.
  induction f as [|f IH]; intros s mi; [reflexivity|]. cbn [deflate_slow_insert].
  gzkgoE; apply (eq_trans (IH _ _)); gzkgoE.
Qed.

Ltac gzkgoF1 :=
  lazymatch goal with
  | |- gzk ?x = gzk ?x => reflexivity
  | |- gzk (let x := ?t in @?E x) = gzk ?s0 =>
      first [ is_var t; change (gzk (E t) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (let x := ?t in @?E x)) = gzk ?s0 =>
      first [ is_var t; change (gzk (fst (E t)) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (?a, ?b)) = _ => change (gzk (fst (a, b))) with (gzk a)
  | |- gzk (set_bi_buf ?a ?v) = _ => change (gzk (set_bi_buf a v)) with (gzk a)
  | |- gzk (set_bi_valid ?a ?v) = _ => change (gzk (set_bi_valid a v)) with (gzk a)
  | |- gzk (set_bl_count ?a ?v) = _ => change (gzk (set_bl_count a v)) with (gzk a)
  | |- gzk (set_bl_max_code ?a ?v) = _ => change (gzk (set_bl_max_code a v)) with (gzk a)
  | |- gzk (set_bl_tree_dl ?a ?v) = _ => change (gzk (set_bl_tree_dl a v)) with (gzk a)
  | |- gzk (set_bl_tree_fc ?a ?v) = _ => change (gzk (set_bl_tree_fc a v)) with (gzk a)
  | |- gzk (set_block_start ?a ?v) = _ => change (gzk (set_block_start a v)) with (gzk a)
  | |- gzk (set_d_max_code ?a ?v) = _ => change (gzk (set_d_max_code a v)) with (gzk a)
  | |- gzk (set_depth ?a ?v) = _ => change (gzk (set_depth a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_dl ?a ?v) = _ => change (gzk (set_dyn_dtree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_fc ?a ?v) = _ => change (gzk (set_dyn_dtree_fc a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_dl ?a ?v) = _ => change (gzk (set_dyn_ltree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_fc ?a ?v) = _ => change (gzk (set_dyn_ltree_fc a v)) with (gzk a)
  | |- gzk (set_good_match ?a ?v) = _ => change (gzk (set_good_match a v)) with (gzk a)
  | |- gzk (set_gzindex ?a ?v) = _ => change (gzk (set_gzindex a v)) with (gzk a)
  | |- gzk (set_hash_bits ?a ?v) = _ => change (gzk (set_hash_bits a v)) with (gzk a)
  | |- gzk (set_hash_mask ?a ?v) = _ => change (gzk (set_hash_mask a v)) with (gzk a)
  | |- gzk (set_hash_shift ?a ?v) = _ => change (gzk (set_hash_shift a v)) with (gzk a)
  | |- gzk (set_head ?a ?v) = _ => change (gzk (set_head a v)) with (gzk a)
  | |- gzk (set_heap ?a ?v) = _ => change (gzk (set_heap a v)) with (gzk a)
  | |- gzk (set_heap_len ?a ?v) = _ => change (gzk (set_heap_len a v)) with (gzk a)
  | |- gzk (set_heap_max ?a ?v) = _ => change (gzk (set_heap_max a v)) with (gzk a)
  | |- gzk (set_high_water ?a ?v) = _ => change (gzk (set_high_water a v)) with (gzk a)
  | |- gzk (set_ins_h ?a ?v) = _ => change (gzk (set_ins_h a v)) with (gzk a)
  | |- gzk (set_insert ?a ?v) = _ => change (gzk (set_insert a v)) with (gzk a)
  | |- gzk (set_l_max_code ?a ?v) = _ => change (gzk (set_l_max_code a v)) with (gzk a)
  | |- gzk (set_last_flush ?a ?v) = _ => change (gzk (set_last_flush a v)) with (gzk a)
  | |- gzk (set_level ?a ?v) = _ => change (gzk (set_level a v)) with (gzk a)
  | |- gzk (set_lookahead ?a ?v) = _ => change (gzk (set_lookahead a v)) with (gzk a)
  | |- gzk (set_match_available ?a ?v) = _ => change (gzk (set_match_available a v)) with (gzk a)
  | |- gzk (set_match_length ?a ?v) = _ => change (gzk (set_match_length a v)) with (gzk a)
  | |- gzk (set_match_start ?a ?v) = _ => change (gzk (set_match_start a v)) with (gzk a)
  | |- gzk (set_matches ?a ?v) = _ => change (gzk (set_matches a v)) with (gzk a)
  | |- gzk (set_max_chain_length ?a ?v) = _ => change (gzk (set_max_chain_length a v)) with (gzk a)
  | |- gzk (set_max_lazy_match ?a ?v) = _ => change (gzk (set_max_lazy_match a v)) with (gzk a)
  | |- gzk (set_method ?a ?v) = _ => change (gzk (set_method a v)) with (gzk a)
  | |- gzk (set_nice_match ?a ?v) = _ => change (gzk (set_nice_match a v)) with (gzk a)
  | |- gzk (set_opt_len ?a ?v) = _ => change (gzk (set_opt_len a v)) with (gzk a)
  | |- gzk (set_pending ?a ?v) = _ => change (gzk (set_pending a v)) with (gzk a)
  | |- gzk (set_pending_buf ?a ?v) = _ => change (gzk (set_pending_buf a v)) with (gzk a)
  | |- gzk (set_pending_buf_size ?a ?v) = _ => change (gzk (set_pending_buf_size a v)) with (gzk a)
  | |- gzk (set_pending_out ?a ?v) = _ => change (gzk (set_pending_out a v)) with (gzk a)
  | |- gzk (set_prev ?a ?v) = _ => change (gzk (set_prev a v)) with (gzk a)
  | |- gzk (set_slid ?a ?v) = _ => change (gzk (set_slid a v)) with (gzk a)
  | |- gzk (set_prev_length ?a ?v) = _ => change (gzk (set_prev_length a v)) with (gzk a)
  | |- gzk (set_prev_match ?a ?v) = _ => change (gzk (set_prev_match a v)) with (gzk a)
  | |- gzk (set_static_len ?a ?v) = _ => change (gzk (set_static_len a v)) with (gzk a)
  | |- gzk (set_status ?a ?v) = _ => change (gzk (set_status a v)) with (gzk a)
  | |- gzk (set_strategy ?a ?v) = _ => change (gzk (set_strategy a v)) with (gzk a)
  | |- gzk (set_strm ?a ?v) = _ => change (gzk (set_strm a v)) with (gzk a)
  | |- gzk (set_strstart ?a ?v) = _ => change (gzk (set_strstart a v)) with (gzk a)
  | |- gzk (set_sym_end ?a ?v) = _ => change (gzk (set_sym_end a v)) with (gzk a)
  | |- gzk (set_sym_next ?a ?v) = _ => change (gzk (set_sym_next a v)) with (gzk a)
  | |- gzk (set_w_bits ?a ?v) = _ => change (gzk (set_w_bits a v)) with (gzk a)
  | |- gzk (set_w_mask ?a ?v) = _ => change (gzk (set_w_mask a v)) with (gzk a)
  | |- gzk (set_window ?a ?v) = _ => change (gzk (set_window a v)) with (gzk a)
  | |- gzk (set_window_size ?a ?v) = _ => change (gzk (set_window_size a v)) with (gzk a)
  | |- gzk (set_wrap ?a ?v) = _ => change (gzk (set_wrap a v)) with (gzk a)
  | |- gzk (put_byte ?a ?v) = _ => change (gzk (put_byte a v)) with (gzk a)
  | |- gzk (putShortMSB ?a ?v) = _ => change (gzk (putShortMSB a v)) with (gzk a)
  | |- gzk (set_tree_fc ?a ?v ?w) = _ => change (gzk (set_tree_fc a v w)) with (gzk a)
  | |- gzk (set_tree_dl ?a ?v ?w) = _ => change (gzk (set_tree_dl a v w)) with (gzk a)
  | |- gzk (set_max_code ?a ?v ?w) = _ => change (gzk (set_max_code a v w)) with (gzk a)
  | |- gzk (sym_buf_set ?a ?v ?w) = _ => change (gzk (sym_buf_set a v w)) with (gzk a)
  | |- gzk (set_Freq ?a ?v ?w ?x) = _ => change (gzk (set_Freq a v w x)) with (gzk a)
  | |- gzk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_flush_block a x0 x1 x2))
  | |- gzk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_stored_block a x0 x1 x2))
  | |- gzk (tr_align ?a ) = _ => apply (eq_trans (gzk_tr_align a ))
  | |- gzk (flush_pending ?a ) = _ => apply (eq_trans (gzk_flush_pending a ))
  | |- gzk (bi_flush ?a ) = _ => apply (eq_trans (gzk_bi_flush a ))
  | |- gzk (clear_hash ?a ) = _ => apply (eq_trans (gzk_clear_hash a ))
  | |- gzk (slide_hash ?a ) = _ => apply (eq_trans (gzk_slide_hash a ))
  | |- gzk (fill_window ?a ) = _ => apply (eq_trans (gzk_fill_window a ))
  | |- gzk (flush_block_only ?a ?x0) = _ => apply (eq_trans (gzk_flush_block_only a x0))
  | |- gzk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (gzk_tr_tally_lit a x0))
  | |- gzk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_tr_tally_dist a x0 x1))
  | |- gzk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (gzk_insert_string a x0))
  | |- gzk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_read_buf a x0 x1))
  | |- gzk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (gzk_longest_match a x0))
  | |- gzk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (gzk_fill_window_insert fu a x0))
  | |- gzk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (gzk_flush_block a x0))
  | |- gzk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_tail a x0))
  | |- gzk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (gzk_deflate_stored_used a x0))
  | |- gzk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_stored_fin a x0))
  | |- gzk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_stored_slide a x0))
  | |- gzk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_deflate_stored_loop fu a x0 x1))
  | |- gzk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (gzk_deflate_fast_insert fu a))
  | |- gzk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (gzk_deflate_slow_insert fu a x0))
  | |- gzk (match ?t with pair _ _ => _ end) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (fst (match ?t with pair _ _ => _ end)) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (if ?c then _ else _) = _ => destruct c
  | |- gzk (fst (if ?c then _ else _)) = _ => destruct c
  | |- gzk ?y = gzk _ => is_var y; assumption
  end.
Ltac gzkgoF := repeat gzkgoF1.

Lemma gzk_deflate_fast_body : forall s flush, gzk (fst (deflate_fast_body s flush)) = gzk s.
Proof. intros. cbv beta delta [deflate_fast_body]. gzkgoF. Qed.
Lemma gzk_deflate_slow_body : forall s flush, gzk (fst (deflate_slow_body s flush)) = gzk s.
Proof. intros. cbv beta delta [deflate_slow_body]. gzkgoF. Qed.
Lemma gzk_deflate_huff_body : forall s flush, gzk (fst (deflate_huff_body s flush)) = gzk s.
Proof. intros. cbv beta delta [deflate_huff_body]. gzkgoF. Qed.
Lemma gzk_deflate_rle_body : forall s flush, gzk (fst (deflate_rle_body s flush)) = gzk s.
Proof. intros. cbv beta delta [deflate_rle_body]. gzkgoF. Qed.

Lemma gzk_deflate_fast_loop : forall fuel s flush, gzk (fst (deflate_fast_loop fuel s flush)) = gzk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_fast_loop].
  pose proof (gzk_deflate_fast_body s flush) as X. destruct (deflate_fast_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma gzk_deflate_slow_loop : forall fuel s flush, gzk (fst (deflate_slow_loop fuel s flush)) = gzk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_slow_loop].
  pose proof (gzk_deflate_slow_body s flush) as X. destruct (deflate_slow_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma gzk_deflate_huff_loop : forall fuel s flush, gzk (fst (deflate_huff_loop fuel s flush)) = gzk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_huff_loop].
  pose proof (gzk_deflate_huff_body s flush) as X. destruct (deflate_huff_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma gzk_deflate_rle_loop : forall fuel s flush, gzk (fst (deflate_rle_loop fuel s flush)) = gzk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_rle_loop].
  pose proof (gzk_deflate_rle_body s flush) as X. destruct (deflate_rle_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.

Ltac gzkgoG1 :=
  lazymatch goal with
  | |- gzk ?x = gzk ?x => reflexivity
  | |- gzk (let x := ?t in @?E x) = gzk ?s0 =>
      first [ is_var t; change (gzk (E t) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (let x := ?t in @?E x)) = gzk ?s0 =>
      first [ is_var t; change (gzk (fst (E t)) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (?a, ?b)) = _ => change (gzk (fst (a, b))) with (gzk a)
  | |- gzk (set_bi_buf ?a ?v) = _ => change (gzk (set_bi_buf a v)) with (gzk a)
  | |- gzk (set_bi_valid ?a ?v) = _ => change (gzk (set_bi_valid a v)) with (gzk a)
  | |- gzk (set_bl_count ?a ?v) = _ => change (gzk (set_bl_count a v)) with (gzk a)
  | |- gzk (set_bl_max_code ?a ?v) = _ => change (gzk (set_bl_max_code a v)) with (gzk a)
  | |- gzk (set_bl_tree_dl ?a ?v) = _ => change (gzk (set_bl_tree_dl a v)) with (gzk a)
  | |- gzk (set_bl_tree_fc ?a ?v) = _ => change (gzk (set_bl_tree_fc a v)) with (gzk a)
  | |- gzk (set_block_start ?a ?v) = _ => change (gzk (set_block_start a v)) with (gzk a)
  | |- gzk (set_d_max_code ?a ?v) = _ => change (gzk (set_d_max_code a v)) with (gzk a)
  | |- gzk (set_depth ?a ?v) = _ => change (gzk (set_depth a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_dl ?a ?v) = _ => change (gzk (set_dyn_dtree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_fc ?a ?v) = _ => change (gzk (set_dyn_dtree_fc a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_dl ?a ?v) = _ => change (gzk (set_dyn_ltree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_fc ?a ?v) = _ => change (gzk (set_dyn_ltree_fc a v)) with (gzk a)
  | |- gzk (set_good_match ?a ?v) = _ => change (gzk (set_good_match a v)) with (gzk a)
  | |- gzk (set_gzindex ?a ?v) = _ => change (gzk (set_gzindex a v)) with (gzk a)
  | |- gzk (set_hash_bits ?a ?v) = _ => change (gzk (set_hash_bits a v)) with (gzk a)
  | |- gzk (set_hash_mask ?a ?v) = _ => change (gzk (set_hash_mask a v)) with (gzk a)
  | |- gzk (set_hash_shift ?a ?v) = _ => change (gzk (set_hash_shift a v)) with (gzk a)
  | |- gzk (set_head ?a ?v) = _ => change (gzk (set_head a v)) with (gzk a)
  | |- gzk (set_heap ?a ?v) = _ => change (gzk (set_heap a v)) with (gzk a)
  | |- gzk (set_heap_len ?a ?v) = _ => change (gzk (set_heap_len a v)) with (gzk a)
  | |- gzk (set_heap_max ?a ?v) = _ => change (gzk (set_heap_max a v)) with (gzk a)
  | |- gzk (set_high_water ?a ?v) = _ => change (gzk (set_high_water a v)) with (gzk a)
  | |- gzk (set_ins_h ?a ?v) = _ => change (gzk (set_ins_h a v)) with (gzk a)
  | |- gzk (set_insert ?a ?v) = _ => change (gzk (set_insert a v)) with (gzk a)
  | |- gzk (set_l_max_code ?a ?v) = _ => change (gzk (set_l_max_code a v)) with (gzk a)
  | |- gzk (set_last_flush ?a ?v) = _ => change (gzk (set_last_flush a v)) with (gzk a)
  | |- gzk (set_level ?a ?v) = _ => change (gzk (set_level a v)) with (gzk a)
  | |- gzk (set_lookahead ?a ?v) = _ => change (gzk (set_lookahead a v)) with (gzk a)
  | |- gzk (set_match_available ?a ?v) = _ => change (gzk (set_match_available a v)) with (gzk a)
  | |- gzk (set_match_length ?a ?v) = _ => change (gzk (set_match_length a v)) with (gzk a)
  | |- gzk (set_match_start ?a ?v) = _ => change (gzk (set_match_start a v)) with (gzk a)
  | |- gzk (set_matches ?a ?v) = _ => change (gzk (set_matches a v)) with (gzk a)
  | |- gzk (set_max_chain_length ?a ?v) = _ => change (gzk (set_max_chain_length a v)) with (gzk a)
  | |- gzk (set_max_lazy_match ?a ?v) = _ => change (gzk (set_max_lazy_match a v)) with (gzk a)
  | |- gzk (set_method ?a ?v) = _ => change (gzk (set_method a v)) with (gzk a)
  | |- gzk (set_nice_match ?a ?v) = _ => change (gzk (set_nice_match a v)) with (gzk a)
  | |- gzk (set_opt_len ?a ?v) = _ => change (gzk (set_opt_len a v)) with (gzk a)
  | |- gzk (set_pending ?a ?v) = _ => change (gzk (set_pending a v)) with (gzk a)
  | |- gzk (set_pending_buf ?a ?v) = _ => change (gzk (set_pending_buf a v)) with (gzk a)
  | |- gzk (set_pending_buf_size ?a ?v) = _ => change (gzk (set_pending_buf_size a v)) with (gzk a)
  | |- gzk (set_pending_out ?a ?v) = _ => change (gzk (set_pending_out a v)) with (gzk a)
  | |- gzk (set_prev ?a ?v) = _ => change (gzk (set_prev a v)) with (gzk a)
  | |- gzk (set_slid ?a ?v) = _ => change (gzk (set_slid a v)) with (gzk a)
  | |- gzk (set_prev_length ?a ?v) = _ => change (gzk (set_prev_length a v)) with (gzk a)
  | |- gzk (set_prev_match ?a ?v) = _ => change (gzk (set_prev_match a v)) with (gzk a)
  | |- gzk (set_static_len ?a ?v) = _ => change (gzk (set_static_len a v)) with (gzk a)
  | |- gzk (set_status ?a ?v) = _ => change (gzk (set_status a v)) with (gzk a)
  | |- gzk (set_strategy ?a ?v) = _ => change (gzk (set_strategy a v)) with (gzk a)
  | |- gzk (set_strm ?a ?v) = _ => change (gzk (set_strm a v)) with (gzk a)
  | |- gzk (set_strstart ?a ?v) = _ => change (gzk (set_strstart a v)) with (gzk a)
  | |- gzk (set_sym_end ?a ?v) = _ => change (gzk (set_sym_end a v)) with (gzk a)
  | |- gzk (set_sym_next ?a ?v) = _ => change (gzk (set_sym_next a v)) with (gzk a)
  | |- gzk (set_w_bits ?a ?v) = _ => change (gzk (set_w_bits a v)) with (gzk a)
  | |- gzk (set_w_mask ?a ?v) = _ => change (gzk (set_w_mask a v)) with (gzk a)
  | |- gzk (set_window ?a ?v) = _ => change (gzk (set_window a v)) with (gzk a)
  | |- gzk (set_window_size ?a ?v) = _ => change (gzk (set_window_size a v)) with (gzk a)
  | |- gzk (set_wrap ?a ?v) = _ => change (gzk (set_wrap a v)) with (gzk a)
  | |- gzk (put_byte ?a ?v) = _ => change (gzk (put_byte a v)) with (gzk a)
  | |- gzk (putShortMSB ?a ?v) = _ => change (gzk (putShortMSB a v)) with (gzk a)
  | |- gzk (set_tree_fc ?a ?v ?w) = _ => change (gzk (set_tree_fc a v w)) with (gzk a)
  | |- gzk (set_tree_dl ?a ?v ?w) = _ => change (gzk (set_tree_dl a v w)) with (gzk a)
  | |- gzk (set_max_code ?a ?v ?w) = _ => change (gzk (set_max_code a v w)) with (gzk a)
  | |- gzk (sym_buf_set ?a ?v ?w) = _ => change (gzk (sym_buf_set a v w)) with (gzk a)
  | |- gzk (set_Freq ?a ?v ?w ?x) = _ => change (gzk (set_Freq a v w x)) with (gzk a)
  | |- gzk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_flush_block a x0 x1 x2))
  | |- gzk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_stored_block a x0 x1 x2))
  | |- gzk (tr_align ?a ) = _ => apply (eq_trans (gzk_tr_align a ))
  | |- gzk (flush_pending ?a ) = _ => apply (eq_trans (gzk_flush_pending a ))
  | |- gzk (bi_flush ?a ) = _ => apply (eq_trans (gzk_bi_flush a ))
  | |- gzk (clear_hash ?a ) = _ => apply (eq_trans (gzk_clear_hash a ))
  | |- gzk (slide_hash ?a ) = _ => apply (eq_trans (gzk_slide_hash a ))
  | |- gzk (fill_window ?a ) = _ => apply (eq_trans (gzk_fill_window a ))
  | |- gzk (flush_block_only ?a ?x0) = _ => apply (eq_trans (gzk_flush_block_only a x0))
  | |- gzk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (gzk_tr_tally_lit a x0))
  | |- gzk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_tr_tally_dist a x0 x1))
  | |- gzk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (gzk_insert_string a x0))
  | |- gzk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_read_buf a x0 x1))
  | |- gzk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (gzk_longest_match a x0))
  | |- gzk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (gzk_fill_window_insert fu a x0))
  | |- gzk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (gzk_flush_block a x0))
  | |- gzk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_tail a x0))
  | |- gzk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (gzk_deflate_stored_used a x0))
  | |- gzk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_stored_fin a x0))
  | |- gzk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_stored_slide a x0))
  | |- gzk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_deflate_stored_loop fu a x0 x1))
  | |- gzk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (gzk_deflate_fast_insert fu a))
  | |- gzk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (gzk_deflate_slow_insert fu a x0))
  | |- gzk (fst (deflate_fast_loop ?fu ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_fast_loop fu a x0))
  | |- gzk (fst (deflate_slow_loop ?fu ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_slow_loop fu a x0))
  | |- gzk (fst (deflate_huff_loop ?fu ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_huff_loop fu a x0))
  | |- gzk (fst (deflate_rle_loop ?fu ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_rle_loop fu a x0))
  | |- gzk (fst (deflate_stored ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_stored a x0))
  | |- gzk (match ?t with pair _ _ => _ end) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (fst (match ?t with pair _ _ => _ end)) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (if ?c then _ else _) = _ => destruct c
  | |- gzk (fst (if ?c then _ else _)) = _ => destruct c
  | |- gzk ?y = gzk _ => is_var y; assumption
  end.
Ltac gzkgoG := repeat gzkgoG1.

Lemma gzk_deflate_fast : forall s flush, gzk (fst (deflate_fast s flush)) = gzk s.
Proof. intros. cbv beta delta [deflate_fast]. gzkgoG. Qed.
Lemma gzk_deflate_slow : forall s flush, gzk (fst (deflate_slow s flush)) = gzk s.
Proof. intros. cbv beta delta [deflate_slow]. gzkgoG. Qed.
Lemma gzk_deflate_huff : forall s flush, gzk (fst (deflate_huff s flush)) = gzk s.
Proof. intros. cbv beta delta [deflate_huff]. gzkgoG. Qed.
Lemma gzk_deflate_rle : forall s flush, gzk (fst (deflate_rle s flush)) = gzk s.
Proof. intros. cbv beta delta [deflate_rle]. gzkgoG. Qed.
Lemma gzk_run_compress_func : forall s flush, gzk (fst (run_compress_func s flush)) = gzk s.
Proof.
  intros. cbv beta delta [run_compress_func].
  destruct (_ =? 0); [apply gzk_deflate_stored|]. destruct (_ =? _); [apply gzk_deflate_huff|].
  destruct (_ =? _); [apply gzk_deflate_rle|]. destruct (_ <=? _); [apply gzk_deflate_fast | apply gzk_deflate_slow].
Qed.
Lemma gzk_err_return : forall s e, gzk (fst (err_return s e)) = gzk s.
Proof. reflexivity. Qed.
Lemma gzk_deflate_zlib_header : forall s, gzk (fst (deflate_zlib_header s)) = gzk s.
Proof. intros. cbv beta delta [deflate_zlib_header]. gzkgoG. Qed.
Lemma gzk_deflate_gzip_header : forall s, gzk (fst (deflate_gzip_header s)) = gzk s.
Proof. intros. cbv beta delta [deflate_gzip_header]. gzkgoG. Qed.
Lemma gzk_deflate_trailer : forall s, gzk (fst (deflate_trailer s)) = gzk s.
Proof. intros. cbv beta delta [deflate_trailer]. gzkgoG. Qed.

Ltac gzkgoH1 :=
  lazymatch goal with
  | |- gzk ?x = gzk ?x => reflexivity
  | |- gzk (let x := ?t in @?E x) = gzk ?s0 =>
      first [ is_var t; change (gzk (E t) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (let x := ?t in @?E x)) = gzk ?s0 =>
      first [ is_var t; change (gzk (fst (E t)) = gzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hgzk" in assert (H : gzk t = gzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- gzk (fst (?a, ?b)) = _ => change (gzk (fst (a, b))) with (gzk a)
  | |- gzk (set_bi_buf ?a ?v) = _ => change (gzk (set_bi_buf a v)) with (gzk a)
  | |- gzk (set_bi_valid ?a ?v) = _ => change (gzk (set_bi_valid a v)) with (gzk a)
  | |- gzk (set_bl_count ?a ?v) = _ => change (gzk (set_bl_count a v)) with (gzk a)
  | |- gzk (set_bl_max_code ?a ?v) = _ => change (gzk (set_bl_max_code a v)) with (gzk a)
  | |- gzk (set_bl_tree_dl ?a ?v) = _ => change (gzk (set_bl_tree_dl a v)) with (gzk a)
  | |- gzk (set_bl_tree_fc ?a ?v) = _ => change (gzk (set_bl_tree_fc a v)) with (gzk a)
  | |- gzk (set_block_start ?a ?v) = _ => change (gzk (set_block_start a v)) with (gzk a)
  | |- gzk (set_d_max_code ?a ?v) = _ => change (gzk (set_d_max_code a v)) with (gzk a)
  | |- gzk (set_depth ?a ?v) = _ => change (gzk (set_depth a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_dl ?a ?v) = _ => change (gzk (set_dyn_dtree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_dtree_fc ?a ?v) = _ => change (gzk (set_dyn_dtree_fc a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_dl ?a ?v) = _ => change (gzk (set_dyn_ltree_dl a v)) with (gzk a)
  | |- gzk (set_dyn_ltree_fc ?a ?v) = _ => change (gzk (set_dyn_ltree_fc a v)) with (gzk a)
  | |- gzk (set_good_match ?a ?v) = _ => change (gzk (set_good_match a v)) with (gzk a)
  | |- gzk (set_gzindex ?a ?v) = _ => change (gzk (set_gzindex a v)) with (gzk a)
  | |- gzk (set_hash_bits ?a ?v) = _ => change (gzk (set_hash_bits a v)) with (gzk a)
  | |- gzk (set_hash_mask ?a ?v) = _ => change (gzk (set_hash_mask a v)) with (gzk a)
  | |- gzk (set_hash_shift ?a ?v) = _ => change (gzk (set_hash_shift a v)) with (gzk a)
  | |- gzk (set_head ?a ?v) = _ => change (gzk (set_head a v)) with (gzk a)
  | |- gzk (set_heap ?a ?v) = _ => change (gzk (set_heap a v)) with (gzk a)
  | |- gzk (set_heap_len ?a ?v) = _ => change (gzk (set_heap_len a v)) with (gzk a)
  | |- gzk (set_heap_max ?a ?v) = _ => change (gzk (set_heap_max a v)) with (gzk a)
  | |- gzk (set_high_water ?a ?v) = _ => change (gzk (set_high_water a v)) with (gzk a)
  | |- gzk (set_ins_h ?a ?v) = _ => change (gzk (set_ins_h a v)) with (gzk a)
  | |- gzk (set_insert ?a ?v) = _ => change (gzk (set_insert a v)) with (gzk a)
  | |- gzk (set_l_max_code ?a ?v) = _ => change (gzk (set_l_max_code a v)) with (gzk a)
  | |- gzk (set_last_flush ?a ?v) = _ => change (gzk (set_last_flush a v)) with (gzk a)
  | |- gzk (set_level ?a ?v) = _ => change (gzk (set_level a v)) with (gzk a)
  | |- gzk (set_lookahead ?a ?v) = _ => change (gzk (set_lookahead a v)) with (gzk a)
  | |- gzk (set_match_available ?a ?v) = _ => change (gzk (set_match_available a v)) with (gzk a)
  | |- gzk (set_match_length ?a ?v) = _ => change (gzk (set_match_length a v)) with (gzk a)
  | |- gzk (set_match_start ?a ?v) = _ => change (gzk (set_match_start a v)) with (gzk a)
  | |- gzk (set_matches ?a ?v) = _ => change (gzk (set_matches a v)) with (gzk a)
  | |- gzk (set_max_chain_length ?a ?v) = _ => change (gzk (set_max_chain_length a v)) with (gzk a)
  | |- gzk (set_max_lazy_match ?a ?v) = _ => change (gzk (set_max_lazy_match a v)) with (gzk a)
  | |- gzk (set_method ?a ?v) = _ => change (gzk (set_method a v)) with (gzk a)
  | |- gzk (set_nice_match ?a ?v) = _ => change (gzk (set_nice_match a v)) with (gzk a)
  | |- gzk (set_opt_len ?a ?v) = _ => change (gzk (set_opt_len a v)) with (gzk a)
  | |- gzk (set_pending ?a ?v) = _ => change (gzk (set_pending a v)) with (gzk a)
  | |- gzk (set_pending_buf ?a ?v) = _ => change (gzk (set_pending_buf a v)) with (gzk a)
  | |- gzk (set_pending_buf_size ?a ?v) = _ => change (gzk (set_pending_buf_size a v)) with (gzk a)
  | |- gzk (set_pending_out ?a ?v) = _ => change (gzk (set_pending_out a v)) with (gzk a)
  | |- gzk (set_prev ?a ?v) = _ => change (gzk (set_prev a v)) with (gzk a)
  | |- gzk (set_slid ?a ?v) = _ => change (gzk (set_slid a v)) with (gzk a)
  | |- gzk (set_prev_length ?a ?v) = _ => change (gzk (set_prev_length a v)) with (gzk a)
  | |- gzk (set_prev_match ?a ?v) = _ => change (gzk (set_prev_match a v)) with (gzk a)
  | |- gzk (set_static_len ?a ?v) = _ => change (gzk (set_static_len a v)) with (gzk a)
  | |- gzk (set_status ?a ?v) = _ => change (gzk (set_status a v)) with (gzk a)
  | |- gzk (set_strategy ?a ?v) = _ => change (gzk (set_strategy a v)) with (gzk a)
  | |- gzk (set_strm ?a ?v) = _ => change (gzk (set_strm a v)) with (gzk a)
  | |- gzk (set_strstart ?a ?v) = _ => change (gzk (set_strstart a v)) with (gzk a)
  | |- gzk (set_sym_end ?a ?v) = _ => change (gzk (set_sym_end a v)) with (gzk a)
  | |- gzk (set_sym_next ?a ?v) = _ => change (gzk (set_sym_next a v)) with (gzk a)
  | |- gzk (set_w_bits ?a ?v) = _ => change (gzk (set_w_bits a v)) with (gzk a)
  | |- gzk (set_w_mask ?a ?v) = _ => change (gzk (set_w_mask a v)) with (gzk a)
  | |- gzk (set_window ?a ?v) = _ => change (gzk (set_window a v)) with (gzk a)
  | |- gzk (set_window_size ?a ?v) = _ => change (gzk (set_window_size a v)) with (gzk a)
  | |- gzk (set_wrap ?a ?v) = _ => change (gzk (set_wrap a v)) with (gzk a)
  | |- gzk (put_byte ?a ?v) = _ => change (gzk (put_byte a v)) with (gzk a)
  | |- gzk (putShortMSB ?a ?v) = _ => change (gzk (putShortMSB a v)) with (gzk a)
  | |- gzk (set_tree_fc ?a ?v ?w) = _ => change (gzk (set_tree_fc a v w)) with (gzk a)
  | |- gzk (set_tree_dl ?a ?v ?w) = _ => change (gzk (set_tree_dl a v w)) with (gzk a)
  | |- gzk (set_max_code ?a ?v ?w) = _ => change (gzk (set_max_code a v w)) with (gzk a)
  | |- gzk (sym_buf_set ?a ?v ?w) = _ => change (gzk (sym_buf_set a v w)) with (gzk a)
  | |- gzk (set_Freq ?a ?v ?w ?x) = _ => change (gzk (set_Freq a v w x)) with (gzk a)
  | |- gzk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_flush_block a x0 x1 x2))
  | |- gzk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (gzk_tr_stored_block a x0 x1 x2))
  | |- gzk (tr_align ?a ) = _ => apply (eq_trans (gzk_tr_align a ))
  | |- gzk (flush_pending ?a ) = _ => apply (eq_trans (gzk_flush_pending a ))
  | |- gzk (bi_flush ?a ) = _ => apply (eq_trans (gzk_bi_flush a ))
  | |- gzk (clear_hash ?a ) = _ => apply (eq_trans (gzk_clear_hash a ))
  | |- gzk (slide_hash ?a ) = _ => apply (eq_trans (gzk_slide_hash a ))
  | |- gzk (fill_window ?a ) = _ => apply (eq_trans (gzk_fill_window a ))
  | |- gzk (flush_block_only ?a ?x0) = _ => apply (eq_trans (gzk_flush_block_only a x0))
  | |- gzk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (gzk_tr_tally_lit a x0))
  | |- gzk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_tr_tally_dist a x0 x1))
  | |- gzk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (gzk_insert_string a x0))
  | |- gzk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_read_buf a x0 x1))
  | |- gzk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (gzk_longest_match a x0))
  | |- gzk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (gzk_fill_window_insert fu a x0))
  | |- gzk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (gzk_flush_block a x0))
  | |- gzk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_tail a x0))
  | |- gzk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (gzk_deflate_stored_used a x0))
  | |- gzk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_stored_fin a x0))
  | |- gzk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_stored_slide a x0))
  | |- gzk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (gzk_deflate_stored_loop fu a x0 x1))
  | |- gzk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (gzk_deflate_fast_insert fu a))
  | |- gzk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (gzk_deflate_slow_insert fu a x0))
  | |- gzk (fst (deflate_fast_loop ?fu ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_fast_loop fu a x0))
  | |- gzk (fst (deflate_slow_loop ?fu ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_slow_loop fu a x0))
  | |- gzk (fst (deflate_huff_loop ?fu ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_huff_loop fu a x0))
  | |- gzk (fst (deflate_rle_loop ?fu ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_rle_loop fu a x0))
  | |- gzk (fst (deflate_stored ?a ?x0)) = _ => apply (eq_trans (gzk_deflate_stored a x0))
  | |- gzk (fst (run_compress_func ?a ?x0)) = _ => apply (eq_trans (gzk_run_compress_func a x0))
  | |- gzk (fst (err_return ?a ?x0)) = _ => apply (eq_trans (gzk_err_return a x0))
  | |- gzk (fst (deflate_zlib_header ?a)) = _ => apply (eq_trans (gzk_deflate_zlib_header a))
  | |- gzk (fst (deflate_gzip_header ?a)) = _ => apply (eq_trans (gzk_deflate_gzip_header a))
  | |- gzk (fst (deflate_trailer ?a)) = _ => apply (eq_trans (gzk_deflate_trailer a))
  | |- gzk (match ?t with pair _ _ => _ end) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (fst (match ?t with pair _ _ => _ end)) = gzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hgzk" in assert (H : gzk (fst t) = gzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- gzk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- gzk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- gzk (if ?c then _ else _) = _ => destruct c
  | |- gzk (fst (if ?c then _ else _)) = _ => destruct c
  | |- gzk ?y = gzk _ => is_var y; assumption
  end.
Ltac gzkgoH := repeat gzkgoH1.

Lemma gzk_deflate_blocks : forall s flush, gzk (fst (deflate_blocks s flush)) = gzk s.
Proof. intros. cbv beta delta [deflate_blocks]. gzkgoH. Qed.
Lemma gzk_deflate_core : forall s flush, gzk (fst (deflate_core s flush)) = gzk s.
Proof. intros. cbv beta delta [deflate_core]. gzkgoH; apply (eq_trans (gzk_deflate_blocks _ _)); gzkgoH. Qed.


 
 
 
Lemma gzk_setdict_inner : forall fuel s str n, gzk (fst (setdict_inner fuel s str n)) = gzk s.
Proof.
  induction fuel as [|f IH]; intros s str n; cbn [setdict_inner]; [reflexivity|]. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; [rewrite IH|]; unfold gzk; cbn; reflexivity.
Qed.
Lemma gzk_setdict_outer : forall fuel s, gzk (setdict_outer fuel s) = gzk s.
Proof.
  induction fuel as [|f IH]; intros s; cbn [setdict_outer]; [reflexivity|].
  destruct (Z.leb MIN_MATCH (ds_lookahead s)); [| reflexivity]. cbv zeta.
  lazymatch goal with |- context [setdict_inner ?fu s ?a ?b] =>
    pose proof (gzk_setdict_inner fu s a b) as H1; destruct (setdict_inner fu s a b) as [s1 str1]; cbn [fst] in H1 end.
  cbv beta iota. rewrite IH, gzk_fill_window. unfold gzk in *. cbn. exact H1.
Qed.
Lemma dsetdict_fst : forall ds zc dict, ds_gzhead (fst (deflateSetDictionary_m ds zc dict)) = ds_gzhead ds.
Proof.
  intros ds zc dict. unfold deflateSetDictionary_m. cbv zeta.
  destruct (deflateStateCheck _); [cbn; reflexivity|].
  match goal with |- context [if ?c then _ else _] => destruct c end; [cbn; reflexivity|].
  lazymatch goal with |- context [match ?p with pair _ _ => _ end] =>
    assert (H1 : ds_gzhead (fst p) = ds_gzhead ds)
      by (repeat (match goal with |- context [if ?c then _ else _] => destruct c end); cbn; reflexivity);
    destruct p as [s1 dict1]; cbn [fst] in H1 end.
  cbv beta iota.
  cbn [fst ds_gzhead set_wrap set_strm set_match_available set_match_length set_prev_length set_lookahead set_insert set_block_start
       set_strstart].
  lazymatch goal with |- ds_gzhead (setdict_outer ?n ?x) = _ =>
    pose proof (gzk_setdict_outer n x) as G2; unfold gzk in G2; rewrite G2 end.
  lazymatch goal with |- ds_gzhead (fill_window ?x) = _ =>
    pose proof (gzk_fill_window x) as G3; unfold gzk in G3; rewrite G3 end.
  cbn. exact H1.
Qed.
Lemma dsetdict_gzhead : forall ds zc dict ds' zr, deflateSetDictionary_m ds zc dict = (ds', zr) -> ds_gzhead ds' = ds_gzhead ds.
Proof. intros ds zc dict ds' zr E. pose proof (dsetdict_fst ds zc dict) as G. rewrite E in G. exact G. Qed.

 


 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateParams DeflateGz.

Lemma gzk_set_strm' y v : gzk (set_strm y v) = gzk y.                         Proof. reflexivity. Qed.
Lemma gzk_set_pending' y v : gzk (set_pending y v) = gzk y.                   Proof. reflexivity. Qed.
Lemma gzk_set_pending_buf' y v : gzk (set_pending_buf y v) = gzk y.           Proof. reflexivity. Qed.
Lemma gzk_set_gzindex' y v : gzk (set_gzindex y v) = gzk y.                   Proof. reflexivity. Qed.
Lemma gzk_set_last_flush' y v : gzk (set_last_flush y v) = gzk y.             Proof. reflexivity. Qed.
Lemma gzk_set_status' y v : gzk (set_status y v) = gzk y.                     Proof. reflexivity. Qed.
Lemma gzk_put_byte' y v : gzk (put_byte y v) = gzk y.                         Proof. reflexivity. Qed.
Lemma gzk_set_matches' y v : gzk (set_matches y v) = gzk y.                   Proof. reflexivity. Qed.
Lemma gzk_set_level' y v : gzk (set_level y v) = gzk y.                       Proof. reflexivity. Qed.
Lemma gzk_set_max_lazy_match' y v : gzk (set_max_lazy_match y v) = gzk y.     Proof. reflexivity. Qed.
Lemma gzk_set_good_match' y v : gzk (set_good_match y v) = gzk y.             Proof. reflexivity. Qed.
Lemma gzk_set_nice_match' y v : gzk (set_nice_match y v) = gzk y.             Proof. reflexivity. Qed.
Lemma gzk_set_max_chain_length' y v : gzk (set_max_chain_length y v) = gzk y. Proof. reflexivity. Qed.
Lemma gzk_set_strategy' y v : gzk (set_strategy y v) = gzk y.                 Proof. reflexivity. Qed.
Lemma gzk_set_wrap' y v : gzk (set_wrap y v) = gzk y.                         Proof. reflexivity. Qed.
Lemma gzk_set_strstart' y v : gzk (set_strstart y v) = gzk y.                 Proof. reflexivity. Qed.
Lemma gzk_set_block_start' y v : gzk (set_block_start y v) = gzk y.           Proof. reflexivity. Qed.
Lemma gzk_set_insert' y v : gzk (set_insert y v) = gzk y.                     Proof. reflexivity. Qed.
Lemma gzk_set_lookahead' y v : gzk (set_lookahead y v) = gzk y.               Proof. reflexivity. Qed.
Lemma gzk_set_prev_length' y v : gzk (set_prev_length y v) = gzk y.           Proof. reflexivity. Qed.
Lemma gzk_set_match_length' y v : gzk (set_match_length y v) = gzk y.         Proof. reflexivity. Qed.
Lemma gzk_set_match_available' y v : gzk (set_match_available y v) = gzk y.   Proof. reflexivity. Qed.
Lemma gzk_set_ins_h' y v : gzk (set_ins_h y v) = gzk y.                       Proof. reflexivity. Qed.
Lemma gzk_set_prev' y v : gzk (set_prev y v) = gzk y.                         Proof. reflexivity. Qed.
Lemma gzk_set_head' y v : gzk (set_head y v) = gzk y.                         Proof. reflexivity. Qed.
Lemma gzk_crc_pending' y b : gzk (crc_pending y b) = gzk y.                   Proof. reflexivity. Qed.
Lemma gzk_hcrc_update' g y b : gzk (hcrc_update g y b) = gzk y.               Proof. unfold hcrc_update. destruct (_ && _); reflexivity. Qed.
Lemma gzk_copy_extra' g y n : gzk (copy_extra g y n) = gzk y.                 Proof. reflexivity. Qed.
Lemma gzk_need_room' y : gzk (fst (need_room y)) = gzk y.                     Proof. reflexivity. Qed.

Create HintDb gzkdb.
#[export] Hint Rewrite gzk_set_strm' gzk_set_pending' gzk_set_pending_buf' gzk_set_gzindex' gzk_set_last_flush' gzk_set_status'
  gzk_put_byte' gzk_set_matches' gzk_set_level' gzk_set_max_lazy_match' gzk_set_good_match' gzk_set_nice_match'
  gzk_set_max_chain_length' gzk_set_strategy' gzk_set_wrap' gzk_set_strstart' gzk_set_block_start' gzk_set_insert'
  gzk_set_lookahead' gzk_set_prev_length' gzk_set_match_length' gzk_set_match_available' gzk_set_ins_h' gzk_set_prev'
  gzk_set_head' gzk_crc_pending' gzk_hcrc_update' gzk_copy_extra' gzk_need_room' gzk_flush_pending gzk_clear_hash
  gzk_slide_hash gzk_fill_window gzk_err_return : gzkdb.

 
Ltac gzR1 :=
  first
    [ progress (autorewrite with gzkdb)
    | lazymatch goal with
      | |- gzk ?x = gzk ?x => reflexivity
      | |- context [gzk (fst (?a, ?b))] => cbn [fst]
      | |- context [gzk (if ?c then _ else _)] => destruct c
      | |- context [gzk (fst (if ?c then _ else _))] => destruct c
      | |- context [gzk (match ?o with Some _ => _ | None => _ end)] => destruct o
      | |- context [gzk (fst (match ?o with Some _ => _ | None => _ end))] => destruct o
      | |- gzk ?y = gzk _ => is_var y; first [assumption| symmetry; assumption]
      end ].
Ltac gzR := repeat gzR1.

 
Lemma gzk_extra_loop : forall fuel gzh s beg lft,
  match extra_loop fuel gzh s beg lft with
  | inl (s', _, _) => gzk s' = gzk s
  | inr s' => gzk s' = gzk s
  end.
Proof.
  induction fuel as [|f IH]; intros gzh s beg lft; cbn [extra_loop]; [reflexivity|].
  destruct (ds_pending_buf_size s <? ds_pending s + lft); [| reflexivity].
  cbv zeta.
  lazymatch goal with |- context [negb (ds_pending ?x =? 0)] =>
    assert (H1 : gzk x = gzk s) by gzR; set (s1 := x) in *; clearbody s1
  end.
  destruct (negb (ds_pending s1 =? 0)); [gzR|].
  lazymatch goal with |- match extra_loop f ?g ?a ?b ?c with _ => _ end =>
    pose proof (IH g a b c) as H2; destruct (extra_loop f g a b c) as [[[s2 b2] l2]|s2] end;
    (rewrite H2; exact H1).
Qed.

 
Lemma gzk_str_loop : forall fuel gzh str s beg,
  match str_loop fuel gzh str s beg with
  | inl (s', _) => gzk s' = gzk s
  | inr s' => gzk s' = gzk s
  end.
Proof.
  induction fuel as [|f IH]; intros gzh str s beg; cbn [str_loop]; [reflexivity|].
  lazymatch goal with |- context [if ds_pending s =? ds_pending_buf_size s then ?A else ?B] =>
    assert (H1 : gzk (fst (fst (if ds_pending s =? ds_pending_buf_size s then A else B))) = gzk s);
    [| generalize H1; generalize (if ds_pending s =? ds_pending_buf_size s then A else B); intros [[s1 beg1] stop] H1']
  end.
  { destruct (ds_pending s =? ds_pending_buf_size s); [| cbn [fst]; reflexivity].
    cbv zeta. destruct (negb (ds_pending (flush_pending (hcrc_update gzh s beg)) =? 0)); cbn [fst]; gzR. }
  cbn [fst] in H1'. cbv beta iota zeta.
  destruct stop; [exact H1'|].
  lazymatch goal with |- context [put_byte ?a ?v] =>
    assert (H2 : gzk (put_byte a v) = gzk s) by (gzR; exact H1'); set (s2 := put_byte a v) in *; clearbody s2 end.
  destruct (buf_get str (ds_gzindex s1) =? 0); [exact H2|].
  pose proof (IH gzh str s2 beg1) as H3. destruct (str_loop f gzh str s2 beg1) as [[s3 b3]|s3]; (rewrite H3; exact H2).
Qed.

 
Lemma gzk_gzip_header_g : forall gzh s, gzk (fst (deflate_gzip_header_g gzh s)) = gzk s.
Proof.
  intros gzh s. unfold deflate_gzip_header_g.
  destruct (ds_gzhead s =? 0); [apply gzk_deflate_gzip_header|]. cbv zeta. cbn [fst]. gzR.
Qed.
Lemma gzk_extra_state : forall gzh s, gzk (fst (deflate_extra_state gzh s)) = gzk s.
Proof.
  intros gzh s. unfold deflate_extra_state.
  destruct (negb (ds_status s =? EXTRA_STATE)); [reflexivity|].
  destruct (gzh_extra gzh) as [ex|]; [| cbn [fst]; gzR].
  cbv zeta.
  lazymatch goal with |- context [extra_loop ?fu ?g ?a ?b ?c] =>
    pose proof (gzk_extra_loop fu g a b c) as HL; destruct (extra_loop fu g a b c) as [[[s1 b1] l1]|s1] end;
    cbn [fst]; gzR.
Qed.
Lemma gzk_name_state : forall gzh s, gzk (fst (deflate_name_state gzh s)) = gzk s.
Proof.
  intros gzh s. unfold deflate_name_state.
  destruct (negb (ds_status s =? NAME_STATE)); [reflexivity|].
  destruct (gzh_name gzh) as [str|]; [| cbn [fst]; gzR].
  lazymatch goal with |- context [str_loop ?fu ?g ?st ?a ?b] =>
    pose proof (gzk_str_loop fu g st a b) as HL; destruct (str_loop fu g st a b) as [[s1 b1]|s1] end;
    cbv zeta; cbn [fst]; gzR.
Qed.
Lemma gzk_comment_state : forall gzh s, gzk (fst (deflate_comment_state gzh s)) = gzk s.
Proof.
  intros gzh s. unfold deflate_comment_state.
  destruct (negb (ds_status s =? COMMENT_STATE)); [reflexivity|].
  destruct (gzh_comment gzh) as [str|]; [| cbn [fst]; gzR].
  lazymatch goal with |- context [str_loop ?fu ?g ?st ?a ?b] =>
    pose proof (gzk_str_loop fu g st a b) as HL; destruct (str_loop fu g st a b) as [[s1 b1]|s1] end;
    cbv zeta; cbn [fst]; gzR.
Qed.
Lemma gzk_hcrc_state : forall gzh s, gzk (fst (deflate_hcrc_state gzh s)) = gzk s.
Proof.
  intros gzh s. unfold deflate_hcrc_state.
  destruct (negb (ds_status s =? HCRC_STATE)); [reflexivity|].
  unfold need_room. cbv zeta.
  repeat (first [ progress cbv beta iota
                | match goal with |- context [match (if ?c then _ else _) with pair _ _ => _ end] => destruct c end
                | match goal with |- context [match (match (if ?c then _ else _) with pair _ _ => _ end) with pair _ _ => _ end] =>
                    destruct c end ]).
  all: cbn [fst]; gzR.
Qed.

 
Lemma gzk_deflate_core_g : forall gzh s flush, gzk (fst (deflate_core_g gzh s flush)) = gzk s.
Proof.
  intros gzh s flush. unfold deflate_core_g.
  destruct (deflateStateCheck s || _ || _); [reflexivity|].
  destruct (Z.eqb (ds_status s) FINISH_STATE && _); [apply gzk_err_return|].
  destruct (Z.eqb (cs_avail_out (ds_strm s)) 0); [apply gzk_err_return|].
  cbv zeta.
  match goal with |- gzk (fst (let '(s0, r) := ?P in _)) = _ => set (PR := P) end.
  assert (HP : gzk (fst PR) = gzk s).
  { subst PR. destruct (negb (Z.eqb (ds_pending (set_last_flush s flush)) 0)).
    - destruct (Z.eqb (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush)))) 0); cbn [fst]; gzR.
    - destruct (_ && _ && _); [unfold err_return; cbn [fst]| cbn [fst]]; gzR. }
  clearbody PR. destruct PR as [s1 [rc1|]]; cbn [fst] in HP |- *; [exact HP|].
  destruct (Z.eqb (ds_status s1) FINISH_STATE && _); [rewrite gzk_err_return; exact HP|].
  set (s2 := if Z.eqb (ds_status s1) INIT_STATE && Z.eqb (ds_wrap s1) 0 then set_status s1 BUSY_STATE else s1).
  assert (G2 : gzk s2 = gzk s) by (subst s2; destruct (_ && _); [rewrite gzk_set_status'; exact HP| exact HP]). clearbody s2.
  set (ZR := if Z.eqb (ds_status s2) INIT_STATE then deflate_zlib_header s2 else (s2, None)).
  assert (G3 : gzk (fst ZR) = gzk s)
    by (subst ZR; destruct (Z.eqb (ds_status s2) INIT_STATE); [rewrite gzk_deflate_zlib_header; exact G2| exact G2]).
  clearbody ZR. destruct ZR as [s3 [rc3|]]; cbn [fst] in G3 |- *; [exact G3|].
  set (GR := if Z.eqb (ds_status s3) GZIP_STATE then deflate_gzip_header_g gzh s3 else (s3, None)).
  assert (G4 : gzk (fst GR) = gzk s)
    by (subst GR; destruct (Z.eqb (ds_status s3) GZIP_STATE); [rewrite gzk_gzip_header_g; exact G3| exact G3]).
  clearbody GR. destruct GR as [s4 [rc4|]]; cbn [fst] in G4 |- *; [exact G4|].
  pose proof (gzk_extra_state gzh s4) as G5. rewrite G4 in G5.
  destruct (deflate_extra_state gzh s4) as [s5 [rc5|]]; cbn [fst] in G5 |- *; [exact G5|].
  pose proof (gzk_name_state gzh s5) as G6. rewrite G5 in G6.
  destruct (deflate_name_state gzh s5) as [s6 [rc6|]]; cbn [fst] in G6 |- *; [exact G6|].
  pose proof (gzk_comment_state gzh s6) as G7. rewrite G6 in G7.
  destruct (deflate_comment_state gzh s6) as [s7 [rc7|]]; cbn [fst] in G7 |- *; [exact G7|].
  pose proof (gzk_hcrc_state gzh s7) as G8. rewrite G7 in G8.
  destruct (deflate_hcrc_state gzh s7) as [s8 [rc8|]]; cbn [fst] in G8 |- *; [exact G8|].
  pose proof (gzk_deflate_blocks s8 flush) as G9. rewrite G8 in G9.
  destruct (deflate_blocks s8 flush) as [s9 [rc9|]]; cbn [fst] in G9 |- *; [exact G9|].
  destruct (negb (Z.eqb flush Z_FINISH)); [exact G9|].
  destruct (Z.leb (ds_wrap s9) 0); [exact G9|].
  rewrite gzk_deflate_trailer. exact G9.
Qed.
Lemma dgm_gzhead : forall gzh ds zc fl ds' zr, deflate_gm gzh ds zc fl = (ds', zr) -> ds_gzhead ds' = ds_gzhead ds.
Proof.
  intros gzh ds zc fl ds' zr E. unfold deflate_gm in E.
  pose proof (gzk_deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) fl) as G.
  destruct (deflate_core_g gzh _ fl) as [s1 rc]. injection E as <- _. exact G.
Qed.

 
Lemma gzk_params_switch : forall s level strategy, gzk (deflateParams_switch s level strategy) = gzk s.
Proof.
  intros s level strategy. unfold deflateParams_switch. cbv zeta.
  destruct (configuration_table level) as [[[good lazy] nice] chain]. cbv beta iota zeta. gzR.
Qed.
Lemma gzk_params_pcore : forall gzh s level strategy, gzk (fst (deflateParams_pcore gzh s level strategy)) = gzk s.
Proof.
  intros gzh s level strategy. unfold deflateParams_pcore.
  destruct (deflateStateCheck s); [reflexivity|].
  cbv zeta. destruct (_ || _ || _ || _); [reflexivity|].
  match goal with |- gzk (fst (let '(s0, r) := ?P in _)) = _ => set (PR := P) end.
  assert (HP : gzk (fst PR) = gzk s).
  { subst PR. destruct (_ && _); [| reflexivity].
    pose proof (gzk_deflate_core_g gzh s Z_BLOCK) as G1. destruct (deflate_core_g gzh s Z_BLOCK) as [s1 err]. cbn [fst] in G1.
    destruct (Z.eqb err Z_STREAM_ERROR); [exact G1|]. destruct (_ || _); exact G1. }
  clearbody PR. destruct PR as [s1 [rc1|]]; cbn [fst] in HP |- *; [exact HP|].
  rewrite gzk_params_switch. exact HP.
Qed.
Lemma dparams_gzhead : forall gzh ds zc level strategy ds' zr,
  deflateParams_pm gzh ds zc level strategy = (ds', zr) -> ds_gzhead ds' = ds_gzhead ds.
Proof.
  intros gzh ds zc level strategy ds' zr E. unfold deflateParams_pm in E.
  pose proof (gzk_params_pcore gzh (set_strm ds (cstrm_of_call zc)) level strategy) as G.
  destruct (deflateParams_pcore gzh _ level strategy) as [s1 rc]. injection E as <- _. exact G.
Qed.

Print Assumptions dgm_gzhead.
Print Assumptions dparams_gzhead.
