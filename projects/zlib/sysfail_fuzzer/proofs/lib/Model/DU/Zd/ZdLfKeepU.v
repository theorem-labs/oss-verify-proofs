(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate ZdLfKeepU to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/DeflInvBk.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import RefDeflatePost.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition lfk (s : deflate_state) :=
  (ds_self_blk s, ds_window_blk s, ds_prev_blk s, ds_head_blk s, ds_pending_buf_blk s, ds_w_size s, ds_hash_size s, ds_lit_bufsize s,
   ds_last_flush s).

Lemma lfk_kp : forall a b, kproj a = kproj b -> lfk a = lfk b.
Proof.
  intros a b K. unfold lfk.
  rewrite (kp_self_blk _ _ K), (kp_window_blk _ _ K), (kp_prev_blk _ _ K), (kp_head_blk _ _ K), (kp_pending_buf_blk _ _ K),
          (kp_w_size _ _ K), (kp_hash_size _ _ K), (kp_lit_bufsize _ _ K), (kp_last_flush _ _ K). reflexivity.
Qed.
 

 
Lemma lfk_tr_tally_lit : forall s c, lfk (fst (tr_tally_lit s c)) = lfk s.
Proof. intros s c. rewrite (lfk_kp _ _ (kp_tr_tally_lit s c)). reflexivity. Qed.
Lemma lfk_tr_tally_dist : forall s d l, lfk (fst (tr_tally_dist s d l)) = lfk s.
Proof. intros s d l. rewrite (lfk_kp _ _ (kp_tr_tally_dist s d l)). reflexivity. Qed.
Lemma lfk_tr_flush_block : forall s buf len last, lfk (tr_flush_block s buf len last) = lfk s.
Proof. intros. exact (lfk_kp _ _ (kp_tr_flush_block s buf len last)). Qed.
Lemma lfk_tr_stored_block : forall s buf len last, lfk (tr_stored_block s buf len last) = lfk s.
Proof. intros. exact (lfk_kp _ _ (kp_tr_stored_block s buf len last)). Qed.
Lemma lfk_tr_align : forall s, lfk (tr_align s) = lfk s.
Proof. intros. exact (lfk_kp _ _ (kp_tr_align s)). Qed.
Lemma lfk_bi_flush : forall s, lfk (bi_flush s) = lfk s.
Proof. intros. unfold bi_flush, put_short. destruct (_ =? _); [reflexivity|]. destruct (_ <=? _); reflexivity. Qed.
Lemma lfk_flush_pending : forall s, lfk (flush_pending s) = lfk s.
Proof.
  intros. unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (_ =? 0); [apply lfk_bi_flush|]. rewrite <- (lfk_bi_flush s). destruct (_ =? 0); reflexivity.
Qed.


Ltac lfkgoA1 :=
  lazymatch goal with
  | |- lfk ?x = lfk ?x => reflexivity
  | |- lfk (let x := ?t in @?E x) = lfk ?s0 =>
      first [ is_var t; change (lfk (E t) = lfk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lfk t = lfk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lfk (fst (let x := ?t in @?E x)) = lfk ?s0 =>
      first [ is_var t; change (lfk (fst (E t)) = lfk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lfk t = lfk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lfk (fst (?a, ?b)) = _ => change (lfk (fst (a, b))) with (lfk a)
  | |- lfk (set_bi_buf ?a ?v) = _ => change (lfk (set_bi_buf a v)) with (lfk a)
  | |- lfk (set_bi_valid ?a ?v) = _ => change (lfk (set_bi_valid a v)) with (lfk a)
  | |- lfk (set_bl_count ?a ?v) = _ => change (lfk (set_bl_count a v)) with (lfk a)
  | |- lfk (set_bl_max_code ?a ?v) = _ => change (lfk (set_bl_max_code a v)) with (lfk a)
  | |- lfk (set_bl_tree_dl ?a ?v) = _ => change (lfk (set_bl_tree_dl a v)) with (lfk a)
  | |- lfk (set_bl_tree_fc ?a ?v) = _ => change (lfk (set_bl_tree_fc a v)) with (lfk a)
  | |- lfk (set_block_start ?a ?v) = _ => change (lfk (set_block_start a v)) with (lfk a)
  | |- lfk (set_d_max_code ?a ?v) = _ => change (lfk (set_d_max_code a v)) with (lfk a)
  | |- lfk (set_depth ?a ?v) = _ => change (lfk (set_depth a v)) with (lfk a)
  | |- lfk (set_dyn_dtree_dl ?a ?v) = _ => change (lfk (set_dyn_dtree_dl a v)) with (lfk a)
  | |- lfk (set_dyn_dtree_fc ?a ?v) = _ => change (lfk (set_dyn_dtree_fc a v)) with (lfk a)
  | |- lfk (set_dyn_ltree_dl ?a ?v) = _ => change (lfk (set_dyn_ltree_dl a v)) with (lfk a)
  | |- lfk (set_dyn_ltree_fc ?a ?v) = _ => change (lfk (set_dyn_ltree_fc a v)) with (lfk a)
  | |- lfk (set_good_match ?a ?v) = _ => change (lfk (set_good_match a v)) with (lfk a)
  | |- lfk (set_gzhead ?a ?v) = _ => change (lfk (set_gzhead a v)) with (lfk a)
  | |- lfk (set_gzindex ?a ?v) = _ => change (lfk (set_gzindex a v)) with (lfk a)
  | |- lfk (set_hash_bits ?a ?v) = _ => change (lfk (set_hash_bits a v)) with (lfk a)
  | |- lfk (set_hash_mask ?a ?v) = _ => change (lfk (set_hash_mask a v)) with (lfk a)
  | |- lfk (set_hash_shift ?a ?v) = _ => change (lfk (set_hash_shift a v)) with (lfk a)
  | |- lfk (set_head ?a ?v) = _ => change (lfk (set_head a v)) with (lfk a)
  | |- lfk (set_heap ?a ?v) = _ => change (lfk (set_heap a v)) with (lfk a)
  | |- lfk (set_heap_len ?a ?v) = _ => change (lfk (set_heap_len a v)) with (lfk a)
  | |- lfk (set_heap_max ?a ?v) = _ => change (lfk (set_heap_max a v)) with (lfk a)
  | |- lfk (set_high_water ?a ?v) = _ => change (lfk (set_high_water a v)) with (lfk a)
  | |- lfk (set_ins_h ?a ?v) = _ => change (lfk (set_ins_h a v)) with (lfk a)
  | |- lfk (set_insert ?a ?v) = _ => change (lfk (set_insert a v)) with (lfk a)
  | |- lfk (set_l_max_code ?a ?v) = _ => change (lfk (set_l_max_code a v)) with (lfk a)
  | |- lfk (set_last_flush ?a ?v) = _ => change (lfk (set_last_flush a v)) with (lfk a)
  | |- lfk (set_level ?a ?v) = _ => change (lfk (set_level a v)) with (lfk a)
  | |- lfk (set_lookahead ?a ?v) = _ => change (lfk (set_lookahead a v)) with (lfk a)
  | |- lfk (set_match_available ?a ?v) = _ => change (lfk (set_match_available a v)) with (lfk a)
  | |- lfk (set_match_length ?a ?v) = _ => change (lfk (set_match_length a v)) with (lfk a)
  | |- lfk (set_match_start ?a ?v) = _ => change (lfk (set_match_start a v)) with (lfk a)
  | |- lfk (set_matches ?a ?v) = _ => change (lfk (set_matches a v)) with (lfk a)
  | |- lfk (set_max_chain_length ?a ?v) = _ => change (lfk (set_max_chain_length a v)) with (lfk a)
  | |- lfk (set_max_lazy_match ?a ?v) = _ => change (lfk (set_max_lazy_match a v)) with (lfk a)
  | |- lfk (set_method ?a ?v) = _ => change (lfk (set_method a v)) with (lfk a)
  | |- lfk (set_nice_match ?a ?v) = _ => change (lfk (set_nice_match a v)) with (lfk a)
  | |- lfk (set_opt_len ?a ?v) = _ => change (lfk (set_opt_len a v)) with (lfk a)
  | |- lfk (set_pending ?a ?v) = _ => change (lfk (set_pending a v)) with (lfk a)
  | |- lfk (set_pending_buf ?a ?v) = _ => change (lfk (set_pending_buf a v)) with (lfk a)
  | |- lfk (set_pending_buf_size ?a ?v) = _ => change (lfk (set_pending_buf_size a v)) with (lfk a)
  | |- lfk (set_pending_out ?a ?v) = _ => change (lfk (set_pending_out a v)) with (lfk a)
  | |- lfk (set_prev ?a ?v) = _ => change (lfk (set_prev a v)) with (lfk a)
  | |- lfk (set_slid ?a ?v) = _ => change (lfk (set_slid a v)) with (lfk a)
  | |- lfk (set_prev_length ?a ?v) = _ => change (lfk (set_prev_length a v)) with (lfk a)
  | |- lfk (set_prev_match ?a ?v) = _ => change (lfk (set_prev_match a v)) with (lfk a)
  | |- lfk (set_static_len ?a ?v) = _ => change (lfk (set_static_len a v)) with (lfk a)
  | |- lfk (set_status ?a ?v) = _ => change (lfk (set_status a v)) with (lfk a)
  | |- lfk (set_strategy ?a ?v) = _ => change (lfk (set_strategy a v)) with (lfk a)
  | |- lfk (set_strm ?a ?v) = _ => change (lfk (set_strm a v)) with (lfk a)
  | |- lfk (set_strstart ?a ?v) = _ => change (lfk (set_strstart a v)) with (lfk a)
  | |- lfk (set_sym_end ?a ?v) = _ => change (lfk (set_sym_end a v)) with (lfk a)
  | |- lfk (set_sym_next ?a ?v) = _ => change (lfk (set_sym_next a v)) with (lfk a)
  | |- lfk (set_w_bits ?a ?v) = _ => change (lfk (set_w_bits a v)) with (lfk a)
  | |- lfk (set_w_mask ?a ?v) = _ => change (lfk (set_w_mask a v)) with (lfk a)
  | |- lfk (set_window ?a ?v) = _ => change (lfk (set_window a v)) with (lfk a)
  | |- lfk (set_window_size ?a ?v) = _ => change (lfk (set_window_size a v)) with (lfk a)
  | |- lfk (set_wrap ?a ?v) = _ => change (lfk (set_wrap a v)) with (lfk a)
  | |- lfk (put_byte ?a ?v) = _ => change (lfk (put_byte a v)) with (lfk a)
  | |- lfk (putShortMSB ?a ?v) = _ => change (lfk (putShortMSB a v)) with (lfk a)
  | |- lfk (set_tree_fc ?a ?v ?w) = _ => change (lfk (set_tree_fc a v w)) with (lfk a)
  | |- lfk (set_tree_dl ?a ?v ?w) = _ => change (lfk (set_tree_dl a v w)) with (lfk a)
  | |- lfk (set_max_code ?a ?v ?w) = _ => change (lfk (set_max_code a v w)) with (lfk a)
  | |- lfk (sym_buf_set ?a ?v ?w) = _ => change (lfk (sym_buf_set a v w)) with (lfk a)
  | |- lfk (set_Freq ?a ?v ?w ?x) = _ => change (lfk (set_Freq a v w x)) with (lfk a)
  | |- lfk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lfk_tr_flush_block a x0 x1 x2))
  | |- lfk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lfk_tr_stored_block a x0 x1 x2))
  | |- lfk (tr_align ?a ) = _ => apply (eq_trans (lfk_tr_align a ))
  | |- lfk (flush_pending ?a ) = _ => apply (eq_trans (lfk_flush_pending a ))
  | |- lfk (bi_flush ?a ) = _ => apply (eq_trans (lfk_bi_flush a ))
  | |- lfk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (lfk_tr_tally_lit a x0))
  | |- lfk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_tr_tally_dist a x0 x1))
  | |- lfk (match ?t with pair _ _ => _ end) = lfk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lfk (fst t) = lfk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lfk (fst (match ?t with pair _ _ => _ end)) = lfk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lfk (fst t) = lfk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lfk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (if ?c then _ else _) = _ => destruct c
  | |- lfk (fst (if ?c then _ else _)) = _ => destruct c
  | |- lfk ?y = lfk _ => is_var y; assumption
  end.
Ltac lfkgoA := repeat lfkgoA1.

 
 
 

Lemma lfk_insert_string : forall s str, lfk (fst (insert_string s str)) = lfk s.
Proof. intros. cbv beta delta [insert_string]. lfkgoA. Qed.
Lemma lfk_clear_hash : forall s, lfk (clear_hash s) = lfk s.
Proof. intros. cbv beta delta [clear_hash]. lfkgoA. Qed.
Lemma lfk_slide_hash : forall s, lfk (slide_hash s) = lfk s.
Proof. intros. cbv beta delta [slide_hash]. lfkgoA. Qed.
Lemma lfk_read_buf : forall s dst size, lfk (fst (read_buf s dst size)) = lfk s.
Proof. intros. cbv beta delta [read_buf]. lfkgoA. Qed.
Lemma lfk_fill_window_insert : forall f s str, lfk (fill_window_insert f s str) = lfk s.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|]. cbn [fill_window_insert].
  lfkgoA; apply (eq_trans (IH _ _)); lfkgoA.
Qed.

Ltac lfkgoB1 :=
  lazymatch goal with
  | |- lfk ?x = lfk ?x => reflexivity
  | |- lfk (let x := ?t in @?E x) = lfk ?s0 =>
      first [ is_var t; change (lfk (E t) = lfk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lfk t = lfk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lfk (fst (let x := ?t in @?E x)) = lfk ?s0 =>
      first [ is_var t; change (lfk (fst (E t)) = lfk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lfk t = lfk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lfk (fst (?a, ?b)) = _ => change (lfk (fst (a, b))) with (lfk a)
  | |- lfk (set_bi_buf ?a ?v) = _ => change (lfk (set_bi_buf a v)) with (lfk a)
  | |- lfk (set_bi_valid ?a ?v) = _ => change (lfk (set_bi_valid a v)) with (lfk a)
  | |- lfk (set_bl_count ?a ?v) = _ => change (lfk (set_bl_count a v)) with (lfk a)
  | |- lfk (set_bl_max_code ?a ?v) = _ => change (lfk (set_bl_max_code a v)) with (lfk a)
  | |- lfk (set_bl_tree_dl ?a ?v) = _ => change (lfk (set_bl_tree_dl a v)) with (lfk a)
  | |- lfk (set_bl_tree_fc ?a ?v) = _ => change (lfk (set_bl_tree_fc a v)) with (lfk a)
  | |- lfk (set_block_start ?a ?v) = _ => change (lfk (set_block_start a v)) with (lfk a)
  | |- lfk (set_d_max_code ?a ?v) = _ => change (lfk (set_d_max_code a v)) with (lfk a)
  | |- lfk (set_depth ?a ?v) = _ => change (lfk (set_depth a v)) with (lfk a)
  | |- lfk (set_dyn_dtree_dl ?a ?v) = _ => change (lfk (set_dyn_dtree_dl a v)) with (lfk a)
  | |- lfk (set_dyn_dtree_fc ?a ?v) = _ => change (lfk (set_dyn_dtree_fc a v)) with (lfk a)
  | |- lfk (set_dyn_ltree_dl ?a ?v) = _ => change (lfk (set_dyn_ltree_dl a v)) with (lfk a)
  | |- lfk (set_dyn_ltree_fc ?a ?v) = _ => change (lfk (set_dyn_ltree_fc a v)) with (lfk a)
  | |- lfk (set_good_match ?a ?v) = _ => change (lfk (set_good_match a v)) with (lfk a)
  | |- lfk (set_gzhead ?a ?v) = _ => change (lfk (set_gzhead a v)) with (lfk a)
  | |- lfk (set_gzindex ?a ?v) = _ => change (lfk (set_gzindex a v)) with (lfk a)
  | |- lfk (set_hash_bits ?a ?v) = _ => change (lfk (set_hash_bits a v)) with (lfk a)
  | |- lfk (set_hash_mask ?a ?v) = _ => change (lfk (set_hash_mask a v)) with (lfk a)
  | |- lfk (set_hash_shift ?a ?v) = _ => change (lfk (set_hash_shift a v)) with (lfk a)
  | |- lfk (set_head ?a ?v) = _ => change (lfk (set_head a v)) with (lfk a)
  | |- lfk (set_heap ?a ?v) = _ => change (lfk (set_heap a v)) with (lfk a)
  | |- lfk (set_heap_len ?a ?v) = _ => change (lfk (set_heap_len a v)) with (lfk a)
  | |- lfk (set_heap_max ?a ?v) = _ => change (lfk (set_heap_max a v)) with (lfk a)
  | |- lfk (set_high_water ?a ?v) = _ => change (lfk (set_high_water a v)) with (lfk a)
  | |- lfk (set_ins_h ?a ?v) = _ => change (lfk (set_ins_h a v)) with (lfk a)
  | |- lfk (set_insert ?a ?v) = _ => change (lfk (set_insert a v)) with (lfk a)
  | |- lfk (set_l_max_code ?a ?v) = _ => change (lfk (set_l_max_code a v)) with (lfk a)
  | |- lfk (set_last_flush ?a ?v) = _ => change (lfk (set_last_flush a v)) with (lfk a)
  | |- lfk (set_level ?a ?v) = _ => change (lfk (set_level a v)) with (lfk a)
  | |- lfk (set_lookahead ?a ?v) = _ => change (lfk (set_lookahead a v)) with (lfk a)
  | |- lfk (set_match_available ?a ?v) = _ => change (lfk (set_match_available a v)) with (lfk a)
  | |- lfk (set_match_length ?a ?v) = _ => change (lfk (set_match_length a v)) with (lfk a)
  | |- lfk (set_match_start ?a ?v) = _ => change (lfk (set_match_start a v)) with (lfk a)
  | |- lfk (set_matches ?a ?v) = _ => change (lfk (set_matches a v)) with (lfk a)
  | |- lfk (set_max_chain_length ?a ?v) = _ => change (lfk (set_max_chain_length a v)) with (lfk a)
  | |- lfk (set_max_lazy_match ?a ?v) = _ => change (lfk (set_max_lazy_match a v)) with (lfk a)
  | |- lfk (set_method ?a ?v) = _ => change (lfk (set_method a v)) with (lfk a)
  | |- lfk (set_nice_match ?a ?v) = _ => change (lfk (set_nice_match a v)) with (lfk a)
  | |- lfk (set_opt_len ?a ?v) = _ => change (lfk (set_opt_len a v)) with (lfk a)
  | |- lfk (set_pending ?a ?v) = _ => change (lfk (set_pending a v)) with (lfk a)
  | |- lfk (set_pending_buf ?a ?v) = _ => change (lfk (set_pending_buf a v)) with (lfk a)
  | |- lfk (set_pending_buf_size ?a ?v) = _ => change (lfk (set_pending_buf_size a v)) with (lfk a)
  | |- lfk (set_pending_out ?a ?v) = _ => change (lfk (set_pending_out a v)) with (lfk a)
  | |- lfk (set_prev ?a ?v) = _ => change (lfk (set_prev a v)) with (lfk a)
  | |- lfk (set_slid ?a ?v) = _ => change (lfk (set_slid a v)) with (lfk a)
  | |- lfk (set_prev_length ?a ?v) = _ => change (lfk (set_prev_length a v)) with (lfk a)
  | |- lfk (set_prev_match ?a ?v) = _ => change (lfk (set_prev_match a v)) with (lfk a)
  | |- lfk (set_static_len ?a ?v) = _ => change (lfk (set_static_len a v)) with (lfk a)
  | |- lfk (set_status ?a ?v) = _ => change (lfk (set_status a v)) with (lfk a)
  | |- lfk (set_strategy ?a ?v) = _ => change (lfk (set_strategy a v)) with (lfk a)
  | |- lfk (set_strm ?a ?v) = _ => change (lfk (set_strm a v)) with (lfk a)
  | |- lfk (set_strstart ?a ?v) = _ => change (lfk (set_strstart a v)) with (lfk a)
  | |- lfk (set_sym_end ?a ?v) = _ => change (lfk (set_sym_end a v)) with (lfk a)
  | |- lfk (set_sym_next ?a ?v) = _ => change (lfk (set_sym_next a v)) with (lfk a)
  | |- lfk (set_w_bits ?a ?v) = _ => change (lfk (set_w_bits a v)) with (lfk a)
  | |- lfk (set_w_mask ?a ?v) = _ => change (lfk (set_w_mask a v)) with (lfk a)
  | |- lfk (set_window ?a ?v) = _ => change (lfk (set_window a v)) with (lfk a)
  | |- lfk (set_window_size ?a ?v) = _ => change (lfk (set_window_size a v)) with (lfk a)
  | |- lfk (set_wrap ?a ?v) = _ => change (lfk (set_wrap a v)) with (lfk a)
  | |- lfk (put_byte ?a ?v) = _ => change (lfk (put_byte a v)) with (lfk a)
  | |- lfk (putShortMSB ?a ?v) = _ => change (lfk (putShortMSB a v)) with (lfk a)
  | |- lfk (set_tree_fc ?a ?v ?w) = _ => change (lfk (set_tree_fc a v w)) with (lfk a)
  | |- lfk (set_tree_dl ?a ?v ?w) = _ => change (lfk (set_tree_dl a v w)) with (lfk a)
  | |- lfk (set_max_code ?a ?v ?w) = _ => change (lfk (set_max_code a v w)) with (lfk a)
  | |- lfk (sym_buf_set ?a ?v ?w) = _ => change (lfk (sym_buf_set a v w)) with (lfk a)
  | |- lfk (set_Freq ?a ?v ?w ?x) = _ => change (lfk (set_Freq a v w x)) with (lfk a)
  | |- lfk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lfk_tr_flush_block a x0 x1 x2))
  | |- lfk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lfk_tr_stored_block a x0 x1 x2))
  | |- lfk (tr_align ?a ) = _ => apply (eq_trans (lfk_tr_align a ))
  | |- lfk (flush_pending ?a ) = _ => apply (eq_trans (lfk_flush_pending a ))
  | |- lfk (bi_flush ?a ) = _ => apply (eq_trans (lfk_bi_flush a ))
  | |- lfk (clear_hash ?a ) = _ => apply (eq_trans (lfk_clear_hash a ))
  | |- lfk (slide_hash ?a ) = _ => apply (eq_trans (lfk_slide_hash a ))
  | |- lfk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (lfk_tr_tally_lit a x0))
  | |- lfk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_tr_tally_dist a x0 x1))
  | |- lfk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (lfk_insert_string a x0))
  | |- lfk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_read_buf a x0 x1))
  | |- lfk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (lfk_fill_window_insert fu a x0))
  | |- lfk (match ?t with pair _ _ => _ end) = lfk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lfk (fst t) = lfk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lfk (fst (match ?t with pair _ _ => _ end)) = lfk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lfk (fst t) = lfk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lfk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (if ?c then _ else _) = _ => destruct c
  | |- lfk (fst (if ?c then _ else _)) = _ => destruct c
  | |- lfk ?y = lfk _ => is_var y; assumption
  end.
Ltac lfkgoB := repeat lfkgoB1.

Lemma lfk_fill_window_body : forall s wsize, lfk (fst (fill_window_body s wsize)) = lfk s.
Proof. intros. cbv beta delta [fill_window_body]. lfkgoB. Qed.
Lemma lfk_fill_window_loop : forall f s wsize, lfk (fill_window_loop f s wsize) = lfk s.
Proof.
  induction f as [|f IH]; intros s wsize; [reflexivity|]. cbn [fill_window_loop].
  pose proof (lfk_fill_window_body s wsize) as X. destruct (fill_window_body s wsize) as [s1 b]. cbn [fst] in X.
  destruct b; [exact X|]. destruct (_ && _); [rewrite IH|]; exact X.
Qed.
Lemma lfk_fill_window_high : forall s, lfk (fill_window_high s) = lfk s.
Proof. intros. cbv beta delta [fill_window_high]. lfkgoB. Qed.
Lemma lfk_fill_window : forall s, lfk (fill_window s) = lfk s.
Proof. intros. cbv beta delta [fill_window]. cbv zeta. rewrite lfk_fill_window_high. apply lfk_fill_window_loop. Qed.
Lemma lfk_longest_match_body : forall s a b c d e f g,
  lfk (fst (fst (fst (fst (fst (fst (longest_match_body s a b c d e f g))))))) = lfk s.
Proof.
  intros. cbv beta delta [longest_match_body]. cbv zeta.
  repeat (first [ reflexivity | match goal with |- context [if ?c then _ else _] => destruct c end ]; cbn [fst snd]).
Qed.
Lemma lfk_longest_match_loop : forall fuel s a b c d e f g, lfk (fst (longest_match_loop fuel s a b c d e f g)) = lfk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [longest_match_loop].
  pose proof (lfk_longest_match_body s a b c d e f g) as X.
  destruct (longest_match_body s a b c d e f g) as [[[[[[s1 x1] x2] x3] x4] x5] cont]. cbn [fst] in X.
  destruct cont; [rewrite IH|]; exact X.
Qed.
Lemma lfk_longest_match : forall s cur, lfk (fst (longest_match s cur)) = lfk s.
Proof.
  intros. cbv beta delta [longest_match]. cbv zeta.
  match goal with |- context [lm_trips ?m s cur ?a ?b ?c ?d ?e ?f] => destruct (lm_trips_loop m s cur a b c d e f) as [?fuel ->] end.
  match goal with |- context [longest_match_loop ?n s cur ?a ?b ?c ?d ?e ?f] =>
    pose proof (lfk_longest_match_loop n s cur a b c d e f) as X; destruct (longest_match_loop n s cur a b c d e f) as [s1 bl] end.
  cbn [fst] in X. destruct (_ <=? _); exact X.
Qed.
Lemma lfk_flush_block_only : forall s last, lfk (flush_block_only s last) = lfk s.
Proof. intros. cbv beta delta [flush_block_only]. lfkgoB. Qed.

Ltac lfkgoC1 :=
  lazymatch goal with
  | |- lfk ?x = lfk ?x => reflexivity
  | |- lfk (let x := ?t in @?E x) = lfk ?s0 =>
      first [ is_var t; change (lfk (E t) = lfk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lfk t = lfk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lfk (fst (let x := ?t in @?E x)) = lfk ?s0 =>
      first [ is_var t; change (lfk (fst (E t)) = lfk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lfk t = lfk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lfk (fst (?a, ?b)) = _ => change (lfk (fst (a, b))) with (lfk a)
  | |- lfk (set_bi_buf ?a ?v) = _ => change (lfk (set_bi_buf a v)) with (lfk a)
  | |- lfk (set_bi_valid ?a ?v) = _ => change (lfk (set_bi_valid a v)) with (lfk a)
  | |- lfk (set_bl_count ?a ?v) = _ => change (lfk (set_bl_count a v)) with (lfk a)
  | |- lfk (set_bl_max_code ?a ?v) = _ => change (lfk (set_bl_max_code a v)) with (lfk a)
  | |- lfk (set_bl_tree_dl ?a ?v) = _ => change (lfk (set_bl_tree_dl a v)) with (lfk a)
  | |- lfk (set_bl_tree_fc ?a ?v) = _ => change (lfk (set_bl_tree_fc a v)) with (lfk a)
  | |- lfk (set_block_start ?a ?v) = _ => change (lfk (set_block_start a v)) with (lfk a)
  | |- lfk (set_d_max_code ?a ?v) = _ => change (lfk (set_d_max_code a v)) with (lfk a)
  | |- lfk (set_depth ?a ?v) = _ => change (lfk (set_depth a v)) with (lfk a)
  | |- lfk (set_dyn_dtree_dl ?a ?v) = _ => change (lfk (set_dyn_dtree_dl a v)) with (lfk a)
  | |- lfk (set_dyn_dtree_fc ?a ?v) = _ => change (lfk (set_dyn_dtree_fc a v)) with (lfk a)
  | |- lfk (set_dyn_ltree_dl ?a ?v) = _ => change (lfk (set_dyn_ltree_dl a v)) with (lfk a)
  | |- lfk (set_dyn_ltree_fc ?a ?v) = _ => change (lfk (set_dyn_ltree_fc a v)) with (lfk a)
  | |- lfk (set_good_match ?a ?v) = _ => change (lfk (set_good_match a v)) with (lfk a)
  | |- lfk (set_gzhead ?a ?v) = _ => change (lfk (set_gzhead a v)) with (lfk a)
  | |- lfk (set_gzindex ?a ?v) = _ => change (lfk (set_gzindex a v)) with (lfk a)
  | |- lfk (set_hash_bits ?a ?v) = _ => change (lfk (set_hash_bits a v)) with (lfk a)
  | |- lfk (set_hash_mask ?a ?v) = _ => change (lfk (set_hash_mask a v)) with (lfk a)
  | |- lfk (set_hash_shift ?a ?v) = _ => change (lfk (set_hash_shift a v)) with (lfk a)
  | |- lfk (set_head ?a ?v) = _ => change (lfk (set_head a v)) with (lfk a)
  | |- lfk (set_heap ?a ?v) = _ => change (lfk (set_heap a v)) with (lfk a)
  | |- lfk (set_heap_len ?a ?v) = _ => change (lfk (set_heap_len a v)) with (lfk a)
  | |- lfk (set_heap_max ?a ?v) = _ => change (lfk (set_heap_max a v)) with (lfk a)
  | |- lfk (set_high_water ?a ?v) = _ => change (lfk (set_high_water a v)) with (lfk a)
  | |- lfk (set_ins_h ?a ?v) = _ => change (lfk (set_ins_h a v)) with (lfk a)
  | |- lfk (set_insert ?a ?v) = _ => change (lfk (set_insert a v)) with (lfk a)
  | |- lfk (set_l_max_code ?a ?v) = _ => change (lfk (set_l_max_code a v)) with (lfk a)
  | |- lfk (set_last_flush ?a ?v) = _ => change (lfk (set_last_flush a v)) with (lfk a)
  | |- lfk (set_level ?a ?v) = _ => change (lfk (set_level a v)) with (lfk a)
  | |- lfk (set_lookahead ?a ?v) = _ => change (lfk (set_lookahead a v)) with (lfk a)
  | |- lfk (set_match_available ?a ?v) = _ => change (lfk (set_match_available a v)) with (lfk a)
  | |- lfk (set_match_length ?a ?v) = _ => change (lfk (set_match_length a v)) with (lfk a)
  | |- lfk (set_match_start ?a ?v) = _ => change (lfk (set_match_start a v)) with (lfk a)
  | |- lfk (set_matches ?a ?v) = _ => change (lfk (set_matches a v)) with (lfk a)
  | |- lfk (set_max_chain_length ?a ?v) = _ => change (lfk (set_max_chain_length a v)) with (lfk a)
  | |- lfk (set_max_lazy_match ?a ?v) = _ => change (lfk (set_max_lazy_match a v)) with (lfk a)
  | |- lfk (set_method ?a ?v) = _ => change (lfk (set_method a v)) with (lfk a)
  | |- lfk (set_nice_match ?a ?v) = _ => change (lfk (set_nice_match a v)) with (lfk a)
  | |- lfk (set_opt_len ?a ?v) = _ => change (lfk (set_opt_len a v)) with (lfk a)
  | |- lfk (set_pending ?a ?v) = _ => change (lfk (set_pending a v)) with (lfk a)
  | |- lfk (set_pending_buf ?a ?v) = _ => change (lfk (set_pending_buf a v)) with (lfk a)
  | |- lfk (set_pending_buf_size ?a ?v) = _ => change (lfk (set_pending_buf_size a v)) with (lfk a)
  | |- lfk (set_pending_out ?a ?v) = _ => change (lfk (set_pending_out a v)) with (lfk a)
  | |- lfk (set_prev ?a ?v) = _ => change (lfk (set_prev a v)) with (lfk a)
  | |- lfk (set_slid ?a ?v) = _ => change (lfk (set_slid a v)) with (lfk a)
  | |- lfk (set_prev_length ?a ?v) = _ => change (lfk (set_prev_length a v)) with (lfk a)
  | |- lfk (set_prev_match ?a ?v) = _ => change (lfk (set_prev_match a v)) with (lfk a)
  | |- lfk (set_static_len ?a ?v) = _ => change (lfk (set_static_len a v)) with (lfk a)
  | |- lfk (set_status ?a ?v) = _ => change (lfk (set_status a v)) with (lfk a)
  | |- lfk (set_strategy ?a ?v) = _ => change (lfk (set_strategy a v)) with (lfk a)
  | |- lfk (set_strm ?a ?v) = _ => change (lfk (set_strm a v)) with (lfk a)
  | |- lfk (set_strstart ?a ?v) = _ => change (lfk (set_strstart a v)) with (lfk a)
  | |- lfk (set_sym_end ?a ?v) = _ => change (lfk (set_sym_end a v)) with (lfk a)
  | |- lfk (set_sym_next ?a ?v) = _ => change (lfk (set_sym_next a v)) with (lfk a)
  | |- lfk (set_w_bits ?a ?v) = _ => change (lfk (set_w_bits a v)) with (lfk a)
  | |- lfk (set_w_mask ?a ?v) = _ => change (lfk (set_w_mask a v)) with (lfk a)
  | |- lfk (set_window ?a ?v) = _ => change (lfk (set_window a v)) with (lfk a)
  | |- lfk (set_window_size ?a ?v) = _ => change (lfk (set_window_size a v)) with (lfk a)
  | |- lfk (set_wrap ?a ?v) = _ => change (lfk (set_wrap a v)) with (lfk a)
  | |- lfk (put_byte ?a ?v) = _ => change (lfk (put_byte a v)) with (lfk a)
  | |- lfk (putShortMSB ?a ?v) = _ => change (lfk (putShortMSB a v)) with (lfk a)
  | |- lfk (set_tree_fc ?a ?v ?w) = _ => change (lfk (set_tree_fc a v w)) with (lfk a)
  | |- lfk (set_tree_dl ?a ?v ?w) = _ => change (lfk (set_tree_dl a v w)) with (lfk a)
  | |- lfk (set_max_code ?a ?v ?w) = _ => change (lfk (set_max_code a v w)) with (lfk a)
  | |- lfk (sym_buf_set ?a ?v ?w) = _ => change (lfk (sym_buf_set a v w)) with (lfk a)
  | |- lfk (set_Freq ?a ?v ?w ?x) = _ => change (lfk (set_Freq a v w x)) with (lfk a)
  | |- lfk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lfk_tr_flush_block a x0 x1 x2))
  | |- lfk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lfk_tr_stored_block a x0 x1 x2))
  | |- lfk (tr_align ?a ) = _ => apply (eq_trans (lfk_tr_align a ))
  | |- lfk (flush_pending ?a ) = _ => apply (eq_trans (lfk_flush_pending a ))
  | |- lfk (bi_flush ?a ) = _ => apply (eq_trans (lfk_bi_flush a ))
  | |- lfk (clear_hash ?a ) = _ => apply (eq_trans (lfk_clear_hash a ))
  | |- lfk (slide_hash ?a ) = _ => apply (eq_trans (lfk_slide_hash a ))
  | |- lfk (fill_window ?a ) = _ => apply (eq_trans (lfk_fill_window a ))
  | |- lfk (flush_block_only ?a ?x0) = _ => apply (eq_trans (lfk_flush_block_only a x0))
  | |- lfk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (lfk_tr_tally_lit a x0))
  | |- lfk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_tr_tally_dist a x0 x1))
  | |- lfk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (lfk_insert_string a x0))
  | |- lfk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_read_buf a x0 x1))
  | |- lfk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (lfk_longest_match a x0))
  | |- lfk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (lfk_fill_window_insert fu a x0))
  | |- lfk (match ?t with pair _ _ => _ end) = lfk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lfk (fst t) = lfk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lfk (fst (match ?t with pair _ _ => _ end)) = lfk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lfk (fst t) = lfk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lfk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (if ?c then _ else _) = _ => destruct c
  | |- lfk (fst (if ?c then _ else _)) = _ => destruct c
  | |- lfk ?y = lfk _ => is_var y; assumption
  end.
Ltac lfkgoC := repeat lfkgoC1.

Lemma lfk_flush_block : forall s last, lfk (fst (flush_block s last)) = lfk s.
Proof. intros. cbv beta delta [flush_block]. lfkgoC. Qed.
Lemma lfk_deflate_tail : forall s flush, lfk (fst (deflate_tail s flush)) = lfk s.
Proof. intros. cbv beta delta [deflate_tail]. lfkgoC; apply (eq_trans (lfk_flush_block _ _)); lfkgoC. Qed.

Ltac lfkgoD1 :=
  lazymatch goal with
  | |- lfk ?x = lfk ?x => reflexivity
  | |- lfk (let x := ?t in @?E x) = lfk ?s0 =>
      first [ is_var t; change (lfk (E t) = lfk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lfk t = lfk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lfk (fst (let x := ?t in @?E x)) = lfk ?s0 =>
      first [ is_var t; change (lfk (fst (E t)) = lfk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lfk t = lfk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lfk (fst (?a, ?b)) = _ => change (lfk (fst (a, b))) with (lfk a)
  | |- lfk (set_bi_buf ?a ?v) = _ => change (lfk (set_bi_buf a v)) with (lfk a)
  | |- lfk (set_bi_valid ?a ?v) = _ => change (lfk (set_bi_valid a v)) with (lfk a)
  | |- lfk (set_bl_count ?a ?v) = _ => change (lfk (set_bl_count a v)) with (lfk a)
  | |- lfk (set_bl_max_code ?a ?v) = _ => change (lfk (set_bl_max_code a v)) with (lfk a)
  | |- lfk (set_bl_tree_dl ?a ?v) = _ => change (lfk (set_bl_tree_dl a v)) with (lfk a)
  | |- lfk (set_bl_tree_fc ?a ?v) = _ => change (lfk (set_bl_tree_fc a v)) with (lfk a)
  | |- lfk (set_block_start ?a ?v) = _ => change (lfk (set_block_start a v)) with (lfk a)
  | |- lfk (set_d_max_code ?a ?v) = _ => change (lfk (set_d_max_code a v)) with (lfk a)
  | |- lfk (set_depth ?a ?v) = _ => change (lfk (set_depth a v)) with (lfk a)
  | |- lfk (set_dyn_dtree_dl ?a ?v) = _ => change (lfk (set_dyn_dtree_dl a v)) with (lfk a)
  | |- lfk (set_dyn_dtree_fc ?a ?v) = _ => change (lfk (set_dyn_dtree_fc a v)) with (lfk a)
  | |- lfk (set_dyn_ltree_dl ?a ?v) = _ => change (lfk (set_dyn_ltree_dl a v)) with (lfk a)
  | |- lfk (set_dyn_ltree_fc ?a ?v) = _ => change (lfk (set_dyn_ltree_fc a v)) with (lfk a)
  | |- lfk (set_good_match ?a ?v) = _ => change (lfk (set_good_match a v)) with (lfk a)
  | |- lfk (set_gzhead ?a ?v) = _ => change (lfk (set_gzhead a v)) with (lfk a)
  | |- lfk (set_gzindex ?a ?v) = _ => change (lfk (set_gzindex a v)) with (lfk a)
  | |- lfk (set_hash_bits ?a ?v) = _ => change (lfk (set_hash_bits a v)) with (lfk a)
  | |- lfk (set_hash_mask ?a ?v) = _ => change (lfk (set_hash_mask a v)) with (lfk a)
  | |- lfk (set_hash_shift ?a ?v) = _ => change (lfk (set_hash_shift a v)) with (lfk a)
  | |- lfk (set_head ?a ?v) = _ => change (lfk (set_head a v)) with (lfk a)
  | |- lfk (set_heap ?a ?v) = _ => change (lfk (set_heap a v)) with (lfk a)
  | |- lfk (set_heap_len ?a ?v) = _ => change (lfk (set_heap_len a v)) with (lfk a)
  | |- lfk (set_heap_max ?a ?v) = _ => change (lfk (set_heap_max a v)) with (lfk a)
  | |- lfk (set_high_water ?a ?v) = _ => change (lfk (set_high_water a v)) with (lfk a)
  | |- lfk (set_ins_h ?a ?v) = _ => change (lfk (set_ins_h a v)) with (lfk a)
  | |- lfk (set_insert ?a ?v) = _ => change (lfk (set_insert a v)) with (lfk a)
  | |- lfk (set_l_max_code ?a ?v) = _ => change (lfk (set_l_max_code a v)) with (lfk a)
  | |- lfk (set_last_flush ?a ?v) = _ => change (lfk (set_last_flush a v)) with (lfk a)
  | |- lfk (set_level ?a ?v) = _ => change (lfk (set_level a v)) with (lfk a)
  | |- lfk (set_lookahead ?a ?v) = _ => change (lfk (set_lookahead a v)) with (lfk a)
  | |- lfk (set_match_available ?a ?v) = _ => change (lfk (set_match_available a v)) with (lfk a)
  | |- lfk (set_match_length ?a ?v) = _ => change (lfk (set_match_length a v)) with (lfk a)
  | |- lfk (set_match_start ?a ?v) = _ => change (lfk (set_match_start a v)) with (lfk a)
  | |- lfk (set_matches ?a ?v) = _ => change (lfk (set_matches a v)) with (lfk a)
  | |- lfk (set_max_chain_length ?a ?v) = _ => change (lfk (set_max_chain_length a v)) with (lfk a)
  | |- lfk (set_max_lazy_match ?a ?v) = _ => change (lfk (set_max_lazy_match a v)) with (lfk a)
  | |- lfk (set_method ?a ?v) = _ => change (lfk (set_method a v)) with (lfk a)
  | |- lfk (set_nice_match ?a ?v) = _ => change (lfk (set_nice_match a v)) with (lfk a)
  | |- lfk (set_opt_len ?a ?v) = _ => change (lfk (set_opt_len a v)) with (lfk a)
  | |- lfk (set_pending ?a ?v) = _ => change (lfk (set_pending a v)) with (lfk a)
  | |- lfk (set_pending_buf ?a ?v) = _ => change (lfk (set_pending_buf a v)) with (lfk a)
  | |- lfk (set_pending_buf_size ?a ?v) = _ => change (lfk (set_pending_buf_size a v)) with (lfk a)
  | |- lfk (set_pending_out ?a ?v) = _ => change (lfk (set_pending_out a v)) with (lfk a)
  | |- lfk (set_prev ?a ?v) = _ => change (lfk (set_prev a v)) with (lfk a)
  | |- lfk (set_slid ?a ?v) = _ => change (lfk (set_slid a v)) with (lfk a)
  | |- lfk (set_prev_length ?a ?v) = _ => change (lfk (set_prev_length a v)) with (lfk a)
  | |- lfk (set_prev_match ?a ?v) = _ => change (lfk (set_prev_match a v)) with (lfk a)
  | |- lfk (set_static_len ?a ?v) = _ => change (lfk (set_static_len a v)) with (lfk a)
  | |- lfk (set_status ?a ?v) = _ => change (lfk (set_status a v)) with (lfk a)
  | |- lfk (set_strategy ?a ?v) = _ => change (lfk (set_strategy a v)) with (lfk a)
  | |- lfk (set_strm ?a ?v) = _ => change (lfk (set_strm a v)) with (lfk a)
  | |- lfk (set_strstart ?a ?v) = _ => change (lfk (set_strstart a v)) with (lfk a)
  | |- lfk (set_sym_end ?a ?v) = _ => change (lfk (set_sym_end a v)) with (lfk a)
  | |- lfk (set_sym_next ?a ?v) = _ => change (lfk (set_sym_next a v)) with (lfk a)
  | |- lfk (set_w_bits ?a ?v) = _ => change (lfk (set_w_bits a v)) with (lfk a)
  | |- lfk (set_w_mask ?a ?v) = _ => change (lfk (set_w_mask a v)) with (lfk a)
  | |- lfk (set_window ?a ?v) = _ => change (lfk (set_window a v)) with (lfk a)
  | |- lfk (set_window_size ?a ?v) = _ => change (lfk (set_window_size a v)) with (lfk a)
  | |- lfk (set_wrap ?a ?v) = _ => change (lfk (set_wrap a v)) with (lfk a)
  | |- lfk (put_byte ?a ?v) = _ => change (lfk (put_byte a v)) with (lfk a)
  | |- lfk (putShortMSB ?a ?v) = _ => change (lfk (putShortMSB a v)) with (lfk a)
  | |- lfk (set_tree_fc ?a ?v ?w) = _ => change (lfk (set_tree_fc a v w)) with (lfk a)
  | |- lfk (set_tree_dl ?a ?v ?w) = _ => change (lfk (set_tree_dl a v w)) with (lfk a)
  | |- lfk (set_max_code ?a ?v ?w) = _ => change (lfk (set_max_code a v w)) with (lfk a)
  | |- lfk (sym_buf_set ?a ?v ?w) = _ => change (lfk (sym_buf_set a v w)) with (lfk a)
  | |- lfk (set_Freq ?a ?v ?w ?x) = _ => change (lfk (set_Freq a v w x)) with (lfk a)
  | |- lfk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lfk_tr_flush_block a x0 x1 x2))
  | |- lfk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lfk_tr_stored_block a x0 x1 x2))
  | |- lfk (tr_align ?a ) = _ => apply (eq_trans (lfk_tr_align a ))
  | |- lfk (flush_pending ?a ) = _ => apply (eq_trans (lfk_flush_pending a ))
  | |- lfk (bi_flush ?a ) = _ => apply (eq_trans (lfk_bi_flush a ))
  | |- lfk (clear_hash ?a ) = _ => apply (eq_trans (lfk_clear_hash a ))
  | |- lfk (slide_hash ?a ) = _ => apply (eq_trans (lfk_slide_hash a ))
  | |- lfk (fill_window ?a ) = _ => apply (eq_trans (lfk_fill_window a ))
  | |- lfk (flush_block_only ?a ?x0) = _ => apply (eq_trans (lfk_flush_block_only a x0))
  | |- lfk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (lfk_tr_tally_lit a x0))
  | |- lfk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_tr_tally_dist a x0 x1))
  | |- lfk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (lfk_insert_string a x0))
  | |- lfk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_read_buf a x0 x1))
  | |- lfk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (lfk_longest_match a x0))
  | |- lfk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (lfk_fill_window_insert fu a x0))
  | |- lfk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (lfk_flush_block a x0))
  | |- lfk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (lfk_deflate_tail a x0))
  | |- lfk (match ?t with pair _ _ => _ end) = lfk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lfk (fst t) = lfk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lfk (fst (match ?t with pair _ _ => _ end)) = lfk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lfk (fst t) = lfk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lfk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (if ?c then _ else _) = _ => destruct c
  | |- lfk (fst (if ?c then _ else _)) = _ => destruct c
  | |- lfk ?y = lfk _ => is_var y; assumption
  end.
Ltac lfkgoD := repeat lfkgoD1.

 
 
 

Lemma lfk_deflate_stored_body : forall s flush mb, lfk (fst (fst (deflate_stored_body s flush mb))) = lfk s.
Proof.
  intros. cbv beta delta [deflate_stored_body].
   
  repeat (lfkgoD1
          || lazymatch goal with
             | |- lfk (fst (fst (?a, ?b, ?c))) = _ => change (lfk (fst (fst (a, b, c)))) with (lfk a)
             | |- lfk (fst (fst (if ?c then _ else _))) = _ => destruct c
             | |- lfk (fst (fst (let x := ?t in @?E x))) = lfk ?s0 =>
                 first [ is_var t; change (lfk (fst (fst (E t))) = lfk s0); cbv beta
                       | lazymatch type of t with
                         | deflate_state => let H := fresh "Hbk" in assert (H : lfk t = lfk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
                         | _ => generalize t; let y := fresh "v" in intros y
                         end ]
             | |- lfk (fst (fst (match ?t with pair _ _ => _ end))) = lfk ?s0 =>
                 let H := fresh "Hbk" in assert (H : lfk (fst t) = lfk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
             end).
Qed.
Lemma lfk_deflate_stored_loop : forall fuel s flush mb, lfk (fst (deflate_stored_loop fuel s flush mb)) = lfk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_stored_loop].
  pose proof (lfk_deflate_stored_body s flush mb) as X. destruct (deflate_stored_body s flush mb) as [[s1 last] broke]. cbn [fst] in X.
  destruct broke; [exact X|]. destruct (last =? 0); [rewrite IH|]; exact X.
Qed.
Lemma lfk_deflate_stored_used : forall s used, lfk (deflate_stored_used s used) = lfk s.
Proof. intros. cbv beta delta [deflate_stored_used]. lfkgoD. Qed.
Lemma lfk_deflate_stored_fin : forall s flush, lfk (fst (deflate_stored_fin s flush)) = lfk s.
Proof. intros. cbv beta delta [deflate_stored_fin]. lfkgoD. Qed.
Lemma lfk_deflate_stored_slide : forall s hv, lfk (fst (deflate_stored_slide s hv)) = lfk s.
Proof. intros. cbv beta delta [deflate_stored_slide]. lfkgoD. Qed.

Ltac lfkgoE1 :=
  lazymatch goal with
  | |- lfk ?x = lfk ?x => reflexivity
  | |- lfk (let x := ?t in @?E x) = lfk ?s0 =>
      first [ is_var t; change (lfk (E t) = lfk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lfk t = lfk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lfk (fst (let x := ?t in @?E x)) = lfk ?s0 =>
      first [ is_var t; change (lfk (fst (E t)) = lfk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lfk t = lfk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lfk (fst (?a, ?b)) = _ => change (lfk (fst (a, b))) with (lfk a)
  | |- lfk (set_bi_buf ?a ?v) = _ => change (lfk (set_bi_buf a v)) with (lfk a)
  | |- lfk (set_bi_valid ?a ?v) = _ => change (lfk (set_bi_valid a v)) with (lfk a)
  | |- lfk (set_bl_count ?a ?v) = _ => change (lfk (set_bl_count a v)) with (lfk a)
  | |- lfk (set_bl_max_code ?a ?v) = _ => change (lfk (set_bl_max_code a v)) with (lfk a)
  | |- lfk (set_bl_tree_dl ?a ?v) = _ => change (lfk (set_bl_tree_dl a v)) with (lfk a)
  | |- lfk (set_bl_tree_fc ?a ?v) = _ => change (lfk (set_bl_tree_fc a v)) with (lfk a)
  | |- lfk (set_block_start ?a ?v) = _ => change (lfk (set_block_start a v)) with (lfk a)
  | |- lfk (set_d_max_code ?a ?v) = _ => change (lfk (set_d_max_code a v)) with (lfk a)
  | |- lfk (set_depth ?a ?v) = _ => change (lfk (set_depth a v)) with (lfk a)
  | |- lfk (set_dyn_dtree_dl ?a ?v) = _ => change (lfk (set_dyn_dtree_dl a v)) with (lfk a)
  | |- lfk (set_dyn_dtree_fc ?a ?v) = _ => change (lfk (set_dyn_dtree_fc a v)) with (lfk a)
  | |- lfk (set_dyn_ltree_dl ?a ?v) = _ => change (lfk (set_dyn_ltree_dl a v)) with (lfk a)
  | |- lfk (set_dyn_ltree_fc ?a ?v) = _ => change (lfk (set_dyn_ltree_fc a v)) with (lfk a)
  | |- lfk (set_good_match ?a ?v) = _ => change (lfk (set_good_match a v)) with (lfk a)
  | |- lfk (set_gzhead ?a ?v) = _ => change (lfk (set_gzhead a v)) with (lfk a)
  | |- lfk (set_gzindex ?a ?v) = _ => change (lfk (set_gzindex a v)) with (lfk a)
  | |- lfk (set_hash_bits ?a ?v) = _ => change (lfk (set_hash_bits a v)) with (lfk a)
  | |- lfk (set_hash_mask ?a ?v) = _ => change (lfk (set_hash_mask a v)) with (lfk a)
  | |- lfk (set_hash_shift ?a ?v) = _ => change (lfk (set_hash_shift a v)) with (lfk a)
  | |- lfk (set_head ?a ?v) = _ => change (lfk (set_head a v)) with (lfk a)
  | |- lfk (set_heap ?a ?v) = _ => change (lfk (set_heap a v)) with (lfk a)
  | |- lfk (set_heap_len ?a ?v) = _ => change (lfk (set_heap_len a v)) with (lfk a)
  | |- lfk (set_heap_max ?a ?v) = _ => change (lfk (set_heap_max a v)) with (lfk a)
  | |- lfk (set_high_water ?a ?v) = _ => change (lfk (set_high_water a v)) with (lfk a)
  | |- lfk (set_ins_h ?a ?v) = _ => change (lfk (set_ins_h a v)) with (lfk a)
  | |- lfk (set_insert ?a ?v) = _ => change (lfk (set_insert a v)) with (lfk a)
  | |- lfk (set_l_max_code ?a ?v) = _ => change (lfk (set_l_max_code a v)) with (lfk a)
  | |- lfk (set_last_flush ?a ?v) = _ => change (lfk (set_last_flush a v)) with (lfk a)
  | |- lfk (set_level ?a ?v) = _ => change (lfk (set_level a v)) with (lfk a)
  | |- lfk (set_lookahead ?a ?v) = _ => change (lfk (set_lookahead a v)) with (lfk a)
  | |- lfk (set_match_available ?a ?v) = _ => change (lfk (set_match_available a v)) with (lfk a)
  | |- lfk (set_match_length ?a ?v) = _ => change (lfk (set_match_length a v)) with (lfk a)
  | |- lfk (set_match_start ?a ?v) = _ => change (lfk (set_match_start a v)) with (lfk a)
  | |- lfk (set_matches ?a ?v) = _ => change (lfk (set_matches a v)) with (lfk a)
  | |- lfk (set_max_chain_length ?a ?v) = _ => change (lfk (set_max_chain_length a v)) with (lfk a)
  | |- lfk (set_max_lazy_match ?a ?v) = _ => change (lfk (set_max_lazy_match a v)) with (lfk a)
  | |- lfk (set_method ?a ?v) = _ => change (lfk (set_method a v)) with (lfk a)
  | |- lfk (set_nice_match ?a ?v) = _ => change (lfk (set_nice_match a v)) with (lfk a)
  | |- lfk (set_opt_len ?a ?v) = _ => change (lfk (set_opt_len a v)) with (lfk a)
  | |- lfk (set_pending ?a ?v) = _ => change (lfk (set_pending a v)) with (lfk a)
  | |- lfk (set_pending_buf ?a ?v) = _ => change (lfk (set_pending_buf a v)) with (lfk a)
  | |- lfk (set_pending_buf_size ?a ?v) = _ => change (lfk (set_pending_buf_size a v)) with (lfk a)
  | |- lfk (set_pending_out ?a ?v) = _ => change (lfk (set_pending_out a v)) with (lfk a)
  | |- lfk (set_prev ?a ?v) = _ => change (lfk (set_prev a v)) with (lfk a)
  | |- lfk (set_slid ?a ?v) = _ => change (lfk (set_slid a v)) with (lfk a)
  | |- lfk (set_prev_length ?a ?v) = _ => change (lfk (set_prev_length a v)) with (lfk a)
  | |- lfk (set_prev_match ?a ?v) = _ => change (lfk (set_prev_match a v)) with (lfk a)
  | |- lfk (set_static_len ?a ?v) = _ => change (lfk (set_static_len a v)) with (lfk a)
  | |- lfk (set_status ?a ?v) = _ => change (lfk (set_status a v)) with (lfk a)
  | |- lfk (set_strategy ?a ?v) = _ => change (lfk (set_strategy a v)) with (lfk a)
  | |- lfk (set_strm ?a ?v) = _ => change (lfk (set_strm a v)) with (lfk a)
  | |- lfk (set_strstart ?a ?v) = _ => change (lfk (set_strstart a v)) with (lfk a)
  | |- lfk (set_sym_end ?a ?v) = _ => change (lfk (set_sym_end a v)) with (lfk a)
  | |- lfk (set_sym_next ?a ?v) = _ => change (lfk (set_sym_next a v)) with (lfk a)
  | |- lfk (set_w_bits ?a ?v) = _ => change (lfk (set_w_bits a v)) with (lfk a)
  | |- lfk (set_w_mask ?a ?v) = _ => change (lfk (set_w_mask a v)) with (lfk a)
  | |- lfk (set_window ?a ?v) = _ => change (lfk (set_window a v)) with (lfk a)
  | |- lfk (set_window_size ?a ?v) = _ => change (lfk (set_window_size a v)) with (lfk a)
  | |- lfk (set_wrap ?a ?v) = _ => change (lfk (set_wrap a v)) with (lfk a)
  | |- lfk (put_byte ?a ?v) = _ => change (lfk (put_byte a v)) with (lfk a)
  | |- lfk (putShortMSB ?a ?v) = _ => change (lfk (putShortMSB a v)) with (lfk a)
  | |- lfk (set_tree_fc ?a ?v ?w) = _ => change (lfk (set_tree_fc a v w)) with (lfk a)
  | |- lfk (set_tree_dl ?a ?v ?w) = _ => change (lfk (set_tree_dl a v w)) with (lfk a)
  | |- lfk (set_max_code ?a ?v ?w) = _ => change (lfk (set_max_code a v w)) with (lfk a)
  | |- lfk (sym_buf_set ?a ?v ?w) = _ => change (lfk (sym_buf_set a v w)) with (lfk a)
  | |- lfk (set_Freq ?a ?v ?w ?x) = _ => change (lfk (set_Freq a v w x)) with (lfk a)
  | |- lfk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lfk_tr_flush_block a x0 x1 x2))
  | |- lfk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lfk_tr_stored_block a x0 x1 x2))
  | |- lfk (tr_align ?a ) = _ => apply (eq_trans (lfk_tr_align a ))
  | |- lfk (flush_pending ?a ) = _ => apply (eq_trans (lfk_flush_pending a ))
  | |- lfk (bi_flush ?a ) = _ => apply (eq_trans (lfk_bi_flush a ))
  | |- lfk (clear_hash ?a ) = _ => apply (eq_trans (lfk_clear_hash a ))
  | |- lfk (slide_hash ?a ) = _ => apply (eq_trans (lfk_slide_hash a ))
  | |- lfk (fill_window ?a ) = _ => apply (eq_trans (lfk_fill_window a ))
  | |- lfk (flush_block_only ?a ?x0) = _ => apply (eq_trans (lfk_flush_block_only a x0))
  | |- lfk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (lfk_tr_tally_lit a x0))
  | |- lfk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_tr_tally_dist a x0 x1))
  | |- lfk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (lfk_insert_string a x0))
  | |- lfk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_read_buf a x0 x1))
  | |- lfk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (lfk_longest_match a x0))
  | |- lfk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (lfk_fill_window_insert fu a x0))
  | |- lfk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (lfk_flush_block a x0))
  | |- lfk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (lfk_deflate_tail a x0))
  | |- lfk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (lfk_deflate_stored_used a x0))
  | |- lfk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (lfk_deflate_stored_fin a x0))
  | |- lfk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (lfk_deflate_stored_slide a x0))
  | |- lfk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_deflate_stored_loop fu a x0 x1))
  | |- lfk (match ?t with pair _ _ => _ end) = lfk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lfk (fst t) = lfk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lfk (fst (match ?t with pair _ _ => _ end)) = lfk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lfk (fst t) = lfk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lfk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (if ?c then _ else _) = _ => destruct c
  | |- lfk (fst (if ?c then _ else _)) = _ => destruct c
  | |- lfk ?y = lfk _ => is_var y; assumption
  end.
Ltac lfkgoE := repeat lfkgoE1.

Lemma lfk_deflate_stored_mid : forall s flush, lfk (fst (deflate_stored_mid s flush)) = lfk s.
Proof. intros. cbv beta delta [deflate_stored_mid]. lfkgoE. Qed.
Lemma lfk_deflate_stored : forall s flush, lfk (fst (deflate_stored s flush)) = lfk s.
Proof.
  intros. cbv beta delta [deflate_stored]. lfkgoE; apply (eq_trans (lfk_deflate_stored_mid _ _)); lfkgoE.
Qed.

Lemma lfk_deflate_fast_insert : forall f s, lfk (deflate_fast_insert f s) = lfk s.
Proof.
  induction f as [|f IH]; intros s; [reflexivity|]. cbn [deflate_fast_insert].
  lfkgoE; apply (eq_trans (IH _)); lfkgoE.
Qed.
Lemma lfk_deflate_slow_insert : forall f s mi, lfk (deflate_slow_insert f s mi) = lfk s.
Proof.
  induction f as [|f IH]; intros s mi; [reflexivity|]. cbn [deflate_slow_insert].
  lfkgoE; apply (eq_trans (IH _ _)); lfkgoE.
Qed.

Ltac lfkgoF1 :=
  lazymatch goal with
  | |- lfk ?x = lfk ?x => reflexivity
  | |- lfk (let x := ?t in @?E x) = lfk ?s0 =>
      first [ is_var t; change (lfk (E t) = lfk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lfk t = lfk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lfk (fst (let x := ?t in @?E x)) = lfk ?s0 =>
      first [ is_var t; change (lfk (fst (E t)) = lfk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lfk t = lfk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lfk (fst (?a, ?b)) = _ => change (lfk (fst (a, b))) with (lfk a)
  | |- lfk (set_bi_buf ?a ?v) = _ => change (lfk (set_bi_buf a v)) with (lfk a)
  | |- lfk (set_bi_valid ?a ?v) = _ => change (lfk (set_bi_valid a v)) with (lfk a)
  | |- lfk (set_bl_count ?a ?v) = _ => change (lfk (set_bl_count a v)) with (lfk a)
  | |- lfk (set_bl_max_code ?a ?v) = _ => change (lfk (set_bl_max_code a v)) with (lfk a)
  | |- lfk (set_bl_tree_dl ?a ?v) = _ => change (lfk (set_bl_tree_dl a v)) with (lfk a)
  | |- lfk (set_bl_tree_fc ?a ?v) = _ => change (lfk (set_bl_tree_fc a v)) with (lfk a)
  | |- lfk (set_block_start ?a ?v) = _ => change (lfk (set_block_start a v)) with (lfk a)
  | |- lfk (set_d_max_code ?a ?v) = _ => change (lfk (set_d_max_code a v)) with (lfk a)
  | |- lfk (set_depth ?a ?v) = _ => change (lfk (set_depth a v)) with (lfk a)
  | |- lfk (set_dyn_dtree_dl ?a ?v) = _ => change (lfk (set_dyn_dtree_dl a v)) with (lfk a)
  | |- lfk (set_dyn_dtree_fc ?a ?v) = _ => change (lfk (set_dyn_dtree_fc a v)) with (lfk a)
  | |- lfk (set_dyn_ltree_dl ?a ?v) = _ => change (lfk (set_dyn_ltree_dl a v)) with (lfk a)
  | |- lfk (set_dyn_ltree_fc ?a ?v) = _ => change (lfk (set_dyn_ltree_fc a v)) with (lfk a)
  | |- lfk (set_good_match ?a ?v) = _ => change (lfk (set_good_match a v)) with (lfk a)
  | |- lfk (set_gzhead ?a ?v) = _ => change (lfk (set_gzhead a v)) with (lfk a)
  | |- lfk (set_gzindex ?a ?v) = _ => change (lfk (set_gzindex a v)) with (lfk a)
  | |- lfk (set_hash_bits ?a ?v) = _ => change (lfk (set_hash_bits a v)) with (lfk a)
  | |- lfk (set_hash_mask ?a ?v) = _ => change (lfk (set_hash_mask a v)) with (lfk a)
  | |- lfk (set_hash_shift ?a ?v) = _ => change (lfk (set_hash_shift a v)) with (lfk a)
  | |- lfk (set_head ?a ?v) = _ => change (lfk (set_head a v)) with (lfk a)
  | |- lfk (set_heap ?a ?v) = _ => change (lfk (set_heap a v)) with (lfk a)
  | |- lfk (set_heap_len ?a ?v) = _ => change (lfk (set_heap_len a v)) with (lfk a)
  | |- lfk (set_heap_max ?a ?v) = _ => change (lfk (set_heap_max a v)) with (lfk a)
  | |- lfk (set_high_water ?a ?v) = _ => change (lfk (set_high_water a v)) with (lfk a)
  | |- lfk (set_ins_h ?a ?v) = _ => change (lfk (set_ins_h a v)) with (lfk a)
  | |- lfk (set_insert ?a ?v) = _ => change (lfk (set_insert a v)) with (lfk a)
  | |- lfk (set_l_max_code ?a ?v) = _ => change (lfk (set_l_max_code a v)) with (lfk a)
  | |- lfk (set_last_flush ?a ?v) = _ => change (lfk (set_last_flush a v)) with (lfk a)
  | |- lfk (set_level ?a ?v) = _ => change (lfk (set_level a v)) with (lfk a)
  | |- lfk (set_lookahead ?a ?v) = _ => change (lfk (set_lookahead a v)) with (lfk a)
  | |- lfk (set_match_available ?a ?v) = _ => change (lfk (set_match_available a v)) with (lfk a)
  | |- lfk (set_match_length ?a ?v) = _ => change (lfk (set_match_length a v)) with (lfk a)
  | |- lfk (set_match_start ?a ?v) = _ => change (lfk (set_match_start a v)) with (lfk a)
  | |- lfk (set_matches ?a ?v) = _ => change (lfk (set_matches a v)) with (lfk a)
  | |- lfk (set_max_chain_length ?a ?v) = _ => change (lfk (set_max_chain_length a v)) with (lfk a)
  | |- lfk (set_max_lazy_match ?a ?v) = _ => change (lfk (set_max_lazy_match a v)) with (lfk a)
  | |- lfk (set_method ?a ?v) = _ => change (lfk (set_method a v)) with (lfk a)
  | |- lfk (set_nice_match ?a ?v) = _ => change (lfk (set_nice_match a v)) with (lfk a)
  | |- lfk (set_opt_len ?a ?v) = _ => change (lfk (set_opt_len a v)) with (lfk a)
  | |- lfk (set_pending ?a ?v) = _ => change (lfk (set_pending a v)) with (lfk a)
  | |- lfk (set_pending_buf ?a ?v) = _ => change (lfk (set_pending_buf a v)) with (lfk a)
  | |- lfk (set_pending_buf_size ?a ?v) = _ => change (lfk (set_pending_buf_size a v)) with (lfk a)
  | |- lfk (set_pending_out ?a ?v) = _ => change (lfk (set_pending_out a v)) with (lfk a)
  | |- lfk (set_prev ?a ?v) = _ => change (lfk (set_prev a v)) with (lfk a)
  | |- lfk (set_slid ?a ?v) = _ => change (lfk (set_slid a v)) with (lfk a)
  | |- lfk (set_prev_length ?a ?v) = _ => change (lfk (set_prev_length a v)) with (lfk a)
  | |- lfk (set_prev_match ?a ?v) = _ => change (lfk (set_prev_match a v)) with (lfk a)
  | |- lfk (set_static_len ?a ?v) = _ => change (lfk (set_static_len a v)) with (lfk a)
  | |- lfk (set_status ?a ?v) = _ => change (lfk (set_status a v)) with (lfk a)
  | |- lfk (set_strategy ?a ?v) = _ => change (lfk (set_strategy a v)) with (lfk a)
  | |- lfk (set_strm ?a ?v) = _ => change (lfk (set_strm a v)) with (lfk a)
  | |- lfk (set_strstart ?a ?v) = _ => change (lfk (set_strstart a v)) with (lfk a)
  | |- lfk (set_sym_end ?a ?v) = _ => change (lfk (set_sym_end a v)) with (lfk a)
  | |- lfk (set_sym_next ?a ?v) = _ => change (lfk (set_sym_next a v)) with (lfk a)
  | |- lfk (set_w_bits ?a ?v) = _ => change (lfk (set_w_bits a v)) with (lfk a)
  | |- lfk (set_w_mask ?a ?v) = _ => change (lfk (set_w_mask a v)) with (lfk a)
  | |- lfk (set_window ?a ?v) = _ => change (lfk (set_window a v)) with (lfk a)
  | |- lfk (set_window_size ?a ?v) = _ => change (lfk (set_window_size a v)) with (lfk a)
  | |- lfk (set_wrap ?a ?v) = _ => change (lfk (set_wrap a v)) with (lfk a)
  | |- lfk (put_byte ?a ?v) = _ => change (lfk (put_byte a v)) with (lfk a)
  | |- lfk (putShortMSB ?a ?v) = _ => change (lfk (putShortMSB a v)) with (lfk a)
  | |- lfk (set_tree_fc ?a ?v ?w) = _ => change (lfk (set_tree_fc a v w)) with (lfk a)
  | |- lfk (set_tree_dl ?a ?v ?w) = _ => change (lfk (set_tree_dl a v w)) with (lfk a)
  | |- lfk (set_max_code ?a ?v ?w) = _ => change (lfk (set_max_code a v w)) with (lfk a)
  | |- lfk (sym_buf_set ?a ?v ?w) = _ => change (lfk (sym_buf_set a v w)) with (lfk a)
  | |- lfk (set_Freq ?a ?v ?w ?x) = _ => change (lfk (set_Freq a v w x)) with (lfk a)
  | |- lfk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lfk_tr_flush_block a x0 x1 x2))
  | |- lfk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lfk_tr_stored_block a x0 x1 x2))
  | |- lfk (tr_align ?a ) = _ => apply (eq_trans (lfk_tr_align a ))
  | |- lfk (flush_pending ?a ) = _ => apply (eq_trans (lfk_flush_pending a ))
  | |- lfk (bi_flush ?a ) = _ => apply (eq_trans (lfk_bi_flush a ))
  | |- lfk (clear_hash ?a ) = _ => apply (eq_trans (lfk_clear_hash a ))
  | |- lfk (slide_hash ?a ) = _ => apply (eq_trans (lfk_slide_hash a ))
  | |- lfk (fill_window ?a ) = _ => apply (eq_trans (lfk_fill_window a ))
  | |- lfk (flush_block_only ?a ?x0) = _ => apply (eq_trans (lfk_flush_block_only a x0))
  | |- lfk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (lfk_tr_tally_lit a x0))
  | |- lfk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_tr_tally_dist a x0 x1))
  | |- lfk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (lfk_insert_string a x0))
  | |- lfk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_read_buf a x0 x1))
  | |- lfk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (lfk_longest_match a x0))
  | |- lfk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (lfk_fill_window_insert fu a x0))
  | |- lfk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (lfk_flush_block a x0))
  | |- lfk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (lfk_deflate_tail a x0))
  | |- lfk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (lfk_deflate_stored_used a x0))
  | |- lfk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (lfk_deflate_stored_fin a x0))
  | |- lfk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (lfk_deflate_stored_slide a x0))
  | |- lfk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_deflate_stored_loop fu a x0 x1))
  | |- lfk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (lfk_deflate_fast_insert fu a))
  | |- lfk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (lfk_deflate_slow_insert fu a x0))
  | |- lfk (match ?t with pair _ _ => _ end) = lfk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lfk (fst t) = lfk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lfk (fst (match ?t with pair _ _ => _ end)) = lfk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lfk (fst t) = lfk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lfk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (if ?c then _ else _) = _ => destruct c
  | |- lfk (fst (if ?c then _ else _)) = _ => destruct c
  | |- lfk ?y = lfk _ => is_var y; assumption
  end.
Ltac lfkgoF := repeat lfkgoF1.

Lemma lfk_deflate_fast_body : forall s flush, lfk (fst (deflate_fast_body s flush)) = lfk s.
Proof. intros. cbv beta delta [deflate_fast_body]. lfkgoF. Qed.
Lemma lfk_deflate_slow_body : forall s flush, lfk (fst (deflate_slow_body s flush)) = lfk s.
Proof. intros. cbv beta delta [deflate_slow_body]. lfkgoF. Qed.
Lemma lfk_deflate_huff_body : forall s flush, lfk (fst (deflate_huff_body s flush)) = lfk s.
Proof. intros. cbv beta delta [deflate_huff_body]. lfkgoF. Qed.
Lemma lfk_deflate_rle_body : forall s flush, lfk (fst (deflate_rle_body s flush)) = lfk s.
Proof. intros. cbv beta delta [deflate_rle_body]. lfkgoF. Qed.

Lemma lfk_deflate_fast_loop : forall fuel s flush, lfk (fst (deflate_fast_loop fuel s flush)) = lfk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_fast_loop].
  pose proof (lfk_deflate_fast_body s flush) as X. destruct (deflate_fast_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma lfk_deflate_slow_loop : forall fuel s flush, lfk (fst (deflate_slow_loop fuel s flush)) = lfk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_slow_loop].
  pose proof (lfk_deflate_slow_body s flush) as X. destruct (deflate_slow_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma lfk_deflate_huff_loop : forall fuel s flush, lfk (fst (deflate_huff_loop fuel s flush)) = lfk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_huff_loop].
  pose proof (lfk_deflate_huff_body s flush) as X. destruct (deflate_huff_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma lfk_deflate_rle_loop : forall fuel s flush, lfk (fst (deflate_rle_loop fuel s flush)) = lfk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_rle_loop].
  pose proof (lfk_deflate_rle_body s flush) as X. destruct (deflate_rle_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.

Ltac lfkgoG1 :=
  lazymatch goal with
  | |- lfk ?x = lfk ?x => reflexivity
  | |- lfk (let x := ?t in @?E x) = lfk ?s0 =>
      first [ is_var t; change (lfk (E t) = lfk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lfk t = lfk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lfk (fst (let x := ?t in @?E x)) = lfk ?s0 =>
      first [ is_var t; change (lfk (fst (E t)) = lfk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lfk t = lfk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lfk (fst (?a, ?b)) = _ => change (lfk (fst (a, b))) with (lfk a)
  | |- lfk (set_bi_buf ?a ?v) = _ => change (lfk (set_bi_buf a v)) with (lfk a)
  | |- lfk (set_bi_valid ?a ?v) = _ => change (lfk (set_bi_valid a v)) with (lfk a)
  | |- lfk (set_bl_count ?a ?v) = _ => change (lfk (set_bl_count a v)) with (lfk a)
  | |- lfk (set_bl_max_code ?a ?v) = _ => change (lfk (set_bl_max_code a v)) with (lfk a)
  | |- lfk (set_bl_tree_dl ?a ?v) = _ => change (lfk (set_bl_tree_dl a v)) with (lfk a)
  | |- lfk (set_bl_tree_fc ?a ?v) = _ => change (lfk (set_bl_tree_fc a v)) with (lfk a)
  | |- lfk (set_block_start ?a ?v) = _ => change (lfk (set_block_start a v)) with (lfk a)
  | |- lfk (set_d_max_code ?a ?v) = _ => change (lfk (set_d_max_code a v)) with (lfk a)
  | |- lfk (set_depth ?a ?v) = _ => change (lfk (set_depth a v)) with (lfk a)
  | |- lfk (set_dyn_dtree_dl ?a ?v) = _ => change (lfk (set_dyn_dtree_dl a v)) with (lfk a)
  | |- lfk (set_dyn_dtree_fc ?a ?v) = _ => change (lfk (set_dyn_dtree_fc a v)) with (lfk a)
  | |- lfk (set_dyn_ltree_dl ?a ?v) = _ => change (lfk (set_dyn_ltree_dl a v)) with (lfk a)
  | |- lfk (set_dyn_ltree_fc ?a ?v) = _ => change (lfk (set_dyn_ltree_fc a v)) with (lfk a)
  | |- lfk (set_good_match ?a ?v) = _ => change (lfk (set_good_match a v)) with (lfk a)
  | |- lfk (set_gzhead ?a ?v) = _ => change (lfk (set_gzhead a v)) with (lfk a)
  | |- lfk (set_gzindex ?a ?v) = _ => change (lfk (set_gzindex a v)) with (lfk a)
  | |- lfk (set_hash_bits ?a ?v) = _ => change (lfk (set_hash_bits a v)) with (lfk a)
  | |- lfk (set_hash_mask ?a ?v) = _ => change (lfk (set_hash_mask a v)) with (lfk a)
  | |- lfk (set_hash_shift ?a ?v) = _ => change (lfk (set_hash_shift a v)) with (lfk a)
  | |- lfk (set_head ?a ?v) = _ => change (lfk (set_head a v)) with (lfk a)
  | |- lfk (set_heap ?a ?v) = _ => change (lfk (set_heap a v)) with (lfk a)
  | |- lfk (set_heap_len ?a ?v) = _ => change (lfk (set_heap_len a v)) with (lfk a)
  | |- lfk (set_heap_max ?a ?v) = _ => change (lfk (set_heap_max a v)) with (lfk a)
  | |- lfk (set_high_water ?a ?v) = _ => change (lfk (set_high_water a v)) with (lfk a)
  | |- lfk (set_ins_h ?a ?v) = _ => change (lfk (set_ins_h a v)) with (lfk a)
  | |- lfk (set_insert ?a ?v) = _ => change (lfk (set_insert a v)) with (lfk a)
  | |- lfk (set_l_max_code ?a ?v) = _ => change (lfk (set_l_max_code a v)) with (lfk a)
  | |- lfk (set_last_flush ?a ?v) = _ => change (lfk (set_last_flush a v)) with (lfk a)
  | |- lfk (set_level ?a ?v) = _ => change (lfk (set_level a v)) with (lfk a)
  | |- lfk (set_lookahead ?a ?v) = _ => change (lfk (set_lookahead a v)) with (lfk a)
  | |- lfk (set_match_available ?a ?v) = _ => change (lfk (set_match_available a v)) with (lfk a)
  | |- lfk (set_match_length ?a ?v) = _ => change (lfk (set_match_length a v)) with (lfk a)
  | |- lfk (set_match_start ?a ?v) = _ => change (lfk (set_match_start a v)) with (lfk a)
  | |- lfk (set_matches ?a ?v) = _ => change (lfk (set_matches a v)) with (lfk a)
  | |- lfk (set_max_chain_length ?a ?v) = _ => change (lfk (set_max_chain_length a v)) with (lfk a)
  | |- lfk (set_max_lazy_match ?a ?v) = _ => change (lfk (set_max_lazy_match a v)) with (lfk a)
  | |- lfk (set_method ?a ?v) = _ => change (lfk (set_method a v)) with (lfk a)
  | |- lfk (set_nice_match ?a ?v) = _ => change (lfk (set_nice_match a v)) with (lfk a)
  | |- lfk (set_opt_len ?a ?v) = _ => change (lfk (set_opt_len a v)) with (lfk a)
  | |- lfk (set_pending ?a ?v) = _ => change (lfk (set_pending a v)) with (lfk a)
  | |- lfk (set_pending_buf ?a ?v) = _ => change (lfk (set_pending_buf a v)) with (lfk a)
  | |- lfk (set_pending_buf_size ?a ?v) = _ => change (lfk (set_pending_buf_size a v)) with (lfk a)
  | |- lfk (set_pending_out ?a ?v) = _ => change (lfk (set_pending_out a v)) with (lfk a)
  | |- lfk (set_prev ?a ?v) = _ => change (lfk (set_prev a v)) with (lfk a)
  | |- lfk (set_slid ?a ?v) = _ => change (lfk (set_slid a v)) with (lfk a)
  | |- lfk (set_prev_length ?a ?v) = _ => change (lfk (set_prev_length a v)) with (lfk a)
  | |- lfk (set_prev_match ?a ?v) = _ => change (lfk (set_prev_match a v)) with (lfk a)
  | |- lfk (set_static_len ?a ?v) = _ => change (lfk (set_static_len a v)) with (lfk a)
  | |- lfk (set_status ?a ?v) = _ => change (lfk (set_status a v)) with (lfk a)
  | |- lfk (set_strategy ?a ?v) = _ => change (lfk (set_strategy a v)) with (lfk a)
  | |- lfk (set_strm ?a ?v) = _ => change (lfk (set_strm a v)) with (lfk a)
  | |- lfk (set_strstart ?a ?v) = _ => change (lfk (set_strstart a v)) with (lfk a)
  | |- lfk (set_sym_end ?a ?v) = _ => change (lfk (set_sym_end a v)) with (lfk a)
  | |- lfk (set_sym_next ?a ?v) = _ => change (lfk (set_sym_next a v)) with (lfk a)
  | |- lfk (set_w_bits ?a ?v) = _ => change (lfk (set_w_bits a v)) with (lfk a)
  | |- lfk (set_w_mask ?a ?v) = _ => change (lfk (set_w_mask a v)) with (lfk a)
  | |- lfk (set_window ?a ?v) = _ => change (lfk (set_window a v)) with (lfk a)
  | |- lfk (set_window_size ?a ?v) = _ => change (lfk (set_window_size a v)) with (lfk a)
  | |- lfk (set_wrap ?a ?v) = _ => change (lfk (set_wrap a v)) with (lfk a)
  | |- lfk (put_byte ?a ?v) = _ => change (lfk (put_byte a v)) with (lfk a)
  | |- lfk (putShortMSB ?a ?v) = _ => change (lfk (putShortMSB a v)) with (lfk a)
  | |- lfk (set_tree_fc ?a ?v ?w) = _ => change (lfk (set_tree_fc a v w)) with (lfk a)
  | |- lfk (set_tree_dl ?a ?v ?w) = _ => change (lfk (set_tree_dl a v w)) with (lfk a)
  | |- lfk (set_max_code ?a ?v ?w) = _ => change (lfk (set_max_code a v w)) with (lfk a)
  | |- lfk (sym_buf_set ?a ?v ?w) = _ => change (lfk (sym_buf_set a v w)) with (lfk a)
  | |- lfk (set_Freq ?a ?v ?w ?x) = _ => change (lfk (set_Freq a v w x)) with (lfk a)
  | |- lfk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lfk_tr_flush_block a x0 x1 x2))
  | |- lfk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lfk_tr_stored_block a x0 x1 x2))
  | |- lfk (tr_align ?a ) = _ => apply (eq_trans (lfk_tr_align a ))
  | |- lfk (flush_pending ?a ) = _ => apply (eq_trans (lfk_flush_pending a ))
  | |- lfk (bi_flush ?a ) = _ => apply (eq_trans (lfk_bi_flush a ))
  | |- lfk (clear_hash ?a ) = _ => apply (eq_trans (lfk_clear_hash a ))
  | |- lfk (slide_hash ?a ) = _ => apply (eq_trans (lfk_slide_hash a ))
  | |- lfk (fill_window ?a ) = _ => apply (eq_trans (lfk_fill_window a ))
  | |- lfk (flush_block_only ?a ?x0) = _ => apply (eq_trans (lfk_flush_block_only a x0))
  | |- lfk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (lfk_tr_tally_lit a x0))
  | |- lfk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_tr_tally_dist a x0 x1))
  | |- lfk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (lfk_insert_string a x0))
  | |- lfk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_read_buf a x0 x1))
  | |- lfk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (lfk_longest_match a x0))
  | |- lfk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (lfk_fill_window_insert fu a x0))
  | |- lfk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (lfk_flush_block a x0))
  | |- lfk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (lfk_deflate_tail a x0))
  | |- lfk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (lfk_deflate_stored_used a x0))
  | |- lfk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (lfk_deflate_stored_fin a x0))
  | |- lfk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (lfk_deflate_stored_slide a x0))
  | |- lfk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (lfk_deflate_stored_loop fu a x0 x1))
  | |- lfk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (lfk_deflate_fast_insert fu a))
  | |- lfk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (lfk_deflate_slow_insert fu a x0))
  | |- lfk (fst (deflate_fast_loop ?fu ?a ?x0)) = _ => apply (eq_trans (lfk_deflate_fast_loop fu a x0))
  | |- lfk (fst (deflate_slow_loop ?fu ?a ?x0)) = _ => apply (eq_trans (lfk_deflate_slow_loop fu a x0))
  | |- lfk (fst (deflate_huff_loop ?fu ?a ?x0)) = _ => apply (eq_trans (lfk_deflate_huff_loop fu a x0))
  | |- lfk (fst (deflate_rle_loop ?fu ?a ?x0)) = _ => apply (eq_trans (lfk_deflate_rle_loop fu a x0))
  | |- lfk (fst (deflate_stored ?a ?x0)) = _ => apply (eq_trans (lfk_deflate_stored a x0))
  | |- lfk (match ?t with pair _ _ => _ end) = lfk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lfk (fst t) = lfk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lfk (fst (match ?t with pair _ _ => _ end)) = lfk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lfk (fst t) = lfk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lfk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- lfk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- lfk (if ?c then _ else _) = _ => destruct c
  | |- lfk (fst (if ?c then _ else _)) = _ => destruct c
  | |- lfk ?y = lfk _ => is_var y; assumption
  end.
Ltac lfkgoG := repeat lfkgoG1.

Lemma lfk_deflate_fast : forall s flush, lfk (fst (deflate_fast s flush)) = lfk s.
Proof. intros. cbv beta delta [deflate_fast]. lfkgoG. Qed.
Lemma lfk_deflate_slow : forall s flush, lfk (fst (deflate_slow s flush)) = lfk s.
Proof. intros. cbv beta delta [deflate_slow]. lfkgoG. Qed.
Lemma lfk_deflate_huff : forall s flush, lfk (fst (deflate_huff s flush)) = lfk s.
Proof. intros. cbv beta delta [deflate_huff]. lfkgoG. Qed.
Lemma lfk_deflate_rle : forall s flush, lfk (fst (deflate_rle s flush)) = lfk s.
Proof. intros. cbv beta delta [deflate_rle]. lfkgoG. Qed.
Lemma lfk_run_compress_func : forall s flush, lfk (fst (run_compress_func s flush)) = lfk s.
Proof.
  intros. cbv beta delta [run_compress_func].
  destruct (_ =? 0); [apply lfk_deflate_stored|]. destruct (_ =? _); [apply lfk_deflate_huff|].
  destruct (_ =? _); [apply lfk_deflate_rle|]. destruct (_ <=? _); [apply lfk_deflate_fast | apply lfk_deflate_slow].
Qed.
