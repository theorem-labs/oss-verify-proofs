(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate ZdPkKeepU to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/DeflInvBk.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import RefDeflatePost.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition pkk (s : deflate_state) :=
  (ds_self_blk s, ds_window_blk s, ds_prev_blk s, ds_head_blk s, ds_pending_buf_blk s, ds_w_size s, ds_hash_size s, ds_lit_bufsize s,
   ds_match_available s, ds_match_length s, ds_prev_length s, ds_strategy s).

Lemma pkk_kp : forall a b, kproj a = kproj b -> pkk a = pkk b.
Proof.
  intros a b K. unfold pkk.
  rewrite (kp_self_blk _ _ K), (kp_window_blk _ _ K), (kp_prev_blk _ _ K), (kp_head_blk _ _ K), (kp_pending_buf_blk _ _ K),
          (kp_w_size _ _ K), (kp_hash_size _ _ K), (kp_lit_bufsize _ _ K), (kp_match_available _ _ K), (kp_match_length _ _ K), (kp_prev_length _ _ K), (kp_strategy _ _ K). reflexivity.
Qed.
 

 
Lemma pkk_tr_tally_lit : forall s c, pkk (fst (tr_tally_lit s c)) = pkk s.
Proof. intros s c. rewrite (pkk_kp _ _ (kp_tr_tally_lit s c)). reflexivity. Qed.
Lemma pkk_tr_tally_dist : forall s d l, pkk (fst (tr_tally_dist s d l)) = pkk s.
Proof. intros s d l. rewrite (pkk_kp _ _ (kp_tr_tally_dist s d l)). reflexivity. Qed.
Lemma pkk_tr_flush_block : forall s buf len last, pkk (tr_flush_block s buf len last) = pkk s.
Proof. intros. exact (pkk_kp _ _ (kp_tr_flush_block s buf len last)). Qed.
Lemma pkk_tr_stored_block : forall s buf len last, pkk (tr_stored_block s buf len last) = pkk s.
Proof. intros. exact (pkk_kp _ _ (kp_tr_stored_block s buf len last)). Qed.
Lemma pkk_tr_align : forall s, pkk (tr_align s) = pkk s.
Proof. intros. exact (pkk_kp _ _ (kp_tr_align s)). Qed.
Lemma pkk_bi_flush : forall s, pkk (bi_flush s) = pkk s.
Proof. intros. unfold bi_flush, put_short. destruct (_ =? _); [reflexivity|]. destruct (_ <=? _); reflexivity. Qed.
Lemma pkk_flush_pending : forall s, pkk (flush_pending s) = pkk s.
Proof.
  intros. unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (_ =? 0); [apply pkk_bi_flush|]. rewrite <- (pkk_bi_flush s). destruct (_ =? 0); reflexivity.
Qed.


Ltac pkkgoA1 :=
  lazymatch goal with
  | |- pkk ?x = pkk ?x => reflexivity
  | |- pkk (let x := ?t in @?E x) = pkk ?s0 =>
      first [ is_var t; change (pkk (E t) = pkk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : pkk t = pkk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- pkk (fst (let x := ?t in @?E x)) = pkk ?s0 =>
      first [ is_var t; change (pkk (fst (E t)) = pkk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : pkk t = pkk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- pkk (fst (?a, ?b)) = _ => change (pkk (fst (a, b))) with (pkk a)
  | |- pkk (set_bi_buf ?a ?v) = _ => change (pkk (set_bi_buf a v)) with (pkk a)
  | |- pkk (set_bi_valid ?a ?v) = _ => change (pkk (set_bi_valid a v)) with (pkk a)
  | |- pkk (set_bl_count ?a ?v) = _ => change (pkk (set_bl_count a v)) with (pkk a)
  | |- pkk (set_bl_max_code ?a ?v) = _ => change (pkk (set_bl_max_code a v)) with (pkk a)
  | |- pkk (set_bl_tree_dl ?a ?v) = _ => change (pkk (set_bl_tree_dl a v)) with (pkk a)
  | |- pkk (set_bl_tree_fc ?a ?v) = _ => change (pkk (set_bl_tree_fc a v)) with (pkk a)
  | |- pkk (set_block_start ?a ?v) = _ => change (pkk (set_block_start a v)) with (pkk a)
  | |- pkk (set_d_max_code ?a ?v) = _ => change (pkk (set_d_max_code a v)) with (pkk a)
  | |- pkk (set_depth ?a ?v) = _ => change (pkk (set_depth a v)) with (pkk a)
  | |- pkk (set_dyn_dtree_dl ?a ?v) = _ => change (pkk (set_dyn_dtree_dl a v)) with (pkk a)
  | |- pkk (set_dyn_dtree_fc ?a ?v) = _ => change (pkk (set_dyn_dtree_fc a v)) with (pkk a)
  | |- pkk (set_dyn_ltree_dl ?a ?v) = _ => change (pkk (set_dyn_ltree_dl a v)) with (pkk a)
  | |- pkk (set_dyn_ltree_fc ?a ?v) = _ => change (pkk (set_dyn_ltree_fc a v)) with (pkk a)
  | |- pkk (set_good_match ?a ?v) = _ => change (pkk (set_good_match a v)) with (pkk a)
  | |- pkk (set_gzhead ?a ?v) = _ => change (pkk (set_gzhead a v)) with (pkk a)
  | |- pkk (set_gzindex ?a ?v) = _ => change (pkk (set_gzindex a v)) with (pkk a)
  | |- pkk (set_hash_bits ?a ?v) = _ => change (pkk (set_hash_bits a v)) with (pkk a)
  | |- pkk (set_hash_mask ?a ?v) = _ => change (pkk (set_hash_mask a v)) with (pkk a)
  | |- pkk (set_hash_shift ?a ?v) = _ => change (pkk (set_hash_shift a v)) with (pkk a)
  | |- pkk (set_head ?a ?v) = _ => change (pkk (set_head a v)) with (pkk a)
  | |- pkk (set_heap ?a ?v) = _ => change (pkk (set_heap a v)) with (pkk a)
  | |- pkk (set_heap_len ?a ?v) = _ => change (pkk (set_heap_len a v)) with (pkk a)
  | |- pkk (set_heap_max ?a ?v) = _ => change (pkk (set_heap_max a v)) with (pkk a)
  | |- pkk (set_high_water ?a ?v) = _ => change (pkk (set_high_water a v)) with (pkk a)
  | |- pkk (set_ins_h ?a ?v) = _ => change (pkk (set_ins_h a v)) with (pkk a)
  | |- pkk (set_insert ?a ?v) = _ => change (pkk (set_insert a v)) with (pkk a)
  | |- pkk (set_l_max_code ?a ?v) = _ => change (pkk (set_l_max_code a v)) with (pkk a)
  | |- pkk (set_last_flush ?a ?v) = _ => change (pkk (set_last_flush a v)) with (pkk a)
  | |- pkk (set_level ?a ?v) = _ => change (pkk (set_level a v)) with (pkk a)
  | |- pkk (set_lookahead ?a ?v) = _ => change (pkk (set_lookahead a v)) with (pkk a)
  | |- pkk (set_match_available ?a ?v) = _ => change (pkk (set_match_available a v)) with (pkk a)
  | |- pkk (set_match_length ?a ?v) = _ => change (pkk (set_match_length a v)) with (pkk a)
  | |- pkk (set_match_start ?a ?v) = _ => change (pkk (set_match_start a v)) with (pkk a)
  | |- pkk (set_matches ?a ?v) = _ => change (pkk (set_matches a v)) with (pkk a)
  | |- pkk (set_max_chain_length ?a ?v) = _ => change (pkk (set_max_chain_length a v)) with (pkk a)
  | |- pkk (set_max_lazy_match ?a ?v) = _ => change (pkk (set_max_lazy_match a v)) with (pkk a)
  | |- pkk (set_method ?a ?v) = _ => change (pkk (set_method a v)) with (pkk a)
  | |- pkk (set_nice_match ?a ?v) = _ => change (pkk (set_nice_match a v)) with (pkk a)
  | |- pkk (set_opt_len ?a ?v) = _ => change (pkk (set_opt_len a v)) with (pkk a)
  | |- pkk (set_pending ?a ?v) = _ => change (pkk (set_pending a v)) with (pkk a)
  | |- pkk (set_pending_buf ?a ?v) = _ => change (pkk (set_pending_buf a v)) with (pkk a)
  | |- pkk (set_pending_buf_size ?a ?v) = _ => change (pkk (set_pending_buf_size a v)) with (pkk a)
  | |- pkk (set_pending_out ?a ?v) = _ => change (pkk (set_pending_out a v)) with (pkk a)
  | |- pkk (set_prev ?a ?v) = _ => change (pkk (set_prev a v)) with (pkk a)
  | |- pkk (set_slid ?a ?v) = _ => change (pkk (set_slid a v)) with (pkk a)
  | |- pkk (set_prev_length ?a ?v) = _ => change (pkk (set_prev_length a v)) with (pkk a)
  | |- pkk (set_prev_match ?a ?v) = _ => change (pkk (set_prev_match a v)) with (pkk a)
  | |- pkk (set_static_len ?a ?v) = _ => change (pkk (set_static_len a v)) with (pkk a)
  | |- pkk (set_status ?a ?v) = _ => change (pkk (set_status a v)) with (pkk a)
  | |- pkk (set_strategy ?a ?v) = _ => change (pkk (set_strategy a v)) with (pkk a)
  | |- pkk (set_strm ?a ?v) = _ => change (pkk (set_strm a v)) with (pkk a)
  | |- pkk (set_strstart ?a ?v) = _ => change (pkk (set_strstart a v)) with (pkk a)
  | |- pkk (set_sym_end ?a ?v) = _ => change (pkk (set_sym_end a v)) with (pkk a)
  | |- pkk (set_sym_next ?a ?v) = _ => change (pkk (set_sym_next a v)) with (pkk a)
  | |- pkk (set_w_bits ?a ?v) = _ => change (pkk (set_w_bits a v)) with (pkk a)
  | |- pkk (set_w_mask ?a ?v) = _ => change (pkk (set_w_mask a v)) with (pkk a)
  | |- pkk (set_window ?a ?v) = _ => change (pkk (set_window a v)) with (pkk a)
  | |- pkk (set_window_size ?a ?v) = _ => change (pkk (set_window_size a v)) with (pkk a)
  | |- pkk (set_wrap ?a ?v) = _ => change (pkk (set_wrap a v)) with (pkk a)
  | |- pkk (put_byte ?a ?v) = _ => change (pkk (put_byte a v)) with (pkk a)
  | |- pkk (putShortMSB ?a ?v) = _ => change (pkk (putShortMSB a v)) with (pkk a)
  | |- pkk (set_tree_fc ?a ?v ?w) = _ => change (pkk (set_tree_fc a v w)) with (pkk a)
  | |- pkk (set_tree_dl ?a ?v ?w) = _ => change (pkk (set_tree_dl a v w)) with (pkk a)
  | |- pkk (set_max_code ?a ?v ?w) = _ => change (pkk (set_max_code a v w)) with (pkk a)
  | |- pkk (sym_buf_set ?a ?v ?w) = _ => change (pkk (sym_buf_set a v w)) with (pkk a)
  | |- pkk (set_Freq ?a ?v ?w ?x) = _ => change (pkk (set_Freq a v w x)) with (pkk a)
  | |- pkk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (pkk_tr_flush_block a x0 x1 x2))
  | |- pkk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (pkk_tr_stored_block a x0 x1 x2))
  | |- pkk (tr_align ?a ) = _ => apply (eq_trans (pkk_tr_align a ))
  | |- pkk (flush_pending ?a ) = _ => apply (eq_trans (pkk_flush_pending a ))
  | |- pkk (bi_flush ?a ) = _ => apply (eq_trans (pkk_bi_flush a ))
  | |- pkk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (pkk_tr_tally_lit a x0))
  | |- pkk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (pkk_tr_tally_dist a x0 x1))
  | |- pkk (match ?t with pair _ _ => _ end) = pkk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : pkk (fst t) = pkk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- pkk (fst (match ?t with pair _ _ => _ end)) = pkk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : pkk (fst t) = pkk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- pkk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (if ?c then _ else _) = _ => destruct c
  | |- pkk (fst (if ?c then _ else _)) = _ => destruct c
  | |- pkk ?y = pkk _ => is_var y; assumption
  end.
Ltac pkkgoA := repeat pkkgoA1.

 
 
 

Lemma pkk_insert_string : forall s str, pkk (fst (insert_string s str)) = pkk s.
Proof. intros. cbv beta delta [insert_string]. pkkgoA. Qed.
Lemma pkk_clear_hash : forall s, pkk (clear_hash s) = pkk s.
Proof. intros. cbv beta delta [clear_hash]. pkkgoA. Qed.
Lemma pkk_slide_hash : forall s, pkk (slide_hash s) = pkk s.
Proof. intros. cbv beta delta [slide_hash]. pkkgoA. Qed.
Lemma pkk_read_buf : forall s dst size, pkk (fst (read_buf s dst size)) = pkk s.
Proof. intros. cbv beta delta [read_buf]. pkkgoA. Qed.
Lemma pkk_fill_window_insert : forall f s str, pkk (fill_window_insert f s str) = pkk s.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|]. cbn [fill_window_insert].
  pkkgoA; apply (eq_trans (IH _ _)); pkkgoA.
Qed.

Ltac pkkgoB1 :=
  lazymatch goal with
  | |- pkk ?x = pkk ?x => reflexivity
  | |- pkk (let x := ?t in @?E x) = pkk ?s0 =>
      first [ is_var t; change (pkk (E t) = pkk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : pkk t = pkk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- pkk (fst (let x := ?t in @?E x)) = pkk ?s0 =>
      first [ is_var t; change (pkk (fst (E t)) = pkk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : pkk t = pkk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- pkk (fst (?a, ?b)) = _ => change (pkk (fst (a, b))) with (pkk a)
  | |- pkk (set_bi_buf ?a ?v) = _ => change (pkk (set_bi_buf a v)) with (pkk a)
  | |- pkk (set_bi_valid ?a ?v) = _ => change (pkk (set_bi_valid a v)) with (pkk a)
  | |- pkk (set_bl_count ?a ?v) = _ => change (pkk (set_bl_count a v)) with (pkk a)
  | |- pkk (set_bl_max_code ?a ?v) = _ => change (pkk (set_bl_max_code a v)) with (pkk a)
  | |- pkk (set_bl_tree_dl ?a ?v) = _ => change (pkk (set_bl_tree_dl a v)) with (pkk a)
  | |- pkk (set_bl_tree_fc ?a ?v) = _ => change (pkk (set_bl_tree_fc a v)) with (pkk a)
  | |- pkk (set_block_start ?a ?v) = _ => change (pkk (set_block_start a v)) with (pkk a)
  | |- pkk (set_d_max_code ?a ?v) = _ => change (pkk (set_d_max_code a v)) with (pkk a)
  | |- pkk (set_depth ?a ?v) = _ => change (pkk (set_depth a v)) with (pkk a)
  | |- pkk (set_dyn_dtree_dl ?a ?v) = _ => change (pkk (set_dyn_dtree_dl a v)) with (pkk a)
  | |- pkk (set_dyn_dtree_fc ?a ?v) = _ => change (pkk (set_dyn_dtree_fc a v)) with (pkk a)
  | |- pkk (set_dyn_ltree_dl ?a ?v) = _ => change (pkk (set_dyn_ltree_dl a v)) with (pkk a)
  | |- pkk (set_dyn_ltree_fc ?a ?v) = _ => change (pkk (set_dyn_ltree_fc a v)) with (pkk a)
  | |- pkk (set_good_match ?a ?v) = _ => change (pkk (set_good_match a v)) with (pkk a)
  | |- pkk (set_gzhead ?a ?v) = _ => change (pkk (set_gzhead a v)) with (pkk a)
  | |- pkk (set_gzindex ?a ?v) = _ => change (pkk (set_gzindex a v)) with (pkk a)
  | |- pkk (set_hash_bits ?a ?v) = _ => change (pkk (set_hash_bits a v)) with (pkk a)
  | |- pkk (set_hash_mask ?a ?v) = _ => change (pkk (set_hash_mask a v)) with (pkk a)
  | |- pkk (set_hash_shift ?a ?v) = _ => change (pkk (set_hash_shift a v)) with (pkk a)
  | |- pkk (set_head ?a ?v) = _ => change (pkk (set_head a v)) with (pkk a)
  | |- pkk (set_heap ?a ?v) = _ => change (pkk (set_heap a v)) with (pkk a)
  | |- pkk (set_heap_len ?a ?v) = _ => change (pkk (set_heap_len a v)) with (pkk a)
  | |- pkk (set_heap_max ?a ?v) = _ => change (pkk (set_heap_max a v)) with (pkk a)
  | |- pkk (set_high_water ?a ?v) = _ => change (pkk (set_high_water a v)) with (pkk a)
  | |- pkk (set_ins_h ?a ?v) = _ => change (pkk (set_ins_h a v)) with (pkk a)
  | |- pkk (set_insert ?a ?v) = _ => change (pkk (set_insert a v)) with (pkk a)
  | |- pkk (set_l_max_code ?a ?v) = _ => change (pkk (set_l_max_code a v)) with (pkk a)
  | |- pkk (set_last_flush ?a ?v) = _ => change (pkk (set_last_flush a v)) with (pkk a)
  | |- pkk (set_level ?a ?v) = _ => change (pkk (set_level a v)) with (pkk a)
  | |- pkk (set_lookahead ?a ?v) = _ => change (pkk (set_lookahead a v)) with (pkk a)
  | |- pkk (set_match_available ?a ?v) = _ => change (pkk (set_match_available a v)) with (pkk a)
  | |- pkk (set_match_length ?a ?v) = _ => change (pkk (set_match_length a v)) with (pkk a)
  | |- pkk (set_match_start ?a ?v) = _ => change (pkk (set_match_start a v)) with (pkk a)
  | |- pkk (set_matches ?a ?v) = _ => change (pkk (set_matches a v)) with (pkk a)
  | |- pkk (set_max_chain_length ?a ?v) = _ => change (pkk (set_max_chain_length a v)) with (pkk a)
  | |- pkk (set_max_lazy_match ?a ?v) = _ => change (pkk (set_max_lazy_match a v)) with (pkk a)
  | |- pkk (set_method ?a ?v) = _ => change (pkk (set_method a v)) with (pkk a)
  | |- pkk (set_nice_match ?a ?v) = _ => change (pkk (set_nice_match a v)) with (pkk a)
  | |- pkk (set_opt_len ?a ?v) = _ => change (pkk (set_opt_len a v)) with (pkk a)
  | |- pkk (set_pending ?a ?v) = _ => change (pkk (set_pending a v)) with (pkk a)
  | |- pkk (set_pending_buf ?a ?v) = _ => change (pkk (set_pending_buf a v)) with (pkk a)
  | |- pkk (set_pending_buf_size ?a ?v) = _ => change (pkk (set_pending_buf_size a v)) with (pkk a)
  | |- pkk (set_pending_out ?a ?v) = _ => change (pkk (set_pending_out a v)) with (pkk a)
  | |- pkk (set_prev ?a ?v) = _ => change (pkk (set_prev a v)) with (pkk a)
  | |- pkk (set_slid ?a ?v) = _ => change (pkk (set_slid a v)) with (pkk a)
  | |- pkk (set_prev_length ?a ?v) = _ => change (pkk (set_prev_length a v)) with (pkk a)
  | |- pkk (set_prev_match ?a ?v) = _ => change (pkk (set_prev_match a v)) with (pkk a)
  | |- pkk (set_static_len ?a ?v) = _ => change (pkk (set_static_len a v)) with (pkk a)
  | |- pkk (set_status ?a ?v) = _ => change (pkk (set_status a v)) with (pkk a)
  | |- pkk (set_strategy ?a ?v) = _ => change (pkk (set_strategy a v)) with (pkk a)
  | |- pkk (set_strm ?a ?v) = _ => change (pkk (set_strm a v)) with (pkk a)
  | |- pkk (set_strstart ?a ?v) = _ => change (pkk (set_strstart a v)) with (pkk a)
  | |- pkk (set_sym_end ?a ?v) = _ => change (pkk (set_sym_end a v)) with (pkk a)
  | |- pkk (set_sym_next ?a ?v) = _ => change (pkk (set_sym_next a v)) with (pkk a)
  | |- pkk (set_w_bits ?a ?v) = _ => change (pkk (set_w_bits a v)) with (pkk a)
  | |- pkk (set_w_mask ?a ?v) = _ => change (pkk (set_w_mask a v)) with (pkk a)
  | |- pkk (set_window ?a ?v) = _ => change (pkk (set_window a v)) with (pkk a)
  | |- pkk (set_window_size ?a ?v) = _ => change (pkk (set_window_size a v)) with (pkk a)
  | |- pkk (set_wrap ?a ?v) = _ => change (pkk (set_wrap a v)) with (pkk a)
  | |- pkk (put_byte ?a ?v) = _ => change (pkk (put_byte a v)) with (pkk a)
  | |- pkk (putShortMSB ?a ?v) = _ => change (pkk (putShortMSB a v)) with (pkk a)
  | |- pkk (set_tree_fc ?a ?v ?w) = _ => change (pkk (set_tree_fc a v w)) with (pkk a)
  | |- pkk (set_tree_dl ?a ?v ?w) = _ => change (pkk (set_tree_dl a v w)) with (pkk a)
  | |- pkk (set_max_code ?a ?v ?w) = _ => change (pkk (set_max_code a v w)) with (pkk a)
  | |- pkk (sym_buf_set ?a ?v ?w) = _ => change (pkk (sym_buf_set a v w)) with (pkk a)
  | |- pkk (set_Freq ?a ?v ?w ?x) = _ => change (pkk (set_Freq a v w x)) with (pkk a)
  | |- pkk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (pkk_tr_flush_block a x0 x1 x2))
  | |- pkk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (pkk_tr_stored_block a x0 x1 x2))
  | |- pkk (tr_align ?a ) = _ => apply (eq_trans (pkk_tr_align a ))
  | |- pkk (flush_pending ?a ) = _ => apply (eq_trans (pkk_flush_pending a ))
  | |- pkk (bi_flush ?a ) = _ => apply (eq_trans (pkk_bi_flush a ))
  | |- pkk (clear_hash ?a ) = _ => apply (eq_trans (pkk_clear_hash a ))
  | |- pkk (slide_hash ?a ) = _ => apply (eq_trans (pkk_slide_hash a ))
  | |- pkk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (pkk_tr_tally_lit a x0))
  | |- pkk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (pkk_tr_tally_dist a x0 x1))
  | |- pkk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (pkk_insert_string a x0))
  | |- pkk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (pkk_read_buf a x0 x1))
  | |- pkk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (pkk_fill_window_insert fu a x0))
  | |- pkk (match ?t with pair _ _ => _ end) = pkk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : pkk (fst t) = pkk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- pkk (fst (match ?t with pair _ _ => _ end)) = pkk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : pkk (fst t) = pkk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- pkk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (if ?c then _ else _) = _ => destruct c
  | |- pkk (fst (if ?c then _ else _)) = _ => destruct c
  | |- pkk ?y = pkk _ => is_var y; assumption
  end.
Ltac pkkgoB := repeat pkkgoB1.

Lemma pkk_fill_window_body : forall s wsize, pkk (fst (fill_window_body s wsize)) = pkk s.
Proof. intros. cbv beta delta [fill_window_body]. pkkgoB. Qed.
Lemma pkk_fill_window_loop : forall f s wsize, pkk (fill_window_loop f s wsize) = pkk s.
Proof.
  induction f as [|f IH]; intros s wsize; [reflexivity|]. cbn [fill_window_loop].
  pose proof (pkk_fill_window_body s wsize) as X. destruct (fill_window_body s wsize) as [s1 b]. cbn [fst] in X.
  destruct b; [exact X|]. destruct (_ && _); [rewrite IH|]; exact X.
Qed.
Lemma pkk_fill_window_high : forall s, pkk (fill_window_high s) = pkk s.
Proof. intros. cbv beta delta [fill_window_high]. pkkgoB. Qed.
Lemma pkk_fill_window : forall s, pkk (fill_window s) = pkk s.
Proof. intros. cbv beta delta [fill_window]. cbv zeta. rewrite pkk_fill_window_high. apply pkk_fill_window_loop. Qed.
Lemma pkk_longest_match_body : forall s a b c d e f g,
  pkk (fst (fst (fst (fst (fst (fst (longest_match_body s a b c d e f g))))))) = pkk s.
Proof.
  intros. cbv beta delta [longest_match_body]. cbv zeta.
  repeat (first [ reflexivity | match goal with |- context [if ?c then _ else _] => destruct c end ]; cbn [fst snd]).
Qed.
Lemma pkk_longest_match_loop : forall fuel s a b c d e f g, pkk (fst (longest_match_loop fuel s a b c d e f g)) = pkk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [longest_match_loop].
  pose proof (pkk_longest_match_body s a b c d e f g) as X.
  destruct (longest_match_body s a b c d e f g) as [[[[[[s1 x1] x2] x3] x4] x5] cont]. cbn [fst] in X.
  destruct cont; [rewrite IH|]; exact X.
Qed.
Lemma pkk_longest_match : forall s cur, pkk (fst (longest_match s cur)) = pkk s.
Proof.
  intros. cbv beta delta [longest_match]. cbv zeta.
  match goal with |- context [lm_trips ?m s cur ?a ?b ?c ?d ?e ?f] => destruct (lm_trips_loop m s cur a b c d e f) as [?fuel ->] end.
  match goal with |- context [longest_match_loop ?n s cur ?a ?b ?c ?d ?e ?f] =>
    pose proof (pkk_longest_match_loop n s cur a b c d e f) as X; destruct (longest_match_loop n s cur a b c d e f) as [s1 bl] end.
  cbn [fst] in X. destruct (_ <=? _); exact X.
Qed.
Lemma pkk_flush_block_only : forall s last, pkk (flush_block_only s last) = pkk s.
Proof. intros. cbv beta delta [flush_block_only]. pkkgoB. Qed.

Ltac pkkgoC1 :=
  lazymatch goal with
  | |- pkk ?x = pkk ?x => reflexivity
  | |- pkk (let x := ?t in @?E x) = pkk ?s0 =>
      first [ is_var t; change (pkk (E t) = pkk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : pkk t = pkk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- pkk (fst (let x := ?t in @?E x)) = pkk ?s0 =>
      first [ is_var t; change (pkk (fst (E t)) = pkk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : pkk t = pkk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- pkk (fst (?a, ?b)) = _ => change (pkk (fst (a, b))) with (pkk a)
  | |- pkk (set_bi_buf ?a ?v) = _ => change (pkk (set_bi_buf a v)) with (pkk a)
  | |- pkk (set_bi_valid ?a ?v) = _ => change (pkk (set_bi_valid a v)) with (pkk a)
  | |- pkk (set_bl_count ?a ?v) = _ => change (pkk (set_bl_count a v)) with (pkk a)
  | |- pkk (set_bl_max_code ?a ?v) = _ => change (pkk (set_bl_max_code a v)) with (pkk a)
  | |- pkk (set_bl_tree_dl ?a ?v) = _ => change (pkk (set_bl_tree_dl a v)) with (pkk a)
  | |- pkk (set_bl_tree_fc ?a ?v) = _ => change (pkk (set_bl_tree_fc a v)) with (pkk a)
  | |- pkk (set_block_start ?a ?v) = _ => change (pkk (set_block_start a v)) with (pkk a)
  | |- pkk (set_d_max_code ?a ?v) = _ => change (pkk (set_d_max_code a v)) with (pkk a)
  | |- pkk (set_depth ?a ?v) = _ => change (pkk (set_depth a v)) with (pkk a)
  | |- pkk (set_dyn_dtree_dl ?a ?v) = _ => change (pkk (set_dyn_dtree_dl a v)) with (pkk a)
  | |- pkk (set_dyn_dtree_fc ?a ?v) = _ => change (pkk (set_dyn_dtree_fc a v)) with (pkk a)
  | |- pkk (set_dyn_ltree_dl ?a ?v) = _ => change (pkk (set_dyn_ltree_dl a v)) with (pkk a)
  | |- pkk (set_dyn_ltree_fc ?a ?v) = _ => change (pkk (set_dyn_ltree_fc a v)) with (pkk a)
  | |- pkk (set_good_match ?a ?v) = _ => change (pkk (set_good_match a v)) with (pkk a)
  | |- pkk (set_gzhead ?a ?v) = _ => change (pkk (set_gzhead a v)) with (pkk a)
  | |- pkk (set_gzindex ?a ?v) = _ => change (pkk (set_gzindex a v)) with (pkk a)
  | |- pkk (set_hash_bits ?a ?v) = _ => change (pkk (set_hash_bits a v)) with (pkk a)
  | |- pkk (set_hash_mask ?a ?v) = _ => change (pkk (set_hash_mask a v)) with (pkk a)
  | |- pkk (set_hash_shift ?a ?v) = _ => change (pkk (set_hash_shift a v)) with (pkk a)
  | |- pkk (set_head ?a ?v) = _ => change (pkk (set_head a v)) with (pkk a)
  | |- pkk (set_heap ?a ?v) = _ => change (pkk (set_heap a v)) with (pkk a)
  | |- pkk (set_heap_len ?a ?v) = _ => change (pkk (set_heap_len a v)) with (pkk a)
  | |- pkk (set_heap_max ?a ?v) = _ => change (pkk (set_heap_max a v)) with (pkk a)
  | |- pkk (set_high_water ?a ?v) = _ => change (pkk (set_high_water a v)) with (pkk a)
  | |- pkk (set_ins_h ?a ?v) = _ => change (pkk (set_ins_h a v)) with (pkk a)
  | |- pkk (set_insert ?a ?v) = _ => change (pkk (set_insert a v)) with (pkk a)
  | |- pkk (set_l_max_code ?a ?v) = _ => change (pkk (set_l_max_code a v)) with (pkk a)
  | |- pkk (set_last_flush ?a ?v) = _ => change (pkk (set_last_flush a v)) with (pkk a)
  | |- pkk (set_level ?a ?v) = _ => change (pkk (set_level a v)) with (pkk a)
  | |- pkk (set_lookahead ?a ?v) = _ => change (pkk (set_lookahead a v)) with (pkk a)
  | |- pkk (set_match_available ?a ?v) = _ => change (pkk (set_match_available a v)) with (pkk a)
  | |- pkk (set_match_length ?a ?v) = _ => change (pkk (set_match_length a v)) with (pkk a)
  | |- pkk (set_match_start ?a ?v) = _ => change (pkk (set_match_start a v)) with (pkk a)
  | |- pkk (set_matches ?a ?v) = _ => change (pkk (set_matches a v)) with (pkk a)
  | |- pkk (set_max_chain_length ?a ?v) = _ => change (pkk (set_max_chain_length a v)) with (pkk a)
  | |- pkk (set_max_lazy_match ?a ?v) = _ => change (pkk (set_max_lazy_match a v)) with (pkk a)
  | |- pkk (set_method ?a ?v) = _ => change (pkk (set_method a v)) with (pkk a)
  | |- pkk (set_nice_match ?a ?v) = _ => change (pkk (set_nice_match a v)) with (pkk a)
  | |- pkk (set_opt_len ?a ?v) = _ => change (pkk (set_opt_len a v)) with (pkk a)
  | |- pkk (set_pending ?a ?v) = _ => change (pkk (set_pending a v)) with (pkk a)
  | |- pkk (set_pending_buf ?a ?v) = _ => change (pkk (set_pending_buf a v)) with (pkk a)
  | |- pkk (set_pending_buf_size ?a ?v) = _ => change (pkk (set_pending_buf_size a v)) with (pkk a)
  | |- pkk (set_pending_out ?a ?v) = _ => change (pkk (set_pending_out a v)) with (pkk a)
  | |- pkk (set_prev ?a ?v) = _ => change (pkk (set_prev a v)) with (pkk a)
  | |- pkk (set_slid ?a ?v) = _ => change (pkk (set_slid a v)) with (pkk a)
  | |- pkk (set_prev_length ?a ?v) = _ => change (pkk (set_prev_length a v)) with (pkk a)
  | |- pkk (set_prev_match ?a ?v) = _ => change (pkk (set_prev_match a v)) with (pkk a)
  | |- pkk (set_static_len ?a ?v) = _ => change (pkk (set_static_len a v)) with (pkk a)
  | |- pkk (set_status ?a ?v) = _ => change (pkk (set_status a v)) with (pkk a)
  | |- pkk (set_strategy ?a ?v) = _ => change (pkk (set_strategy a v)) with (pkk a)
  | |- pkk (set_strm ?a ?v) = _ => change (pkk (set_strm a v)) with (pkk a)
  | |- pkk (set_strstart ?a ?v) = _ => change (pkk (set_strstart a v)) with (pkk a)
  | |- pkk (set_sym_end ?a ?v) = _ => change (pkk (set_sym_end a v)) with (pkk a)
  | |- pkk (set_sym_next ?a ?v) = _ => change (pkk (set_sym_next a v)) with (pkk a)
  | |- pkk (set_w_bits ?a ?v) = _ => change (pkk (set_w_bits a v)) with (pkk a)
  | |- pkk (set_w_mask ?a ?v) = _ => change (pkk (set_w_mask a v)) with (pkk a)
  | |- pkk (set_window ?a ?v) = _ => change (pkk (set_window a v)) with (pkk a)
  | |- pkk (set_window_size ?a ?v) = _ => change (pkk (set_window_size a v)) with (pkk a)
  | |- pkk (set_wrap ?a ?v) = _ => change (pkk (set_wrap a v)) with (pkk a)
  | |- pkk (put_byte ?a ?v) = _ => change (pkk (put_byte a v)) with (pkk a)
  | |- pkk (putShortMSB ?a ?v) = _ => change (pkk (putShortMSB a v)) with (pkk a)
  | |- pkk (set_tree_fc ?a ?v ?w) = _ => change (pkk (set_tree_fc a v w)) with (pkk a)
  | |- pkk (set_tree_dl ?a ?v ?w) = _ => change (pkk (set_tree_dl a v w)) with (pkk a)
  | |- pkk (set_max_code ?a ?v ?w) = _ => change (pkk (set_max_code a v w)) with (pkk a)
  | |- pkk (sym_buf_set ?a ?v ?w) = _ => change (pkk (sym_buf_set a v w)) with (pkk a)
  | |- pkk (set_Freq ?a ?v ?w ?x) = _ => change (pkk (set_Freq a v w x)) with (pkk a)
  | |- pkk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (pkk_tr_flush_block a x0 x1 x2))
  | |- pkk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (pkk_tr_stored_block a x0 x1 x2))
  | |- pkk (tr_align ?a ) = _ => apply (eq_trans (pkk_tr_align a ))
  | |- pkk (flush_pending ?a ) = _ => apply (eq_trans (pkk_flush_pending a ))
  | |- pkk (bi_flush ?a ) = _ => apply (eq_trans (pkk_bi_flush a ))
  | |- pkk (clear_hash ?a ) = _ => apply (eq_trans (pkk_clear_hash a ))
  | |- pkk (slide_hash ?a ) = _ => apply (eq_trans (pkk_slide_hash a ))
  | |- pkk (fill_window ?a ) = _ => apply (eq_trans (pkk_fill_window a ))
  | |- pkk (flush_block_only ?a ?x0) = _ => apply (eq_trans (pkk_flush_block_only a x0))
  | |- pkk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (pkk_tr_tally_lit a x0))
  | |- pkk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (pkk_tr_tally_dist a x0 x1))
  | |- pkk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (pkk_insert_string a x0))
  | |- pkk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (pkk_read_buf a x0 x1))
  | |- pkk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (pkk_longest_match a x0))
  | |- pkk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (pkk_fill_window_insert fu a x0))
  | |- pkk (match ?t with pair _ _ => _ end) = pkk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : pkk (fst t) = pkk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- pkk (fst (match ?t with pair _ _ => _ end)) = pkk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : pkk (fst t) = pkk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- pkk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (if ?c then _ else _) = _ => destruct c
  | |- pkk (fst (if ?c then _ else _)) = _ => destruct c
  | |- pkk ?y = pkk _ => is_var y; assumption
  end.
Ltac pkkgoC := repeat pkkgoC1.

Lemma pkk_flush_block : forall s last, pkk (fst (flush_block s last)) = pkk s.
Proof. intros. cbv beta delta [flush_block]. pkkgoC. Qed.
Lemma pkk_deflate_tail : forall s flush, pkk (fst (deflate_tail s flush)) = pkk s.
Proof. intros. cbv beta delta [deflate_tail]. pkkgoC; apply (eq_trans (pkk_flush_block _ _)); pkkgoC. Qed.

Ltac pkkgoD1 :=
  lazymatch goal with
  | |- pkk ?x = pkk ?x => reflexivity
  | |- pkk (let x := ?t in @?E x) = pkk ?s0 =>
      first [ is_var t; change (pkk (E t) = pkk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : pkk t = pkk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- pkk (fst (let x := ?t in @?E x)) = pkk ?s0 =>
      first [ is_var t; change (pkk (fst (E t)) = pkk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : pkk t = pkk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- pkk (fst (?a, ?b)) = _ => change (pkk (fst (a, b))) with (pkk a)
  | |- pkk (set_bi_buf ?a ?v) = _ => change (pkk (set_bi_buf a v)) with (pkk a)
  | |- pkk (set_bi_valid ?a ?v) = _ => change (pkk (set_bi_valid a v)) with (pkk a)
  | |- pkk (set_bl_count ?a ?v) = _ => change (pkk (set_bl_count a v)) with (pkk a)
  | |- pkk (set_bl_max_code ?a ?v) = _ => change (pkk (set_bl_max_code a v)) with (pkk a)
  | |- pkk (set_bl_tree_dl ?a ?v) = _ => change (pkk (set_bl_tree_dl a v)) with (pkk a)
  | |- pkk (set_bl_tree_fc ?a ?v) = _ => change (pkk (set_bl_tree_fc a v)) with (pkk a)
  | |- pkk (set_block_start ?a ?v) = _ => change (pkk (set_block_start a v)) with (pkk a)
  | |- pkk (set_d_max_code ?a ?v) = _ => change (pkk (set_d_max_code a v)) with (pkk a)
  | |- pkk (set_depth ?a ?v) = _ => change (pkk (set_depth a v)) with (pkk a)
  | |- pkk (set_dyn_dtree_dl ?a ?v) = _ => change (pkk (set_dyn_dtree_dl a v)) with (pkk a)
  | |- pkk (set_dyn_dtree_fc ?a ?v) = _ => change (pkk (set_dyn_dtree_fc a v)) with (pkk a)
  | |- pkk (set_dyn_ltree_dl ?a ?v) = _ => change (pkk (set_dyn_ltree_dl a v)) with (pkk a)
  | |- pkk (set_dyn_ltree_fc ?a ?v) = _ => change (pkk (set_dyn_ltree_fc a v)) with (pkk a)
  | |- pkk (set_good_match ?a ?v) = _ => change (pkk (set_good_match a v)) with (pkk a)
  | |- pkk (set_gzhead ?a ?v) = _ => change (pkk (set_gzhead a v)) with (pkk a)
  | |- pkk (set_gzindex ?a ?v) = _ => change (pkk (set_gzindex a v)) with (pkk a)
  | |- pkk (set_hash_bits ?a ?v) = _ => change (pkk (set_hash_bits a v)) with (pkk a)
  | |- pkk (set_hash_mask ?a ?v) = _ => change (pkk (set_hash_mask a v)) with (pkk a)
  | |- pkk (set_hash_shift ?a ?v) = _ => change (pkk (set_hash_shift a v)) with (pkk a)
  | |- pkk (set_head ?a ?v) = _ => change (pkk (set_head a v)) with (pkk a)
  | |- pkk (set_heap ?a ?v) = _ => change (pkk (set_heap a v)) with (pkk a)
  | |- pkk (set_heap_len ?a ?v) = _ => change (pkk (set_heap_len a v)) with (pkk a)
  | |- pkk (set_heap_max ?a ?v) = _ => change (pkk (set_heap_max a v)) with (pkk a)
  | |- pkk (set_high_water ?a ?v) = _ => change (pkk (set_high_water a v)) with (pkk a)
  | |- pkk (set_ins_h ?a ?v) = _ => change (pkk (set_ins_h a v)) with (pkk a)
  | |- pkk (set_insert ?a ?v) = _ => change (pkk (set_insert a v)) with (pkk a)
  | |- pkk (set_l_max_code ?a ?v) = _ => change (pkk (set_l_max_code a v)) with (pkk a)
  | |- pkk (set_last_flush ?a ?v) = _ => change (pkk (set_last_flush a v)) with (pkk a)
  | |- pkk (set_level ?a ?v) = _ => change (pkk (set_level a v)) with (pkk a)
  | |- pkk (set_lookahead ?a ?v) = _ => change (pkk (set_lookahead a v)) with (pkk a)
  | |- pkk (set_match_available ?a ?v) = _ => change (pkk (set_match_available a v)) with (pkk a)
  | |- pkk (set_match_length ?a ?v) = _ => change (pkk (set_match_length a v)) with (pkk a)
  | |- pkk (set_match_start ?a ?v) = _ => change (pkk (set_match_start a v)) with (pkk a)
  | |- pkk (set_matches ?a ?v) = _ => change (pkk (set_matches a v)) with (pkk a)
  | |- pkk (set_max_chain_length ?a ?v) = _ => change (pkk (set_max_chain_length a v)) with (pkk a)
  | |- pkk (set_max_lazy_match ?a ?v) = _ => change (pkk (set_max_lazy_match a v)) with (pkk a)
  | |- pkk (set_method ?a ?v) = _ => change (pkk (set_method a v)) with (pkk a)
  | |- pkk (set_nice_match ?a ?v) = _ => change (pkk (set_nice_match a v)) with (pkk a)
  | |- pkk (set_opt_len ?a ?v) = _ => change (pkk (set_opt_len a v)) with (pkk a)
  | |- pkk (set_pending ?a ?v) = _ => change (pkk (set_pending a v)) with (pkk a)
  | |- pkk (set_pending_buf ?a ?v) = _ => change (pkk (set_pending_buf a v)) with (pkk a)
  | |- pkk (set_pending_buf_size ?a ?v) = _ => change (pkk (set_pending_buf_size a v)) with (pkk a)
  | |- pkk (set_pending_out ?a ?v) = _ => change (pkk (set_pending_out a v)) with (pkk a)
  | |- pkk (set_prev ?a ?v) = _ => change (pkk (set_prev a v)) with (pkk a)
  | |- pkk (set_slid ?a ?v) = _ => change (pkk (set_slid a v)) with (pkk a)
  | |- pkk (set_prev_length ?a ?v) = _ => change (pkk (set_prev_length a v)) with (pkk a)
  | |- pkk (set_prev_match ?a ?v) = _ => change (pkk (set_prev_match a v)) with (pkk a)
  | |- pkk (set_static_len ?a ?v) = _ => change (pkk (set_static_len a v)) with (pkk a)
  | |- pkk (set_status ?a ?v) = _ => change (pkk (set_status a v)) with (pkk a)
  | |- pkk (set_strategy ?a ?v) = _ => change (pkk (set_strategy a v)) with (pkk a)
  | |- pkk (set_strm ?a ?v) = _ => change (pkk (set_strm a v)) with (pkk a)
  | |- pkk (set_strstart ?a ?v) = _ => change (pkk (set_strstart a v)) with (pkk a)
  | |- pkk (set_sym_end ?a ?v) = _ => change (pkk (set_sym_end a v)) with (pkk a)
  | |- pkk (set_sym_next ?a ?v) = _ => change (pkk (set_sym_next a v)) with (pkk a)
  | |- pkk (set_w_bits ?a ?v) = _ => change (pkk (set_w_bits a v)) with (pkk a)
  | |- pkk (set_w_mask ?a ?v) = _ => change (pkk (set_w_mask a v)) with (pkk a)
  | |- pkk (set_window ?a ?v) = _ => change (pkk (set_window a v)) with (pkk a)
  | |- pkk (set_window_size ?a ?v) = _ => change (pkk (set_window_size a v)) with (pkk a)
  | |- pkk (set_wrap ?a ?v) = _ => change (pkk (set_wrap a v)) with (pkk a)
  | |- pkk (put_byte ?a ?v) = _ => change (pkk (put_byte a v)) with (pkk a)
  | |- pkk (putShortMSB ?a ?v) = _ => change (pkk (putShortMSB a v)) with (pkk a)
  | |- pkk (set_tree_fc ?a ?v ?w) = _ => change (pkk (set_tree_fc a v w)) with (pkk a)
  | |- pkk (set_tree_dl ?a ?v ?w) = _ => change (pkk (set_tree_dl a v w)) with (pkk a)
  | |- pkk (set_max_code ?a ?v ?w) = _ => change (pkk (set_max_code a v w)) with (pkk a)
  | |- pkk (sym_buf_set ?a ?v ?w) = _ => change (pkk (sym_buf_set a v w)) with (pkk a)
  | |- pkk (set_Freq ?a ?v ?w ?x) = _ => change (pkk (set_Freq a v w x)) with (pkk a)
  | |- pkk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (pkk_tr_flush_block a x0 x1 x2))
  | |- pkk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (pkk_tr_stored_block a x0 x1 x2))
  | |- pkk (tr_align ?a ) = _ => apply (eq_trans (pkk_tr_align a ))
  | |- pkk (flush_pending ?a ) = _ => apply (eq_trans (pkk_flush_pending a ))
  | |- pkk (bi_flush ?a ) = _ => apply (eq_trans (pkk_bi_flush a ))
  | |- pkk (clear_hash ?a ) = _ => apply (eq_trans (pkk_clear_hash a ))
  | |- pkk (slide_hash ?a ) = _ => apply (eq_trans (pkk_slide_hash a ))
  | |- pkk (fill_window ?a ) = _ => apply (eq_trans (pkk_fill_window a ))
  | |- pkk (flush_block_only ?a ?x0) = _ => apply (eq_trans (pkk_flush_block_only a x0))
  | |- pkk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (pkk_tr_tally_lit a x0))
  | |- pkk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (pkk_tr_tally_dist a x0 x1))
  | |- pkk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (pkk_insert_string a x0))
  | |- pkk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (pkk_read_buf a x0 x1))
  | |- pkk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (pkk_longest_match a x0))
  | |- pkk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (pkk_fill_window_insert fu a x0))
  | |- pkk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (pkk_flush_block a x0))
  | |- pkk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (pkk_deflate_tail a x0))
  | |- pkk (match ?t with pair _ _ => _ end) = pkk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : pkk (fst t) = pkk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- pkk (fst (match ?t with pair _ _ => _ end)) = pkk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : pkk (fst t) = pkk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- pkk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (if ?c then _ else _) = _ => destruct c
  | |- pkk (fst (if ?c then _ else _)) = _ => destruct c
  | |- pkk ?y = pkk _ => is_var y; assumption
  end.
Ltac pkkgoD := repeat pkkgoD1.

 
 
 

Lemma pkk_deflate_stored_body : forall s flush mb, pkk (fst (fst (deflate_stored_body s flush mb))) = pkk s.
Proof.
  intros. cbv beta delta [deflate_stored_body].
   
  repeat (pkkgoD1
          || lazymatch goal with
             | |- pkk (fst (fst (?a, ?b, ?c))) = _ => change (pkk (fst (fst (a, b, c)))) with (pkk a)
             | |- pkk (fst (fst (if ?c then _ else _))) = _ => destruct c
             | |- pkk (fst (fst (let x := ?t in @?E x))) = pkk ?s0 =>
                 first [ is_var t; change (pkk (fst (fst (E t))) = pkk s0); cbv beta
                       | lazymatch type of t with
                         | deflate_state => let H := fresh "Hbk" in assert (H : pkk t = pkk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
                         | _ => generalize t; let y := fresh "v" in intros y
                         end ]
             | |- pkk (fst (fst (match ?t with pair _ _ => _ end))) = pkk ?s0 =>
                 let H := fresh "Hbk" in assert (H : pkk (fst t) = pkk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
             end).
Qed.
Lemma pkk_deflate_stored_loop : forall fuel s flush mb, pkk (fst (deflate_stored_loop fuel s flush mb)) = pkk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_stored_loop].
  pose proof (pkk_deflate_stored_body s flush mb) as X. destruct (deflate_stored_body s flush mb) as [[s1 last] broke]. cbn [fst] in X.
  destruct broke; [exact X|]. destruct (last =? 0); [rewrite IH|]; exact X.
Qed.
Lemma pkk_deflate_stored_used : forall s used, pkk (deflate_stored_used s used) = pkk s.
Proof. intros. cbv beta delta [deflate_stored_used]. pkkgoD. Qed.
Lemma pkk_deflate_stored_fin : forall s flush, pkk (fst (deflate_stored_fin s flush)) = pkk s.
Proof. intros. cbv beta delta [deflate_stored_fin]. pkkgoD. Qed.
Lemma pkk_deflate_stored_slide : forall s hv, pkk (fst (deflate_stored_slide s hv)) = pkk s.
Proof. intros. cbv beta delta [deflate_stored_slide]. pkkgoD. Qed.

Ltac pkkgoE1 :=
  lazymatch goal with
  | |- pkk ?x = pkk ?x => reflexivity
  | |- pkk (let x := ?t in @?E x) = pkk ?s0 =>
      first [ is_var t; change (pkk (E t) = pkk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : pkk t = pkk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- pkk (fst (let x := ?t in @?E x)) = pkk ?s0 =>
      first [ is_var t; change (pkk (fst (E t)) = pkk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : pkk t = pkk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- pkk (fst (?a, ?b)) = _ => change (pkk (fst (a, b))) with (pkk a)
  | |- pkk (set_bi_buf ?a ?v) = _ => change (pkk (set_bi_buf a v)) with (pkk a)
  | |- pkk (set_bi_valid ?a ?v) = _ => change (pkk (set_bi_valid a v)) with (pkk a)
  | |- pkk (set_bl_count ?a ?v) = _ => change (pkk (set_bl_count a v)) with (pkk a)
  | |- pkk (set_bl_max_code ?a ?v) = _ => change (pkk (set_bl_max_code a v)) with (pkk a)
  | |- pkk (set_bl_tree_dl ?a ?v) = _ => change (pkk (set_bl_tree_dl a v)) with (pkk a)
  | |- pkk (set_bl_tree_fc ?a ?v) = _ => change (pkk (set_bl_tree_fc a v)) with (pkk a)
  | |- pkk (set_block_start ?a ?v) = _ => change (pkk (set_block_start a v)) with (pkk a)
  | |- pkk (set_d_max_code ?a ?v) = _ => change (pkk (set_d_max_code a v)) with (pkk a)
  | |- pkk (set_depth ?a ?v) = _ => change (pkk (set_depth a v)) with (pkk a)
  | |- pkk (set_dyn_dtree_dl ?a ?v) = _ => change (pkk (set_dyn_dtree_dl a v)) with (pkk a)
  | |- pkk (set_dyn_dtree_fc ?a ?v) = _ => change (pkk (set_dyn_dtree_fc a v)) with (pkk a)
  | |- pkk (set_dyn_ltree_dl ?a ?v) = _ => change (pkk (set_dyn_ltree_dl a v)) with (pkk a)
  | |- pkk (set_dyn_ltree_fc ?a ?v) = _ => change (pkk (set_dyn_ltree_fc a v)) with (pkk a)
  | |- pkk (set_good_match ?a ?v) = _ => change (pkk (set_good_match a v)) with (pkk a)
  | |- pkk (set_gzhead ?a ?v) = _ => change (pkk (set_gzhead a v)) with (pkk a)
  | |- pkk (set_gzindex ?a ?v) = _ => change (pkk (set_gzindex a v)) with (pkk a)
  | |- pkk (set_hash_bits ?a ?v) = _ => change (pkk (set_hash_bits a v)) with (pkk a)
  | |- pkk (set_hash_mask ?a ?v) = _ => change (pkk (set_hash_mask a v)) with (pkk a)
  | |- pkk (set_hash_shift ?a ?v) = _ => change (pkk (set_hash_shift a v)) with (pkk a)
  | |- pkk (set_head ?a ?v) = _ => change (pkk (set_head a v)) with (pkk a)
  | |- pkk (set_heap ?a ?v) = _ => change (pkk (set_heap a v)) with (pkk a)
  | |- pkk (set_heap_len ?a ?v) = _ => change (pkk (set_heap_len a v)) with (pkk a)
  | |- pkk (set_heap_max ?a ?v) = _ => change (pkk (set_heap_max a v)) with (pkk a)
  | |- pkk (set_high_water ?a ?v) = _ => change (pkk (set_high_water a v)) with (pkk a)
  | |- pkk (set_ins_h ?a ?v) = _ => change (pkk (set_ins_h a v)) with (pkk a)
  | |- pkk (set_insert ?a ?v) = _ => change (pkk (set_insert a v)) with (pkk a)
  | |- pkk (set_l_max_code ?a ?v) = _ => change (pkk (set_l_max_code a v)) with (pkk a)
  | |- pkk (set_last_flush ?a ?v) = _ => change (pkk (set_last_flush a v)) with (pkk a)
  | |- pkk (set_level ?a ?v) = _ => change (pkk (set_level a v)) with (pkk a)
  | |- pkk (set_lookahead ?a ?v) = _ => change (pkk (set_lookahead a v)) with (pkk a)
  | |- pkk (set_match_available ?a ?v) = _ => change (pkk (set_match_available a v)) with (pkk a)
  | |- pkk (set_match_length ?a ?v) = _ => change (pkk (set_match_length a v)) with (pkk a)
  | |- pkk (set_match_start ?a ?v) = _ => change (pkk (set_match_start a v)) with (pkk a)
  | |- pkk (set_matches ?a ?v) = _ => change (pkk (set_matches a v)) with (pkk a)
  | |- pkk (set_max_chain_length ?a ?v) = _ => change (pkk (set_max_chain_length a v)) with (pkk a)
  | |- pkk (set_max_lazy_match ?a ?v) = _ => change (pkk (set_max_lazy_match a v)) with (pkk a)
  | |- pkk (set_method ?a ?v) = _ => change (pkk (set_method a v)) with (pkk a)
  | |- pkk (set_nice_match ?a ?v) = _ => change (pkk (set_nice_match a v)) with (pkk a)
  | |- pkk (set_opt_len ?a ?v) = _ => change (pkk (set_opt_len a v)) with (pkk a)
  | |- pkk (set_pending ?a ?v) = _ => change (pkk (set_pending a v)) with (pkk a)
  | |- pkk (set_pending_buf ?a ?v) = _ => change (pkk (set_pending_buf a v)) with (pkk a)
  | |- pkk (set_pending_buf_size ?a ?v) = _ => change (pkk (set_pending_buf_size a v)) with (pkk a)
  | |- pkk (set_pending_out ?a ?v) = _ => change (pkk (set_pending_out a v)) with (pkk a)
  | |- pkk (set_prev ?a ?v) = _ => change (pkk (set_prev a v)) with (pkk a)
  | |- pkk (set_slid ?a ?v) = _ => change (pkk (set_slid a v)) with (pkk a)
  | |- pkk (set_prev_length ?a ?v) = _ => change (pkk (set_prev_length a v)) with (pkk a)
  | |- pkk (set_prev_match ?a ?v) = _ => change (pkk (set_prev_match a v)) with (pkk a)
  | |- pkk (set_static_len ?a ?v) = _ => change (pkk (set_static_len a v)) with (pkk a)
  | |- pkk (set_status ?a ?v) = _ => change (pkk (set_status a v)) with (pkk a)
  | |- pkk (set_strategy ?a ?v) = _ => change (pkk (set_strategy a v)) with (pkk a)
  | |- pkk (set_strm ?a ?v) = _ => change (pkk (set_strm a v)) with (pkk a)
  | |- pkk (set_strstart ?a ?v) = _ => change (pkk (set_strstart a v)) with (pkk a)
  | |- pkk (set_sym_end ?a ?v) = _ => change (pkk (set_sym_end a v)) with (pkk a)
  | |- pkk (set_sym_next ?a ?v) = _ => change (pkk (set_sym_next a v)) with (pkk a)
  | |- pkk (set_w_bits ?a ?v) = _ => change (pkk (set_w_bits a v)) with (pkk a)
  | |- pkk (set_w_mask ?a ?v) = _ => change (pkk (set_w_mask a v)) with (pkk a)
  | |- pkk (set_window ?a ?v) = _ => change (pkk (set_window a v)) with (pkk a)
  | |- pkk (set_window_size ?a ?v) = _ => change (pkk (set_window_size a v)) with (pkk a)
  | |- pkk (set_wrap ?a ?v) = _ => change (pkk (set_wrap a v)) with (pkk a)
  | |- pkk (put_byte ?a ?v) = _ => change (pkk (put_byte a v)) with (pkk a)
  | |- pkk (putShortMSB ?a ?v) = _ => change (pkk (putShortMSB a v)) with (pkk a)
  | |- pkk (set_tree_fc ?a ?v ?w) = _ => change (pkk (set_tree_fc a v w)) with (pkk a)
  | |- pkk (set_tree_dl ?a ?v ?w) = _ => change (pkk (set_tree_dl a v w)) with (pkk a)
  | |- pkk (set_max_code ?a ?v ?w) = _ => change (pkk (set_max_code a v w)) with (pkk a)
  | |- pkk (sym_buf_set ?a ?v ?w) = _ => change (pkk (sym_buf_set a v w)) with (pkk a)
  | |- pkk (set_Freq ?a ?v ?w ?x) = _ => change (pkk (set_Freq a v w x)) with (pkk a)
  | |- pkk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (pkk_tr_flush_block a x0 x1 x2))
  | |- pkk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (pkk_tr_stored_block a x0 x1 x2))
  | |- pkk (tr_align ?a ) = _ => apply (eq_trans (pkk_tr_align a ))
  | |- pkk (flush_pending ?a ) = _ => apply (eq_trans (pkk_flush_pending a ))
  | |- pkk (bi_flush ?a ) = _ => apply (eq_trans (pkk_bi_flush a ))
  | |- pkk (clear_hash ?a ) = _ => apply (eq_trans (pkk_clear_hash a ))
  | |- pkk (slide_hash ?a ) = _ => apply (eq_trans (pkk_slide_hash a ))
  | |- pkk (fill_window ?a ) = _ => apply (eq_trans (pkk_fill_window a ))
  | |- pkk (flush_block_only ?a ?x0) = _ => apply (eq_trans (pkk_flush_block_only a x0))
  | |- pkk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (pkk_tr_tally_lit a x0))
  | |- pkk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (pkk_tr_tally_dist a x0 x1))
  | |- pkk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (pkk_insert_string a x0))
  | |- pkk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (pkk_read_buf a x0 x1))
  | |- pkk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (pkk_longest_match a x0))
  | |- pkk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (pkk_fill_window_insert fu a x0))
  | |- pkk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (pkk_flush_block a x0))
  | |- pkk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (pkk_deflate_tail a x0))
  | |- pkk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (pkk_deflate_stored_used a x0))
  | |- pkk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (pkk_deflate_stored_fin a x0))
  | |- pkk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (pkk_deflate_stored_slide a x0))
  | |- pkk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (pkk_deflate_stored_loop fu a x0 x1))
  | |- pkk (match ?t with pair _ _ => _ end) = pkk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : pkk (fst t) = pkk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- pkk (fst (match ?t with pair _ _ => _ end)) = pkk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : pkk (fst t) = pkk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- pkk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- pkk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- pkk (if ?c then _ else _) = _ => destruct c
  | |- pkk (fst (if ?c then _ else _)) = _ => destruct c
  | |- pkk ?y = pkk _ => is_var y; assumption
  end.
Ltac pkkgoE := repeat pkkgoE1.

Lemma pkk_deflate_stored_mid : forall s flush, pkk (fst (deflate_stored_mid s flush)) = pkk s.
Proof. intros. cbv beta delta [deflate_stored_mid]. pkkgoE. Qed.
Lemma pkk_deflate_stored : forall s flush, pkk (fst (deflate_stored s flush)) = pkk s.
Proof.
  intros. cbv beta delta [deflate_stored]. pkkgoE; apply (eq_trans (pkk_deflate_stored_mid _ _)); pkkgoE.
Qed.
