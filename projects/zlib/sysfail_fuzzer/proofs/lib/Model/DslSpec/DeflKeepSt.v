(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflKeepSt to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/DeflInvTk.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import RefDeflatePost.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition sk (s : deflate_state) : Z := ds_status s.

Lemma sk_kp : forall a b, kproj a = kproj b -> sk a = sk b.
Proof. intros a b K. unfold sk. exact (kp_status _ _ K). Qed.
Lemma sk_ep : forall a b, eproj a = eproj b -> sk a = sk b.
Proof. intros a b E. apply sk_kp. apply ep_kp. exact E. Qed.
Lemma sk_set_strm : forall s st, sk (set_strm s st) = sk s.
Proof. intros s st. destruct s. reflexivity. Qed.

 
Lemma sk_tr_tally_lit : forall s c, sk (fst (tr_tally_lit s c)) = sk s.
Proof. intros s c. rewrite (sk_kp _ _ (kp_tr_tally_lit s c)). reflexivity. Qed.
Lemma sk_tr_tally_dist : forall s d l, sk (fst (tr_tally_dist s d l)) = sk s.
Proof. intros s d l. rewrite (sk_kp _ _ (kp_tr_tally_dist s d l)). reflexivity. Qed.
Lemma sk_tr_flush_block : forall s buf len last, sk (tr_flush_block s buf len last) = sk s.
Proof. intros. rewrite (sk_kp _ _ (kp_tr_flush_block s buf len last)). unfold sk. destruct s; reflexivity. Qed.
Lemma sk_tr_stored_block : forall s buf len last, sk (tr_stored_block s buf len last) = sk s.
Proof. intros. exact (sk_kp _ _ (kp_tr_stored_block s buf len last)). Qed.
Lemma sk_tr_align : forall s, sk (tr_align s) = sk s.
Proof. intros. exact (sk_kp _ _ (kp_tr_align s)). Qed.
Lemma sk_bi_flush : forall s, sk (bi_flush s) = sk s.
Proof. intros. unfold bi_flush, put_short. destruct (_ =? _); [reflexivity|]. destruct (_ <=? _); reflexivity. Qed.
Lemma sk_flush_pending : forall s, sk (flush_pending s) = sk s.
Proof.
  intros. unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (_ =? 0); [apply sk_bi_flush|]. rewrite <- (sk_bi_flush s). destruct (_ =? 0); reflexivity.
Qed.



Ltac skgoA1 :=
  lazymatch goal with
  | |- sk ?x = sk ?x => reflexivity
  | |- sk (let x := ?t in @?E x) = sk ?s0 =>
      first [ is_var t; change (sk (E t) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (E t) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (let x := ?t in @?E x)) = sk ?s0 =>
      first [ is_var t; change (sk (fst (E t)) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (fst (E t)) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (?a, ?b)) = _ => change (sk (fst (a, b))) with (sk a)
  | |- sk (set_bi_buf ?a ?v) = _ => change (sk (set_bi_buf a v)) with (sk a)
  | |- sk (set_bi_valid ?a ?v) = _ => change (sk (set_bi_valid a v)) with (sk a)
  | |- sk (set_bl_count ?a ?v) = _ => change (sk (set_bl_count a v)) with (sk a)
  | |- sk (set_bl_max_code ?a ?v) = _ => change (sk (set_bl_max_code a v)) with (sk a)
  | |- sk (set_bl_tree_dl ?a ?v) = _ => change (sk (set_bl_tree_dl a v)) with (sk a)
  | |- sk (set_bl_tree_fc ?a ?v) = _ => change (sk (set_bl_tree_fc a v)) with (sk a)
  | |- sk (set_block_start ?a ?v) = _ => change (sk (set_block_start a v)) with (sk a)
  | |- sk (set_d_max_code ?a ?v) = _ => change (sk (set_d_max_code a v)) with (sk a)
  | |- sk (set_depth ?a ?v) = _ => change (sk (set_depth a v)) with (sk a)
  | |- sk (set_dyn_dtree_dl ?a ?v) = _ => change (sk (set_dyn_dtree_dl a v)) with (sk a)
  | |- sk (set_dyn_dtree_fc ?a ?v) = _ => change (sk (set_dyn_dtree_fc a v)) with (sk a)
  | |- sk (set_dyn_ltree_dl ?a ?v) = _ => change (sk (set_dyn_ltree_dl a v)) with (sk a)
  | |- sk (set_dyn_ltree_fc ?a ?v) = _ => change (sk (set_dyn_ltree_fc a v)) with (sk a)
  | |- sk (set_good_match ?a ?v) = _ => change (sk (set_good_match a v)) with (sk a)
  | |- sk (set_gzhead ?a ?v) = _ => change (sk (set_gzhead a v)) with (sk a)
  | |- sk (set_gzindex ?a ?v) = _ => change (sk (set_gzindex a v)) with (sk a)
  | |- sk (set_hash_bits ?a ?v) = _ => change (sk (set_hash_bits a v)) with (sk a)
  | |- sk (set_hash_mask ?a ?v) = _ => change (sk (set_hash_mask a v)) with (sk a)
  | |- sk (set_hash_shift ?a ?v) = _ => change (sk (set_hash_shift a v)) with (sk a)
  | |- sk (set_head ?a ?v) = _ => change (sk (set_head a v)) with (sk a)
  | |- sk (set_heap ?a ?v) = _ => change (sk (set_heap a v)) with (sk a)
  | |- sk (set_heap_len ?a ?v) = _ => change (sk (set_heap_len a v)) with (sk a)
  | |- sk (set_heap_max ?a ?v) = _ => change (sk (set_heap_max a v)) with (sk a)
  | |- sk (set_high_water ?a ?v) = _ => change (sk (set_high_water a v)) with (sk a)
  | |- sk (set_ins_h ?a ?v) = _ => change (sk (set_ins_h a v)) with (sk a)
  | |- sk (set_insert ?a ?v) = _ => change (sk (set_insert a v)) with (sk a)
  | |- sk (set_l_max_code ?a ?v) = _ => change (sk (set_l_max_code a v)) with (sk a)
  | |- sk (set_last_flush ?a ?v) = _ => change (sk (set_last_flush a v)) with (sk a)
  | |- sk (set_level ?a ?v) = _ => change (sk (set_level a v)) with (sk a)
  | |- sk (set_lookahead ?a ?v) = _ => change (sk (set_lookahead a v)) with (sk a)
  | |- sk (set_match_available ?a ?v) = _ => change (sk (set_match_available a v)) with (sk a)
  | |- sk (set_match_length ?a ?v) = _ => change (sk (set_match_length a v)) with (sk a)
  | |- sk (set_match_start ?a ?v) = _ => change (sk (set_match_start a v)) with (sk a)
  | |- sk (set_matches ?a ?v) = _ => change (sk (set_matches a v)) with (sk a)
  | |- sk (set_max_chain_length ?a ?v) = _ => change (sk (set_max_chain_length a v)) with (sk a)
  | |- sk (set_max_lazy_match ?a ?v) = _ => change (sk (set_max_lazy_match a v)) with (sk a)
  | |- sk (set_method ?a ?v) = _ => change (sk (set_method a v)) with (sk a)
  | |- sk (set_nice_match ?a ?v) = _ => change (sk (set_nice_match a v)) with (sk a)
  | |- sk (set_opt_len ?a ?v) = _ => change (sk (set_opt_len a v)) with (sk a)
  | |- sk (set_pending ?a ?v) = _ => change (sk (set_pending a v)) with (sk a)
  | |- sk (set_pending_buf ?a ?v) = _ => change (sk (set_pending_buf a v)) with (sk a)
  | |- sk (set_pending_buf_size ?a ?v) = _ => change (sk (set_pending_buf_size a v)) with (sk a)
  | |- sk (set_pending_out ?a ?v) = _ => change (sk (set_pending_out a v)) with (sk a)
  | |- sk (set_prev ?a ?v) = _ => change (sk (set_prev a v)) with (sk a)
  | |- sk (set_slid ?a ?v) = _ => change (sk (set_slid a v)) with (sk a)
  | |- sk (set_prev_length ?a ?v) = _ => change (sk (set_prev_length a v)) with (sk a)
  | |- sk (set_prev_match ?a ?v) = _ => change (sk (set_prev_match a v)) with (sk a)
  | |- sk (set_static_len ?a ?v) = _ => change (sk (set_static_len a v)) with (sk a)
  | |- sk (set_status ?a ?v) = _ => change (sk (set_status a v)) with (sk a)
  | |- sk (set_strategy ?a ?v) = _ => change (sk (set_strategy a v)) with (sk a)
  | |- sk (set_strm ?a ?v) = _ => change (sk (set_strm a v)) with (sk a)
  | |- sk (set_strstart ?a ?v) = _ => change (sk (set_strstart a v)) with (sk a)
  | |- sk (set_sym_end ?a ?v) = _ => change (sk (set_sym_end a v)) with (sk a)
  | |- sk (set_sym_next ?a ?v) = _ => change (sk (set_sym_next a v)) with (sk a)
  | |- sk (set_w_bits ?a ?v) = _ => change (sk (set_w_bits a v)) with (sk a)
  | |- sk (set_w_mask ?a ?v) = _ => change (sk (set_w_mask a v)) with (sk a)
  | |- sk (set_window ?a ?v) = _ => change (sk (set_window a v)) with (sk a)
  | |- sk (set_window_size ?a ?v) = _ => change (sk (set_window_size a v)) with (sk a)
  | |- sk (set_wrap ?a ?v) = _ => change (sk (set_wrap a v)) with (sk a)
  | |- sk (put_byte ?a ?v) = _ => change (sk (put_byte a v)) with (sk a)
  | |- sk (putShortMSB ?a ?v) = _ => change (sk (putShortMSB a v)) with (sk a)
  | |- sk (set_tree_fc ?a ?v ?w) = _ => change (sk (set_tree_fc a v w)) with (sk a)
  | |- sk (set_tree_dl ?a ?v ?w) = _ => change (sk (set_tree_dl a v w)) with (sk a)
  | |- sk (set_max_code ?a ?v ?w) = _ => change (sk (set_max_code a v w)) with (sk a)
  | |- sk (sym_buf_set ?a ?v ?w) = _ => change (sk (sym_buf_set a v w)) with (sk a)
  | |- sk (set_Freq ?a ?v ?w ?x) = _ => change (sk (set_Freq a v w x)) with (sk a)
  | |- sk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_flush_block a x0 x1 x2))
  | |- sk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_stored_block a x0 x1 x2))
  | |- sk (tr_align ?a ) = _ => apply (eq_trans (sk_tr_align a ))
  | |- sk (flush_pending ?a ) = _ => apply (eq_trans (sk_flush_pending a ))
  | |- sk (bi_flush ?a ) = _ => apply (eq_trans (sk_bi_flush a ))
  | |- sk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (sk_tr_tally_lit a x0))
  | |- sk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_tr_tally_dist a x0 x1))
  | |- sk (match ?t with pair _ _ => _ end) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (fst (match ?t with pair _ _ => _ end)) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (if ?c then _ else _) = _ => destruct c
  | |- sk (fst (if ?c then _ else _)) = _ => destruct c
  | |- sk ?y = sk _ => is_var y; assumption
  end.
Ltac skgoA := repeat skgoA1.

 
 
 

Lemma sk_insert_string : forall s str, sk (fst (insert_string s str)) = sk s.
Proof. intros. cbv beta delta [insert_string]. skgoA. Qed.
Lemma sk_clear_hash : forall s, sk (clear_hash s) = sk s.
Proof. intros. cbv beta delta [clear_hash]. skgoA. Qed.
Lemma sk_slide_hash : forall s, sk (slide_hash s) = sk s.
Proof. intros. cbv beta delta [slide_hash]. skgoA. Qed.
Lemma ds_strm_set_strm' : forall s st, ds_strm (set_strm s st) = st.
Proof. intros s st; destruct s; reflexivity. Qed.
Lemma ds_wrap_set_window' : forall s w, ds_wrap (set_window s w) = ds_wrap s.
Proof. intros s w; destruct s; reflexivity. Qed.
Lemma sk_read_buf : forall s dst size, sk (fst (read_buf s dst size)) = sk s.
Proof.
  intros. unfold read_buf. cbv zeta. destruct (_ =? 0); [reflexivity|].
  destruct dst as [off|]; cbv beta iota; cbn [fst]; (destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]); destruct s; reflexivity.
Qed.
Lemma sk_fill_window_insert : forall f s str, sk (fill_window_insert f s str) = sk s.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|]. cbn [fill_window_insert].
  skgoA; apply (eq_trans (IH _ _)); skgoA.
Qed.

Ltac skgoB1 :=
  lazymatch goal with
  | |- sk ?x = sk ?x => reflexivity
  | |- sk (let x := ?t in @?E x) = sk ?s0 =>
      first [ is_var t; change (sk (E t) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (E t) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (let x := ?t in @?E x)) = sk ?s0 =>
      first [ is_var t; change (sk (fst (E t)) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (fst (E t)) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (?a, ?b)) = _ => change (sk (fst (a, b))) with (sk a)
  | |- sk (set_bi_buf ?a ?v) = _ => change (sk (set_bi_buf a v)) with (sk a)
  | |- sk (set_bi_valid ?a ?v) = _ => change (sk (set_bi_valid a v)) with (sk a)
  | |- sk (set_bl_count ?a ?v) = _ => change (sk (set_bl_count a v)) with (sk a)
  | |- sk (set_bl_max_code ?a ?v) = _ => change (sk (set_bl_max_code a v)) with (sk a)
  | |- sk (set_bl_tree_dl ?a ?v) = _ => change (sk (set_bl_tree_dl a v)) with (sk a)
  | |- sk (set_bl_tree_fc ?a ?v) = _ => change (sk (set_bl_tree_fc a v)) with (sk a)
  | |- sk (set_block_start ?a ?v) = _ => change (sk (set_block_start a v)) with (sk a)
  | |- sk (set_d_max_code ?a ?v) = _ => change (sk (set_d_max_code a v)) with (sk a)
  | |- sk (set_depth ?a ?v) = _ => change (sk (set_depth a v)) with (sk a)
  | |- sk (set_dyn_dtree_dl ?a ?v) = _ => change (sk (set_dyn_dtree_dl a v)) with (sk a)
  | |- sk (set_dyn_dtree_fc ?a ?v) = _ => change (sk (set_dyn_dtree_fc a v)) with (sk a)
  | |- sk (set_dyn_ltree_dl ?a ?v) = _ => change (sk (set_dyn_ltree_dl a v)) with (sk a)
  | |- sk (set_dyn_ltree_fc ?a ?v) = _ => change (sk (set_dyn_ltree_fc a v)) with (sk a)
  | |- sk (set_good_match ?a ?v) = _ => change (sk (set_good_match a v)) with (sk a)
  | |- sk (set_gzhead ?a ?v) = _ => change (sk (set_gzhead a v)) with (sk a)
  | |- sk (set_gzindex ?a ?v) = _ => change (sk (set_gzindex a v)) with (sk a)
  | |- sk (set_hash_bits ?a ?v) = _ => change (sk (set_hash_bits a v)) with (sk a)
  | |- sk (set_hash_mask ?a ?v) = _ => change (sk (set_hash_mask a v)) with (sk a)
  | |- sk (set_hash_shift ?a ?v) = _ => change (sk (set_hash_shift a v)) with (sk a)
  | |- sk (set_head ?a ?v) = _ => change (sk (set_head a v)) with (sk a)
  | |- sk (set_heap ?a ?v) = _ => change (sk (set_heap a v)) with (sk a)
  | |- sk (set_heap_len ?a ?v) = _ => change (sk (set_heap_len a v)) with (sk a)
  | |- sk (set_heap_max ?a ?v) = _ => change (sk (set_heap_max a v)) with (sk a)
  | |- sk (set_high_water ?a ?v) = _ => change (sk (set_high_water a v)) with (sk a)
  | |- sk (set_ins_h ?a ?v) = _ => change (sk (set_ins_h a v)) with (sk a)
  | |- sk (set_insert ?a ?v) = _ => change (sk (set_insert a v)) with (sk a)
  | |- sk (set_l_max_code ?a ?v) = _ => change (sk (set_l_max_code a v)) with (sk a)
  | |- sk (set_last_flush ?a ?v) = _ => change (sk (set_last_flush a v)) with (sk a)
  | |- sk (set_level ?a ?v) = _ => change (sk (set_level a v)) with (sk a)
  | |- sk (set_lookahead ?a ?v) = _ => change (sk (set_lookahead a v)) with (sk a)
  | |- sk (set_match_available ?a ?v) = _ => change (sk (set_match_available a v)) with (sk a)
  | |- sk (set_match_length ?a ?v) = _ => change (sk (set_match_length a v)) with (sk a)
  | |- sk (set_match_start ?a ?v) = _ => change (sk (set_match_start a v)) with (sk a)
  | |- sk (set_matches ?a ?v) = _ => change (sk (set_matches a v)) with (sk a)
  | |- sk (set_max_chain_length ?a ?v) = _ => change (sk (set_max_chain_length a v)) with (sk a)
  | |- sk (set_max_lazy_match ?a ?v) = _ => change (sk (set_max_lazy_match a v)) with (sk a)
  | |- sk (set_method ?a ?v) = _ => change (sk (set_method a v)) with (sk a)
  | |- sk (set_nice_match ?a ?v) = _ => change (sk (set_nice_match a v)) with (sk a)
  | |- sk (set_opt_len ?a ?v) = _ => change (sk (set_opt_len a v)) with (sk a)
  | |- sk (set_pending ?a ?v) = _ => change (sk (set_pending a v)) with (sk a)
  | |- sk (set_pending_buf ?a ?v) = _ => change (sk (set_pending_buf a v)) with (sk a)
  | |- sk (set_pending_buf_size ?a ?v) = _ => change (sk (set_pending_buf_size a v)) with (sk a)
  | |- sk (set_pending_out ?a ?v) = _ => change (sk (set_pending_out a v)) with (sk a)
  | |- sk (set_prev ?a ?v) = _ => change (sk (set_prev a v)) with (sk a)
  | |- sk (set_slid ?a ?v) = _ => change (sk (set_slid a v)) with (sk a)
  | |- sk (set_prev_length ?a ?v) = _ => change (sk (set_prev_length a v)) with (sk a)
  | |- sk (set_prev_match ?a ?v) = _ => change (sk (set_prev_match a v)) with (sk a)
  | |- sk (set_static_len ?a ?v) = _ => change (sk (set_static_len a v)) with (sk a)
  | |- sk (set_status ?a ?v) = _ => change (sk (set_status a v)) with (sk a)
  | |- sk (set_strategy ?a ?v) = _ => change (sk (set_strategy a v)) with (sk a)
  | |- sk (set_strm ?a ?v) = _ => change (sk (set_strm a v)) with (sk a)
  | |- sk (set_strstart ?a ?v) = _ => change (sk (set_strstart a v)) with (sk a)
  | |- sk (set_sym_end ?a ?v) = _ => change (sk (set_sym_end a v)) with (sk a)
  | |- sk (set_sym_next ?a ?v) = _ => change (sk (set_sym_next a v)) with (sk a)
  | |- sk (set_w_bits ?a ?v) = _ => change (sk (set_w_bits a v)) with (sk a)
  | |- sk (set_w_mask ?a ?v) = _ => change (sk (set_w_mask a v)) with (sk a)
  | |- sk (set_window ?a ?v) = _ => change (sk (set_window a v)) with (sk a)
  | |- sk (set_window_size ?a ?v) = _ => change (sk (set_window_size a v)) with (sk a)
  | |- sk (set_wrap ?a ?v) = _ => change (sk (set_wrap a v)) with (sk a)
  | |- sk (put_byte ?a ?v) = _ => change (sk (put_byte a v)) with (sk a)
  | |- sk (putShortMSB ?a ?v) = _ => change (sk (putShortMSB a v)) with (sk a)
  | |- sk (set_tree_fc ?a ?v ?w) = _ => change (sk (set_tree_fc a v w)) with (sk a)
  | |- sk (set_tree_dl ?a ?v ?w) = _ => change (sk (set_tree_dl a v w)) with (sk a)
  | |- sk (set_max_code ?a ?v ?w) = _ => change (sk (set_max_code a v w)) with (sk a)
  | |- sk (sym_buf_set ?a ?v ?w) = _ => change (sk (sym_buf_set a v w)) with (sk a)
  | |- sk (set_Freq ?a ?v ?w ?x) = _ => change (sk (set_Freq a v w x)) with (sk a)
  | |- sk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_flush_block a x0 x1 x2))
  | |- sk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_stored_block a x0 x1 x2))
  | |- sk (tr_align ?a ) = _ => apply (eq_trans (sk_tr_align a ))
  | |- sk (flush_pending ?a ) = _ => apply (eq_trans (sk_flush_pending a ))
  | |- sk (bi_flush ?a ) = _ => apply (eq_trans (sk_bi_flush a ))
  | |- sk (clear_hash ?a ) = _ => apply (eq_trans (sk_clear_hash a ))
  | |- sk (slide_hash ?a ) = _ => apply (eq_trans (sk_slide_hash a ))
  | |- sk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (sk_tr_tally_lit a x0))
  | |- sk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_tr_tally_dist a x0 x1))
  | |- sk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (sk_insert_string a x0))
  | |- sk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_read_buf a x0 x1))
  | |- sk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (sk_fill_window_insert fu a x0))
  | |- sk (match ?t with pair _ _ => _ end) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (fst (match ?t with pair _ _ => _ end)) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (if ?c then _ else _) = _ => destruct c
  | |- sk (fst (if ?c then _ else _)) = _ => destruct c
  | |- sk ?y = sk _ => is_var y; assumption
  end.
Ltac skgoB := repeat skgoB1.

Lemma sk_fill_window_body : forall s wsize, sk (fst (fill_window_body s wsize)) = sk s.
Proof. intros. cbv beta delta [fill_window_body]. skgoB. Qed.
Lemma sk_fill_window_loop : forall f s wsize, sk (fill_window_loop f s wsize) = sk s.
Proof.
  induction f as [|f IH]; intros s wsize; [reflexivity|]. cbn [fill_window_loop].
  pose proof (sk_fill_window_body s wsize) as X. destruct (fill_window_body s wsize) as [s1 b]. cbn [fst] in X.
  destruct b; [exact X|]. destruct (_ && _); [rewrite IH|]; exact X.
Qed.
Lemma sk_fill_window_high : forall s, sk (fill_window_high s) = sk s.
Proof. intros. cbv beta delta [fill_window_high]. skgoB. Qed.
Lemma sk_fill_window : forall s, sk (fill_window s) = sk s.
Proof. intros. cbv beta delta [fill_window]. cbv zeta. rewrite sk_fill_window_high. apply sk_fill_window_loop. Qed.
Lemma sk_longest_match_body : forall s a b c d e f g,
  sk (fst (fst (fst (fst (fst (fst (longest_match_body s a b c d e f g))))))) = sk s.
Proof.
  intros. cbv beta delta [longest_match_body]. cbv zeta.
  repeat (first [ reflexivity | match goal with |- context [if ?c then _ else _] => destruct c end ]; cbn [fst snd]).
Qed.
Lemma sk_longest_match_loop : forall fuel s a b c d e f g, sk (fst (longest_match_loop fuel s a b c d e f g)) = sk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [longest_match_loop].
  pose proof (sk_longest_match_body s a b c d e f g) as X.
  destruct (longest_match_body s a b c d e f g) as [[[[[[s1 x1] x2] x3] x4] x5] cont]. cbn [fst] in X.
  destruct cont; [rewrite IH|]; exact X.
Qed.
Lemma sk_longest_match : forall s cur, sk (fst (longest_match s cur)) = sk s.
Proof.
  intros. cbv beta delta [longest_match]. cbv zeta.
  match goal with |- context [lm_trips ?m s cur ?a ?b ?c ?d ?e ?f] => destruct (lm_trips_loop m s cur a b c d e f) as [?fuel ->] end.
  match goal with |- context [longest_match_loop ?n s cur ?a ?b ?c ?d ?e ?f] =>
    pose proof (sk_longest_match_loop n s cur a b c d e f) as X; destruct (longest_match_loop n s cur a b c d e f) as [s1 bl] end.
  cbn [fst] in X. destruct (_ <=? _); exact X.
Qed.
Lemma sk_flush_block_only : forall s last, sk (flush_block_only s last) = sk s.
Proof. intros. cbv beta delta [flush_block_only]. skgoB. Qed.

Ltac skgoC1 :=
  lazymatch goal with
  | |- sk ?x = sk ?x => reflexivity
  | |- sk (let x := ?t in @?E x) = sk ?s0 =>
      first [ is_var t; change (sk (E t) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (E t) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (let x := ?t in @?E x)) = sk ?s0 =>
      first [ is_var t; change (sk (fst (E t)) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (fst (E t)) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (?a, ?b)) = _ => change (sk (fst (a, b))) with (sk a)
  | |- sk (set_bi_buf ?a ?v) = _ => change (sk (set_bi_buf a v)) with (sk a)
  | |- sk (set_bi_valid ?a ?v) = _ => change (sk (set_bi_valid a v)) with (sk a)
  | |- sk (set_bl_count ?a ?v) = _ => change (sk (set_bl_count a v)) with (sk a)
  | |- sk (set_bl_max_code ?a ?v) = _ => change (sk (set_bl_max_code a v)) with (sk a)
  | |- sk (set_bl_tree_dl ?a ?v) = _ => change (sk (set_bl_tree_dl a v)) with (sk a)
  | |- sk (set_bl_tree_fc ?a ?v) = _ => change (sk (set_bl_tree_fc a v)) with (sk a)
  | |- sk (set_block_start ?a ?v) = _ => change (sk (set_block_start a v)) with (sk a)
  | |- sk (set_d_max_code ?a ?v) = _ => change (sk (set_d_max_code a v)) with (sk a)
  | |- sk (set_depth ?a ?v) = _ => change (sk (set_depth a v)) with (sk a)
  | |- sk (set_dyn_dtree_dl ?a ?v) = _ => change (sk (set_dyn_dtree_dl a v)) with (sk a)
  | |- sk (set_dyn_dtree_fc ?a ?v) = _ => change (sk (set_dyn_dtree_fc a v)) with (sk a)
  | |- sk (set_dyn_ltree_dl ?a ?v) = _ => change (sk (set_dyn_ltree_dl a v)) with (sk a)
  | |- sk (set_dyn_ltree_fc ?a ?v) = _ => change (sk (set_dyn_ltree_fc a v)) with (sk a)
  | |- sk (set_good_match ?a ?v) = _ => change (sk (set_good_match a v)) with (sk a)
  | |- sk (set_gzhead ?a ?v) = _ => change (sk (set_gzhead a v)) with (sk a)
  | |- sk (set_gzindex ?a ?v) = _ => change (sk (set_gzindex a v)) with (sk a)
  | |- sk (set_hash_bits ?a ?v) = _ => change (sk (set_hash_bits a v)) with (sk a)
  | |- sk (set_hash_mask ?a ?v) = _ => change (sk (set_hash_mask a v)) with (sk a)
  | |- sk (set_hash_shift ?a ?v) = _ => change (sk (set_hash_shift a v)) with (sk a)
  | |- sk (set_head ?a ?v) = _ => change (sk (set_head a v)) with (sk a)
  | |- sk (set_heap ?a ?v) = _ => change (sk (set_heap a v)) with (sk a)
  | |- sk (set_heap_len ?a ?v) = _ => change (sk (set_heap_len a v)) with (sk a)
  | |- sk (set_heap_max ?a ?v) = _ => change (sk (set_heap_max a v)) with (sk a)
  | |- sk (set_high_water ?a ?v) = _ => change (sk (set_high_water a v)) with (sk a)
  | |- sk (set_ins_h ?a ?v) = _ => change (sk (set_ins_h a v)) with (sk a)
  | |- sk (set_insert ?a ?v) = _ => change (sk (set_insert a v)) with (sk a)
  | |- sk (set_l_max_code ?a ?v) = _ => change (sk (set_l_max_code a v)) with (sk a)
  | |- sk (set_last_flush ?a ?v) = _ => change (sk (set_last_flush a v)) with (sk a)
  | |- sk (set_level ?a ?v) = _ => change (sk (set_level a v)) with (sk a)
  | |- sk (set_lookahead ?a ?v) = _ => change (sk (set_lookahead a v)) with (sk a)
  | |- sk (set_match_available ?a ?v) = _ => change (sk (set_match_available a v)) with (sk a)
  | |- sk (set_match_length ?a ?v) = _ => change (sk (set_match_length a v)) with (sk a)
  | |- sk (set_match_start ?a ?v) = _ => change (sk (set_match_start a v)) with (sk a)
  | |- sk (set_matches ?a ?v) = _ => change (sk (set_matches a v)) with (sk a)
  | |- sk (set_max_chain_length ?a ?v) = _ => change (sk (set_max_chain_length a v)) with (sk a)
  | |- sk (set_max_lazy_match ?a ?v) = _ => change (sk (set_max_lazy_match a v)) with (sk a)
  | |- sk (set_method ?a ?v) = _ => change (sk (set_method a v)) with (sk a)
  | |- sk (set_nice_match ?a ?v) = _ => change (sk (set_nice_match a v)) with (sk a)
  | |- sk (set_opt_len ?a ?v) = _ => change (sk (set_opt_len a v)) with (sk a)
  | |- sk (set_pending ?a ?v) = _ => change (sk (set_pending a v)) with (sk a)
  | |- sk (set_pending_buf ?a ?v) = _ => change (sk (set_pending_buf a v)) with (sk a)
  | |- sk (set_pending_buf_size ?a ?v) = _ => change (sk (set_pending_buf_size a v)) with (sk a)
  | |- sk (set_pending_out ?a ?v) = _ => change (sk (set_pending_out a v)) with (sk a)
  | |- sk (set_prev ?a ?v) = _ => change (sk (set_prev a v)) with (sk a)
  | |- sk (set_slid ?a ?v) = _ => change (sk (set_slid a v)) with (sk a)
  | |- sk (set_prev_length ?a ?v) = _ => change (sk (set_prev_length a v)) with (sk a)
  | |- sk (set_prev_match ?a ?v) = _ => change (sk (set_prev_match a v)) with (sk a)
  | |- sk (set_static_len ?a ?v) = _ => change (sk (set_static_len a v)) with (sk a)
  | |- sk (set_status ?a ?v) = _ => change (sk (set_status a v)) with (sk a)
  | |- sk (set_strategy ?a ?v) = _ => change (sk (set_strategy a v)) with (sk a)
  | |- sk (set_strm ?a ?v) = _ => change (sk (set_strm a v)) with (sk a)
  | |- sk (set_strstart ?a ?v) = _ => change (sk (set_strstart a v)) with (sk a)
  | |- sk (set_sym_end ?a ?v) = _ => change (sk (set_sym_end a v)) with (sk a)
  | |- sk (set_sym_next ?a ?v) = _ => change (sk (set_sym_next a v)) with (sk a)
  | |- sk (set_w_bits ?a ?v) = _ => change (sk (set_w_bits a v)) with (sk a)
  | |- sk (set_w_mask ?a ?v) = _ => change (sk (set_w_mask a v)) with (sk a)
  | |- sk (set_window ?a ?v) = _ => change (sk (set_window a v)) with (sk a)
  | |- sk (set_window_size ?a ?v) = _ => change (sk (set_window_size a v)) with (sk a)
  | |- sk (set_wrap ?a ?v) = _ => change (sk (set_wrap a v)) with (sk a)
  | |- sk (put_byte ?a ?v) = _ => change (sk (put_byte a v)) with (sk a)
  | |- sk (putShortMSB ?a ?v) = _ => change (sk (putShortMSB a v)) with (sk a)
  | |- sk (set_tree_fc ?a ?v ?w) = _ => change (sk (set_tree_fc a v w)) with (sk a)
  | |- sk (set_tree_dl ?a ?v ?w) = _ => change (sk (set_tree_dl a v w)) with (sk a)
  | |- sk (set_max_code ?a ?v ?w) = _ => change (sk (set_max_code a v w)) with (sk a)
  | |- sk (sym_buf_set ?a ?v ?w) = _ => change (sk (sym_buf_set a v w)) with (sk a)
  | |- sk (set_Freq ?a ?v ?w ?x) = _ => change (sk (set_Freq a v w x)) with (sk a)
  | |- sk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_flush_block a x0 x1 x2))
  | |- sk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_stored_block a x0 x1 x2))
  | |- sk (tr_align ?a ) = _ => apply (eq_trans (sk_tr_align a ))
  | |- sk (flush_pending ?a ) = _ => apply (eq_trans (sk_flush_pending a ))
  | |- sk (bi_flush ?a ) = _ => apply (eq_trans (sk_bi_flush a ))
  | |- sk (clear_hash ?a ) = _ => apply (eq_trans (sk_clear_hash a ))
  | |- sk (slide_hash ?a ) = _ => apply (eq_trans (sk_slide_hash a ))
  | |- sk (fill_window ?a ) = _ => apply (eq_trans (sk_fill_window a ))
  | |- sk (flush_block_only ?a ?x0) = _ => apply (eq_trans (sk_flush_block_only a x0))
  | |- sk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (sk_tr_tally_lit a x0))
  | |- sk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_tr_tally_dist a x0 x1))
  | |- sk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (sk_insert_string a x0))
  | |- sk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_read_buf a x0 x1))
  | |- sk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (sk_longest_match a x0))
  | |- sk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (sk_fill_window_insert fu a x0))
  | |- sk (match ?t with pair _ _ => _ end) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (fst (match ?t with pair _ _ => _ end)) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (if ?c then _ else _) = _ => destruct c
  | |- sk (fst (if ?c then _ else _)) = _ => destruct c
  | |- sk ?y = sk _ => is_var y; assumption
  end.
Ltac skgoC := repeat skgoC1.

Lemma sk_flush_block : forall s last, sk (fst (flush_block s last)) = sk s.
Proof. intros. cbv beta delta [flush_block]. skgoC. Qed.
Lemma sk_deflate_tail : forall s flush, sk (fst (deflate_tail s flush)) = sk s.
Proof. intros. cbv beta delta [deflate_tail]. skgoC; apply (eq_trans (sk_flush_block _ _)); skgoC. Qed.

Ltac skgoD1 :=
  lazymatch goal with
  | |- sk ?x = sk ?x => reflexivity
  | |- sk (let x := ?t in @?E x) = sk ?s0 =>
      first [ is_var t; change (sk (E t) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (E t) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (let x := ?t in @?E x)) = sk ?s0 =>
      first [ is_var t; change (sk (fst (E t)) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (fst (E t)) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (?a, ?b)) = _ => change (sk (fst (a, b))) with (sk a)
  | |- sk (set_bi_buf ?a ?v) = _ => change (sk (set_bi_buf a v)) with (sk a)
  | |- sk (set_bi_valid ?a ?v) = _ => change (sk (set_bi_valid a v)) with (sk a)
  | |- sk (set_bl_count ?a ?v) = _ => change (sk (set_bl_count a v)) with (sk a)
  | |- sk (set_bl_max_code ?a ?v) = _ => change (sk (set_bl_max_code a v)) with (sk a)
  | |- sk (set_bl_tree_dl ?a ?v) = _ => change (sk (set_bl_tree_dl a v)) with (sk a)
  | |- sk (set_bl_tree_fc ?a ?v) = _ => change (sk (set_bl_tree_fc a v)) with (sk a)
  | |- sk (set_block_start ?a ?v) = _ => change (sk (set_block_start a v)) with (sk a)
  | |- sk (set_d_max_code ?a ?v) = _ => change (sk (set_d_max_code a v)) with (sk a)
  | |- sk (set_depth ?a ?v) = _ => change (sk (set_depth a v)) with (sk a)
  | |- sk (set_dyn_dtree_dl ?a ?v) = _ => change (sk (set_dyn_dtree_dl a v)) with (sk a)
  | |- sk (set_dyn_dtree_fc ?a ?v) = _ => change (sk (set_dyn_dtree_fc a v)) with (sk a)
  | |- sk (set_dyn_ltree_dl ?a ?v) = _ => change (sk (set_dyn_ltree_dl a v)) with (sk a)
  | |- sk (set_dyn_ltree_fc ?a ?v) = _ => change (sk (set_dyn_ltree_fc a v)) with (sk a)
  | |- sk (set_good_match ?a ?v) = _ => change (sk (set_good_match a v)) with (sk a)
  | |- sk (set_gzhead ?a ?v) = _ => change (sk (set_gzhead a v)) with (sk a)
  | |- sk (set_gzindex ?a ?v) = _ => change (sk (set_gzindex a v)) with (sk a)
  | |- sk (set_hash_bits ?a ?v) = _ => change (sk (set_hash_bits a v)) with (sk a)
  | |- sk (set_hash_mask ?a ?v) = _ => change (sk (set_hash_mask a v)) with (sk a)
  | |- sk (set_hash_shift ?a ?v) = _ => change (sk (set_hash_shift a v)) with (sk a)
  | |- sk (set_head ?a ?v) = _ => change (sk (set_head a v)) with (sk a)
  | |- sk (set_heap ?a ?v) = _ => change (sk (set_heap a v)) with (sk a)
  | |- sk (set_heap_len ?a ?v) = _ => change (sk (set_heap_len a v)) with (sk a)
  | |- sk (set_heap_max ?a ?v) = _ => change (sk (set_heap_max a v)) with (sk a)
  | |- sk (set_high_water ?a ?v) = _ => change (sk (set_high_water a v)) with (sk a)
  | |- sk (set_ins_h ?a ?v) = _ => change (sk (set_ins_h a v)) with (sk a)
  | |- sk (set_insert ?a ?v) = _ => change (sk (set_insert a v)) with (sk a)
  | |- sk (set_l_max_code ?a ?v) = _ => change (sk (set_l_max_code a v)) with (sk a)
  | |- sk (set_last_flush ?a ?v) = _ => change (sk (set_last_flush a v)) with (sk a)
  | |- sk (set_level ?a ?v) = _ => change (sk (set_level a v)) with (sk a)
  | |- sk (set_lookahead ?a ?v) = _ => change (sk (set_lookahead a v)) with (sk a)
  | |- sk (set_match_available ?a ?v) = _ => change (sk (set_match_available a v)) with (sk a)
  | |- sk (set_match_length ?a ?v) = _ => change (sk (set_match_length a v)) with (sk a)
  | |- sk (set_match_start ?a ?v) = _ => change (sk (set_match_start a v)) with (sk a)
  | |- sk (set_matches ?a ?v) = _ => change (sk (set_matches a v)) with (sk a)
  | |- sk (set_max_chain_length ?a ?v) = _ => change (sk (set_max_chain_length a v)) with (sk a)
  | |- sk (set_max_lazy_match ?a ?v) = _ => change (sk (set_max_lazy_match a v)) with (sk a)
  | |- sk (set_method ?a ?v) = _ => change (sk (set_method a v)) with (sk a)
  | |- sk (set_nice_match ?a ?v) = _ => change (sk (set_nice_match a v)) with (sk a)
  | |- sk (set_opt_len ?a ?v) = _ => change (sk (set_opt_len a v)) with (sk a)
  | |- sk (set_pending ?a ?v) = _ => change (sk (set_pending a v)) with (sk a)
  | |- sk (set_pending_buf ?a ?v) = _ => change (sk (set_pending_buf a v)) with (sk a)
  | |- sk (set_pending_buf_size ?a ?v) = _ => change (sk (set_pending_buf_size a v)) with (sk a)
  | |- sk (set_pending_out ?a ?v) = _ => change (sk (set_pending_out a v)) with (sk a)
  | |- sk (set_prev ?a ?v) = _ => change (sk (set_prev a v)) with (sk a)
  | |- sk (set_slid ?a ?v) = _ => change (sk (set_slid a v)) with (sk a)
  | |- sk (set_prev_length ?a ?v) = _ => change (sk (set_prev_length a v)) with (sk a)
  | |- sk (set_prev_match ?a ?v) = _ => change (sk (set_prev_match a v)) with (sk a)
  | |- sk (set_static_len ?a ?v) = _ => change (sk (set_static_len a v)) with (sk a)
  | |- sk (set_status ?a ?v) = _ => change (sk (set_status a v)) with (sk a)
  | |- sk (set_strategy ?a ?v) = _ => change (sk (set_strategy a v)) with (sk a)
  | |- sk (set_strm ?a ?v) = _ => change (sk (set_strm a v)) with (sk a)
  | |- sk (set_strstart ?a ?v) = _ => change (sk (set_strstart a v)) with (sk a)
  | |- sk (set_sym_end ?a ?v) = _ => change (sk (set_sym_end a v)) with (sk a)
  | |- sk (set_sym_next ?a ?v) = _ => change (sk (set_sym_next a v)) with (sk a)
  | |- sk (set_w_bits ?a ?v) = _ => change (sk (set_w_bits a v)) with (sk a)
  | |- sk (set_w_mask ?a ?v) = _ => change (sk (set_w_mask a v)) with (sk a)
  | |- sk (set_window ?a ?v) = _ => change (sk (set_window a v)) with (sk a)
  | |- sk (set_window_size ?a ?v) = _ => change (sk (set_window_size a v)) with (sk a)
  | |- sk (set_wrap ?a ?v) = _ => change (sk (set_wrap a v)) with (sk a)
  | |- sk (put_byte ?a ?v) = _ => change (sk (put_byte a v)) with (sk a)
  | |- sk (putShortMSB ?a ?v) = _ => change (sk (putShortMSB a v)) with (sk a)
  | |- sk (set_tree_fc ?a ?v ?w) = _ => change (sk (set_tree_fc a v w)) with (sk a)
  | |- sk (set_tree_dl ?a ?v ?w) = _ => change (sk (set_tree_dl a v w)) with (sk a)
  | |- sk (set_max_code ?a ?v ?w) = _ => change (sk (set_max_code a v w)) with (sk a)
  | |- sk (sym_buf_set ?a ?v ?w) = _ => change (sk (sym_buf_set a v w)) with (sk a)
  | |- sk (set_Freq ?a ?v ?w ?x) = _ => change (sk (set_Freq a v w x)) with (sk a)
  | |- sk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_flush_block a x0 x1 x2))
  | |- sk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_stored_block a x0 x1 x2))
  | |- sk (tr_align ?a ) = _ => apply (eq_trans (sk_tr_align a ))
  | |- sk (flush_pending ?a ) = _ => apply (eq_trans (sk_flush_pending a ))
  | |- sk (bi_flush ?a ) = _ => apply (eq_trans (sk_bi_flush a ))
  | |- sk (clear_hash ?a ) = _ => apply (eq_trans (sk_clear_hash a ))
  | |- sk (slide_hash ?a ) = _ => apply (eq_trans (sk_slide_hash a ))
  | |- sk (fill_window ?a ) = _ => apply (eq_trans (sk_fill_window a ))
  | |- sk (flush_block_only ?a ?x0) = _ => apply (eq_trans (sk_flush_block_only a x0))
  | |- sk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (sk_tr_tally_lit a x0))
  | |- sk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_tr_tally_dist a x0 x1))
  | |- sk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (sk_insert_string a x0))
  | |- sk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_read_buf a x0 x1))
  | |- sk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (sk_longest_match a x0))
  | |- sk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (sk_fill_window_insert fu a x0))
  | |- sk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (sk_flush_block a x0))
  | |- sk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (sk_deflate_tail a x0))
  | |- sk (match ?t with pair _ _ => _ end) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (fst (match ?t with pair _ _ => _ end)) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (if ?c then _ else _) = _ => destruct c
  | |- sk (fst (if ?c then _ else _)) = _ => destruct c
  | |- sk ?y = sk _ => is_var y; assumption
  end.
Ltac skgoD := repeat skgoD1.

 
 
 

Lemma sk_deflate_stored_body : forall s flush mb, sk (fst (fst (deflate_stored_body s flush mb))) = sk s.
Proof.
  intros. cbv beta delta [deflate_stored_body].
   
  repeat (skgoD1
          || lazymatch goal with
             | |- sk (fst (fst (?a, ?b, ?c))) = _ => change (sk (fst (fst (a, b, c)))) with (sk a)
             | |- sk (fst (fst (if ?c then _ else _))) = _ => destruct c
             | |- sk (fst (fst (let x := ?t in @?E x))) = sk ?s0 =>
                 first [ is_var t; change (sk (fst (fst (E t))) = sk s0); cbv beta
                       | lazymatch type of t with
                         | cstrm => change (sk (fst (fst (E t))) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
                         | _ => generalize t; let y := fresh "v" in intros y
                         end ]
             | |- sk (fst (fst (match ?t with pair _ _ => _ end))) = sk ?s0 =>
                 let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
             end).
Qed.
Lemma sk_deflate_stored_loop : forall fuel s flush mb, sk (fst (deflate_stored_loop fuel s flush mb)) = sk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_stored_loop].
  pose proof (sk_deflate_stored_body s flush mb) as X. destruct (deflate_stored_body s flush mb) as [[s1 last] broke]. cbn [fst] in X.
  destruct broke; [exact X|]. destruct (last =? 0); [rewrite IH|]; exact X.
Qed.
Lemma sk_deflate_stored_used : forall s used, sk (deflate_stored_used s used) = sk s.
Proof. intros. cbv beta delta [deflate_stored_used]. skgoD. Qed.
Lemma sk_deflate_stored_fin : forall s flush, sk (fst (deflate_stored_fin s flush)) = sk s.
Proof. intros. cbv beta delta [deflate_stored_fin]. skgoD. Qed.
Lemma sk_deflate_stored_slide : forall s hv, sk (fst (deflate_stored_slide s hv)) = sk s.
Proof. intros. cbv beta delta [deflate_stored_slide]. skgoD. Qed.

Ltac skgoE1 :=
  lazymatch goal with
  | |- sk ?x = sk ?x => reflexivity
  | |- sk (let x := ?t in @?E x) = sk ?s0 =>
      first [ is_var t; change (sk (E t) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (E t) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (let x := ?t in @?E x)) = sk ?s0 =>
      first [ is_var t; change (sk (fst (E t)) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (fst (E t)) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (?a, ?b)) = _ => change (sk (fst (a, b))) with (sk a)
  | |- sk (set_bi_buf ?a ?v) = _ => change (sk (set_bi_buf a v)) with (sk a)
  | |- sk (set_bi_valid ?a ?v) = _ => change (sk (set_bi_valid a v)) with (sk a)
  | |- sk (set_bl_count ?a ?v) = _ => change (sk (set_bl_count a v)) with (sk a)
  | |- sk (set_bl_max_code ?a ?v) = _ => change (sk (set_bl_max_code a v)) with (sk a)
  | |- sk (set_bl_tree_dl ?a ?v) = _ => change (sk (set_bl_tree_dl a v)) with (sk a)
  | |- sk (set_bl_tree_fc ?a ?v) = _ => change (sk (set_bl_tree_fc a v)) with (sk a)
  | |- sk (set_block_start ?a ?v) = _ => change (sk (set_block_start a v)) with (sk a)
  | |- sk (set_d_max_code ?a ?v) = _ => change (sk (set_d_max_code a v)) with (sk a)
  | |- sk (set_depth ?a ?v) = _ => change (sk (set_depth a v)) with (sk a)
  | |- sk (set_dyn_dtree_dl ?a ?v) = _ => change (sk (set_dyn_dtree_dl a v)) with (sk a)
  | |- sk (set_dyn_dtree_fc ?a ?v) = _ => change (sk (set_dyn_dtree_fc a v)) with (sk a)
  | |- sk (set_dyn_ltree_dl ?a ?v) = _ => change (sk (set_dyn_ltree_dl a v)) with (sk a)
  | |- sk (set_dyn_ltree_fc ?a ?v) = _ => change (sk (set_dyn_ltree_fc a v)) with (sk a)
  | |- sk (set_good_match ?a ?v) = _ => change (sk (set_good_match a v)) with (sk a)
  | |- sk (set_gzhead ?a ?v) = _ => change (sk (set_gzhead a v)) with (sk a)
  | |- sk (set_gzindex ?a ?v) = _ => change (sk (set_gzindex a v)) with (sk a)
  | |- sk (set_hash_bits ?a ?v) = _ => change (sk (set_hash_bits a v)) with (sk a)
  | |- sk (set_hash_mask ?a ?v) = _ => change (sk (set_hash_mask a v)) with (sk a)
  | |- sk (set_hash_shift ?a ?v) = _ => change (sk (set_hash_shift a v)) with (sk a)
  | |- sk (set_head ?a ?v) = _ => change (sk (set_head a v)) with (sk a)
  | |- sk (set_heap ?a ?v) = _ => change (sk (set_heap a v)) with (sk a)
  | |- sk (set_heap_len ?a ?v) = _ => change (sk (set_heap_len a v)) with (sk a)
  | |- sk (set_heap_max ?a ?v) = _ => change (sk (set_heap_max a v)) with (sk a)
  | |- sk (set_high_water ?a ?v) = _ => change (sk (set_high_water a v)) with (sk a)
  | |- sk (set_ins_h ?a ?v) = _ => change (sk (set_ins_h a v)) with (sk a)
  | |- sk (set_insert ?a ?v) = _ => change (sk (set_insert a v)) with (sk a)
  | |- sk (set_l_max_code ?a ?v) = _ => change (sk (set_l_max_code a v)) with (sk a)
  | |- sk (set_last_flush ?a ?v) = _ => change (sk (set_last_flush a v)) with (sk a)
  | |- sk (set_level ?a ?v) = _ => change (sk (set_level a v)) with (sk a)
  | |- sk (set_lookahead ?a ?v) = _ => change (sk (set_lookahead a v)) with (sk a)
  | |- sk (set_match_available ?a ?v) = _ => change (sk (set_match_available a v)) with (sk a)
  | |- sk (set_match_length ?a ?v) = _ => change (sk (set_match_length a v)) with (sk a)
  | |- sk (set_match_start ?a ?v) = _ => change (sk (set_match_start a v)) with (sk a)
  | |- sk (set_matches ?a ?v) = _ => change (sk (set_matches a v)) with (sk a)
  | |- sk (set_max_chain_length ?a ?v) = _ => change (sk (set_max_chain_length a v)) with (sk a)
  | |- sk (set_max_lazy_match ?a ?v) = _ => change (sk (set_max_lazy_match a v)) with (sk a)
  | |- sk (set_method ?a ?v) = _ => change (sk (set_method a v)) with (sk a)
  | |- sk (set_nice_match ?a ?v) = _ => change (sk (set_nice_match a v)) with (sk a)
  | |- sk (set_opt_len ?a ?v) = _ => change (sk (set_opt_len a v)) with (sk a)
  | |- sk (set_pending ?a ?v) = _ => change (sk (set_pending a v)) with (sk a)
  | |- sk (set_pending_buf ?a ?v) = _ => change (sk (set_pending_buf a v)) with (sk a)
  | |- sk (set_pending_buf_size ?a ?v) = _ => change (sk (set_pending_buf_size a v)) with (sk a)
  | |- sk (set_pending_out ?a ?v) = _ => change (sk (set_pending_out a v)) with (sk a)
  | |- sk (set_prev ?a ?v) = _ => change (sk (set_prev a v)) with (sk a)
  | |- sk (set_slid ?a ?v) = _ => change (sk (set_slid a v)) with (sk a)
  | |- sk (set_prev_length ?a ?v) = _ => change (sk (set_prev_length a v)) with (sk a)
  | |- sk (set_prev_match ?a ?v) = _ => change (sk (set_prev_match a v)) with (sk a)
  | |- sk (set_static_len ?a ?v) = _ => change (sk (set_static_len a v)) with (sk a)
  | |- sk (set_status ?a ?v) = _ => change (sk (set_status a v)) with (sk a)
  | |- sk (set_strategy ?a ?v) = _ => change (sk (set_strategy a v)) with (sk a)
  | |- sk (set_strm ?a ?v) = _ => change (sk (set_strm a v)) with (sk a)
  | |- sk (set_strstart ?a ?v) = _ => change (sk (set_strstart a v)) with (sk a)
  | |- sk (set_sym_end ?a ?v) = _ => change (sk (set_sym_end a v)) with (sk a)
  | |- sk (set_sym_next ?a ?v) = _ => change (sk (set_sym_next a v)) with (sk a)
  | |- sk (set_w_bits ?a ?v) = _ => change (sk (set_w_bits a v)) with (sk a)
  | |- sk (set_w_mask ?a ?v) = _ => change (sk (set_w_mask a v)) with (sk a)
  | |- sk (set_window ?a ?v) = _ => change (sk (set_window a v)) with (sk a)
  | |- sk (set_window_size ?a ?v) = _ => change (sk (set_window_size a v)) with (sk a)
  | |- sk (set_wrap ?a ?v) = _ => change (sk (set_wrap a v)) with (sk a)
  | |- sk (put_byte ?a ?v) = _ => change (sk (put_byte a v)) with (sk a)
  | |- sk (putShortMSB ?a ?v) = _ => change (sk (putShortMSB a v)) with (sk a)
  | |- sk (set_tree_fc ?a ?v ?w) = _ => change (sk (set_tree_fc a v w)) with (sk a)
  | |- sk (set_tree_dl ?a ?v ?w) = _ => change (sk (set_tree_dl a v w)) with (sk a)
  | |- sk (set_max_code ?a ?v ?w) = _ => change (sk (set_max_code a v w)) with (sk a)
  | |- sk (sym_buf_set ?a ?v ?w) = _ => change (sk (sym_buf_set a v w)) with (sk a)
  | |- sk (set_Freq ?a ?v ?w ?x) = _ => change (sk (set_Freq a v w x)) with (sk a)
  | |- sk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_flush_block a x0 x1 x2))
  | |- sk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_stored_block a x0 x1 x2))
  | |- sk (tr_align ?a ) = _ => apply (eq_trans (sk_tr_align a ))
  | |- sk (flush_pending ?a ) = _ => apply (eq_trans (sk_flush_pending a ))
  | |- sk (bi_flush ?a ) = _ => apply (eq_trans (sk_bi_flush a ))
  | |- sk (clear_hash ?a ) = _ => apply (eq_trans (sk_clear_hash a ))
  | |- sk (slide_hash ?a ) = _ => apply (eq_trans (sk_slide_hash a ))
  | |- sk (fill_window ?a ) = _ => apply (eq_trans (sk_fill_window a ))
  | |- sk (flush_block_only ?a ?x0) = _ => apply (eq_trans (sk_flush_block_only a x0))
  | |- sk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (sk_tr_tally_lit a x0))
  | |- sk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_tr_tally_dist a x0 x1))
  | |- sk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (sk_insert_string a x0))
  | |- sk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_read_buf a x0 x1))
  | |- sk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (sk_longest_match a x0))
  | |- sk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (sk_fill_window_insert fu a x0))
  | |- sk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (sk_flush_block a x0))
  | |- sk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (sk_deflate_tail a x0))
  | |- sk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (sk_deflate_stored_used a x0))
  | |- sk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (sk_deflate_stored_fin a x0))
  | |- sk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (sk_deflate_stored_slide a x0))
  | |- sk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_deflate_stored_loop fu a x0 x1))
  | |- sk (match ?t with pair _ _ => _ end) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (fst (match ?t with pair _ _ => _ end)) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (if ?c then _ else _) = _ => destruct c
  | |- sk (fst (if ?c then _ else _)) = _ => destruct c
  | |- sk ?y = sk _ => is_var y; assumption
  end.
Ltac skgoE := repeat skgoE1.

Lemma sk_deflate_stored_mid : forall s flush, sk (fst (deflate_stored_mid s flush)) = sk s.
Proof. intros. cbv beta delta [deflate_stored_mid]. skgoE. Qed.
Lemma sk_deflate_stored : forall s flush, sk (fst (deflate_stored s flush)) = sk s.
Proof.
  intros. cbv beta delta [deflate_stored]. skgoE; apply (eq_trans (sk_deflate_stored_mid _ _)); skgoE.
Qed.

Lemma sk_deflate_fast_insert : forall f s, sk (deflate_fast_insert f s) = sk s.
Proof.
  induction f as [|f IH]; intros s; [reflexivity|]. cbn [deflate_fast_insert].
  skgoE; apply (eq_trans (IH _)); skgoE.
Qed.
Lemma sk_deflate_slow_insert : forall f s mi, sk (deflate_slow_insert f s mi) = sk s.
Proof.
  induction f as [|f IH]; intros s mi; [reflexivity|]. cbn [deflate_slow_insert].
  skgoE; apply (eq_trans (IH _ _)); skgoE.
Qed.

Ltac skgoF1 :=
  lazymatch goal with
  | |- sk ?x = sk ?x => reflexivity
  | |- sk (let x := ?t in @?E x) = sk ?s0 =>
      first [ is_var t; change (sk (E t) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (E t) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (let x := ?t in @?E x)) = sk ?s0 =>
      first [ is_var t; change (sk (fst (E t)) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (fst (E t)) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (?a, ?b)) = _ => change (sk (fst (a, b))) with (sk a)
  | |- sk (set_bi_buf ?a ?v) = _ => change (sk (set_bi_buf a v)) with (sk a)
  | |- sk (set_bi_valid ?a ?v) = _ => change (sk (set_bi_valid a v)) with (sk a)
  | |- sk (set_bl_count ?a ?v) = _ => change (sk (set_bl_count a v)) with (sk a)
  | |- sk (set_bl_max_code ?a ?v) = _ => change (sk (set_bl_max_code a v)) with (sk a)
  | |- sk (set_bl_tree_dl ?a ?v) = _ => change (sk (set_bl_tree_dl a v)) with (sk a)
  | |- sk (set_bl_tree_fc ?a ?v) = _ => change (sk (set_bl_tree_fc a v)) with (sk a)
  | |- sk (set_block_start ?a ?v) = _ => change (sk (set_block_start a v)) with (sk a)
  | |- sk (set_d_max_code ?a ?v) = _ => change (sk (set_d_max_code a v)) with (sk a)
  | |- sk (set_depth ?a ?v) = _ => change (sk (set_depth a v)) with (sk a)
  | |- sk (set_dyn_dtree_dl ?a ?v) = _ => change (sk (set_dyn_dtree_dl a v)) with (sk a)
  | |- sk (set_dyn_dtree_fc ?a ?v) = _ => change (sk (set_dyn_dtree_fc a v)) with (sk a)
  | |- sk (set_dyn_ltree_dl ?a ?v) = _ => change (sk (set_dyn_ltree_dl a v)) with (sk a)
  | |- sk (set_dyn_ltree_fc ?a ?v) = _ => change (sk (set_dyn_ltree_fc a v)) with (sk a)
  | |- sk (set_good_match ?a ?v) = _ => change (sk (set_good_match a v)) with (sk a)
  | |- sk (set_gzhead ?a ?v) = _ => change (sk (set_gzhead a v)) with (sk a)
  | |- sk (set_gzindex ?a ?v) = _ => change (sk (set_gzindex a v)) with (sk a)
  | |- sk (set_hash_bits ?a ?v) = _ => change (sk (set_hash_bits a v)) with (sk a)
  | |- sk (set_hash_mask ?a ?v) = _ => change (sk (set_hash_mask a v)) with (sk a)
  | |- sk (set_hash_shift ?a ?v) = _ => change (sk (set_hash_shift a v)) with (sk a)
  | |- sk (set_head ?a ?v) = _ => change (sk (set_head a v)) with (sk a)
  | |- sk (set_heap ?a ?v) = _ => change (sk (set_heap a v)) with (sk a)
  | |- sk (set_heap_len ?a ?v) = _ => change (sk (set_heap_len a v)) with (sk a)
  | |- sk (set_heap_max ?a ?v) = _ => change (sk (set_heap_max a v)) with (sk a)
  | |- sk (set_high_water ?a ?v) = _ => change (sk (set_high_water a v)) with (sk a)
  | |- sk (set_ins_h ?a ?v) = _ => change (sk (set_ins_h a v)) with (sk a)
  | |- sk (set_insert ?a ?v) = _ => change (sk (set_insert a v)) with (sk a)
  | |- sk (set_l_max_code ?a ?v) = _ => change (sk (set_l_max_code a v)) with (sk a)
  | |- sk (set_last_flush ?a ?v) = _ => change (sk (set_last_flush a v)) with (sk a)
  | |- sk (set_level ?a ?v) = _ => change (sk (set_level a v)) with (sk a)
  | |- sk (set_lookahead ?a ?v) = _ => change (sk (set_lookahead a v)) with (sk a)
  | |- sk (set_match_available ?a ?v) = _ => change (sk (set_match_available a v)) with (sk a)
  | |- sk (set_match_length ?a ?v) = _ => change (sk (set_match_length a v)) with (sk a)
  | |- sk (set_match_start ?a ?v) = _ => change (sk (set_match_start a v)) with (sk a)
  | |- sk (set_matches ?a ?v) = _ => change (sk (set_matches a v)) with (sk a)
  | |- sk (set_max_chain_length ?a ?v) = _ => change (sk (set_max_chain_length a v)) with (sk a)
  | |- sk (set_max_lazy_match ?a ?v) = _ => change (sk (set_max_lazy_match a v)) with (sk a)
  | |- sk (set_method ?a ?v) = _ => change (sk (set_method a v)) with (sk a)
  | |- sk (set_nice_match ?a ?v) = _ => change (sk (set_nice_match a v)) with (sk a)
  | |- sk (set_opt_len ?a ?v) = _ => change (sk (set_opt_len a v)) with (sk a)
  | |- sk (set_pending ?a ?v) = _ => change (sk (set_pending a v)) with (sk a)
  | |- sk (set_pending_buf ?a ?v) = _ => change (sk (set_pending_buf a v)) with (sk a)
  | |- sk (set_pending_buf_size ?a ?v) = _ => change (sk (set_pending_buf_size a v)) with (sk a)
  | |- sk (set_pending_out ?a ?v) = _ => change (sk (set_pending_out a v)) with (sk a)
  | |- sk (set_prev ?a ?v) = _ => change (sk (set_prev a v)) with (sk a)
  | |- sk (set_slid ?a ?v) = _ => change (sk (set_slid a v)) with (sk a)
  | |- sk (set_prev_length ?a ?v) = _ => change (sk (set_prev_length a v)) with (sk a)
  | |- sk (set_prev_match ?a ?v) = _ => change (sk (set_prev_match a v)) with (sk a)
  | |- sk (set_static_len ?a ?v) = _ => change (sk (set_static_len a v)) with (sk a)
  | |- sk (set_status ?a ?v) = _ => change (sk (set_status a v)) with (sk a)
  | |- sk (set_strategy ?a ?v) = _ => change (sk (set_strategy a v)) with (sk a)
  | |- sk (set_strm ?a ?v) = _ => change (sk (set_strm a v)) with (sk a)
  | |- sk (set_strstart ?a ?v) = _ => change (sk (set_strstart a v)) with (sk a)
  | |- sk (set_sym_end ?a ?v) = _ => change (sk (set_sym_end a v)) with (sk a)
  | |- sk (set_sym_next ?a ?v) = _ => change (sk (set_sym_next a v)) with (sk a)
  | |- sk (set_w_bits ?a ?v) = _ => change (sk (set_w_bits a v)) with (sk a)
  | |- sk (set_w_mask ?a ?v) = _ => change (sk (set_w_mask a v)) with (sk a)
  | |- sk (set_window ?a ?v) = _ => change (sk (set_window a v)) with (sk a)
  | |- sk (set_window_size ?a ?v) = _ => change (sk (set_window_size a v)) with (sk a)
  | |- sk (set_wrap ?a ?v) = _ => change (sk (set_wrap a v)) with (sk a)
  | |- sk (put_byte ?a ?v) = _ => change (sk (put_byte a v)) with (sk a)
  | |- sk (putShortMSB ?a ?v) = _ => change (sk (putShortMSB a v)) with (sk a)
  | |- sk (set_tree_fc ?a ?v ?w) = _ => change (sk (set_tree_fc a v w)) with (sk a)
  | |- sk (set_tree_dl ?a ?v ?w) = _ => change (sk (set_tree_dl a v w)) with (sk a)
  | |- sk (set_max_code ?a ?v ?w) = _ => change (sk (set_max_code a v w)) with (sk a)
  | |- sk (sym_buf_set ?a ?v ?w) = _ => change (sk (sym_buf_set a v w)) with (sk a)
  | |- sk (set_Freq ?a ?v ?w ?x) = _ => change (sk (set_Freq a v w x)) with (sk a)
  | |- sk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_flush_block a x0 x1 x2))
  | |- sk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_stored_block a x0 x1 x2))
  | |- sk (tr_align ?a ) = _ => apply (eq_trans (sk_tr_align a ))
  | |- sk (flush_pending ?a ) = _ => apply (eq_trans (sk_flush_pending a ))
  | |- sk (bi_flush ?a ) = _ => apply (eq_trans (sk_bi_flush a ))
  | |- sk (clear_hash ?a ) = _ => apply (eq_trans (sk_clear_hash a ))
  | |- sk (slide_hash ?a ) = _ => apply (eq_trans (sk_slide_hash a ))
  | |- sk (fill_window ?a ) = _ => apply (eq_trans (sk_fill_window a ))
  | |- sk (flush_block_only ?a ?x0) = _ => apply (eq_trans (sk_flush_block_only a x0))
  | |- sk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (sk_tr_tally_lit a x0))
  | |- sk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_tr_tally_dist a x0 x1))
  | |- sk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (sk_insert_string a x0))
  | |- sk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_read_buf a x0 x1))
  | |- sk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (sk_longest_match a x0))
  | |- sk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (sk_fill_window_insert fu a x0))
  | |- sk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (sk_flush_block a x0))
  | |- sk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (sk_deflate_tail a x0))
  | |- sk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (sk_deflate_stored_used a x0))
  | |- sk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (sk_deflate_stored_fin a x0))
  | |- sk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (sk_deflate_stored_slide a x0))
  | |- sk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_deflate_stored_loop fu a x0 x1))
  | |- sk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (sk_deflate_fast_insert fu a))
  | |- sk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (sk_deflate_slow_insert fu a x0))
  | |- sk (match ?t with pair _ _ => _ end) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (fst (match ?t with pair _ _ => _ end)) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (if ?c then _ else _) = _ => destruct c
  | |- sk (fst (if ?c then _ else _)) = _ => destruct c
  | |- sk ?y = sk _ => is_var y; assumption
  end.
Ltac skgoF := repeat skgoF1.

Lemma sk_deflate_fast_body : forall s flush, sk (fst (deflate_fast_body s flush)) = sk s.
Proof. intros. cbv beta delta [deflate_fast_body]. skgoF. Qed.
Lemma sk_deflate_slow_body : forall s flush, sk (fst (deflate_slow_body s flush)) = sk s.
Proof. intros. cbv beta delta [deflate_slow_body]. skgoF. Qed.
Lemma sk_deflate_huff_body : forall s flush, sk (fst (deflate_huff_body s flush)) = sk s.
Proof. intros. cbv beta delta [deflate_huff_body]. skgoF. Qed.
Lemma sk_deflate_rle_body : forall s flush, sk (fst (deflate_rle_body s flush)) = sk s.
Proof. intros. cbv beta delta [deflate_rle_body]. skgoF. Qed.

Lemma sk_deflate_fast_loop : forall fuel s flush, sk (fst (deflate_fast_loop fuel s flush)) = sk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_fast_loop].
  pose proof (sk_deflate_fast_body s flush) as X. destruct (deflate_fast_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma sk_deflate_slow_loop : forall fuel s flush, sk (fst (deflate_slow_loop fuel s flush)) = sk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_slow_loop].
  pose proof (sk_deflate_slow_body s flush) as X. destruct (deflate_slow_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma sk_deflate_huff_loop : forall fuel s flush, sk (fst (deflate_huff_loop fuel s flush)) = sk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_huff_loop].
  pose proof (sk_deflate_huff_body s flush) as X. destruct (deflate_huff_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma sk_deflate_rle_loop : forall fuel s flush, sk (fst (deflate_rle_loop fuel s flush)) = sk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_rle_loop].
  pose proof (sk_deflate_rle_body s flush) as X. destruct (deflate_rle_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.

Ltac skgoG1 :=
  lazymatch goal with
  | |- sk ?x = sk ?x => reflexivity
  | |- sk (let x := ?t in @?E x) = sk ?s0 =>
      first [ is_var t; change (sk (E t) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (E t) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (let x := ?t in @?E x)) = sk ?s0 =>
      first [ is_var t; change (sk (fst (E t)) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (fst (E t)) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (?a, ?b)) = _ => change (sk (fst (a, b))) with (sk a)
  | |- sk (set_bi_buf ?a ?v) = _ => change (sk (set_bi_buf a v)) with (sk a)
  | |- sk (set_bi_valid ?a ?v) = _ => change (sk (set_bi_valid a v)) with (sk a)
  | |- sk (set_bl_count ?a ?v) = _ => change (sk (set_bl_count a v)) with (sk a)
  | |- sk (set_bl_max_code ?a ?v) = _ => change (sk (set_bl_max_code a v)) with (sk a)
  | |- sk (set_bl_tree_dl ?a ?v) = _ => change (sk (set_bl_tree_dl a v)) with (sk a)
  | |- sk (set_bl_tree_fc ?a ?v) = _ => change (sk (set_bl_tree_fc a v)) with (sk a)
  | |- sk (set_block_start ?a ?v) = _ => change (sk (set_block_start a v)) with (sk a)
  | |- sk (set_d_max_code ?a ?v) = _ => change (sk (set_d_max_code a v)) with (sk a)
  | |- sk (set_depth ?a ?v) = _ => change (sk (set_depth a v)) with (sk a)
  | |- sk (set_dyn_dtree_dl ?a ?v) = _ => change (sk (set_dyn_dtree_dl a v)) with (sk a)
  | |- sk (set_dyn_dtree_fc ?a ?v) = _ => change (sk (set_dyn_dtree_fc a v)) with (sk a)
  | |- sk (set_dyn_ltree_dl ?a ?v) = _ => change (sk (set_dyn_ltree_dl a v)) with (sk a)
  | |- sk (set_dyn_ltree_fc ?a ?v) = _ => change (sk (set_dyn_ltree_fc a v)) with (sk a)
  | |- sk (set_good_match ?a ?v) = _ => change (sk (set_good_match a v)) with (sk a)
  | |- sk (set_gzhead ?a ?v) = _ => change (sk (set_gzhead a v)) with (sk a)
  | |- sk (set_gzindex ?a ?v) = _ => change (sk (set_gzindex a v)) with (sk a)
  | |- sk (set_hash_bits ?a ?v) = _ => change (sk (set_hash_bits a v)) with (sk a)
  | |- sk (set_hash_mask ?a ?v) = _ => change (sk (set_hash_mask a v)) with (sk a)
  | |- sk (set_hash_shift ?a ?v) = _ => change (sk (set_hash_shift a v)) with (sk a)
  | |- sk (set_head ?a ?v) = _ => change (sk (set_head a v)) with (sk a)
  | |- sk (set_heap ?a ?v) = _ => change (sk (set_heap a v)) with (sk a)
  | |- sk (set_heap_len ?a ?v) = _ => change (sk (set_heap_len a v)) with (sk a)
  | |- sk (set_heap_max ?a ?v) = _ => change (sk (set_heap_max a v)) with (sk a)
  | |- sk (set_high_water ?a ?v) = _ => change (sk (set_high_water a v)) with (sk a)
  | |- sk (set_ins_h ?a ?v) = _ => change (sk (set_ins_h a v)) with (sk a)
  | |- sk (set_insert ?a ?v) = _ => change (sk (set_insert a v)) with (sk a)
  | |- sk (set_l_max_code ?a ?v) = _ => change (sk (set_l_max_code a v)) with (sk a)
  | |- sk (set_last_flush ?a ?v) = _ => change (sk (set_last_flush a v)) with (sk a)
  | |- sk (set_level ?a ?v) = _ => change (sk (set_level a v)) with (sk a)
  | |- sk (set_lookahead ?a ?v) = _ => change (sk (set_lookahead a v)) with (sk a)
  | |- sk (set_match_available ?a ?v) = _ => change (sk (set_match_available a v)) with (sk a)
  | |- sk (set_match_length ?a ?v) = _ => change (sk (set_match_length a v)) with (sk a)
  | |- sk (set_match_start ?a ?v) = _ => change (sk (set_match_start a v)) with (sk a)
  | |- sk (set_matches ?a ?v) = _ => change (sk (set_matches a v)) with (sk a)
  | |- sk (set_max_chain_length ?a ?v) = _ => change (sk (set_max_chain_length a v)) with (sk a)
  | |- sk (set_max_lazy_match ?a ?v) = _ => change (sk (set_max_lazy_match a v)) with (sk a)
  | |- sk (set_method ?a ?v) = _ => change (sk (set_method a v)) with (sk a)
  | |- sk (set_nice_match ?a ?v) = _ => change (sk (set_nice_match a v)) with (sk a)
  | |- sk (set_opt_len ?a ?v) = _ => change (sk (set_opt_len a v)) with (sk a)
  | |- sk (set_pending ?a ?v) = _ => change (sk (set_pending a v)) with (sk a)
  | |- sk (set_pending_buf ?a ?v) = _ => change (sk (set_pending_buf a v)) with (sk a)
  | |- sk (set_pending_buf_size ?a ?v) = _ => change (sk (set_pending_buf_size a v)) with (sk a)
  | |- sk (set_pending_out ?a ?v) = _ => change (sk (set_pending_out a v)) with (sk a)
  | |- sk (set_prev ?a ?v) = _ => change (sk (set_prev a v)) with (sk a)
  | |- sk (set_slid ?a ?v) = _ => change (sk (set_slid a v)) with (sk a)
  | |- sk (set_prev_length ?a ?v) = _ => change (sk (set_prev_length a v)) with (sk a)
  | |- sk (set_prev_match ?a ?v) = _ => change (sk (set_prev_match a v)) with (sk a)
  | |- sk (set_static_len ?a ?v) = _ => change (sk (set_static_len a v)) with (sk a)
  | |- sk (set_status ?a ?v) = _ => change (sk (set_status a v)) with (sk a)
  | |- sk (set_strategy ?a ?v) = _ => change (sk (set_strategy a v)) with (sk a)
  | |- sk (set_strm ?a ?v) = _ => change (sk (set_strm a v)) with (sk a)
  | |- sk (set_strstart ?a ?v) = _ => change (sk (set_strstart a v)) with (sk a)
  | |- sk (set_sym_end ?a ?v) = _ => change (sk (set_sym_end a v)) with (sk a)
  | |- sk (set_sym_next ?a ?v) = _ => change (sk (set_sym_next a v)) with (sk a)
  | |- sk (set_w_bits ?a ?v) = _ => change (sk (set_w_bits a v)) with (sk a)
  | |- sk (set_w_mask ?a ?v) = _ => change (sk (set_w_mask a v)) with (sk a)
  | |- sk (set_window ?a ?v) = _ => change (sk (set_window a v)) with (sk a)
  | |- sk (set_window_size ?a ?v) = _ => change (sk (set_window_size a v)) with (sk a)
  | |- sk (set_wrap ?a ?v) = _ => change (sk (set_wrap a v)) with (sk a)
  | |- sk (put_byte ?a ?v) = _ => change (sk (put_byte a v)) with (sk a)
  | |- sk (putShortMSB ?a ?v) = _ => change (sk (putShortMSB a v)) with (sk a)
  | |- sk (set_tree_fc ?a ?v ?w) = _ => change (sk (set_tree_fc a v w)) with (sk a)
  | |- sk (set_tree_dl ?a ?v ?w) = _ => change (sk (set_tree_dl a v w)) with (sk a)
  | |- sk (set_max_code ?a ?v ?w) = _ => change (sk (set_max_code a v w)) with (sk a)
  | |- sk (sym_buf_set ?a ?v ?w) = _ => change (sk (sym_buf_set a v w)) with (sk a)
  | |- sk (set_Freq ?a ?v ?w ?x) = _ => change (sk (set_Freq a v w x)) with (sk a)
  | |- sk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_flush_block a x0 x1 x2))
  | |- sk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_stored_block a x0 x1 x2))
  | |- sk (tr_align ?a ) = _ => apply (eq_trans (sk_tr_align a ))
  | |- sk (flush_pending ?a ) = _ => apply (eq_trans (sk_flush_pending a ))
  | |- sk (bi_flush ?a ) = _ => apply (eq_trans (sk_bi_flush a ))
  | |- sk (clear_hash ?a ) = _ => apply (eq_trans (sk_clear_hash a ))
  | |- sk (slide_hash ?a ) = _ => apply (eq_trans (sk_slide_hash a ))
  | |- sk (fill_window ?a ) = _ => apply (eq_trans (sk_fill_window a ))
  | |- sk (flush_block_only ?a ?x0) = _ => apply (eq_trans (sk_flush_block_only a x0))
  | |- sk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (sk_tr_tally_lit a x0))
  | |- sk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_tr_tally_dist a x0 x1))
  | |- sk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (sk_insert_string a x0))
  | |- sk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_read_buf a x0 x1))
  | |- sk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (sk_longest_match a x0))
  | |- sk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (sk_fill_window_insert fu a x0))
  | |- sk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (sk_flush_block a x0))
  | |- sk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (sk_deflate_tail a x0))
  | |- sk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (sk_deflate_stored_used a x0))
  | |- sk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (sk_deflate_stored_fin a x0))
  | |- sk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (sk_deflate_stored_slide a x0))
  | |- sk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_deflate_stored_loop fu a x0 x1))
  | |- sk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (sk_deflate_fast_insert fu a))
  | |- sk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (sk_deflate_slow_insert fu a x0))
  | |- sk (fst (deflate_fast_loop ?fu ?a ?x0)) = _ => apply (eq_trans (sk_deflate_fast_loop fu a x0))
  | |- sk (fst (deflate_slow_loop ?fu ?a ?x0)) = _ => apply (eq_trans (sk_deflate_slow_loop fu a x0))
  | |- sk (fst (deflate_huff_loop ?fu ?a ?x0)) = _ => apply (eq_trans (sk_deflate_huff_loop fu a x0))
  | |- sk (fst (deflate_rle_loop ?fu ?a ?x0)) = _ => apply (eq_trans (sk_deflate_rle_loop fu a x0))
  | |- sk (fst (deflate_stored ?a ?x0)) = _ => apply (eq_trans (sk_deflate_stored a x0))
  | |- sk (match ?t with pair _ _ => _ end) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (fst (match ?t with pair _ _ => _ end)) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (if ?c then _ else _) = _ => destruct c
  | |- sk (fst (if ?c then _ else _)) = _ => destruct c
  | |- sk ?y = sk _ => is_var y; assumption
  end.
Ltac skgoG := repeat skgoG1.

Lemma sk_deflate_fast : forall s flush, sk (fst (deflate_fast s flush)) = sk s.
Proof. intros. cbv beta delta [deflate_fast]. skgoG. Qed.
Lemma sk_deflate_slow : forall s flush, sk (fst (deflate_slow s flush)) = sk s.
Proof. intros. cbv beta delta [deflate_slow]. skgoG. Qed.
Lemma sk_deflate_huff : forall s flush, sk (fst (deflate_huff s flush)) = sk s.
Proof. intros. cbv beta delta [deflate_huff]. skgoG. Qed.
Lemma sk_deflate_rle : forall s flush, sk (fst (deflate_rle s flush)) = sk s.
Proof. intros. cbv beta delta [deflate_rle]. skgoG. Qed.
Lemma sk_run_compress_func : forall s flush, sk (fst (run_compress_func s flush)) = sk s.
Proof.
  intros. cbv beta delta [run_compress_func].
  destruct (_ =? 0); [apply sk_deflate_stored|]. destruct (_ =? _); [apply sk_deflate_huff|].
  destruct (_ =? _); [apply sk_deflate_rle|]. destruct (_ <=? _); [apply sk_deflate_fast | apply sk_deflate_slow].
Qed.
Lemma sk_err_return : forall s e, sk (fst (err_return s e)) = sk s.
Proof. reflexivity. Qed.
Lemma sk_deflate_trailer : forall s, sk (fst (deflate_trailer s)) = sk s.
Proof. intros. cbv beta delta [deflate_trailer]. skgoG. Qed.

Ltac skgoH1 :=
  lazymatch goal with
  | |- sk ?x = sk ?x => reflexivity
  | |- sk (let x := ?t in @?E x) = sk ?s0 =>
      first [ is_var t; change (sk (E t) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (E t) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (let x := ?t in @?E x)) = sk ?s0 =>
      first [ is_var t; change (sk (fst (E t)) = sk s0); cbv beta
            | lazymatch type of t with
              | cstrm => change (sk (fst (E t)) = sk s0); cbv beta
              | deflate_state => let H := fresh "Htk" in assert (H : sk t = sk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- sk (fst (?a, ?b)) = _ => change (sk (fst (a, b))) with (sk a)
  | |- sk (set_bi_buf ?a ?v) = _ => change (sk (set_bi_buf a v)) with (sk a)
  | |- sk (set_bi_valid ?a ?v) = _ => change (sk (set_bi_valid a v)) with (sk a)
  | |- sk (set_bl_count ?a ?v) = _ => change (sk (set_bl_count a v)) with (sk a)
  | |- sk (set_bl_max_code ?a ?v) = _ => change (sk (set_bl_max_code a v)) with (sk a)
  | |- sk (set_bl_tree_dl ?a ?v) = _ => change (sk (set_bl_tree_dl a v)) with (sk a)
  | |- sk (set_bl_tree_fc ?a ?v) = _ => change (sk (set_bl_tree_fc a v)) with (sk a)
  | |- sk (set_block_start ?a ?v) = _ => change (sk (set_block_start a v)) with (sk a)
  | |- sk (set_d_max_code ?a ?v) = _ => change (sk (set_d_max_code a v)) with (sk a)
  | |- sk (set_depth ?a ?v) = _ => change (sk (set_depth a v)) with (sk a)
  | |- sk (set_dyn_dtree_dl ?a ?v) = _ => change (sk (set_dyn_dtree_dl a v)) with (sk a)
  | |- sk (set_dyn_dtree_fc ?a ?v) = _ => change (sk (set_dyn_dtree_fc a v)) with (sk a)
  | |- sk (set_dyn_ltree_dl ?a ?v) = _ => change (sk (set_dyn_ltree_dl a v)) with (sk a)
  | |- sk (set_dyn_ltree_fc ?a ?v) = _ => change (sk (set_dyn_ltree_fc a v)) with (sk a)
  | |- sk (set_good_match ?a ?v) = _ => change (sk (set_good_match a v)) with (sk a)
  | |- sk (set_gzhead ?a ?v) = _ => change (sk (set_gzhead a v)) with (sk a)
  | |- sk (set_gzindex ?a ?v) = _ => change (sk (set_gzindex a v)) with (sk a)
  | |- sk (set_hash_bits ?a ?v) = _ => change (sk (set_hash_bits a v)) with (sk a)
  | |- sk (set_hash_mask ?a ?v) = _ => change (sk (set_hash_mask a v)) with (sk a)
  | |- sk (set_hash_shift ?a ?v) = _ => change (sk (set_hash_shift a v)) with (sk a)
  | |- sk (set_head ?a ?v) = _ => change (sk (set_head a v)) with (sk a)
  | |- sk (set_heap ?a ?v) = _ => change (sk (set_heap a v)) with (sk a)
  | |- sk (set_heap_len ?a ?v) = _ => change (sk (set_heap_len a v)) with (sk a)
  | |- sk (set_heap_max ?a ?v) = _ => change (sk (set_heap_max a v)) with (sk a)
  | |- sk (set_high_water ?a ?v) = _ => change (sk (set_high_water a v)) with (sk a)
  | |- sk (set_ins_h ?a ?v) = _ => change (sk (set_ins_h a v)) with (sk a)
  | |- sk (set_insert ?a ?v) = _ => change (sk (set_insert a v)) with (sk a)
  | |- sk (set_l_max_code ?a ?v) = _ => change (sk (set_l_max_code a v)) with (sk a)
  | |- sk (set_last_flush ?a ?v) = _ => change (sk (set_last_flush a v)) with (sk a)
  | |- sk (set_level ?a ?v) = _ => change (sk (set_level a v)) with (sk a)
  | |- sk (set_lookahead ?a ?v) = _ => change (sk (set_lookahead a v)) with (sk a)
  | |- sk (set_match_available ?a ?v) = _ => change (sk (set_match_available a v)) with (sk a)
  | |- sk (set_match_length ?a ?v) = _ => change (sk (set_match_length a v)) with (sk a)
  | |- sk (set_match_start ?a ?v) = _ => change (sk (set_match_start a v)) with (sk a)
  | |- sk (set_matches ?a ?v) = _ => change (sk (set_matches a v)) with (sk a)
  | |- sk (set_max_chain_length ?a ?v) = _ => change (sk (set_max_chain_length a v)) with (sk a)
  | |- sk (set_max_lazy_match ?a ?v) = _ => change (sk (set_max_lazy_match a v)) with (sk a)
  | |- sk (set_method ?a ?v) = _ => change (sk (set_method a v)) with (sk a)
  | |- sk (set_nice_match ?a ?v) = _ => change (sk (set_nice_match a v)) with (sk a)
  | |- sk (set_opt_len ?a ?v) = _ => change (sk (set_opt_len a v)) with (sk a)
  | |- sk (set_pending ?a ?v) = _ => change (sk (set_pending a v)) with (sk a)
  | |- sk (set_pending_buf ?a ?v) = _ => change (sk (set_pending_buf a v)) with (sk a)
  | |- sk (set_pending_buf_size ?a ?v) = _ => change (sk (set_pending_buf_size a v)) with (sk a)
  | |- sk (set_pending_out ?a ?v) = _ => change (sk (set_pending_out a v)) with (sk a)
  | |- sk (set_prev ?a ?v) = _ => change (sk (set_prev a v)) with (sk a)
  | |- sk (set_slid ?a ?v) = _ => change (sk (set_slid a v)) with (sk a)
  | |- sk (set_prev_length ?a ?v) = _ => change (sk (set_prev_length a v)) with (sk a)
  | |- sk (set_prev_match ?a ?v) = _ => change (sk (set_prev_match a v)) with (sk a)
  | |- sk (set_static_len ?a ?v) = _ => change (sk (set_static_len a v)) with (sk a)
  | |- sk (set_status ?a ?v) = _ => change (sk (set_status a v)) with (sk a)
  | |- sk (set_strategy ?a ?v) = _ => change (sk (set_strategy a v)) with (sk a)
  | |- sk (set_strm ?a ?v) = _ => change (sk (set_strm a v)) with (sk a)
  | |- sk (set_strstart ?a ?v) = _ => change (sk (set_strstart a v)) with (sk a)
  | |- sk (set_sym_end ?a ?v) = _ => change (sk (set_sym_end a v)) with (sk a)
  | |- sk (set_sym_next ?a ?v) = _ => change (sk (set_sym_next a v)) with (sk a)
  | |- sk (set_w_bits ?a ?v) = _ => change (sk (set_w_bits a v)) with (sk a)
  | |- sk (set_w_mask ?a ?v) = _ => change (sk (set_w_mask a v)) with (sk a)
  | |- sk (set_window ?a ?v) = _ => change (sk (set_window a v)) with (sk a)
  | |- sk (set_window_size ?a ?v) = _ => change (sk (set_window_size a v)) with (sk a)
  | |- sk (set_wrap ?a ?v) = _ => change (sk (set_wrap a v)) with (sk a)
  | |- sk (put_byte ?a ?v) = _ => change (sk (put_byte a v)) with (sk a)
  | |- sk (putShortMSB ?a ?v) = _ => change (sk (putShortMSB a v)) with (sk a)
  | |- sk (set_tree_fc ?a ?v ?w) = _ => change (sk (set_tree_fc a v w)) with (sk a)
  | |- sk (set_tree_dl ?a ?v ?w) = _ => change (sk (set_tree_dl a v w)) with (sk a)
  | |- sk (set_max_code ?a ?v ?w) = _ => change (sk (set_max_code a v w)) with (sk a)
  | |- sk (sym_buf_set ?a ?v ?w) = _ => change (sk (sym_buf_set a v w)) with (sk a)
  | |- sk (set_Freq ?a ?v ?w ?x) = _ => change (sk (set_Freq a v w x)) with (sk a)
  | |- sk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_flush_block a x0 x1 x2))
  | |- sk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (sk_tr_stored_block a x0 x1 x2))
  | |- sk (tr_align ?a ) = _ => apply (eq_trans (sk_tr_align a ))
  | |- sk (flush_pending ?a ) = _ => apply (eq_trans (sk_flush_pending a ))
  | |- sk (bi_flush ?a ) = _ => apply (eq_trans (sk_bi_flush a ))
  | |- sk (clear_hash ?a ) = _ => apply (eq_trans (sk_clear_hash a ))
  | |- sk (slide_hash ?a ) = _ => apply (eq_trans (sk_slide_hash a ))
  | |- sk (fill_window ?a ) = _ => apply (eq_trans (sk_fill_window a ))
  | |- sk (flush_block_only ?a ?x0) = _ => apply (eq_trans (sk_flush_block_only a x0))
  | |- sk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (sk_tr_tally_lit a x0))
  | |- sk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_tr_tally_dist a x0 x1))
  | |- sk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (sk_insert_string a x0))
  | |- sk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_read_buf a x0 x1))
  | |- sk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (sk_longest_match a x0))
  | |- sk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (sk_fill_window_insert fu a x0))
  | |- sk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (sk_flush_block a x0))
  | |- sk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (sk_deflate_tail a x0))
  | |- sk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (sk_deflate_stored_used a x0))
  | |- sk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (sk_deflate_stored_fin a x0))
  | |- sk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (sk_deflate_stored_slide a x0))
  | |- sk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (sk_deflate_stored_loop fu a x0 x1))
  | |- sk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (sk_deflate_fast_insert fu a))
  | |- sk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (sk_deflate_slow_insert fu a x0))
  | |- sk (fst (deflate_fast_loop ?fu ?a ?x0)) = _ => apply (eq_trans (sk_deflate_fast_loop fu a x0))
  | |- sk (fst (deflate_slow_loop ?fu ?a ?x0)) = _ => apply (eq_trans (sk_deflate_slow_loop fu a x0))
  | |- sk (fst (deflate_huff_loop ?fu ?a ?x0)) = _ => apply (eq_trans (sk_deflate_huff_loop fu a x0))
  | |- sk (fst (deflate_rle_loop ?fu ?a ?x0)) = _ => apply (eq_trans (sk_deflate_rle_loop fu a x0))
  | |- sk (fst (deflate_stored ?a ?x0)) = _ => apply (eq_trans (sk_deflate_stored a x0))
  | |- sk (fst (run_compress_func ?a ?x0)) = _ => apply (eq_trans (sk_run_compress_func a x0))
  | |- sk (fst (err_return ?a ?x0)) = _ => apply (eq_trans (sk_err_return a x0))
  | |- sk (fst (deflate_trailer ?a)) = _ => apply (eq_trans (sk_deflate_trailer a))
  | |- sk (match ?t with pair _ _ => _ end) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (fst (match ?t with pair _ _ => _ end)) = sk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Htk" in assert (H : sk (fst t) = sk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- sk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- sk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- sk (if ?c then _ else _) = _ => destruct c
  | |- sk (fst (if ?c then _ else _)) = _ => destruct c
  | |- sk ?y = sk _ => is_var y; assumption
  end.
Ltac skgoH := repeat skgoH1.
