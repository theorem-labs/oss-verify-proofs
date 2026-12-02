(*              (Part D E7.4,           ): deflate()'s model leaves the z_stream's msg as it was, or sets
   MSG_ERR Z_STREAM_ERROR / MSG_ERR Z_BUF_ERROR (err_return, deflate_core's only cset_msg). srep_def after deflate needs
   the result's msg to be one of z_errmsg's (zsrep's zmsgU), and DI does not carry msg (DeflateInv's dcall has no msg
   field), so this is its own obligation. The pipeline lemmas below deflate_core are zmodel/DeflInvBk.v's [bk] lemmas
   with the projection renamed ([msk := cs_msg (ds_strm _)];                 after unit-d's           ): every setter
   keeps msk but set_strm, whose table rows reduce the stream's cset_* setters instead. Image free. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflatePost.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition msk (s : deflate_state) : Z := cs_msg (ds_strm s).

Lemma msk_kp : forall a b, kproj a = kproj b -> msk a = msk b.
Proof. intros a b K. unfold msk. rewrite (kp_strm b a K). reflexivity. Qed.
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma msk_tr_tally_lit : forall s c, msk (fst (tr_tally_lit s c)) = msk s.
Proof. intros s c. rewrite (msk_kp _ _ (kp_tr_tally_lit s c)). reflexivity. Qed.
Lemma msk_tr_tally_dist : forall s d l, msk (fst (tr_tally_dist s d l)) = msk s.
Proof. intros s d l. rewrite (msk_kp _ _ (kp_tr_tally_dist s d l)). reflexivity. Qed.
Lemma msk_tr_flush_block : forall s buf len last, msk (tr_flush_block s buf len last) = msk s.
Proof. intros. exact (msk_kp _ _ (kp_tr_flush_block s buf len last)). Qed.
Lemma msk_tr_stored_block : forall s buf len last, msk (tr_stored_block s buf len last) = msk s.
Proof. intros. exact (msk_kp _ _ (kp_tr_stored_block s buf len last)). Qed.
Lemma msk_tr_align : forall s, msk (tr_align s) = msk s.
Proof. intros. exact (msk_kp _ _ (kp_tr_align s)). Qed.
Lemma msk_bi_flush : forall s, msk (bi_flush s) = msk s.
Proof. intros. unfold bi_flush, put_short. destruct (_ =? _); [reflexivity|]. destruct (_ <=? _); reflexivity. Qed.
Lemma msk_flush_pending : forall s, msk (flush_pending s) = msk s.
Proof.
  intros. unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (_ =? 0); [apply msk_bi_flush|]. rewrite <- (msk_bi_flush s). destruct (_ =? 0); reflexivity.
Qed.


Ltac mskgoA1 :=
  lazymatch goal with
  | |- msk ?x = msk ?x => reflexivity
  | |- msk (let x := ?t in @?E x) = msk ?s0 =>
      first [ is_var t; change (msk (E t) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (E t) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (let x := ?t in @?E x)) = msk ?s0 =>
      first [ is_var t; change (msk (fst (E t)) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (fst (E t)) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (?a, ?b)) = _ => change (msk (fst (a, b))) with (msk a)
  | |- msk (set_bi_buf ?a ?v) = _ => change (msk (set_bi_buf a v)) with (msk a)
  | |- msk (set_bi_valid ?a ?v) = _ => change (msk (set_bi_valid a v)) with (msk a)
  | |- msk (set_bl_count ?a ?v) = _ => change (msk (set_bl_count a v)) with (msk a)
  | |- msk (set_bl_max_code ?a ?v) = _ => change (msk (set_bl_max_code a v)) with (msk a)
  | |- msk (set_bl_tree_dl ?a ?v) = _ => change (msk (set_bl_tree_dl a v)) with (msk a)
  | |- msk (set_bl_tree_fc ?a ?v) = _ => change (msk (set_bl_tree_fc a v)) with (msk a)
  | |- msk (set_block_start ?a ?v) = _ => change (msk (set_block_start a v)) with (msk a)
  | |- msk (set_d_max_code ?a ?v) = _ => change (msk (set_d_max_code a v)) with (msk a)
  | |- msk (set_depth ?a ?v) = _ => change (msk (set_depth a v)) with (msk a)
  | |- msk (set_dyn_dtree_dl ?a ?v) = _ => change (msk (set_dyn_dtree_dl a v)) with (msk a)
  | |- msk (set_dyn_dtree_fc ?a ?v) = _ => change (msk (set_dyn_dtree_fc a v)) with (msk a)
  | |- msk (set_dyn_ltree_dl ?a ?v) = _ => change (msk (set_dyn_ltree_dl a v)) with (msk a)
  | |- msk (set_dyn_ltree_fc ?a ?v) = _ => change (msk (set_dyn_ltree_fc a v)) with (msk a)
  | |- msk (set_good_match ?a ?v) = _ => change (msk (set_good_match a v)) with (msk a)
  | |- msk (set_gzhead ?a ?v) = _ => change (msk (set_gzhead a v)) with (msk a)
  | |- msk (set_gzindex ?a ?v) = _ => change (msk (set_gzindex a v)) with (msk a)
  | |- msk (set_hash_bits ?a ?v) = _ => change (msk (set_hash_bits a v)) with (msk a)
  | |- msk (set_hash_mask ?a ?v) = _ => change (msk (set_hash_mask a v)) with (msk a)
  | |- msk (set_hash_shift ?a ?v) = _ => change (msk (set_hash_shift a v)) with (msk a)
  | |- msk (set_head ?a ?v) = _ => change (msk (set_head a v)) with (msk a)
  | |- msk (set_heap ?a ?v) = _ => change (msk (set_heap a v)) with (msk a)
  | |- msk (set_heap_len ?a ?v) = _ => change (msk (set_heap_len a v)) with (msk a)
  | |- msk (set_heap_max ?a ?v) = _ => change (msk (set_heap_max a v)) with (msk a)
  | |- msk (set_high_water ?a ?v) = _ => change (msk (set_high_water a v)) with (msk a)
  | |- msk (set_ins_h ?a ?v) = _ => change (msk (set_ins_h a v)) with (msk a)
  | |- msk (set_insert ?a ?v) = _ => change (msk (set_insert a v)) with (msk a)
  | |- msk (set_l_max_code ?a ?v) = _ => change (msk (set_l_max_code a v)) with (msk a)
  | |- msk (set_last_flush ?a ?v) = _ => change (msk (set_last_flush a v)) with (msk a)
  | |- msk (set_level ?a ?v) = _ => change (msk (set_level a v)) with (msk a)
  | |- msk (set_lookahead ?a ?v) = _ => change (msk (set_lookahead a v)) with (msk a)
  | |- msk (set_match_available ?a ?v) = _ => change (msk (set_match_available a v)) with (msk a)
  | |- msk (set_match_length ?a ?v) = _ => change (msk (set_match_length a v)) with (msk a)
  | |- msk (set_match_start ?a ?v) = _ => change (msk (set_match_start a v)) with (msk a)
  | |- msk (set_matches ?a ?v) = _ => change (msk (set_matches a v)) with (msk a)
  | |- msk (set_max_chain_length ?a ?v) = _ => change (msk (set_max_chain_length a v)) with (msk a)
  | |- msk (set_max_lazy_match ?a ?v) = _ => change (msk (set_max_lazy_match a v)) with (msk a)
  | |- msk (set_method ?a ?v) = _ => change (msk (set_method a v)) with (msk a)
  | |- msk (set_nice_match ?a ?v) = _ => change (msk (set_nice_match a v)) with (msk a)
  | |- msk (set_opt_len ?a ?v) = _ => change (msk (set_opt_len a v)) with (msk a)
  | |- msk (set_pending ?a ?v) = _ => change (msk (set_pending a v)) with (msk a)
  | |- msk (set_pending_buf ?a ?v) = _ => change (msk (set_pending_buf a v)) with (msk a)
  | |- msk (set_pending_buf_size ?a ?v) = _ => change (msk (set_pending_buf_size a v)) with (msk a)
  | |- msk (set_pending_out ?a ?v) = _ => change (msk (set_pending_out a v)) with (msk a)
  | |- msk (set_prev ?a ?v) = _ => change (msk (set_prev a v)) with (msk a)
  | |- msk (set_slid ?a ?v) = _ => change (msk (set_slid a v)) with (msk a)
  | |- msk (set_prev_length ?a ?v) = _ => change (msk (set_prev_length a v)) with (msk a)
  | |- msk (set_prev_match ?a ?v) = _ => change (msk (set_prev_match a v)) with (msk a)
  | |- msk (set_static_len ?a ?v) = _ => change (msk (set_static_len a v)) with (msk a)
  | |- msk (set_status ?a ?v) = _ => change (msk (set_status a v)) with (msk a)
  | |- msk (set_strategy ?a ?v) = _ => change (msk (set_strategy a v)) with (msk a)
  | |- msk (set_strm ?a ?v) = _ => change (msk (set_strm a v)) with (cs_msg v);
      cbn [cs_msg cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
           cset_data_type cset_adler cs_emit];
      lazymatch goal with |- cs_msg (ds_strm ?x) = _ => change (cs_msg (ds_strm x)) with (msk x) end
  | |- msk (set_strstart ?a ?v) = _ => change (msk (set_strstart a v)) with (msk a)
  | |- msk (set_sym_end ?a ?v) = _ => change (msk (set_sym_end a v)) with (msk a)
  | |- msk (set_sym_next ?a ?v) = _ => change (msk (set_sym_next a v)) with (msk a)
  | |- msk (set_w_bits ?a ?v) = _ => change (msk (set_w_bits a v)) with (msk a)
  | |- msk (set_w_mask ?a ?v) = _ => change (msk (set_w_mask a v)) with (msk a)
  | |- msk (set_window ?a ?v) = _ => change (msk (set_window a v)) with (msk a)
  | |- msk (set_window_size ?a ?v) = _ => change (msk (set_window_size a v)) with (msk a)
  | |- msk (set_wrap ?a ?v) = _ => change (msk (set_wrap a v)) with (msk a)
  | |- msk (put_byte ?a ?v) = _ => change (msk (put_byte a v)) with (msk a)
  | |- msk (putShortMSB ?a ?v) = _ => change (msk (putShortMSB a v)) with (msk a)
  | |- msk (set_tree_fc ?a ?v ?w) = _ => change (msk (set_tree_fc a v w)) with (msk a)
  | |- msk (set_tree_dl ?a ?v ?w) = _ => change (msk (set_tree_dl a v w)) with (msk a)
  | |- msk (set_max_code ?a ?v ?w) = _ => change (msk (set_max_code a v w)) with (msk a)
  | |- msk (sym_buf_set ?a ?v ?w) = _ => change (msk (sym_buf_set a v w)) with (msk a)
  | |- msk (set_Freq ?a ?v ?w ?x) = _ => change (msk (set_Freq a v w x)) with (msk a)
  | |- msk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_flush_block a x0 x1 x2))
  | |- msk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_stored_block a x0 x1 x2))
  | |- msk (tr_align ?a ) = _ => apply (eq_trans (msk_tr_align a ))
  | |- msk (flush_pending ?a ) = _ => apply (eq_trans (msk_flush_pending a ))
  | |- msk (bi_flush ?a ) = _ => apply (eq_trans (msk_bi_flush a ))
  | |- msk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (msk_tr_tally_lit a x0))
  | |- msk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_tr_tally_dist a x0 x1))
  | |- msk (match ?t with pair _ _ => _ end) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (fst (match ?t with pair _ _ => _ end)) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (if ?c then _ else _) = _ => destruct c
  | |- msk (fst (if ?c then _ else _)) = _ => destruct c
  | |- msk ?y = msk _ => is_var y; assumption
  end.
Ltac mskgoA := repeat mskgoA1.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma msk_insert_string : forall s str, msk (fst (insert_string s str)) = msk s.
Proof. intros. cbv beta delta [insert_string]. mskgoA. Qed.
Lemma msk_clear_hash : forall s, msk (clear_hash s) = msk s.
Proof. intros. cbv beta delta [clear_hash]. mskgoA. Qed.
Lemma msk_slide_hash : forall s, msk (slide_hash s) = msk s.
Proof. intros. cbv beta delta [slide_hash]. mskgoA. Qed.
Lemma msk_read_buf : forall s dst size, msk (fst (read_buf s dst size)) = msk s.
Proof.
  (* by hand: read_buf's stream is the second component of a pair the table does not follow *)
  intros s dst size. unfold read_buf. cbv zeta. destruct dst; cbv beta iota;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.
Lemma msk_fill_window_insert : forall f s str, msk (fill_window_insert f s str) = msk s.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|]. cbn [fill_window_insert].
  mskgoA; apply (eq_trans (IH _ _)); mskgoA.
Qed.

Ltac mskgoB1 :=
  lazymatch goal with
  | |- msk ?x = msk ?x => reflexivity
  | |- msk (let x := ?t in @?E x) = msk ?s0 =>
      first [ is_var t; change (msk (E t) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (E t) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (let x := ?t in @?E x)) = msk ?s0 =>
      first [ is_var t; change (msk (fst (E t)) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (fst (E t)) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (?a, ?b)) = _ => change (msk (fst (a, b))) with (msk a)
  | |- msk (set_bi_buf ?a ?v) = _ => change (msk (set_bi_buf a v)) with (msk a)
  | |- msk (set_bi_valid ?a ?v) = _ => change (msk (set_bi_valid a v)) with (msk a)
  | |- msk (set_bl_count ?a ?v) = _ => change (msk (set_bl_count a v)) with (msk a)
  | |- msk (set_bl_max_code ?a ?v) = _ => change (msk (set_bl_max_code a v)) with (msk a)
  | |- msk (set_bl_tree_dl ?a ?v) = _ => change (msk (set_bl_tree_dl a v)) with (msk a)
  | |- msk (set_bl_tree_fc ?a ?v) = _ => change (msk (set_bl_tree_fc a v)) with (msk a)
  | |- msk (set_block_start ?a ?v) = _ => change (msk (set_block_start a v)) with (msk a)
  | |- msk (set_d_max_code ?a ?v) = _ => change (msk (set_d_max_code a v)) with (msk a)
  | |- msk (set_depth ?a ?v) = _ => change (msk (set_depth a v)) with (msk a)
  | |- msk (set_dyn_dtree_dl ?a ?v) = _ => change (msk (set_dyn_dtree_dl a v)) with (msk a)
  | |- msk (set_dyn_dtree_fc ?a ?v) = _ => change (msk (set_dyn_dtree_fc a v)) with (msk a)
  | |- msk (set_dyn_ltree_dl ?a ?v) = _ => change (msk (set_dyn_ltree_dl a v)) with (msk a)
  | |- msk (set_dyn_ltree_fc ?a ?v) = _ => change (msk (set_dyn_ltree_fc a v)) with (msk a)
  | |- msk (set_good_match ?a ?v) = _ => change (msk (set_good_match a v)) with (msk a)
  | |- msk (set_gzhead ?a ?v) = _ => change (msk (set_gzhead a v)) with (msk a)
  | |- msk (set_gzindex ?a ?v) = _ => change (msk (set_gzindex a v)) with (msk a)
  | |- msk (set_hash_bits ?a ?v) = _ => change (msk (set_hash_bits a v)) with (msk a)
  | |- msk (set_hash_mask ?a ?v) = _ => change (msk (set_hash_mask a v)) with (msk a)
  | |- msk (set_hash_shift ?a ?v) = _ => change (msk (set_hash_shift a v)) with (msk a)
  | |- msk (set_head ?a ?v) = _ => change (msk (set_head a v)) with (msk a)
  | |- msk (set_heap ?a ?v) = _ => change (msk (set_heap a v)) with (msk a)
  | |- msk (set_heap_len ?a ?v) = _ => change (msk (set_heap_len a v)) with (msk a)
  | |- msk (set_heap_max ?a ?v) = _ => change (msk (set_heap_max a v)) with (msk a)
  | |- msk (set_high_water ?a ?v) = _ => change (msk (set_high_water a v)) with (msk a)
  | |- msk (set_ins_h ?a ?v) = _ => change (msk (set_ins_h a v)) with (msk a)
  | |- msk (set_insert ?a ?v) = _ => change (msk (set_insert a v)) with (msk a)
  | |- msk (set_l_max_code ?a ?v) = _ => change (msk (set_l_max_code a v)) with (msk a)
  | |- msk (set_last_flush ?a ?v) = _ => change (msk (set_last_flush a v)) with (msk a)
  | |- msk (set_level ?a ?v) = _ => change (msk (set_level a v)) with (msk a)
  | |- msk (set_lookahead ?a ?v) = _ => change (msk (set_lookahead a v)) with (msk a)
  | |- msk (set_match_available ?a ?v) = _ => change (msk (set_match_available a v)) with (msk a)
  | |- msk (set_match_length ?a ?v) = _ => change (msk (set_match_length a v)) with (msk a)
  | |- msk (set_match_start ?a ?v) = _ => change (msk (set_match_start a v)) with (msk a)
  | |- msk (set_matches ?a ?v) = _ => change (msk (set_matches a v)) with (msk a)
  | |- msk (set_max_chain_length ?a ?v) = _ => change (msk (set_max_chain_length a v)) with (msk a)
  | |- msk (set_max_lazy_match ?a ?v) = _ => change (msk (set_max_lazy_match a v)) with (msk a)
  | |- msk (set_method ?a ?v) = _ => change (msk (set_method a v)) with (msk a)
  | |- msk (set_nice_match ?a ?v) = _ => change (msk (set_nice_match a v)) with (msk a)
  | |- msk (set_opt_len ?a ?v) = _ => change (msk (set_opt_len a v)) with (msk a)
  | |- msk (set_pending ?a ?v) = _ => change (msk (set_pending a v)) with (msk a)
  | |- msk (set_pending_buf ?a ?v) = _ => change (msk (set_pending_buf a v)) with (msk a)
  | |- msk (set_pending_buf_size ?a ?v) = _ => change (msk (set_pending_buf_size a v)) with (msk a)
  | |- msk (set_pending_out ?a ?v) = _ => change (msk (set_pending_out a v)) with (msk a)
  | |- msk (set_prev ?a ?v) = _ => change (msk (set_prev a v)) with (msk a)
  | |- msk (set_slid ?a ?v) = _ => change (msk (set_slid a v)) with (msk a)
  | |- msk (set_prev_length ?a ?v) = _ => change (msk (set_prev_length a v)) with (msk a)
  | |- msk (set_prev_match ?a ?v) = _ => change (msk (set_prev_match a v)) with (msk a)
  | |- msk (set_static_len ?a ?v) = _ => change (msk (set_static_len a v)) with (msk a)
  | |- msk (set_status ?a ?v) = _ => change (msk (set_status a v)) with (msk a)
  | |- msk (set_strategy ?a ?v) = _ => change (msk (set_strategy a v)) with (msk a)
  | |- msk (set_strm ?a ?v) = _ => change (msk (set_strm a v)) with (cs_msg v);
      cbn [cs_msg cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
           cset_data_type cset_adler cs_emit];
      lazymatch goal with |- cs_msg (ds_strm ?x) = _ => change (cs_msg (ds_strm x)) with (msk x) end
  | |- msk (set_strstart ?a ?v) = _ => change (msk (set_strstart a v)) with (msk a)
  | |- msk (set_sym_end ?a ?v) = _ => change (msk (set_sym_end a v)) with (msk a)
  | |- msk (set_sym_next ?a ?v) = _ => change (msk (set_sym_next a v)) with (msk a)
  | |- msk (set_w_bits ?a ?v) = _ => change (msk (set_w_bits a v)) with (msk a)
  | |- msk (set_w_mask ?a ?v) = _ => change (msk (set_w_mask a v)) with (msk a)
  | |- msk (set_window ?a ?v) = _ => change (msk (set_window a v)) with (msk a)
  | |- msk (set_window_size ?a ?v) = _ => change (msk (set_window_size a v)) with (msk a)
  | |- msk (set_wrap ?a ?v) = _ => change (msk (set_wrap a v)) with (msk a)
  | |- msk (put_byte ?a ?v) = _ => change (msk (put_byte a v)) with (msk a)
  | |- msk (putShortMSB ?a ?v) = _ => change (msk (putShortMSB a v)) with (msk a)
  | |- msk (set_tree_fc ?a ?v ?w) = _ => change (msk (set_tree_fc a v w)) with (msk a)
  | |- msk (set_tree_dl ?a ?v ?w) = _ => change (msk (set_tree_dl a v w)) with (msk a)
  | |- msk (set_max_code ?a ?v ?w) = _ => change (msk (set_max_code a v w)) with (msk a)
  | |- msk (sym_buf_set ?a ?v ?w) = _ => change (msk (sym_buf_set a v w)) with (msk a)
  | |- msk (set_Freq ?a ?v ?w ?x) = _ => change (msk (set_Freq a v w x)) with (msk a)
  | |- msk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_flush_block a x0 x1 x2))
  | |- msk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_stored_block a x0 x1 x2))
  | |- msk (tr_align ?a ) = _ => apply (eq_trans (msk_tr_align a ))
  | |- msk (flush_pending ?a ) = _ => apply (eq_trans (msk_flush_pending a ))
  | |- msk (bi_flush ?a ) = _ => apply (eq_trans (msk_bi_flush a ))
  | |- msk (clear_hash ?a ) = _ => apply (eq_trans (msk_clear_hash a ))
  | |- msk (slide_hash ?a ) = _ => apply (eq_trans (msk_slide_hash a ))
  | |- msk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (msk_tr_tally_lit a x0))
  | |- msk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_tr_tally_dist a x0 x1))
  | |- msk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (msk_insert_string a x0))
  | |- msk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_read_buf a x0 x1))
  | |- msk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (msk_fill_window_insert fu a x0))
  | |- msk (match ?t with pair _ _ => _ end) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (fst (match ?t with pair _ _ => _ end)) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (if ?c then _ else _) = _ => destruct c
  | |- msk (fst (if ?c then _ else _)) = _ => destruct c
  | |- msk ?y = msk _ => is_var y; assumption
  end.
Ltac mskgoB := repeat mskgoB1.

Lemma msk_fill_window_body : forall s wsize, msk (fst (fill_window_body s wsize)) = msk s.
Proof. intros. cbv beta delta [fill_window_body]. mskgoB. Qed.
Lemma msk_fill_window_loop : forall f s wsize, msk (fill_window_loop f s wsize) = msk s.
Proof.
  induction f as [|f IH]; intros s wsize; [reflexivity|]. cbn [fill_window_loop].
  pose proof (msk_fill_window_body s wsize) as X. destruct (fill_window_body s wsize) as [s1 b]. cbn [fst] in X.
  destruct b; [exact X|]. destruct (_ && _); [rewrite IH|]; exact X.
Qed.
Lemma msk_fill_window_high : forall s, msk (fill_window_high s) = msk s.
Proof. intros. cbv beta delta [fill_window_high]. mskgoB. Qed.
Lemma msk_fill_window : forall s, msk (fill_window s) = msk s.
Proof. intros. cbv beta delta [fill_window]. cbv zeta. rewrite msk_fill_window_high. apply msk_fill_window_loop. Qed.
Lemma msk_longest_match_body : forall s a b c d e f g,
  msk (fst (fst (fst (fst (fst (fst (longest_match_body s a b c d e f g))))))) = msk s.
Proof.
  intros. cbv beta delta [longest_match_body]. cbv zeta.
  repeat (first [ reflexivity | match goal with |- context [if ?c then _ else _] => destruct c end ]; cbn [fst snd]).
Qed.
Lemma msk_longest_match_loop : forall fuel s a b c d e f g, msk (fst (longest_match_loop fuel s a b c d e f g)) = msk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [longest_match_loop].
  pose proof (msk_longest_match_body s a b c d e f g) as X.
  destruct (longest_match_body s a b c d e f g) as [[[[[[s1 x1] x2] x3] x4] x5] cont]. cbn [fst] in X.
  destruct cont; [rewrite IH|]; exact X.
Qed.
Lemma msk_longest_match : forall s cur, msk (fst (longest_match s cur)) = msk s.
Proof.
  intros. cbv beta delta [longest_match]. cbv zeta.
  match goal with |- context [lm_trips ?m s cur ?a ?b ?c ?d ?e ?f] => destruct (lm_trips_loop m s cur a b c d e f) as [?fuel ->] end.
  match goal with |- context [longest_match_loop ?n s cur ?a ?b ?c ?d ?e ?f] =>
    pose proof (msk_longest_match_loop n s cur a b c d e f) as X; destruct (longest_match_loop n s cur a b c d e f) as [s1 bl] end.
  cbn [fst] in X. destruct (_ <=? _); exact X.
Qed.
Lemma msk_flush_block_only : forall s last, msk (flush_block_only s last) = msk s.
Proof. intros. cbv beta delta [flush_block_only]. mskgoB. Qed.

Ltac mskgoC1 :=
  lazymatch goal with
  | |- msk ?x = msk ?x => reflexivity
  | |- msk (let x := ?t in @?E x) = msk ?s0 =>
      first [ is_var t; change (msk (E t) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (E t) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (let x := ?t in @?E x)) = msk ?s0 =>
      first [ is_var t; change (msk (fst (E t)) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (fst (E t)) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (?a, ?b)) = _ => change (msk (fst (a, b))) with (msk a)
  | |- msk (set_bi_buf ?a ?v) = _ => change (msk (set_bi_buf a v)) with (msk a)
  | |- msk (set_bi_valid ?a ?v) = _ => change (msk (set_bi_valid a v)) with (msk a)
  | |- msk (set_bl_count ?a ?v) = _ => change (msk (set_bl_count a v)) with (msk a)
  | |- msk (set_bl_max_code ?a ?v) = _ => change (msk (set_bl_max_code a v)) with (msk a)
  | |- msk (set_bl_tree_dl ?a ?v) = _ => change (msk (set_bl_tree_dl a v)) with (msk a)
  | |- msk (set_bl_tree_fc ?a ?v) = _ => change (msk (set_bl_tree_fc a v)) with (msk a)
  | |- msk (set_block_start ?a ?v) = _ => change (msk (set_block_start a v)) with (msk a)
  | |- msk (set_d_max_code ?a ?v) = _ => change (msk (set_d_max_code a v)) with (msk a)
  | |- msk (set_depth ?a ?v) = _ => change (msk (set_depth a v)) with (msk a)
  | |- msk (set_dyn_dtree_dl ?a ?v) = _ => change (msk (set_dyn_dtree_dl a v)) with (msk a)
  | |- msk (set_dyn_dtree_fc ?a ?v) = _ => change (msk (set_dyn_dtree_fc a v)) with (msk a)
  | |- msk (set_dyn_ltree_dl ?a ?v) = _ => change (msk (set_dyn_ltree_dl a v)) with (msk a)
  | |- msk (set_dyn_ltree_fc ?a ?v) = _ => change (msk (set_dyn_ltree_fc a v)) with (msk a)
  | |- msk (set_good_match ?a ?v) = _ => change (msk (set_good_match a v)) with (msk a)
  | |- msk (set_gzhead ?a ?v) = _ => change (msk (set_gzhead a v)) with (msk a)
  | |- msk (set_gzindex ?a ?v) = _ => change (msk (set_gzindex a v)) with (msk a)
  | |- msk (set_hash_bits ?a ?v) = _ => change (msk (set_hash_bits a v)) with (msk a)
  | |- msk (set_hash_mask ?a ?v) = _ => change (msk (set_hash_mask a v)) with (msk a)
  | |- msk (set_hash_shift ?a ?v) = _ => change (msk (set_hash_shift a v)) with (msk a)
  | |- msk (set_head ?a ?v) = _ => change (msk (set_head a v)) with (msk a)
  | |- msk (set_heap ?a ?v) = _ => change (msk (set_heap a v)) with (msk a)
  | |- msk (set_heap_len ?a ?v) = _ => change (msk (set_heap_len a v)) with (msk a)
  | |- msk (set_heap_max ?a ?v) = _ => change (msk (set_heap_max a v)) with (msk a)
  | |- msk (set_high_water ?a ?v) = _ => change (msk (set_high_water a v)) with (msk a)
  | |- msk (set_ins_h ?a ?v) = _ => change (msk (set_ins_h a v)) with (msk a)
  | |- msk (set_insert ?a ?v) = _ => change (msk (set_insert a v)) with (msk a)
  | |- msk (set_l_max_code ?a ?v) = _ => change (msk (set_l_max_code a v)) with (msk a)
  | |- msk (set_last_flush ?a ?v) = _ => change (msk (set_last_flush a v)) with (msk a)
  | |- msk (set_level ?a ?v) = _ => change (msk (set_level a v)) with (msk a)
  | |- msk (set_lookahead ?a ?v) = _ => change (msk (set_lookahead a v)) with (msk a)
  | |- msk (set_match_available ?a ?v) = _ => change (msk (set_match_available a v)) with (msk a)
  | |- msk (set_match_length ?a ?v) = _ => change (msk (set_match_length a v)) with (msk a)
  | |- msk (set_match_start ?a ?v) = _ => change (msk (set_match_start a v)) with (msk a)
  | |- msk (set_matches ?a ?v) = _ => change (msk (set_matches a v)) with (msk a)
  | |- msk (set_max_chain_length ?a ?v) = _ => change (msk (set_max_chain_length a v)) with (msk a)
  | |- msk (set_max_lazy_match ?a ?v) = _ => change (msk (set_max_lazy_match a v)) with (msk a)
  | |- msk (set_method ?a ?v) = _ => change (msk (set_method a v)) with (msk a)
  | |- msk (set_nice_match ?a ?v) = _ => change (msk (set_nice_match a v)) with (msk a)
  | |- msk (set_opt_len ?a ?v) = _ => change (msk (set_opt_len a v)) with (msk a)
  | |- msk (set_pending ?a ?v) = _ => change (msk (set_pending a v)) with (msk a)
  | |- msk (set_pending_buf ?a ?v) = _ => change (msk (set_pending_buf a v)) with (msk a)
  | |- msk (set_pending_buf_size ?a ?v) = _ => change (msk (set_pending_buf_size a v)) with (msk a)
  | |- msk (set_pending_out ?a ?v) = _ => change (msk (set_pending_out a v)) with (msk a)
  | |- msk (set_prev ?a ?v) = _ => change (msk (set_prev a v)) with (msk a)
  | |- msk (set_slid ?a ?v) = _ => change (msk (set_slid a v)) with (msk a)
  | |- msk (set_prev_length ?a ?v) = _ => change (msk (set_prev_length a v)) with (msk a)
  | |- msk (set_prev_match ?a ?v) = _ => change (msk (set_prev_match a v)) with (msk a)
  | |- msk (set_static_len ?a ?v) = _ => change (msk (set_static_len a v)) with (msk a)
  | |- msk (set_status ?a ?v) = _ => change (msk (set_status a v)) with (msk a)
  | |- msk (set_strategy ?a ?v) = _ => change (msk (set_strategy a v)) with (msk a)
  | |- msk (set_strm ?a ?v) = _ => change (msk (set_strm a v)) with (cs_msg v);
      cbn [cs_msg cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
           cset_data_type cset_adler cs_emit];
      lazymatch goal with |- cs_msg (ds_strm ?x) = _ => change (cs_msg (ds_strm x)) with (msk x) end
  | |- msk (set_strstart ?a ?v) = _ => change (msk (set_strstart a v)) with (msk a)
  | |- msk (set_sym_end ?a ?v) = _ => change (msk (set_sym_end a v)) with (msk a)
  | |- msk (set_sym_next ?a ?v) = _ => change (msk (set_sym_next a v)) with (msk a)
  | |- msk (set_w_bits ?a ?v) = _ => change (msk (set_w_bits a v)) with (msk a)
  | |- msk (set_w_mask ?a ?v) = _ => change (msk (set_w_mask a v)) with (msk a)
  | |- msk (set_window ?a ?v) = _ => change (msk (set_window a v)) with (msk a)
  | |- msk (set_window_size ?a ?v) = _ => change (msk (set_window_size a v)) with (msk a)
  | |- msk (set_wrap ?a ?v) = _ => change (msk (set_wrap a v)) with (msk a)
  | |- msk (put_byte ?a ?v) = _ => change (msk (put_byte a v)) with (msk a)
  | |- msk (putShortMSB ?a ?v) = _ => change (msk (putShortMSB a v)) with (msk a)
  | |- msk (set_tree_fc ?a ?v ?w) = _ => change (msk (set_tree_fc a v w)) with (msk a)
  | |- msk (set_tree_dl ?a ?v ?w) = _ => change (msk (set_tree_dl a v w)) with (msk a)
  | |- msk (set_max_code ?a ?v ?w) = _ => change (msk (set_max_code a v w)) with (msk a)
  | |- msk (sym_buf_set ?a ?v ?w) = _ => change (msk (sym_buf_set a v w)) with (msk a)
  | |- msk (set_Freq ?a ?v ?w ?x) = _ => change (msk (set_Freq a v w x)) with (msk a)
  | |- msk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_flush_block a x0 x1 x2))
  | |- msk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_stored_block a x0 x1 x2))
  | |- msk (tr_align ?a ) = _ => apply (eq_trans (msk_tr_align a ))
  | |- msk (flush_pending ?a ) = _ => apply (eq_trans (msk_flush_pending a ))
  | |- msk (bi_flush ?a ) = _ => apply (eq_trans (msk_bi_flush a ))
  | |- msk (clear_hash ?a ) = _ => apply (eq_trans (msk_clear_hash a ))
  | |- msk (slide_hash ?a ) = _ => apply (eq_trans (msk_slide_hash a ))
  | |- msk (fill_window ?a ) = _ => apply (eq_trans (msk_fill_window a ))
  | |- msk (flush_block_only ?a ?x0) = _ => apply (eq_trans (msk_flush_block_only a x0))
  | |- msk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (msk_tr_tally_lit a x0))
  | |- msk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_tr_tally_dist a x0 x1))
  | |- msk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (msk_insert_string a x0))
  | |- msk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_read_buf a x0 x1))
  | |- msk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (msk_longest_match a x0))
  | |- msk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (msk_fill_window_insert fu a x0))
  | |- msk (match ?t with pair _ _ => _ end) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (fst (match ?t with pair _ _ => _ end)) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (if ?c then _ else _) = _ => destruct c
  | |- msk (fst (if ?c then _ else _)) = _ => destruct c
  | |- msk ?y = msk _ => is_var y; assumption
  end.
Ltac mskgoC := repeat mskgoC1.

Lemma msk_flush_block : forall s last, msk (fst (flush_block s last)) = msk s.
Proof. intros. cbv beta delta [flush_block]. mskgoC. Qed.
Lemma msk_deflate_tail : forall s flush, msk (fst (deflate_tail s flush)) = msk s.
Proof. intros. cbv beta delta [deflate_tail]. mskgoC; apply (eq_trans (msk_flush_block _ _)); mskgoC. Qed.

Ltac mskgoD1 :=
  lazymatch goal with
  | |- msk ?x = msk ?x => reflexivity
  | |- msk (let x := ?t in @?E x) = msk ?s0 =>
      first [ is_var t; change (msk (E t) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (E t) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (let x := ?t in @?E x)) = msk ?s0 =>
      first [ is_var t; change (msk (fst (E t)) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (fst (E t)) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (?a, ?b)) = _ => change (msk (fst (a, b))) with (msk a)
  | |- msk (set_bi_buf ?a ?v) = _ => change (msk (set_bi_buf a v)) with (msk a)
  | |- msk (set_bi_valid ?a ?v) = _ => change (msk (set_bi_valid a v)) with (msk a)
  | |- msk (set_bl_count ?a ?v) = _ => change (msk (set_bl_count a v)) with (msk a)
  | |- msk (set_bl_max_code ?a ?v) = _ => change (msk (set_bl_max_code a v)) with (msk a)
  | |- msk (set_bl_tree_dl ?a ?v) = _ => change (msk (set_bl_tree_dl a v)) with (msk a)
  | |- msk (set_bl_tree_fc ?a ?v) = _ => change (msk (set_bl_tree_fc a v)) with (msk a)
  | |- msk (set_block_start ?a ?v) = _ => change (msk (set_block_start a v)) with (msk a)
  | |- msk (set_d_max_code ?a ?v) = _ => change (msk (set_d_max_code a v)) with (msk a)
  | |- msk (set_depth ?a ?v) = _ => change (msk (set_depth a v)) with (msk a)
  | |- msk (set_dyn_dtree_dl ?a ?v) = _ => change (msk (set_dyn_dtree_dl a v)) with (msk a)
  | |- msk (set_dyn_dtree_fc ?a ?v) = _ => change (msk (set_dyn_dtree_fc a v)) with (msk a)
  | |- msk (set_dyn_ltree_dl ?a ?v) = _ => change (msk (set_dyn_ltree_dl a v)) with (msk a)
  | |- msk (set_dyn_ltree_fc ?a ?v) = _ => change (msk (set_dyn_ltree_fc a v)) with (msk a)
  | |- msk (set_good_match ?a ?v) = _ => change (msk (set_good_match a v)) with (msk a)
  | |- msk (set_gzhead ?a ?v) = _ => change (msk (set_gzhead a v)) with (msk a)
  | |- msk (set_gzindex ?a ?v) = _ => change (msk (set_gzindex a v)) with (msk a)
  | |- msk (set_hash_bits ?a ?v) = _ => change (msk (set_hash_bits a v)) with (msk a)
  | |- msk (set_hash_mask ?a ?v) = _ => change (msk (set_hash_mask a v)) with (msk a)
  | |- msk (set_hash_shift ?a ?v) = _ => change (msk (set_hash_shift a v)) with (msk a)
  | |- msk (set_head ?a ?v) = _ => change (msk (set_head a v)) with (msk a)
  | |- msk (set_heap ?a ?v) = _ => change (msk (set_heap a v)) with (msk a)
  | |- msk (set_heap_len ?a ?v) = _ => change (msk (set_heap_len a v)) with (msk a)
  | |- msk (set_heap_max ?a ?v) = _ => change (msk (set_heap_max a v)) with (msk a)
  | |- msk (set_high_water ?a ?v) = _ => change (msk (set_high_water a v)) with (msk a)
  | |- msk (set_ins_h ?a ?v) = _ => change (msk (set_ins_h a v)) with (msk a)
  | |- msk (set_insert ?a ?v) = _ => change (msk (set_insert a v)) with (msk a)
  | |- msk (set_l_max_code ?a ?v) = _ => change (msk (set_l_max_code a v)) with (msk a)
  | |- msk (set_last_flush ?a ?v) = _ => change (msk (set_last_flush a v)) with (msk a)
  | |- msk (set_level ?a ?v) = _ => change (msk (set_level a v)) with (msk a)
  | |- msk (set_lookahead ?a ?v) = _ => change (msk (set_lookahead a v)) with (msk a)
  | |- msk (set_match_available ?a ?v) = _ => change (msk (set_match_available a v)) with (msk a)
  | |- msk (set_match_length ?a ?v) = _ => change (msk (set_match_length a v)) with (msk a)
  | |- msk (set_match_start ?a ?v) = _ => change (msk (set_match_start a v)) with (msk a)
  | |- msk (set_matches ?a ?v) = _ => change (msk (set_matches a v)) with (msk a)
  | |- msk (set_max_chain_length ?a ?v) = _ => change (msk (set_max_chain_length a v)) with (msk a)
  | |- msk (set_max_lazy_match ?a ?v) = _ => change (msk (set_max_lazy_match a v)) with (msk a)
  | |- msk (set_method ?a ?v) = _ => change (msk (set_method a v)) with (msk a)
  | |- msk (set_nice_match ?a ?v) = _ => change (msk (set_nice_match a v)) with (msk a)
  | |- msk (set_opt_len ?a ?v) = _ => change (msk (set_opt_len a v)) with (msk a)
  | |- msk (set_pending ?a ?v) = _ => change (msk (set_pending a v)) with (msk a)
  | |- msk (set_pending_buf ?a ?v) = _ => change (msk (set_pending_buf a v)) with (msk a)
  | |- msk (set_pending_buf_size ?a ?v) = _ => change (msk (set_pending_buf_size a v)) with (msk a)
  | |- msk (set_pending_out ?a ?v) = _ => change (msk (set_pending_out a v)) with (msk a)
  | |- msk (set_prev ?a ?v) = _ => change (msk (set_prev a v)) with (msk a)
  | |- msk (set_slid ?a ?v) = _ => change (msk (set_slid a v)) with (msk a)
  | |- msk (set_prev_length ?a ?v) = _ => change (msk (set_prev_length a v)) with (msk a)
  | |- msk (set_prev_match ?a ?v) = _ => change (msk (set_prev_match a v)) with (msk a)
  | |- msk (set_static_len ?a ?v) = _ => change (msk (set_static_len a v)) with (msk a)
  | |- msk (set_status ?a ?v) = _ => change (msk (set_status a v)) with (msk a)
  | |- msk (set_strategy ?a ?v) = _ => change (msk (set_strategy a v)) with (msk a)
  | |- msk (set_strm ?a ?v) = _ => change (msk (set_strm a v)) with (cs_msg v);
      cbn [cs_msg cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
           cset_data_type cset_adler cs_emit];
      lazymatch goal with |- cs_msg (ds_strm ?x) = _ => change (cs_msg (ds_strm x)) with (msk x) end
  | |- msk (set_strstart ?a ?v) = _ => change (msk (set_strstart a v)) with (msk a)
  | |- msk (set_sym_end ?a ?v) = _ => change (msk (set_sym_end a v)) with (msk a)
  | |- msk (set_sym_next ?a ?v) = _ => change (msk (set_sym_next a v)) with (msk a)
  | |- msk (set_w_bits ?a ?v) = _ => change (msk (set_w_bits a v)) with (msk a)
  | |- msk (set_w_mask ?a ?v) = _ => change (msk (set_w_mask a v)) with (msk a)
  | |- msk (set_window ?a ?v) = _ => change (msk (set_window a v)) with (msk a)
  | |- msk (set_window_size ?a ?v) = _ => change (msk (set_window_size a v)) with (msk a)
  | |- msk (set_wrap ?a ?v) = _ => change (msk (set_wrap a v)) with (msk a)
  | |- msk (put_byte ?a ?v) = _ => change (msk (put_byte a v)) with (msk a)
  | |- msk (putShortMSB ?a ?v) = _ => change (msk (putShortMSB a v)) with (msk a)
  | |- msk (set_tree_fc ?a ?v ?w) = _ => change (msk (set_tree_fc a v w)) with (msk a)
  | |- msk (set_tree_dl ?a ?v ?w) = _ => change (msk (set_tree_dl a v w)) with (msk a)
  | |- msk (set_max_code ?a ?v ?w) = _ => change (msk (set_max_code a v w)) with (msk a)
  | |- msk (sym_buf_set ?a ?v ?w) = _ => change (msk (sym_buf_set a v w)) with (msk a)
  | |- msk (set_Freq ?a ?v ?w ?x) = _ => change (msk (set_Freq a v w x)) with (msk a)
  | |- msk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_flush_block a x0 x1 x2))
  | |- msk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_stored_block a x0 x1 x2))
  | |- msk (tr_align ?a ) = _ => apply (eq_trans (msk_tr_align a ))
  | |- msk (flush_pending ?a ) = _ => apply (eq_trans (msk_flush_pending a ))
  | |- msk (bi_flush ?a ) = _ => apply (eq_trans (msk_bi_flush a ))
  | |- msk (clear_hash ?a ) = _ => apply (eq_trans (msk_clear_hash a ))
  | |- msk (slide_hash ?a ) = _ => apply (eq_trans (msk_slide_hash a ))
  | |- msk (fill_window ?a ) = _ => apply (eq_trans (msk_fill_window a ))
  | |- msk (flush_block_only ?a ?x0) = _ => apply (eq_trans (msk_flush_block_only a x0))
  | |- msk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (msk_tr_tally_lit a x0))
  | |- msk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_tr_tally_dist a x0 x1))
  | |- msk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (msk_insert_string a x0))
  | |- msk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_read_buf a x0 x1))
  | |- msk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (msk_longest_match a x0))
  | |- msk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (msk_fill_window_insert fu a x0))
  | |- msk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (msk_flush_block a x0))
  | |- msk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (msk_deflate_tail a x0))
  | |- msk (match ?t with pair _ _ => _ end) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (fst (match ?t with pair _ _ => _ end)) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (if ?c then _ else _) = _ => destruct c
  | |- msk (fst (if ?c then _ else _)) = _ => destruct c
  | |- msk ?y = msk _ => is_var y; assumption
  end.
Ltac mskgoD := repeat mskgoD1.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma msk_deflate_stored_body : forall s flush mb, msk (fst (fst (deflate_stored_body s flush mb))) = msk s.
Proof.
  intros. cbv beta delta [deflate_stored_body].
  (* [comment removed for export] *)
  repeat (mskgoD1
          || lazymatch goal with
             | |- msk (fst (fst (?a, ?b, ?c))) = _ => change (msk (fst (fst (a, b, c)))) with (msk a)
             | |- msk (fst (fst (if ?c then _ else _))) = _ => destruct c
             | |- msk (fst (fst (let x := ?t in @?E x))) = msk ?s0 =>
                 first [ is_var t; change (msk (fst (fst (E t))) = msk s0); cbv beta
                       | lazymatch type of t with
                         | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
                         | cstrm => change (msk (fst (fst (E t))) = msk s0); cbv beta
                         | _ => generalize t; let y := fresh "v" in intros y
                         end ]
             | |- msk (fst (fst (match ?t with pair _ _ => _ end))) = msk ?s0 =>
                 let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
             end).
Qed.
Lemma msk_deflate_stored_loop : forall fuel s flush mb, msk (fst (deflate_stored_loop fuel s flush mb)) = msk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_stored_loop].
  pose proof (msk_deflate_stored_body s flush mb) as X. destruct (deflate_stored_body s flush mb) as [[s1 last] broke]. cbn [fst] in X.
  destruct broke; [exact X|]. destruct (last =? 0); [rewrite IH|]; exact X.
Qed.
Lemma msk_deflate_stored_used : forall s used, msk (deflate_stored_used s used) = msk s.
Proof. intros. cbv beta delta [deflate_stored_used]. mskgoD. Qed.
Lemma msk_deflate_stored_fin : forall s flush, msk (fst (deflate_stored_fin s flush)) = msk s.
Proof. intros. cbv beta delta [deflate_stored_fin]. mskgoD. Qed.
Lemma msk_deflate_stored_slide : forall s hv, msk (fst (deflate_stored_slide s hv)) = msk s.
Proof. intros. cbv beta delta [deflate_stored_slide]. mskgoD. Qed.

Ltac mskgoE1 :=
  lazymatch goal with
  | |- msk ?x = msk ?x => reflexivity
  | |- msk (let x := ?t in @?E x) = msk ?s0 =>
      first [ is_var t; change (msk (E t) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (E t) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (let x := ?t in @?E x)) = msk ?s0 =>
      first [ is_var t; change (msk (fst (E t)) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (fst (E t)) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (?a, ?b)) = _ => change (msk (fst (a, b))) with (msk a)
  | |- msk (set_bi_buf ?a ?v) = _ => change (msk (set_bi_buf a v)) with (msk a)
  | |- msk (set_bi_valid ?a ?v) = _ => change (msk (set_bi_valid a v)) with (msk a)
  | |- msk (set_bl_count ?a ?v) = _ => change (msk (set_bl_count a v)) with (msk a)
  | |- msk (set_bl_max_code ?a ?v) = _ => change (msk (set_bl_max_code a v)) with (msk a)
  | |- msk (set_bl_tree_dl ?a ?v) = _ => change (msk (set_bl_tree_dl a v)) with (msk a)
  | |- msk (set_bl_tree_fc ?a ?v) = _ => change (msk (set_bl_tree_fc a v)) with (msk a)
  | |- msk (set_block_start ?a ?v) = _ => change (msk (set_block_start a v)) with (msk a)
  | |- msk (set_d_max_code ?a ?v) = _ => change (msk (set_d_max_code a v)) with (msk a)
  | |- msk (set_depth ?a ?v) = _ => change (msk (set_depth a v)) with (msk a)
  | |- msk (set_dyn_dtree_dl ?a ?v) = _ => change (msk (set_dyn_dtree_dl a v)) with (msk a)
  | |- msk (set_dyn_dtree_fc ?a ?v) = _ => change (msk (set_dyn_dtree_fc a v)) with (msk a)
  | |- msk (set_dyn_ltree_dl ?a ?v) = _ => change (msk (set_dyn_ltree_dl a v)) with (msk a)
  | |- msk (set_dyn_ltree_fc ?a ?v) = _ => change (msk (set_dyn_ltree_fc a v)) with (msk a)
  | |- msk (set_good_match ?a ?v) = _ => change (msk (set_good_match a v)) with (msk a)
  | |- msk (set_gzhead ?a ?v) = _ => change (msk (set_gzhead a v)) with (msk a)
  | |- msk (set_gzindex ?a ?v) = _ => change (msk (set_gzindex a v)) with (msk a)
  | |- msk (set_hash_bits ?a ?v) = _ => change (msk (set_hash_bits a v)) with (msk a)
  | |- msk (set_hash_mask ?a ?v) = _ => change (msk (set_hash_mask a v)) with (msk a)
  | |- msk (set_hash_shift ?a ?v) = _ => change (msk (set_hash_shift a v)) with (msk a)
  | |- msk (set_head ?a ?v) = _ => change (msk (set_head a v)) with (msk a)
  | |- msk (set_heap ?a ?v) = _ => change (msk (set_heap a v)) with (msk a)
  | |- msk (set_heap_len ?a ?v) = _ => change (msk (set_heap_len a v)) with (msk a)
  | |- msk (set_heap_max ?a ?v) = _ => change (msk (set_heap_max a v)) with (msk a)
  | |- msk (set_high_water ?a ?v) = _ => change (msk (set_high_water a v)) with (msk a)
  | |- msk (set_ins_h ?a ?v) = _ => change (msk (set_ins_h a v)) with (msk a)
  | |- msk (set_insert ?a ?v) = _ => change (msk (set_insert a v)) with (msk a)
  | |- msk (set_l_max_code ?a ?v) = _ => change (msk (set_l_max_code a v)) with (msk a)
  | |- msk (set_last_flush ?a ?v) = _ => change (msk (set_last_flush a v)) with (msk a)
  | |- msk (set_level ?a ?v) = _ => change (msk (set_level a v)) with (msk a)
  | |- msk (set_lookahead ?a ?v) = _ => change (msk (set_lookahead a v)) with (msk a)
  | |- msk (set_match_available ?a ?v) = _ => change (msk (set_match_available a v)) with (msk a)
  | |- msk (set_match_length ?a ?v) = _ => change (msk (set_match_length a v)) with (msk a)
  | |- msk (set_match_start ?a ?v) = _ => change (msk (set_match_start a v)) with (msk a)
  | |- msk (set_matches ?a ?v) = _ => change (msk (set_matches a v)) with (msk a)
  | |- msk (set_max_chain_length ?a ?v) = _ => change (msk (set_max_chain_length a v)) with (msk a)
  | |- msk (set_max_lazy_match ?a ?v) = _ => change (msk (set_max_lazy_match a v)) with (msk a)
  | |- msk (set_method ?a ?v) = _ => change (msk (set_method a v)) with (msk a)
  | |- msk (set_nice_match ?a ?v) = _ => change (msk (set_nice_match a v)) with (msk a)
  | |- msk (set_opt_len ?a ?v) = _ => change (msk (set_opt_len a v)) with (msk a)
  | |- msk (set_pending ?a ?v) = _ => change (msk (set_pending a v)) with (msk a)
  | |- msk (set_pending_buf ?a ?v) = _ => change (msk (set_pending_buf a v)) with (msk a)
  | |- msk (set_pending_buf_size ?a ?v) = _ => change (msk (set_pending_buf_size a v)) with (msk a)
  | |- msk (set_pending_out ?a ?v) = _ => change (msk (set_pending_out a v)) with (msk a)
  | |- msk (set_prev ?a ?v) = _ => change (msk (set_prev a v)) with (msk a)
  | |- msk (set_slid ?a ?v) = _ => change (msk (set_slid a v)) with (msk a)
  | |- msk (set_prev_length ?a ?v) = _ => change (msk (set_prev_length a v)) with (msk a)
  | |- msk (set_prev_match ?a ?v) = _ => change (msk (set_prev_match a v)) with (msk a)
  | |- msk (set_static_len ?a ?v) = _ => change (msk (set_static_len a v)) with (msk a)
  | |- msk (set_status ?a ?v) = _ => change (msk (set_status a v)) with (msk a)
  | |- msk (set_strategy ?a ?v) = _ => change (msk (set_strategy a v)) with (msk a)
  | |- msk (set_strm ?a ?v) = _ => change (msk (set_strm a v)) with (cs_msg v);
      cbn [cs_msg cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
           cset_data_type cset_adler cs_emit];
      lazymatch goal with |- cs_msg (ds_strm ?x) = _ => change (cs_msg (ds_strm x)) with (msk x) end
  | |- msk (set_strstart ?a ?v) = _ => change (msk (set_strstart a v)) with (msk a)
  | |- msk (set_sym_end ?a ?v) = _ => change (msk (set_sym_end a v)) with (msk a)
  | |- msk (set_sym_next ?a ?v) = _ => change (msk (set_sym_next a v)) with (msk a)
  | |- msk (set_w_bits ?a ?v) = _ => change (msk (set_w_bits a v)) with (msk a)
  | |- msk (set_w_mask ?a ?v) = _ => change (msk (set_w_mask a v)) with (msk a)
  | |- msk (set_window ?a ?v) = _ => change (msk (set_window a v)) with (msk a)
  | |- msk (set_window_size ?a ?v) = _ => change (msk (set_window_size a v)) with (msk a)
  | |- msk (set_wrap ?a ?v) = _ => change (msk (set_wrap a v)) with (msk a)
  | |- msk (put_byte ?a ?v) = _ => change (msk (put_byte a v)) with (msk a)
  | |- msk (putShortMSB ?a ?v) = _ => change (msk (putShortMSB a v)) with (msk a)
  | |- msk (set_tree_fc ?a ?v ?w) = _ => change (msk (set_tree_fc a v w)) with (msk a)
  | |- msk (set_tree_dl ?a ?v ?w) = _ => change (msk (set_tree_dl a v w)) with (msk a)
  | |- msk (set_max_code ?a ?v ?w) = _ => change (msk (set_max_code a v w)) with (msk a)
  | |- msk (sym_buf_set ?a ?v ?w) = _ => change (msk (sym_buf_set a v w)) with (msk a)
  | |- msk (set_Freq ?a ?v ?w ?x) = _ => change (msk (set_Freq a v w x)) with (msk a)
  | |- msk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_flush_block a x0 x1 x2))
  | |- msk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_stored_block a x0 x1 x2))
  | |- msk (tr_align ?a ) = _ => apply (eq_trans (msk_tr_align a ))
  | |- msk (flush_pending ?a ) = _ => apply (eq_trans (msk_flush_pending a ))
  | |- msk (bi_flush ?a ) = _ => apply (eq_trans (msk_bi_flush a ))
  | |- msk (clear_hash ?a ) = _ => apply (eq_trans (msk_clear_hash a ))
  | |- msk (slide_hash ?a ) = _ => apply (eq_trans (msk_slide_hash a ))
  | |- msk (fill_window ?a ) = _ => apply (eq_trans (msk_fill_window a ))
  | |- msk (flush_block_only ?a ?x0) = _ => apply (eq_trans (msk_flush_block_only a x0))
  | |- msk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (msk_tr_tally_lit a x0))
  | |- msk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_tr_tally_dist a x0 x1))
  | |- msk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (msk_insert_string a x0))
  | |- msk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_read_buf a x0 x1))
  | |- msk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (msk_longest_match a x0))
  | |- msk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (msk_fill_window_insert fu a x0))
  | |- msk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (msk_flush_block a x0))
  | |- msk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (msk_deflate_tail a x0))
  | |- msk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (msk_deflate_stored_used a x0))
  | |- msk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (msk_deflate_stored_fin a x0))
  | |- msk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (msk_deflate_stored_slide a x0))
  | |- msk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_deflate_stored_loop fu a x0 x1))
  | |- msk (match ?t with pair _ _ => _ end) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (fst (match ?t with pair _ _ => _ end)) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (if ?c then _ else _) = _ => destruct c
  | |- msk (fst (if ?c then _ else _)) = _ => destruct c
  | |- msk ?y = msk _ => is_var y; assumption
  end.
Ltac mskgoE := repeat mskgoE1.

Lemma msk_deflate_stored_mid : forall s flush, msk (fst (deflate_stored_mid s flush)) = msk s.
Proof. intros. cbv beta delta [deflate_stored_mid]. mskgoE. Qed.
Lemma msk_deflate_stored : forall s flush, msk (fst (deflate_stored s flush)) = msk s.
Proof.
  intros. cbv beta delta [deflate_stored]. mskgoE; apply (eq_trans (msk_deflate_stored_mid _ _)); mskgoE.
Qed.

Lemma msk_deflate_fast_insert : forall f s, msk (deflate_fast_insert f s) = msk s.
Proof.
  induction f as [|f IH]; intros s; [reflexivity|]. cbn [deflate_fast_insert].
  mskgoE; apply (eq_trans (IH _)); mskgoE.
Qed.
Lemma msk_deflate_slow_insert : forall f s mi, msk (deflate_slow_insert f s mi) = msk s.
Proof.
  induction f as [|f IH]; intros s mi; [reflexivity|]. cbn [deflate_slow_insert].
  mskgoE; apply (eq_trans (IH _ _)); mskgoE.
Qed.

Ltac mskgoF1 :=
  lazymatch goal with
  | |- msk ?x = msk ?x => reflexivity
  | |- msk (let x := ?t in @?E x) = msk ?s0 =>
      first [ is_var t; change (msk (E t) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (E t) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (let x := ?t in @?E x)) = msk ?s0 =>
      first [ is_var t; change (msk (fst (E t)) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (fst (E t)) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (?a, ?b)) = _ => change (msk (fst (a, b))) with (msk a)
  | |- msk (set_bi_buf ?a ?v) = _ => change (msk (set_bi_buf a v)) with (msk a)
  | |- msk (set_bi_valid ?a ?v) = _ => change (msk (set_bi_valid a v)) with (msk a)
  | |- msk (set_bl_count ?a ?v) = _ => change (msk (set_bl_count a v)) with (msk a)
  | |- msk (set_bl_max_code ?a ?v) = _ => change (msk (set_bl_max_code a v)) with (msk a)
  | |- msk (set_bl_tree_dl ?a ?v) = _ => change (msk (set_bl_tree_dl a v)) with (msk a)
  | |- msk (set_bl_tree_fc ?a ?v) = _ => change (msk (set_bl_tree_fc a v)) with (msk a)
  | |- msk (set_block_start ?a ?v) = _ => change (msk (set_block_start a v)) with (msk a)
  | |- msk (set_d_max_code ?a ?v) = _ => change (msk (set_d_max_code a v)) with (msk a)
  | |- msk (set_depth ?a ?v) = _ => change (msk (set_depth a v)) with (msk a)
  | |- msk (set_dyn_dtree_dl ?a ?v) = _ => change (msk (set_dyn_dtree_dl a v)) with (msk a)
  | |- msk (set_dyn_dtree_fc ?a ?v) = _ => change (msk (set_dyn_dtree_fc a v)) with (msk a)
  | |- msk (set_dyn_ltree_dl ?a ?v) = _ => change (msk (set_dyn_ltree_dl a v)) with (msk a)
  | |- msk (set_dyn_ltree_fc ?a ?v) = _ => change (msk (set_dyn_ltree_fc a v)) with (msk a)
  | |- msk (set_good_match ?a ?v) = _ => change (msk (set_good_match a v)) with (msk a)
  | |- msk (set_gzhead ?a ?v) = _ => change (msk (set_gzhead a v)) with (msk a)
  | |- msk (set_gzindex ?a ?v) = _ => change (msk (set_gzindex a v)) with (msk a)
  | |- msk (set_hash_bits ?a ?v) = _ => change (msk (set_hash_bits a v)) with (msk a)
  | |- msk (set_hash_mask ?a ?v) = _ => change (msk (set_hash_mask a v)) with (msk a)
  | |- msk (set_hash_shift ?a ?v) = _ => change (msk (set_hash_shift a v)) with (msk a)
  | |- msk (set_head ?a ?v) = _ => change (msk (set_head a v)) with (msk a)
  | |- msk (set_heap ?a ?v) = _ => change (msk (set_heap a v)) with (msk a)
  | |- msk (set_heap_len ?a ?v) = _ => change (msk (set_heap_len a v)) with (msk a)
  | |- msk (set_heap_max ?a ?v) = _ => change (msk (set_heap_max a v)) with (msk a)
  | |- msk (set_high_water ?a ?v) = _ => change (msk (set_high_water a v)) with (msk a)
  | |- msk (set_ins_h ?a ?v) = _ => change (msk (set_ins_h a v)) with (msk a)
  | |- msk (set_insert ?a ?v) = _ => change (msk (set_insert a v)) with (msk a)
  | |- msk (set_l_max_code ?a ?v) = _ => change (msk (set_l_max_code a v)) with (msk a)
  | |- msk (set_last_flush ?a ?v) = _ => change (msk (set_last_flush a v)) with (msk a)
  | |- msk (set_level ?a ?v) = _ => change (msk (set_level a v)) with (msk a)
  | |- msk (set_lookahead ?a ?v) = _ => change (msk (set_lookahead a v)) with (msk a)
  | |- msk (set_match_available ?a ?v) = _ => change (msk (set_match_available a v)) with (msk a)
  | |- msk (set_match_length ?a ?v) = _ => change (msk (set_match_length a v)) with (msk a)
  | |- msk (set_match_start ?a ?v) = _ => change (msk (set_match_start a v)) with (msk a)
  | |- msk (set_matches ?a ?v) = _ => change (msk (set_matches a v)) with (msk a)
  | |- msk (set_max_chain_length ?a ?v) = _ => change (msk (set_max_chain_length a v)) with (msk a)
  | |- msk (set_max_lazy_match ?a ?v) = _ => change (msk (set_max_lazy_match a v)) with (msk a)
  | |- msk (set_method ?a ?v) = _ => change (msk (set_method a v)) with (msk a)
  | |- msk (set_nice_match ?a ?v) = _ => change (msk (set_nice_match a v)) with (msk a)
  | |- msk (set_opt_len ?a ?v) = _ => change (msk (set_opt_len a v)) with (msk a)
  | |- msk (set_pending ?a ?v) = _ => change (msk (set_pending a v)) with (msk a)
  | |- msk (set_pending_buf ?a ?v) = _ => change (msk (set_pending_buf a v)) with (msk a)
  | |- msk (set_pending_buf_size ?a ?v) = _ => change (msk (set_pending_buf_size a v)) with (msk a)
  | |- msk (set_pending_out ?a ?v) = _ => change (msk (set_pending_out a v)) with (msk a)
  | |- msk (set_prev ?a ?v) = _ => change (msk (set_prev a v)) with (msk a)
  | |- msk (set_slid ?a ?v) = _ => change (msk (set_slid a v)) with (msk a)
  | |- msk (set_prev_length ?a ?v) = _ => change (msk (set_prev_length a v)) with (msk a)
  | |- msk (set_prev_match ?a ?v) = _ => change (msk (set_prev_match a v)) with (msk a)
  | |- msk (set_static_len ?a ?v) = _ => change (msk (set_static_len a v)) with (msk a)
  | |- msk (set_status ?a ?v) = _ => change (msk (set_status a v)) with (msk a)
  | |- msk (set_strategy ?a ?v) = _ => change (msk (set_strategy a v)) with (msk a)
  | |- msk (set_strm ?a ?v) = _ => change (msk (set_strm a v)) with (cs_msg v);
      cbn [cs_msg cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
           cset_data_type cset_adler cs_emit];
      lazymatch goal with |- cs_msg (ds_strm ?x) = _ => change (cs_msg (ds_strm x)) with (msk x) end
  | |- msk (set_strstart ?a ?v) = _ => change (msk (set_strstart a v)) with (msk a)
  | |- msk (set_sym_end ?a ?v) = _ => change (msk (set_sym_end a v)) with (msk a)
  | |- msk (set_sym_next ?a ?v) = _ => change (msk (set_sym_next a v)) with (msk a)
  | |- msk (set_w_bits ?a ?v) = _ => change (msk (set_w_bits a v)) with (msk a)
  | |- msk (set_w_mask ?a ?v) = _ => change (msk (set_w_mask a v)) with (msk a)
  | |- msk (set_window ?a ?v) = _ => change (msk (set_window a v)) with (msk a)
  | |- msk (set_window_size ?a ?v) = _ => change (msk (set_window_size a v)) with (msk a)
  | |- msk (set_wrap ?a ?v) = _ => change (msk (set_wrap a v)) with (msk a)
  | |- msk (put_byte ?a ?v) = _ => change (msk (put_byte a v)) with (msk a)
  | |- msk (putShortMSB ?a ?v) = _ => change (msk (putShortMSB a v)) with (msk a)
  | |- msk (set_tree_fc ?a ?v ?w) = _ => change (msk (set_tree_fc a v w)) with (msk a)
  | |- msk (set_tree_dl ?a ?v ?w) = _ => change (msk (set_tree_dl a v w)) with (msk a)
  | |- msk (set_max_code ?a ?v ?w) = _ => change (msk (set_max_code a v w)) with (msk a)
  | |- msk (sym_buf_set ?a ?v ?w) = _ => change (msk (sym_buf_set a v w)) with (msk a)
  | |- msk (set_Freq ?a ?v ?w ?x) = _ => change (msk (set_Freq a v w x)) with (msk a)
  | |- msk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_flush_block a x0 x1 x2))
  | |- msk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_stored_block a x0 x1 x2))
  | |- msk (tr_align ?a ) = _ => apply (eq_trans (msk_tr_align a ))
  | |- msk (flush_pending ?a ) = _ => apply (eq_trans (msk_flush_pending a ))
  | |- msk (bi_flush ?a ) = _ => apply (eq_trans (msk_bi_flush a ))
  | |- msk (clear_hash ?a ) = _ => apply (eq_trans (msk_clear_hash a ))
  | |- msk (slide_hash ?a ) = _ => apply (eq_trans (msk_slide_hash a ))
  | |- msk (fill_window ?a ) = _ => apply (eq_trans (msk_fill_window a ))
  | |- msk (flush_block_only ?a ?x0) = _ => apply (eq_trans (msk_flush_block_only a x0))
  | |- msk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (msk_tr_tally_lit a x0))
  | |- msk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_tr_tally_dist a x0 x1))
  | |- msk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (msk_insert_string a x0))
  | |- msk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_read_buf a x0 x1))
  | |- msk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (msk_longest_match a x0))
  | |- msk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (msk_fill_window_insert fu a x0))
  | |- msk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (msk_flush_block a x0))
  | |- msk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (msk_deflate_tail a x0))
  | |- msk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (msk_deflate_stored_used a x0))
  | |- msk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (msk_deflate_stored_fin a x0))
  | |- msk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (msk_deflate_stored_slide a x0))
  | |- msk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_deflate_stored_loop fu a x0 x1))
  | |- msk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (msk_deflate_fast_insert fu a))
  | |- msk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (msk_deflate_slow_insert fu a x0))
  | |- msk (match ?t with pair _ _ => _ end) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (fst (match ?t with pair _ _ => _ end)) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (if ?c then _ else _) = _ => destruct c
  | |- msk (fst (if ?c then _ else _)) = _ => destruct c
  | |- msk ?y = msk _ => is_var y; assumption
  end.
Ltac mskgoF := repeat mskgoF1.

Lemma msk_deflate_fast_body : forall s flush, msk (fst (deflate_fast_body s flush)) = msk s.
Proof. intros. cbv beta delta [deflate_fast_body]. mskgoF. Qed.
Lemma msk_deflate_slow_body : forall s flush, msk (fst (deflate_slow_body s flush)) = msk s.
Proof. intros. cbv beta delta [deflate_slow_body]. mskgoF. Qed.
Lemma msk_deflate_huff_body : forall s flush, msk (fst (deflate_huff_body s flush)) = msk s.
Proof. intros. cbv beta delta [deflate_huff_body]. mskgoF. Qed.
Lemma msk_deflate_rle_body : forall s flush, msk (fst (deflate_rle_body s flush)) = msk s.
Proof. intros. cbv beta delta [deflate_rle_body]. mskgoF. Qed.

Lemma msk_deflate_fast_loop : forall fuel s flush, msk (fst (deflate_fast_loop fuel s flush)) = msk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_fast_loop].
  pose proof (msk_deflate_fast_body s flush) as X. destruct (deflate_fast_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma msk_deflate_slow_loop : forall fuel s flush, msk (fst (deflate_slow_loop fuel s flush)) = msk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_slow_loop].
  pose proof (msk_deflate_slow_body s flush) as X. destruct (deflate_slow_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma msk_deflate_huff_loop : forall fuel s flush, msk (fst (deflate_huff_loop fuel s flush)) = msk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_huff_loop].
  pose proof (msk_deflate_huff_body s flush) as X. destruct (deflate_huff_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma msk_deflate_rle_loop : forall fuel s flush, msk (fst (deflate_rle_loop fuel s flush)) = msk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_rle_loop].
  pose proof (msk_deflate_rle_body s flush) as X. destruct (deflate_rle_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.

Ltac mskgoG1 :=
  lazymatch goal with
  | |- msk ?x = msk ?x => reflexivity
  | |- msk (let x := ?t in @?E x) = msk ?s0 =>
      first [ is_var t; change (msk (E t) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (E t) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (let x := ?t in @?E x)) = msk ?s0 =>
      first [ is_var t; change (msk (fst (E t)) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (fst (E t)) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (?a, ?b)) = _ => change (msk (fst (a, b))) with (msk a)
  | |- msk (set_bi_buf ?a ?v) = _ => change (msk (set_bi_buf a v)) with (msk a)
  | |- msk (set_bi_valid ?a ?v) = _ => change (msk (set_bi_valid a v)) with (msk a)
  | |- msk (set_bl_count ?a ?v) = _ => change (msk (set_bl_count a v)) with (msk a)
  | |- msk (set_bl_max_code ?a ?v) = _ => change (msk (set_bl_max_code a v)) with (msk a)
  | |- msk (set_bl_tree_dl ?a ?v) = _ => change (msk (set_bl_tree_dl a v)) with (msk a)
  | |- msk (set_bl_tree_fc ?a ?v) = _ => change (msk (set_bl_tree_fc a v)) with (msk a)
  | |- msk (set_block_start ?a ?v) = _ => change (msk (set_block_start a v)) with (msk a)
  | |- msk (set_d_max_code ?a ?v) = _ => change (msk (set_d_max_code a v)) with (msk a)
  | |- msk (set_depth ?a ?v) = _ => change (msk (set_depth a v)) with (msk a)
  | |- msk (set_dyn_dtree_dl ?a ?v) = _ => change (msk (set_dyn_dtree_dl a v)) with (msk a)
  | |- msk (set_dyn_dtree_fc ?a ?v) = _ => change (msk (set_dyn_dtree_fc a v)) with (msk a)
  | |- msk (set_dyn_ltree_dl ?a ?v) = _ => change (msk (set_dyn_ltree_dl a v)) with (msk a)
  | |- msk (set_dyn_ltree_fc ?a ?v) = _ => change (msk (set_dyn_ltree_fc a v)) with (msk a)
  | |- msk (set_good_match ?a ?v) = _ => change (msk (set_good_match a v)) with (msk a)
  | |- msk (set_gzhead ?a ?v) = _ => change (msk (set_gzhead a v)) with (msk a)
  | |- msk (set_gzindex ?a ?v) = _ => change (msk (set_gzindex a v)) with (msk a)
  | |- msk (set_hash_bits ?a ?v) = _ => change (msk (set_hash_bits a v)) with (msk a)
  | |- msk (set_hash_mask ?a ?v) = _ => change (msk (set_hash_mask a v)) with (msk a)
  | |- msk (set_hash_shift ?a ?v) = _ => change (msk (set_hash_shift a v)) with (msk a)
  | |- msk (set_head ?a ?v) = _ => change (msk (set_head a v)) with (msk a)
  | |- msk (set_heap ?a ?v) = _ => change (msk (set_heap a v)) with (msk a)
  | |- msk (set_heap_len ?a ?v) = _ => change (msk (set_heap_len a v)) with (msk a)
  | |- msk (set_heap_max ?a ?v) = _ => change (msk (set_heap_max a v)) with (msk a)
  | |- msk (set_high_water ?a ?v) = _ => change (msk (set_high_water a v)) with (msk a)
  | |- msk (set_ins_h ?a ?v) = _ => change (msk (set_ins_h a v)) with (msk a)
  | |- msk (set_insert ?a ?v) = _ => change (msk (set_insert a v)) with (msk a)
  | |- msk (set_l_max_code ?a ?v) = _ => change (msk (set_l_max_code a v)) with (msk a)
  | |- msk (set_last_flush ?a ?v) = _ => change (msk (set_last_flush a v)) with (msk a)
  | |- msk (set_level ?a ?v) = _ => change (msk (set_level a v)) with (msk a)
  | |- msk (set_lookahead ?a ?v) = _ => change (msk (set_lookahead a v)) with (msk a)
  | |- msk (set_match_available ?a ?v) = _ => change (msk (set_match_available a v)) with (msk a)
  | |- msk (set_match_length ?a ?v) = _ => change (msk (set_match_length a v)) with (msk a)
  | |- msk (set_match_start ?a ?v) = _ => change (msk (set_match_start a v)) with (msk a)
  | |- msk (set_matches ?a ?v) = _ => change (msk (set_matches a v)) with (msk a)
  | |- msk (set_max_chain_length ?a ?v) = _ => change (msk (set_max_chain_length a v)) with (msk a)
  | |- msk (set_max_lazy_match ?a ?v) = _ => change (msk (set_max_lazy_match a v)) with (msk a)
  | |- msk (set_method ?a ?v) = _ => change (msk (set_method a v)) with (msk a)
  | |- msk (set_nice_match ?a ?v) = _ => change (msk (set_nice_match a v)) with (msk a)
  | |- msk (set_opt_len ?a ?v) = _ => change (msk (set_opt_len a v)) with (msk a)
  | |- msk (set_pending ?a ?v) = _ => change (msk (set_pending a v)) with (msk a)
  | |- msk (set_pending_buf ?a ?v) = _ => change (msk (set_pending_buf a v)) with (msk a)
  | |- msk (set_pending_buf_size ?a ?v) = _ => change (msk (set_pending_buf_size a v)) with (msk a)
  | |- msk (set_pending_out ?a ?v) = _ => change (msk (set_pending_out a v)) with (msk a)
  | |- msk (set_prev ?a ?v) = _ => change (msk (set_prev a v)) with (msk a)
  | |- msk (set_slid ?a ?v) = _ => change (msk (set_slid a v)) with (msk a)
  | |- msk (set_prev_length ?a ?v) = _ => change (msk (set_prev_length a v)) with (msk a)
  | |- msk (set_prev_match ?a ?v) = _ => change (msk (set_prev_match a v)) with (msk a)
  | |- msk (set_static_len ?a ?v) = _ => change (msk (set_static_len a v)) with (msk a)
  | |- msk (set_status ?a ?v) = _ => change (msk (set_status a v)) with (msk a)
  | |- msk (set_strategy ?a ?v) = _ => change (msk (set_strategy a v)) with (msk a)
  | |- msk (set_strm ?a ?v) = _ => change (msk (set_strm a v)) with (cs_msg v);
      cbn [cs_msg cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
           cset_data_type cset_adler cs_emit];
      lazymatch goal with |- cs_msg (ds_strm ?x) = _ => change (cs_msg (ds_strm x)) with (msk x) end
  | |- msk (set_strstart ?a ?v) = _ => change (msk (set_strstart a v)) with (msk a)
  | |- msk (set_sym_end ?a ?v) = _ => change (msk (set_sym_end a v)) with (msk a)
  | |- msk (set_sym_next ?a ?v) = _ => change (msk (set_sym_next a v)) with (msk a)
  | |- msk (set_w_bits ?a ?v) = _ => change (msk (set_w_bits a v)) with (msk a)
  | |- msk (set_w_mask ?a ?v) = _ => change (msk (set_w_mask a v)) with (msk a)
  | |- msk (set_window ?a ?v) = _ => change (msk (set_window a v)) with (msk a)
  | |- msk (set_window_size ?a ?v) = _ => change (msk (set_window_size a v)) with (msk a)
  | |- msk (set_wrap ?a ?v) = _ => change (msk (set_wrap a v)) with (msk a)
  | |- msk (put_byte ?a ?v) = _ => change (msk (put_byte a v)) with (msk a)
  | |- msk (putShortMSB ?a ?v) = _ => change (msk (putShortMSB a v)) with (msk a)
  | |- msk (set_tree_fc ?a ?v ?w) = _ => change (msk (set_tree_fc a v w)) with (msk a)
  | |- msk (set_tree_dl ?a ?v ?w) = _ => change (msk (set_tree_dl a v w)) with (msk a)
  | |- msk (set_max_code ?a ?v ?w) = _ => change (msk (set_max_code a v w)) with (msk a)
  | |- msk (sym_buf_set ?a ?v ?w) = _ => change (msk (sym_buf_set a v w)) with (msk a)
  | |- msk (set_Freq ?a ?v ?w ?x) = _ => change (msk (set_Freq a v w x)) with (msk a)
  | |- msk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_flush_block a x0 x1 x2))
  | |- msk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_stored_block a x0 x1 x2))
  | |- msk (tr_align ?a ) = _ => apply (eq_trans (msk_tr_align a ))
  | |- msk (flush_pending ?a ) = _ => apply (eq_trans (msk_flush_pending a ))
  | |- msk (bi_flush ?a ) = _ => apply (eq_trans (msk_bi_flush a ))
  | |- msk (clear_hash ?a ) = _ => apply (eq_trans (msk_clear_hash a ))
  | |- msk (slide_hash ?a ) = _ => apply (eq_trans (msk_slide_hash a ))
  | |- msk (fill_window ?a ) = _ => apply (eq_trans (msk_fill_window a ))
  | |- msk (flush_block_only ?a ?x0) = _ => apply (eq_trans (msk_flush_block_only a x0))
  | |- msk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (msk_tr_tally_lit a x0))
  | |- msk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_tr_tally_dist a x0 x1))
  | |- msk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (msk_insert_string a x0))
  | |- msk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_read_buf a x0 x1))
  | |- msk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (msk_longest_match a x0))
  | |- msk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (msk_fill_window_insert fu a x0))
  | |- msk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (msk_flush_block a x0))
  | |- msk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (msk_deflate_tail a x0))
  | |- msk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (msk_deflate_stored_used a x0))
  | |- msk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (msk_deflate_stored_fin a x0))
  | |- msk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (msk_deflate_stored_slide a x0))
  | |- msk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_deflate_stored_loop fu a x0 x1))
  | |- msk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (msk_deflate_fast_insert fu a))
  | |- msk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (msk_deflate_slow_insert fu a x0))
  | |- msk (fst (deflate_fast_loop ?fu ?a ?x0)) = _ => apply (eq_trans (msk_deflate_fast_loop fu a x0))
  | |- msk (fst (deflate_slow_loop ?fu ?a ?x0)) = _ => apply (eq_trans (msk_deflate_slow_loop fu a x0))
  | |- msk (fst (deflate_huff_loop ?fu ?a ?x0)) = _ => apply (eq_trans (msk_deflate_huff_loop fu a x0))
  | |- msk (fst (deflate_rle_loop ?fu ?a ?x0)) = _ => apply (eq_trans (msk_deflate_rle_loop fu a x0))
  | |- msk (fst (deflate_stored ?a ?x0)) = _ => apply (eq_trans (msk_deflate_stored a x0))
  | |- msk (match ?t with pair _ _ => _ end) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (fst (match ?t with pair _ _ => _ end)) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (if ?c then _ else _) = _ => destruct c
  | |- msk (fst (if ?c then _ else _)) = _ => destruct c
  | |- msk ?y = msk _ => is_var y; assumption
  end.
Ltac mskgoG := repeat mskgoG1.

Lemma msk_deflate_fast : forall s flush, msk (fst (deflate_fast s flush)) = msk s.
Proof. intros. cbv beta delta [deflate_fast]. mskgoG. Qed.
Lemma msk_deflate_slow : forall s flush, msk (fst (deflate_slow s flush)) = msk s.
Proof. intros. cbv beta delta [deflate_slow]. mskgoG. Qed.
Lemma msk_deflate_huff : forall s flush, msk (fst (deflate_huff s flush)) = msk s.
Proof. intros. cbv beta delta [deflate_huff]. mskgoG. Qed.
Lemma msk_deflate_rle : forall s flush, msk (fst (deflate_rle s flush)) = msk s.
Proof. intros. cbv beta delta [deflate_rle]. mskgoG. Qed.
Lemma msk_run_compress_func : forall s flush, msk (fst (run_compress_func s flush)) = msk s.
Proof.
  intros. cbv beta delta [run_compress_func].
  destruct (_ =? 0); [apply msk_deflate_stored|]. destruct (_ =? _); [apply msk_deflate_huff|].
  destruct (_ =? _); [apply msk_deflate_rle|]. destruct (_ <=? _); [apply msk_deflate_fast | apply msk_deflate_slow].
Qed.
Lemma msk_deflate_zlib_header : forall s, msk (fst (deflate_zlib_header s)) = msk s.
Proof. intros. cbv beta delta [deflate_zlib_header]. mskgoG. Qed.
Lemma msk_deflate_gzip_header : forall s, msk (fst (deflate_gzip_header s)) = msk s.
Proof. intros. cbv beta delta [deflate_gzip_header]. mskgoG. Qed.
Lemma msk_deflate_trailer : forall s, msk (fst (deflate_trailer s)) = msk s.
Proof. intros. cbv beta delta [deflate_trailer]. mskgoG. Qed.

Ltac mskgoH1 :=
  lazymatch goal with
  | |- msk ?x = msk ?x => reflexivity
  | |- msk (let x := ?t in @?E x) = msk ?s0 =>
      first [ is_var t; change (msk (E t) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (E t) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (let x := ?t in @?E x)) = msk ?s0 =>
      first [ is_var t; change (msk (fst (E t)) = msk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hmsk" in assert (H : msk t = msk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | cstrm => change (msk (fst (E t)) = msk s0); cbv beta
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- msk (fst (?a, ?b)) = _ => change (msk (fst (a, b))) with (msk a)
  | |- msk (set_bi_buf ?a ?v) = _ => change (msk (set_bi_buf a v)) with (msk a)
  | |- msk (set_bi_valid ?a ?v) = _ => change (msk (set_bi_valid a v)) with (msk a)
  | |- msk (set_bl_count ?a ?v) = _ => change (msk (set_bl_count a v)) with (msk a)
  | |- msk (set_bl_max_code ?a ?v) = _ => change (msk (set_bl_max_code a v)) with (msk a)
  | |- msk (set_bl_tree_dl ?a ?v) = _ => change (msk (set_bl_tree_dl a v)) with (msk a)
  | |- msk (set_bl_tree_fc ?a ?v) = _ => change (msk (set_bl_tree_fc a v)) with (msk a)
  | |- msk (set_block_start ?a ?v) = _ => change (msk (set_block_start a v)) with (msk a)
  | |- msk (set_d_max_code ?a ?v) = _ => change (msk (set_d_max_code a v)) with (msk a)
  | |- msk (set_depth ?a ?v) = _ => change (msk (set_depth a v)) with (msk a)
  | |- msk (set_dyn_dtree_dl ?a ?v) = _ => change (msk (set_dyn_dtree_dl a v)) with (msk a)
  | |- msk (set_dyn_dtree_fc ?a ?v) = _ => change (msk (set_dyn_dtree_fc a v)) with (msk a)
  | |- msk (set_dyn_ltree_dl ?a ?v) = _ => change (msk (set_dyn_ltree_dl a v)) with (msk a)
  | |- msk (set_dyn_ltree_fc ?a ?v) = _ => change (msk (set_dyn_ltree_fc a v)) with (msk a)
  | |- msk (set_good_match ?a ?v) = _ => change (msk (set_good_match a v)) with (msk a)
  | |- msk (set_gzhead ?a ?v) = _ => change (msk (set_gzhead a v)) with (msk a)
  | |- msk (set_gzindex ?a ?v) = _ => change (msk (set_gzindex a v)) with (msk a)
  | |- msk (set_hash_bits ?a ?v) = _ => change (msk (set_hash_bits a v)) with (msk a)
  | |- msk (set_hash_mask ?a ?v) = _ => change (msk (set_hash_mask a v)) with (msk a)
  | |- msk (set_hash_shift ?a ?v) = _ => change (msk (set_hash_shift a v)) with (msk a)
  | |- msk (set_head ?a ?v) = _ => change (msk (set_head a v)) with (msk a)
  | |- msk (set_heap ?a ?v) = _ => change (msk (set_heap a v)) with (msk a)
  | |- msk (set_heap_len ?a ?v) = _ => change (msk (set_heap_len a v)) with (msk a)
  | |- msk (set_heap_max ?a ?v) = _ => change (msk (set_heap_max a v)) with (msk a)
  | |- msk (set_high_water ?a ?v) = _ => change (msk (set_high_water a v)) with (msk a)
  | |- msk (set_ins_h ?a ?v) = _ => change (msk (set_ins_h a v)) with (msk a)
  | |- msk (set_insert ?a ?v) = _ => change (msk (set_insert a v)) with (msk a)
  | |- msk (set_l_max_code ?a ?v) = _ => change (msk (set_l_max_code a v)) with (msk a)
  | |- msk (set_last_flush ?a ?v) = _ => change (msk (set_last_flush a v)) with (msk a)
  | |- msk (set_level ?a ?v) = _ => change (msk (set_level a v)) with (msk a)
  | |- msk (set_lookahead ?a ?v) = _ => change (msk (set_lookahead a v)) with (msk a)
  | |- msk (set_match_available ?a ?v) = _ => change (msk (set_match_available a v)) with (msk a)
  | |- msk (set_match_length ?a ?v) = _ => change (msk (set_match_length a v)) with (msk a)
  | |- msk (set_match_start ?a ?v) = _ => change (msk (set_match_start a v)) with (msk a)
  | |- msk (set_matches ?a ?v) = _ => change (msk (set_matches a v)) with (msk a)
  | |- msk (set_max_chain_length ?a ?v) = _ => change (msk (set_max_chain_length a v)) with (msk a)
  | |- msk (set_max_lazy_match ?a ?v) = _ => change (msk (set_max_lazy_match a v)) with (msk a)
  | |- msk (set_method ?a ?v) = _ => change (msk (set_method a v)) with (msk a)
  | |- msk (set_nice_match ?a ?v) = _ => change (msk (set_nice_match a v)) with (msk a)
  | |- msk (set_opt_len ?a ?v) = _ => change (msk (set_opt_len a v)) with (msk a)
  | |- msk (set_pending ?a ?v) = _ => change (msk (set_pending a v)) with (msk a)
  | |- msk (set_pending_buf ?a ?v) = _ => change (msk (set_pending_buf a v)) with (msk a)
  | |- msk (set_pending_buf_size ?a ?v) = _ => change (msk (set_pending_buf_size a v)) with (msk a)
  | |- msk (set_pending_out ?a ?v) = _ => change (msk (set_pending_out a v)) with (msk a)
  | |- msk (set_prev ?a ?v) = _ => change (msk (set_prev a v)) with (msk a)
  | |- msk (set_slid ?a ?v) = _ => change (msk (set_slid a v)) with (msk a)
  | |- msk (set_prev_length ?a ?v) = _ => change (msk (set_prev_length a v)) with (msk a)
  | |- msk (set_prev_match ?a ?v) = _ => change (msk (set_prev_match a v)) with (msk a)
  | |- msk (set_static_len ?a ?v) = _ => change (msk (set_static_len a v)) with (msk a)
  | |- msk (set_status ?a ?v) = _ => change (msk (set_status a v)) with (msk a)
  | |- msk (set_strategy ?a ?v) = _ => change (msk (set_strategy a v)) with (msk a)
  | |- msk (set_strm ?a ?v) = _ => change (msk (set_strm a v)) with (cs_msg v);
      cbn [cs_msg cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
           cset_data_type cset_adler cs_emit];
      lazymatch goal with |- cs_msg (ds_strm ?x) = _ => change (cs_msg (ds_strm x)) with (msk x) end
  | |- msk (set_strstart ?a ?v) = _ => change (msk (set_strstart a v)) with (msk a)
  | |- msk (set_sym_end ?a ?v) = _ => change (msk (set_sym_end a v)) with (msk a)
  | |- msk (set_sym_next ?a ?v) = _ => change (msk (set_sym_next a v)) with (msk a)
  | |- msk (set_w_bits ?a ?v) = _ => change (msk (set_w_bits a v)) with (msk a)
  | |- msk (set_w_mask ?a ?v) = _ => change (msk (set_w_mask a v)) with (msk a)
  | |- msk (set_window ?a ?v) = _ => change (msk (set_window a v)) with (msk a)
  | |- msk (set_window_size ?a ?v) = _ => change (msk (set_window_size a v)) with (msk a)
  | |- msk (set_wrap ?a ?v) = _ => change (msk (set_wrap a v)) with (msk a)
  | |- msk (put_byte ?a ?v) = _ => change (msk (put_byte a v)) with (msk a)
  | |- msk (putShortMSB ?a ?v) = _ => change (msk (putShortMSB a v)) with (msk a)
  | |- msk (set_tree_fc ?a ?v ?w) = _ => change (msk (set_tree_fc a v w)) with (msk a)
  | |- msk (set_tree_dl ?a ?v ?w) = _ => change (msk (set_tree_dl a v w)) with (msk a)
  | |- msk (set_max_code ?a ?v ?w) = _ => change (msk (set_max_code a v w)) with (msk a)
  | |- msk (sym_buf_set ?a ?v ?w) = _ => change (msk (sym_buf_set a v w)) with (msk a)
  | |- msk (set_Freq ?a ?v ?w ?x) = _ => change (msk (set_Freq a v w x)) with (msk a)
  | |- msk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_flush_block a x0 x1 x2))
  | |- msk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (msk_tr_stored_block a x0 x1 x2))
  | |- msk (tr_align ?a ) = _ => apply (eq_trans (msk_tr_align a ))
  | |- msk (flush_pending ?a ) = _ => apply (eq_trans (msk_flush_pending a ))
  | |- msk (bi_flush ?a ) = _ => apply (eq_trans (msk_bi_flush a ))
  | |- msk (clear_hash ?a ) = _ => apply (eq_trans (msk_clear_hash a ))
  | |- msk (slide_hash ?a ) = _ => apply (eq_trans (msk_slide_hash a ))
  | |- msk (fill_window ?a ) = _ => apply (eq_trans (msk_fill_window a ))
  | |- msk (flush_block_only ?a ?x0) = _ => apply (eq_trans (msk_flush_block_only a x0))
  | |- msk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (msk_tr_tally_lit a x0))
  | |- msk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_tr_tally_dist a x0 x1))
  | |- msk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (msk_insert_string a x0))
  | |- msk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_read_buf a x0 x1))
  | |- msk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (msk_longest_match a x0))
  | |- msk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (msk_fill_window_insert fu a x0))
  | |- msk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (msk_flush_block a x0))
  | |- msk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (msk_deflate_tail a x0))
  | |- msk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (msk_deflate_stored_used a x0))
  | |- msk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (msk_deflate_stored_fin a x0))
  | |- msk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (msk_deflate_stored_slide a x0))
  | |- msk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (msk_deflate_stored_loop fu a x0 x1))
  | |- msk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (msk_deflate_fast_insert fu a))
  | |- msk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (msk_deflate_slow_insert fu a x0))
  | |- msk (fst (deflate_fast_loop ?fu ?a ?x0)) = _ => apply (eq_trans (msk_deflate_fast_loop fu a x0))
  | |- msk (fst (deflate_slow_loop ?fu ?a ?x0)) = _ => apply (eq_trans (msk_deflate_slow_loop fu a x0))
  | |- msk (fst (deflate_huff_loop ?fu ?a ?x0)) = _ => apply (eq_trans (msk_deflate_huff_loop fu a x0))
  | |- msk (fst (deflate_rle_loop ?fu ?a ?x0)) = _ => apply (eq_trans (msk_deflate_rle_loop fu a x0))
  | |- msk (fst (deflate_stored ?a ?x0)) = _ => apply (eq_trans (msk_deflate_stored a x0))
  | |- msk (fst (run_compress_func ?a ?x0)) = _ => apply (eq_trans (msk_run_compress_func a x0))
  | |- msk (fst (deflate_zlib_header ?a)) = _ => apply (eq_trans (msk_deflate_zlib_header a))
  | |- msk (fst (deflate_gzip_header ?a)) = _ => apply (eq_trans (msk_deflate_gzip_header a))
  | |- msk (fst (deflate_trailer ?a)) = _ => apply (eq_trans (msk_deflate_trailer a))
  | |- msk (match ?t with pair _ _ => _ end) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (fst (match ?t with pair _ _ => _ end)) = msk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hmsk" in assert (H : msk (fst t) = msk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- msk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- msk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- msk (if ?c then _ else _) = _ => destruct c
  | |- msk (fst (if ?c then _ else _)) = _ => destruct c
  | |- msk ?y = msk _ => is_var y; assumption
  end.
Ltac mskgoH := repeat mskgoH1.

Lemma msk_deflate_blocks : forall s flush, msk (fst (deflate_blocks s flush)) = msk s.
Proof. intros. cbv beta delta [deflate_blocks]. mskgoH. Qed.


(** err_return sets the message of its code *)
Lemma msk_err_return : forall s e, msk (fst (err_return s e)) = MSG_ERR e.
Proof. reflexivity. Qed.

Lemma msk_set_last_flush : forall s v, msk (set_last_flush s v) = msk s.
Proof. reflexivity. Qed.
Lemma msk_set_status : forall s v, msk (set_status s v) = msk s.
Proof. reflexivity. Qed.

(** deflate(): the message as it was, or one of its two error messages *)
Theorem msk_deflate_core : forall s flush,
  msk (fst (deflate_core s flush)) = msk s \/ msk (fst (deflate_core s flush)) = MSG_ERR Z_STREAM_ERROR
  \/ msk (fst (deflate_core s flush)) = MSG_ERR Z_BUF_ERROR.
Proof.
  intros s flush. unfold deflate_core. cbv zeta.
  destruct (deflateStateCheck s || (Z_BLOCK <? flush) || (flush <? 0)); [left; reflexivity|].
  destruct ((ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH)); [right; left; reflexivity|].
  destruct (cs_avail_out (ds_strm s) =? 0); [right; right; reflexivity|].
  (* the pending / no-progress prefix *)
  match goal with |- context [match ?e with (_, _) => _ end] => destruct e as [s2 r2] eqn:EP end.
  assert (K2 : msk s2 = msk s \/ msk s2 = MSG_ERR Z_BUF_ERROR).
  { clear - EP. revert EP.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      intros EP; injection EP as <- _;
      first [ left; reflexivity | right; reflexivity
            | left; rewrite msk_set_last_flush, msk_flush_pending; reflexivity
            | left; rewrite msk_flush_pending; reflexivity ]. }
  destruct r2 as [rc|].
  { cbn [fst]. destruct K2 as [K|K]; rewrite K; [left| right; right]; reflexivity. }
  destruct ((ds_status s2 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s2) =? 0)); [right; right; reflexivity|].
  set (s3 := if (ds_status s2 =? INIT_STATE) && (ds_wrap s2 =? 0) then set_status s2 BUSY_STATE else s2).
  assert (K3 : msk s3 = msk s2) by (unfold s3; destruct ((ds_status s2 =? INIT_STATE) && (ds_wrap s2 =? 0)); reflexivity).
  clearbody s3.
  match goal with |- context [match ?e with (_, _) => _ end] => destruct e as [s4 r4] eqn:EZ end.
  assert (K4 : msk s4 = msk s3).
  { revert EZ. destruct (ds_status s3 =? INIT_STATE); intros EZ.
    - pose proof (msk_deflate_zlib_header s3) as M. rewrite EZ in M. exact M.
    - injection EZ as <- _. reflexivity. }
  destruct r4 as [rc|].
  { cbn [fst]. rewrite K4, K3. destruct K2 as [K|K]; rewrite K; [left| right; right]; reflexivity. }
  match goal with |- context [match ?e with (_, _) => _ end] => destruct e as [s5 r5] eqn:EG end.
  assert (K5 : msk s5 = msk s4).
  { revert EG. destruct (ds_status s4 =? GZIP_STATE); intros EG.
    - pose proof (msk_deflate_gzip_header s4) as M. rewrite EG in M. exact M.
    - injection EG as <- _. reflexivity. }
  destruct r5 as [rc|].
  { cbn [fst]. rewrite K5, K4, K3. destruct K2 as [K|K]; rewrite K; [left| right; right]; reflexivity. }
  match goal with |- context [match ?e with (_, _) => _ end] => destruct e as [s6 r6] eqn:EB end.
  assert (K6 : msk s6 = msk s5).
  { pose proof (msk_deflate_blocks s5 flush) as M. rewrite EB in M. exact M. }
  assert (K : msk s6 = msk s \/ msk s6 = MSG_ERR Z_BUF_ERROR).
  { rewrite K6, K5, K4, K3. exact K2. }
  destruct r6 as [rc|].
  { cbn [fst]. destruct K as [K|K]; rewrite K; [left| right; right]; reflexivity. }
  destruct (negb (flush =? Z_FINISH)).
  { cbn [fst]. destruct K as [K'|K']; rewrite K'; [left| right; right]; reflexivity. }
  destruct (ds_wrap s6 <=? 0).
  { cbn [fst]. destruct K as [K'|K']; rewrite K'; [left| right; right]; reflexivity. }
  rewrite msk_deflate_trailer. destruct K as [K'|K']; rewrite K'; [left| right; right]; reflexivity.
Qed.

(** the form srep_def's zsrep asks: a message table [zm] (zmsgU / zmsgP) that names the input's message and both error
    messages names the output's *)
Corollary msg_deflate_core : forall (zm : Z -> option Z) s flush,
  (exists a, zm (cs_msg (ds_strm s)) = Some a) ->
  (exists a, zm (MSG_ERR Z_STREAM_ERROR) = Some a) -> (exists a, zm (MSG_ERR Z_BUF_ERROR) = Some a) ->
  exists a, zm (cs_msg (ds_strm (fst (deflate_core s flush)))) = Some a.
Proof.
  intros zm s flush H0 H1 H2. pose proof (msk_deflate_core s flush) as [E|[E|E]]; unfold msk in E; rewrite E; assumption.
Qed.
