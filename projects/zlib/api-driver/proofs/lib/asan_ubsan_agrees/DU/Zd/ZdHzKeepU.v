(*         (S6.4 part 2, piece (b),           ): the stored path keeps what HZ reads.  efl's DeflInvBk frame machinery
   (proofs and tactics as there), restricted to deflate_stored_body / _loop / _fin, with [hzk] the fields HZ reads
   (prev, head, w_size, hash_size, level) plus strstart and matches; the parts of DeflInvBk about functions that write
   them are not copied.  deflate_stored_used / _slide / _mid move strstart and matches: ZdDeqDeflate2U states what
   they keep. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition hzk (s : deflate_state) :=
  (ds_prev s, ds_head s, ds_w_size s, ds_hash_size s, ds_level s, ds_strstart s, ds_matches s).

Lemma hzk_kp : forall a b, kproj a = kproj b -> hzk a = hzk b.
Proof.
  intros a b K. unfold hzk.
  rewrite (kp_prev _ _ K), (kp_head _ _ K), (kp_w_size _ _ K), (kp_hash_size _ _ K), (kp_level _ _ K),
          (kp_strstart _ _ K), (kp_matches _ _ K). reflexivity.
Qed.
Lemma hzk_tr_tally_lit : forall s c, hzk (fst (tr_tally_lit s c)) = hzk s.
Proof. intros s c. rewrite (hzk_kp _ _ (kp_tr_tally_lit s c)). reflexivity. Qed.
Lemma hzk_tr_tally_dist : forall s d l, hzk (fst (tr_tally_dist s d l)) = hzk s.
Proof. intros s d l. rewrite (hzk_kp _ _ (kp_tr_tally_dist s d l)). reflexivity. Qed.
Lemma hzk_tr_stored_block : forall s buf len last, hzk (tr_stored_block s buf len last) = hzk s.
Proof. intros. exact (hzk_kp _ _ (kp_tr_stored_block s buf len last)). Qed.
Lemma hzk_tr_align : forall s, hzk (tr_align s) = hzk s.
Proof. intros. exact (hzk_kp _ _ (kp_tr_align s)). Qed.
Lemma hzk_bi_flush : forall s, hzk (bi_flush s) = hzk s.
Proof. intros. unfold bi_flush, put_short. destruct (_ =? _); [reflexivity|]. destruct (_ <=? _); reflexivity. Qed.
Lemma hzk_flush_pending : forall s, hzk (flush_pending s) = hzk s.
Proof.
  intros. unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (_ =? 0); [apply hzk_bi_flush|]. rewrite <- (hzk_bi_flush s). destruct (_ =? 0); reflexivity.
Qed.


Ltac hzkgoA1 :=
  lazymatch goal with
  | |- hzk ?x = hzk ?x => reflexivity
  | |- hzk (let x := ?t in @?E x) = hzk ?s0 =>
      first [ is_var t; change (hzk (E t) = hzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : hzk t = hzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hzk (fst (let x := ?t in @?E x)) = hzk ?s0 =>
      first [ is_var t; change (hzk (fst (E t)) = hzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : hzk t = hzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hzk (fst (?a, ?b)) = _ => change (hzk (fst (a, b))) with (hzk a)
  | |- hzk (set_bi_buf ?a ?v) = _ => change (hzk (set_bi_buf a v)) with (hzk a)
  | |- hzk (set_bi_valid ?a ?v) = _ => change (hzk (set_bi_valid a v)) with (hzk a)
  | |- hzk (set_bl_count ?a ?v) = _ => change (hzk (set_bl_count a v)) with (hzk a)
  | |- hzk (set_bl_max_code ?a ?v) = _ => change (hzk (set_bl_max_code a v)) with (hzk a)
  | |- hzk (set_bl_tree_dl ?a ?v) = _ => change (hzk (set_bl_tree_dl a v)) with (hzk a)
  | |- hzk (set_bl_tree_fc ?a ?v) = _ => change (hzk (set_bl_tree_fc a v)) with (hzk a)
  | |- hzk (set_block_start ?a ?v) = _ => change (hzk (set_block_start a v)) with (hzk a)
  | |- hzk (set_d_max_code ?a ?v) = _ => change (hzk (set_d_max_code a v)) with (hzk a)
  | |- hzk (set_depth ?a ?v) = _ => change (hzk (set_depth a v)) with (hzk a)
  | |- hzk (set_dyn_dtree_dl ?a ?v) = _ => change (hzk (set_dyn_dtree_dl a v)) with (hzk a)
  | |- hzk (set_dyn_dtree_fc ?a ?v) = _ => change (hzk (set_dyn_dtree_fc a v)) with (hzk a)
  | |- hzk (set_dyn_ltree_dl ?a ?v) = _ => change (hzk (set_dyn_ltree_dl a v)) with (hzk a)
  | |- hzk (set_dyn_ltree_fc ?a ?v) = _ => change (hzk (set_dyn_ltree_fc a v)) with (hzk a)
  | |- hzk (set_good_match ?a ?v) = _ => change (hzk (set_good_match a v)) with (hzk a)
  | |- hzk (set_gzhead ?a ?v) = _ => change (hzk (set_gzhead a v)) with (hzk a)
  | |- hzk (set_gzindex ?a ?v) = _ => change (hzk (set_gzindex a v)) with (hzk a)
  | |- hzk (set_hash_bits ?a ?v) = _ => change (hzk (set_hash_bits a v)) with (hzk a)
  | |- hzk (set_hash_mask ?a ?v) = _ => change (hzk (set_hash_mask a v)) with (hzk a)
  | |- hzk (set_hash_shift ?a ?v) = _ => change (hzk (set_hash_shift a v)) with (hzk a)
  | |- hzk (set_head ?a ?v) = _ => change (hzk (set_head a v)) with (hzk a)
  | |- hzk (set_heap ?a ?v) = _ => change (hzk (set_heap a v)) with (hzk a)
  | |- hzk (set_heap_len ?a ?v) = _ => change (hzk (set_heap_len a v)) with (hzk a)
  | |- hzk (set_heap_max ?a ?v) = _ => change (hzk (set_heap_max a v)) with (hzk a)
  | |- hzk (set_high_water ?a ?v) = _ => change (hzk (set_high_water a v)) with (hzk a)
  | |- hzk (set_ins_h ?a ?v) = _ => change (hzk (set_ins_h a v)) with (hzk a)
  | |- hzk (set_insert ?a ?v) = _ => change (hzk (set_insert a v)) with (hzk a)
  | |- hzk (set_l_max_code ?a ?v) = _ => change (hzk (set_l_max_code a v)) with (hzk a)
  | |- hzk (set_last_flush ?a ?v) = _ => change (hzk (set_last_flush a v)) with (hzk a)
  | |- hzk (set_level ?a ?v) = _ => change (hzk (set_level a v)) with (hzk a)
  | |- hzk (set_lookahead ?a ?v) = _ => change (hzk (set_lookahead a v)) with (hzk a)
  | |- hzk (set_match_available ?a ?v) = _ => change (hzk (set_match_available a v)) with (hzk a)
  | |- hzk (set_match_length ?a ?v) = _ => change (hzk (set_match_length a v)) with (hzk a)
  | |- hzk (set_match_start ?a ?v) = _ => change (hzk (set_match_start a v)) with (hzk a)
  | |- hzk (set_matches ?a ?v) = _ => change (hzk (set_matches a v)) with (hzk a)
  | |- hzk (set_max_chain_length ?a ?v) = _ => change (hzk (set_max_chain_length a v)) with (hzk a)
  | |- hzk (set_max_lazy_match ?a ?v) = _ => change (hzk (set_max_lazy_match a v)) with (hzk a)
  | |- hzk (set_method ?a ?v) = _ => change (hzk (set_method a v)) with (hzk a)
  | |- hzk (set_nice_match ?a ?v) = _ => change (hzk (set_nice_match a v)) with (hzk a)
  | |- hzk (set_opt_len ?a ?v) = _ => change (hzk (set_opt_len a v)) with (hzk a)
  | |- hzk (set_pending ?a ?v) = _ => change (hzk (set_pending a v)) with (hzk a)
  | |- hzk (set_pending_buf ?a ?v) = _ => change (hzk (set_pending_buf a v)) with (hzk a)
  | |- hzk (set_pending_buf_size ?a ?v) = _ => change (hzk (set_pending_buf_size a v)) with (hzk a)
  | |- hzk (set_pending_out ?a ?v) = _ => change (hzk (set_pending_out a v)) with (hzk a)
  | |- hzk (set_prev ?a ?v) = _ => change (hzk (set_prev a v)) with (hzk a)
  | |- hzk (set_prev_length ?a ?v) = _ => change (hzk (set_prev_length a v)) with (hzk a)
  | |- hzk (set_prev_match ?a ?v) = _ => change (hzk (set_prev_match a v)) with (hzk a)
  | |- hzk (set_static_len ?a ?v) = _ => change (hzk (set_static_len a v)) with (hzk a)
  | |- hzk (set_status ?a ?v) = _ => change (hzk (set_status a v)) with (hzk a)
  | |- hzk (set_strategy ?a ?v) = _ => change (hzk (set_strategy a v)) with (hzk a)
  | |- hzk (set_strm ?a ?v) = _ => change (hzk (set_strm a v)) with (hzk a)
  | |- hzk (set_strstart ?a ?v) = _ => change (hzk (set_strstart a v)) with (hzk a)
  | |- hzk (set_sym_end ?a ?v) = _ => change (hzk (set_sym_end a v)) with (hzk a)
  | |- hzk (set_sym_next ?a ?v) = _ => change (hzk (set_sym_next a v)) with (hzk a)
  | |- hzk (set_w_bits ?a ?v) = _ => change (hzk (set_w_bits a v)) with (hzk a)
  | |- hzk (set_w_mask ?a ?v) = _ => change (hzk (set_w_mask a v)) with (hzk a)
  | |- hzk (set_window ?a ?v) = _ => change (hzk (set_window a v)) with (hzk a)
  | |- hzk (set_window_size ?a ?v) = _ => change (hzk (set_window_size a v)) with (hzk a)
  | |- hzk (set_wrap ?a ?v) = _ => change (hzk (set_wrap a v)) with (hzk a)
  | |- hzk (put_byte ?a ?v) = _ => change (hzk (put_byte a v)) with (hzk a)
  | |- hzk (putShortMSB ?a ?v) = _ => change (hzk (putShortMSB a v)) with (hzk a)
  | |- hzk (set_tree_fc ?a ?v ?w) = _ => change (hzk (set_tree_fc a v w)) with (hzk a)
  | |- hzk (set_tree_dl ?a ?v ?w) = _ => change (hzk (set_tree_dl a v w)) with (hzk a)
  | |- hzk (set_max_code ?a ?v ?w) = _ => change (hzk (set_max_code a v w)) with (hzk a)
  | |- hzk (sym_buf_set ?a ?v ?w) = _ => change (hzk (sym_buf_set a v w)) with (hzk a)
  | |- hzk (set_Freq ?a ?v ?w ?x) = _ => change (hzk (set_Freq a v w x)) with (hzk a)
  | |- hzk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hzk_tr_stored_block a x0 x1 x2))
  | |- hzk (tr_align ?a ) = _ => apply (eq_trans (hzk_tr_align a ))
  | |- hzk (flush_pending ?a ) = _ => apply (eq_trans (hzk_flush_pending a ))
  | |- hzk (bi_flush ?a ) = _ => apply (eq_trans (hzk_bi_flush a ))
  | |- hzk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (hzk_tr_tally_lit a x0))
  | |- hzk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (hzk_tr_tally_dist a x0 x1))
  | |- hzk (match ?t with pair _ _ => _ end) = hzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : hzk (fst t) = hzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hzk (fst (match ?t with pair _ _ => _ end)) = hzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : hzk (fst t) = hzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hzk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- hzk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- hzk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- hzk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- hzk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk (if ?c then _ else _) = _ => destruct c
  | |- hzk (fst (if ?c then _ else _)) = _ => destruct c
  | |- hzk ?y = hzk _ => is_var y; assumption
  end.
Ltac hzkgoA := repeat hzkgoA1.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma hzk_read_buf : forall s dst size, hzk (fst (read_buf s dst size)) = hzk s.
Proof. intros. cbv beta delta [read_buf]. hzkgoA. Qed.
Ltac hzkgoD1 :=
  lazymatch goal with
  | |- hzk ?x = hzk ?x => reflexivity
  | |- hzk (let x := ?t in @?E x) = hzk ?s0 =>
      first [ is_var t; change (hzk (E t) = hzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : hzk t = hzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hzk (fst (let x := ?t in @?E x)) = hzk ?s0 =>
      first [ is_var t; change (hzk (fst (E t)) = hzk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : hzk t = hzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hzk (fst (?a, ?b)) = _ => change (hzk (fst (a, b))) with (hzk a)
  | |- hzk (set_bi_buf ?a ?v) = _ => change (hzk (set_bi_buf a v)) with (hzk a)
  | |- hzk (set_bi_valid ?a ?v) = _ => change (hzk (set_bi_valid a v)) with (hzk a)
  | |- hzk (set_bl_count ?a ?v) = _ => change (hzk (set_bl_count a v)) with (hzk a)
  | |- hzk (set_bl_max_code ?a ?v) = _ => change (hzk (set_bl_max_code a v)) with (hzk a)
  | |- hzk (set_bl_tree_dl ?a ?v) = _ => change (hzk (set_bl_tree_dl a v)) with (hzk a)
  | |- hzk (set_bl_tree_fc ?a ?v) = _ => change (hzk (set_bl_tree_fc a v)) with (hzk a)
  | |- hzk (set_block_start ?a ?v) = _ => change (hzk (set_block_start a v)) with (hzk a)
  | |- hzk (set_d_max_code ?a ?v) = _ => change (hzk (set_d_max_code a v)) with (hzk a)
  | |- hzk (set_depth ?a ?v) = _ => change (hzk (set_depth a v)) with (hzk a)
  | |- hzk (set_dyn_dtree_dl ?a ?v) = _ => change (hzk (set_dyn_dtree_dl a v)) with (hzk a)
  | |- hzk (set_dyn_dtree_fc ?a ?v) = _ => change (hzk (set_dyn_dtree_fc a v)) with (hzk a)
  | |- hzk (set_dyn_ltree_dl ?a ?v) = _ => change (hzk (set_dyn_ltree_dl a v)) with (hzk a)
  | |- hzk (set_dyn_ltree_fc ?a ?v) = _ => change (hzk (set_dyn_ltree_fc a v)) with (hzk a)
  | |- hzk (set_good_match ?a ?v) = _ => change (hzk (set_good_match a v)) with (hzk a)
  | |- hzk (set_gzhead ?a ?v) = _ => change (hzk (set_gzhead a v)) with (hzk a)
  | |- hzk (set_gzindex ?a ?v) = _ => change (hzk (set_gzindex a v)) with (hzk a)
  | |- hzk (set_hash_bits ?a ?v) = _ => change (hzk (set_hash_bits a v)) with (hzk a)
  | |- hzk (set_hash_mask ?a ?v) = _ => change (hzk (set_hash_mask a v)) with (hzk a)
  | |- hzk (set_hash_shift ?a ?v) = _ => change (hzk (set_hash_shift a v)) with (hzk a)
  | |- hzk (set_head ?a ?v) = _ => change (hzk (set_head a v)) with (hzk a)
  | |- hzk (set_heap ?a ?v) = _ => change (hzk (set_heap a v)) with (hzk a)
  | |- hzk (set_heap_len ?a ?v) = _ => change (hzk (set_heap_len a v)) with (hzk a)
  | |- hzk (set_heap_max ?a ?v) = _ => change (hzk (set_heap_max a v)) with (hzk a)
  | |- hzk (set_high_water ?a ?v) = _ => change (hzk (set_high_water a v)) with (hzk a)
  | |- hzk (set_ins_h ?a ?v) = _ => change (hzk (set_ins_h a v)) with (hzk a)
  | |- hzk (set_insert ?a ?v) = _ => change (hzk (set_insert a v)) with (hzk a)
  | |- hzk (set_l_max_code ?a ?v) = _ => change (hzk (set_l_max_code a v)) with (hzk a)
  | |- hzk (set_last_flush ?a ?v) = _ => change (hzk (set_last_flush a v)) with (hzk a)
  | |- hzk (set_level ?a ?v) = _ => change (hzk (set_level a v)) with (hzk a)
  | |- hzk (set_lookahead ?a ?v) = _ => change (hzk (set_lookahead a v)) with (hzk a)
  | |- hzk (set_match_available ?a ?v) = _ => change (hzk (set_match_available a v)) with (hzk a)
  | |- hzk (set_match_length ?a ?v) = _ => change (hzk (set_match_length a v)) with (hzk a)
  | |- hzk (set_match_start ?a ?v) = _ => change (hzk (set_match_start a v)) with (hzk a)
  | |- hzk (set_matches ?a ?v) = _ => change (hzk (set_matches a v)) with (hzk a)
  | |- hzk (set_max_chain_length ?a ?v) = _ => change (hzk (set_max_chain_length a v)) with (hzk a)
  | |- hzk (set_max_lazy_match ?a ?v) = _ => change (hzk (set_max_lazy_match a v)) with (hzk a)
  | |- hzk (set_method ?a ?v) = _ => change (hzk (set_method a v)) with (hzk a)
  | |- hzk (set_nice_match ?a ?v) = _ => change (hzk (set_nice_match a v)) with (hzk a)
  | |- hzk (set_opt_len ?a ?v) = _ => change (hzk (set_opt_len a v)) with (hzk a)
  | |- hzk (set_pending ?a ?v) = _ => change (hzk (set_pending a v)) with (hzk a)
  | |- hzk (set_pending_buf ?a ?v) = _ => change (hzk (set_pending_buf a v)) with (hzk a)
  | |- hzk (set_pending_buf_size ?a ?v) = _ => change (hzk (set_pending_buf_size a v)) with (hzk a)
  | |- hzk (set_pending_out ?a ?v) = _ => change (hzk (set_pending_out a v)) with (hzk a)
  | |- hzk (set_prev ?a ?v) = _ => change (hzk (set_prev a v)) with (hzk a)
  | |- hzk (set_prev_length ?a ?v) = _ => change (hzk (set_prev_length a v)) with (hzk a)
  | |- hzk (set_prev_match ?a ?v) = _ => change (hzk (set_prev_match a v)) with (hzk a)
  | |- hzk (set_static_len ?a ?v) = _ => change (hzk (set_static_len a v)) with (hzk a)
  | |- hzk (set_status ?a ?v) = _ => change (hzk (set_status a v)) with (hzk a)
  | |- hzk (set_strategy ?a ?v) = _ => change (hzk (set_strategy a v)) with (hzk a)
  | |- hzk (set_strm ?a ?v) = _ => change (hzk (set_strm a v)) with (hzk a)
  | |- hzk (set_strstart ?a ?v) = _ => change (hzk (set_strstart a v)) with (hzk a)
  | |- hzk (set_sym_end ?a ?v) = _ => change (hzk (set_sym_end a v)) with (hzk a)
  | |- hzk (set_sym_next ?a ?v) = _ => change (hzk (set_sym_next a v)) with (hzk a)
  | |- hzk (set_w_bits ?a ?v) = _ => change (hzk (set_w_bits a v)) with (hzk a)
  | |- hzk (set_w_mask ?a ?v) = _ => change (hzk (set_w_mask a v)) with (hzk a)
  | |- hzk (set_window ?a ?v) = _ => change (hzk (set_window a v)) with (hzk a)
  | |- hzk (set_window_size ?a ?v) = _ => change (hzk (set_window_size a v)) with (hzk a)
  | |- hzk (set_wrap ?a ?v) = _ => change (hzk (set_wrap a v)) with (hzk a)
  | |- hzk (put_byte ?a ?v) = _ => change (hzk (put_byte a v)) with (hzk a)
  | |- hzk (putShortMSB ?a ?v) = _ => change (hzk (putShortMSB a v)) with (hzk a)
  | |- hzk (set_tree_fc ?a ?v ?w) = _ => change (hzk (set_tree_fc a v w)) with (hzk a)
  | |- hzk (set_tree_dl ?a ?v ?w) = _ => change (hzk (set_tree_dl a v w)) with (hzk a)
  | |- hzk (set_max_code ?a ?v ?w) = _ => change (hzk (set_max_code a v w)) with (hzk a)
  | |- hzk (sym_buf_set ?a ?v ?w) = _ => change (hzk (sym_buf_set a v w)) with (hzk a)
  | |- hzk (set_Freq ?a ?v ?w ?x) = _ => change (hzk (set_Freq a v w x)) with (hzk a)
  | |- hzk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hzk_tr_stored_block a x0 x1 x2))
  | |- hzk (tr_align ?a ) = _ => apply (eq_trans (hzk_tr_align a ))
  | |- hzk (flush_pending ?a ) = _ => apply (eq_trans (hzk_flush_pending a ))
  | |- hzk (bi_flush ?a ) = _ => apply (eq_trans (hzk_bi_flush a ))
  | |- hzk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (hzk_tr_tally_lit a x0))
  | |- hzk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (hzk_tr_tally_dist a x0 x1))
  | |- hzk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (hzk_read_buf a x0 x1))
  | |- hzk (match ?t with pair _ _ => _ end) = hzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : hzk (fst t) = hzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hzk (fst (match ?t with pair _ _ => _ end)) = hzk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : hzk (fst t) = hzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hzk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- hzk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- hzk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- hzk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- hzk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk (if ?c then _ else _) = _ => destruct c
  | |- hzk (fst (if ?c then _ else _)) = _ => destruct c
  | |- hzk ?y = hzk _ => is_var y; assumption
  end.
Ltac hzkgoD := repeat hzkgoD1.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma hzk_deflate_stored_body : forall s flush mb, hzk (fst (fst (deflate_stored_body s flush mb))) = hzk s.
Proof.
  intros. cbv beta delta [deflate_stored_body].
  (* [comment removed for export] *)
  repeat (hzkgoD1
          || lazymatch goal with
             | |- hzk (fst (fst (?a, ?b, ?c))) = _ => change (hzk (fst (fst (a, b, c)))) with (hzk a)
             | |- hzk (fst (fst (if ?c then _ else _))) = _ => destruct c
             | |- hzk (fst (fst (let x := ?t in @?E x))) = hzk ?s0 =>
                 first [ is_var t; change (hzk (fst (fst (E t))) = hzk s0); cbv beta
                       | lazymatch type of t with
                         | deflate_state => let H := fresh "Hbk" in assert (H : hzk t = hzk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
                         | _ => generalize t; let y := fresh "v" in intros y
                         end ]
             | |- hzk (fst (fst (match ?t with pair _ _ => _ end))) = hzk ?s0 =>
                 let H := fresh "Hbk" in assert (H : hzk (fst t) = hzk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
             end).
Qed.
Lemma hzk_deflate_stored_loop : forall fuel s flush mb, hzk (fst (deflate_stored_loop fuel s flush mb)) = hzk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_stored_loop].
  pose proof (hzk_deflate_stored_body s flush mb) as X. destruct (deflate_stored_body s flush mb) as [[s1 last] broke]. cbn [fst] in X.
  destruct broke; [exact X|]. destruct (last =? 0); [rewrite IH|]; exact X.
Qed.
Lemma hzk_deflate_stored_fin : forall s flush, hzk (fst (deflate_stored_fin s flush)) = hzk s.
Proof. intros. cbv beta delta [deflate_stored_fin]. hzkgoD. Qed.
