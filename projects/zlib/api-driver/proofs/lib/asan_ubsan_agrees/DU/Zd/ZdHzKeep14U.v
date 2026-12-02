(*                   (zlib 1.4; the HZ restatement, STAGE 1, row 3): the TWIN of                 for the new pair
   ZdHzNewU.HZ14, whose level-0 clause also reads ds_insert (the sharp bound `Ins p -> p < strstart - insert`).
   A copy of that text with the tuple [hzk] extended by ds_insert and every name hzk.. -> hzk14..; the proofs are
   the same sentences (the functions framed here do not write insert either). ZdHzKeepU itself is not edited: its
   citers keep building until DEQs is turned. NEW (one list row).
   The text copied: *)
(*         (S6.4 part 2, piece (b),           ): the stored path keeps what HZ reads.  efl's DeflInvBk frame machinery
   (proofs and tactics as there), restricted to deflate_stored_body / _loop / _fin, with [hzk14] the fields HZ reads
   (prev, head, w_size, hash_size, level) plus strstart and matches; the parts of DeflInvBk about functions that write
   them are not copied.  deflate_stored_used / _slide / _mid move strstart and matches: ZdDeqDeflate2U states what
   they keep. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(*                   (the third bound `Ins p -> p + MIN_MATCH <= strstart + lookahead`): the tuple gains
   ds_lookahead; the stored path does not write it. *)
Definition hzk14 (s : deflate_state) :=
  (ds_prev s, ds_head s, ds_w_size s, ds_hash_size s, ds_level s, ds_strstart s, ds_matches s, ds_insert s,
   ds_lookahead s).

Lemma hzk14_kp : forall a b, kproj a = kproj b -> hzk14 a = hzk14 b.
Proof.
  intros a b K. unfold hzk14.
  rewrite (kp_prev _ _ K), (kp_head _ _ K), (kp_w_size _ _ K), (kp_hash_size _ _ K), (kp_level _ _ K),
          (kp_strstart _ _ K), (kp_matches _ _ K), (kp_insert _ _ K), (kp_lookahead _ _ K). reflexivity.
Qed.
Lemma hzk14_tr_tally_lit : forall s c, hzk14 (fst (tr_tally_lit s c)) = hzk14 s.
Proof. intros s c. rewrite (hzk14_kp _ _ (kp_tr_tally_lit s c)). reflexivity. Qed.
Lemma hzk14_tr_tally_dist : forall s d l, hzk14 (fst (tr_tally_dist s d l)) = hzk14 s.
Proof. intros s d l. rewrite (hzk14_kp _ _ (kp_tr_tally_dist s d l)). reflexivity. Qed.
Lemma hzk14_tr_stored_block : forall s buf len last, hzk14 (tr_stored_block s buf len last) = hzk14 s.
Proof. intros. exact (hzk14_kp _ _ (kp_tr_stored_block s buf len last)). Qed.
Lemma hzk14_tr_align : forall s, hzk14 (tr_align s) = hzk14 s.
Proof. intros. exact (hzk14_kp _ _ (kp_tr_align s)). Qed.
Lemma hzk14_bi_flush : forall s, hzk14 (bi_flush s) = hzk14 s.
Proof. intros. unfold bi_flush, put_short. destruct (_ =? _); [reflexivity|]. destruct (_ <=? _); reflexivity. Qed.
Lemma hzk14_flush_pending : forall s, hzk14 (flush_pending s) = hzk14 s.
Proof.
  intros. unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (_ =? 0); [apply hzk14_bi_flush|]. rewrite <- (hzk14_bi_flush s). destruct (_ =? 0); reflexivity.
Qed.


Ltac hzk14goA1 :=
  lazymatch goal with
  | |- hzk14 ?x = hzk14 ?x => reflexivity
  | |- hzk14 (let x := ?t in @?E x) = hzk14 ?s0 =>
      first [ is_var t; change (hzk14 (E t) = hzk14 s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : hzk14 t = hzk14 s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hzk14 (fst (let x := ?t in @?E x)) = hzk14 ?s0 =>
      first [ is_var t; change (hzk14 (fst (E t)) = hzk14 s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : hzk14 t = hzk14 s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hzk14 (fst (?a, ?b)) = _ => change (hzk14 (fst (a, b))) with (hzk14 a)
  | |- hzk14 (set_bi_buf ?a ?v) = _ => change (hzk14 (set_bi_buf a v)) with (hzk14 a)
  | |- hzk14 (set_bi_valid ?a ?v) = _ => change (hzk14 (set_bi_valid a v)) with (hzk14 a)
  | |- hzk14 (set_bl_count ?a ?v) = _ => change (hzk14 (set_bl_count a v)) with (hzk14 a)
  | |- hzk14 (set_bl_max_code ?a ?v) = _ => change (hzk14 (set_bl_max_code a v)) with (hzk14 a)
  | |- hzk14 (set_bl_tree_dl ?a ?v) = _ => change (hzk14 (set_bl_tree_dl a v)) with (hzk14 a)
  | |- hzk14 (set_bl_tree_fc ?a ?v) = _ => change (hzk14 (set_bl_tree_fc a v)) with (hzk14 a)
  | |- hzk14 (set_block_start ?a ?v) = _ => change (hzk14 (set_block_start a v)) with (hzk14 a)
  | |- hzk14 (set_d_max_code ?a ?v) = _ => change (hzk14 (set_d_max_code a v)) with (hzk14 a)
  | |- hzk14 (set_depth ?a ?v) = _ => change (hzk14 (set_depth a v)) with (hzk14 a)
  | |- hzk14 (set_dyn_dtree_dl ?a ?v) = _ => change (hzk14 (set_dyn_dtree_dl a v)) with (hzk14 a)
  | |- hzk14 (set_dyn_dtree_fc ?a ?v) = _ => change (hzk14 (set_dyn_dtree_fc a v)) with (hzk14 a)
  | |- hzk14 (set_dyn_ltree_dl ?a ?v) = _ => change (hzk14 (set_dyn_ltree_dl a v)) with (hzk14 a)
  | |- hzk14 (set_dyn_ltree_fc ?a ?v) = _ => change (hzk14 (set_dyn_ltree_fc a v)) with (hzk14 a)
  | |- hzk14 (set_good_match ?a ?v) = _ => change (hzk14 (set_good_match a v)) with (hzk14 a)
  | |- hzk14 (set_gzhead ?a ?v) = _ => change (hzk14 (set_gzhead a v)) with (hzk14 a)
  | |- hzk14 (set_gzindex ?a ?v) = _ => change (hzk14 (set_gzindex a v)) with (hzk14 a)
  | |- hzk14 (set_hash_bits ?a ?v) = _ => change (hzk14 (set_hash_bits a v)) with (hzk14 a)
  | |- hzk14 (set_hash_mask ?a ?v) = _ => change (hzk14 (set_hash_mask a v)) with (hzk14 a)
  | |- hzk14 (set_hash_shift ?a ?v) = _ => change (hzk14 (set_hash_shift a v)) with (hzk14 a)
  | |- hzk14 (set_head ?a ?v) = _ => change (hzk14 (set_head a v)) with (hzk14 a)
  | |- hzk14 (set_heap ?a ?v) = _ => change (hzk14 (set_heap a v)) with (hzk14 a)
  | |- hzk14 (set_heap_len ?a ?v) = _ => change (hzk14 (set_heap_len a v)) with (hzk14 a)
  | |- hzk14 (set_heap_max ?a ?v) = _ => change (hzk14 (set_heap_max a v)) with (hzk14 a)
  | |- hzk14 (set_high_water ?a ?v) = _ => change (hzk14 (set_high_water a v)) with (hzk14 a)
  | |- hzk14 (set_ins_h ?a ?v) = _ => change (hzk14 (set_ins_h a v)) with (hzk14 a)
  | |- hzk14 (set_insert ?a ?v) = _ => change (hzk14 (set_insert a v)) with (hzk14 a)
  | |- hzk14 (set_l_max_code ?a ?v) = _ => change (hzk14 (set_l_max_code a v)) with (hzk14 a)
  | |- hzk14 (set_last_flush ?a ?v) = _ => change (hzk14 (set_last_flush a v)) with (hzk14 a)
  | |- hzk14 (set_level ?a ?v) = _ => change (hzk14 (set_level a v)) with (hzk14 a)
  | |- hzk14 (set_match_available ?a ?v) = _ => change (hzk14 (set_match_available a v)) with (hzk14 a)
  | |- hzk14 (set_match_length ?a ?v) = _ => change (hzk14 (set_match_length a v)) with (hzk14 a)
  | |- hzk14 (set_match_start ?a ?v) = _ => change (hzk14 (set_match_start a v)) with (hzk14 a)
  | |- hzk14 (set_matches ?a ?v) = _ => change (hzk14 (set_matches a v)) with (hzk14 a)
  | |- hzk14 (set_max_chain_length ?a ?v) = _ => change (hzk14 (set_max_chain_length a v)) with (hzk14 a)
  | |- hzk14 (set_max_lazy_match ?a ?v) = _ => change (hzk14 (set_max_lazy_match a v)) with (hzk14 a)
  | |- hzk14 (set_method ?a ?v) = _ => change (hzk14 (set_method a v)) with (hzk14 a)
  | |- hzk14 (set_nice_match ?a ?v) = _ => change (hzk14 (set_nice_match a v)) with (hzk14 a)
  | |- hzk14 (set_opt_len ?a ?v) = _ => change (hzk14 (set_opt_len a v)) with (hzk14 a)
  | |- hzk14 (set_pending ?a ?v) = _ => change (hzk14 (set_pending a v)) with (hzk14 a)
  | |- hzk14 (set_pending_buf ?a ?v) = _ => change (hzk14 (set_pending_buf a v)) with (hzk14 a)
  | |- hzk14 (set_pending_buf_size ?a ?v) = _ => change (hzk14 (set_pending_buf_size a v)) with (hzk14 a)
  | |- hzk14 (set_pending_out ?a ?v) = _ => change (hzk14 (set_pending_out a v)) with (hzk14 a)
  | |- hzk14 (set_prev ?a ?v) = _ => change (hzk14 (set_prev a v)) with (hzk14 a)
  | |- hzk14 (set_prev_length ?a ?v) = _ => change (hzk14 (set_prev_length a v)) with (hzk14 a)
  | |- hzk14 (set_prev_match ?a ?v) = _ => change (hzk14 (set_prev_match a v)) with (hzk14 a)
  | |- hzk14 (set_static_len ?a ?v) = _ => change (hzk14 (set_static_len a v)) with (hzk14 a)
  | |- hzk14 (set_status ?a ?v) = _ => change (hzk14 (set_status a v)) with (hzk14 a)
  | |- hzk14 (set_strategy ?a ?v) = _ => change (hzk14 (set_strategy a v)) with (hzk14 a)
  | |- hzk14 (set_strm ?a ?v) = _ => change (hzk14 (set_strm a v)) with (hzk14 a)
  | |- hzk14 (set_strstart ?a ?v) = _ => change (hzk14 (set_strstart a v)) with (hzk14 a)
  | |- hzk14 (set_sym_end ?a ?v) = _ => change (hzk14 (set_sym_end a v)) with (hzk14 a)
  | |- hzk14 (set_sym_next ?a ?v) = _ => change (hzk14 (set_sym_next a v)) with (hzk14 a)
  | |- hzk14 (set_w_bits ?a ?v) = _ => change (hzk14 (set_w_bits a v)) with (hzk14 a)
  | |- hzk14 (set_w_mask ?a ?v) = _ => change (hzk14 (set_w_mask a v)) with (hzk14 a)
  | |- hzk14 (set_window ?a ?v) = _ => change (hzk14 (set_window a v)) with (hzk14 a)
  | |- hzk14 (set_window_size ?a ?v) = _ => change (hzk14 (set_window_size a v)) with (hzk14 a)
  | |- hzk14 (set_wrap ?a ?v) = _ => change (hzk14 (set_wrap a v)) with (hzk14 a)
  | |- hzk14 (put_byte ?a ?v) = _ => change (hzk14 (put_byte a v)) with (hzk14 a)
  | |- hzk14 (putShortMSB ?a ?v) = _ => change (hzk14 (putShortMSB a v)) with (hzk14 a)
  | |- hzk14 (set_tree_fc ?a ?v ?w) = _ => change (hzk14 (set_tree_fc a v w)) with (hzk14 a)
  | |- hzk14 (set_tree_dl ?a ?v ?w) = _ => change (hzk14 (set_tree_dl a v w)) with (hzk14 a)
  | |- hzk14 (set_max_code ?a ?v ?w) = _ => change (hzk14 (set_max_code a v w)) with (hzk14 a)
  | |- hzk14 (sym_buf_set ?a ?v ?w) = _ => change (hzk14 (sym_buf_set a v w)) with (hzk14 a)
  | |- hzk14 (set_Freq ?a ?v ?w ?x) = _ => change (hzk14 (set_Freq a v w x)) with (hzk14 a)
  | |- hzk14 (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hzk14_tr_stored_block a x0 x1 x2))
  | |- hzk14 (tr_align ?a ) = _ => apply (eq_trans (hzk14_tr_align a ))
  | |- hzk14 (flush_pending ?a ) = _ => apply (eq_trans (hzk14_flush_pending a ))
  | |- hzk14 (bi_flush ?a ) = _ => apply (eq_trans (hzk14_bi_flush a ))
  | |- hzk14 (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (hzk14_tr_tally_lit a x0))
  | |- hzk14 (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (hzk14_tr_tally_dist a x0 x1))
  | |- hzk14 (match ?t with pair _ _ => _ end) = hzk14 ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : hzk14 (fst t) = hzk14 s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hzk14 (fst (match ?t with pair _ _ => _ end)) = hzk14 ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : hzk14 (fst t) = hzk14 s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hzk14 (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- hzk14 (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk14 (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- hzk14 (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk14 (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- hzk14 (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk14 (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- hzk14 (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk14 (if ?c then _ else _) = _ => destruct c
  | |- hzk14 (fst (if ?c then _ else _)) = _ => destruct c
  | |- hzk14 ?y = hzk14 _ => is_var y; assumption
  end.
Ltac hzk14goA := repeat hzk14goA1.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma hzk14_read_buf : forall s dst size, hzk14 (fst (read_buf s dst size)) = hzk14 s.
Proof. intros. cbv beta delta [read_buf]. hzk14goA. Qed.
Ltac hzk14goD1 :=
  lazymatch goal with
  | |- hzk14 ?x = hzk14 ?x => reflexivity
  | |- hzk14 (let x := ?t in @?E x) = hzk14 ?s0 =>
      first [ is_var t; change (hzk14 (E t) = hzk14 s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : hzk14 t = hzk14 s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hzk14 (fst (let x := ?t in @?E x)) = hzk14 ?s0 =>
      first [ is_var t; change (hzk14 (fst (E t)) = hzk14 s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : hzk14 t = hzk14 s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- hzk14 (fst (?a, ?b)) = _ => change (hzk14 (fst (a, b))) with (hzk14 a)
  | |- hzk14 (set_bi_buf ?a ?v) = _ => change (hzk14 (set_bi_buf a v)) with (hzk14 a)
  | |- hzk14 (set_bi_valid ?a ?v) = _ => change (hzk14 (set_bi_valid a v)) with (hzk14 a)
  | |- hzk14 (set_bl_count ?a ?v) = _ => change (hzk14 (set_bl_count a v)) with (hzk14 a)
  | |- hzk14 (set_bl_max_code ?a ?v) = _ => change (hzk14 (set_bl_max_code a v)) with (hzk14 a)
  | |- hzk14 (set_bl_tree_dl ?a ?v) = _ => change (hzk14 (set_bl_tree_dl a v)) with (hzk14 a)
  | |- hzk14 (set_bl_tree_fc ?a ?v) = _ => change (hzk14 (set_bl_tree_fc a v)) with (hzk14 a)
  | |- hzk14 (set_block_start ?a ?v) = _ => change (hzk14 (set_block_start a v)) with (hzk14 a)
  | |- hzk14 (set_d_max_code ?a ?v) = _ => change (hzk14 (set_d_max_code a v)) with (hzk14 a)
  | |- hzk14 (set_depth ?a ?v) = _ => change (hzk14 (set_depth a v)) with (hzk14 a)
  | |- hzk14 (set_dyn_dtree_dl ?a ?v) = _ => change (hzk14 (set_dyn_dtree_dl a v)) with (hzk14 a)
  | |- hzk14 (set_dyn_dtree_fc ?a ?v) = _ => change (hzk14 (set_dyn_dtree_fc a v)) with (hzk14 a)
  | |- hzk14 (set_dyn_ltree_dl ?a ?v) = _ => change (hzk14 (set_dyn_ltree_dl a v)) with (hzk14 a)
  | |- hzk14 (set_dyn_ltree_fc ?a ?v) = _ => change (hzk14 (set_dyn_ltree_fc a v)) with (hzk14 a)
  | |- hzk14 (set_good_match ?a ?v) = _ => change (hzk14 (set_good_match a v)) with (hzk14 a)
  | |- hzk14 (set_gzhead ?a ?v) = _ => change (hzk14 (set_gzhead a v)) with (hzk14 a)
  | |- hzk14 (set_gzindex ?a ?v) = _ => change (hzk14 (set_gzindex a v)) with (hzk14 a)
  | |- hzk14 (set_hash_bits ?a ?v) = _ => change (hzk14 (set_hash_bits a v)) with (hzk14 a)
  | |- hzk14 (set_hash_mask ?a ?v) = _ => change (hzk14 (set_hash_mask a v)) with (hzk14 a)
  | |- hzk14 (set_hash_shift ?a ?v) = _ => change (hzk14 (set_hash_shift a v)) with (hzk14 a)
  | |- hzk14 (set_head ?a ?v) = _ => change (hzk14 (set_head a v)) with (hzk14 a)
  | |- hzk14 (set_heap ?a ?v) = _ => change (hzk14 (set_heap a v)) with (hzk14 a)
  | |- hzk14 (set_heap_len ?a ?v) = _ => change (hzk14 (set_heap_len a v)) with (hzk14 a)
  | |- hzk14 (set_heap_max ?a ?v) = _ => change (hzk14 (set_heap_max a v)) with (hzk14 a)
  | |- hzk14 (set_high_water ?a ?v) = _ => change (hzk14 (set_high_water a v)) with (hzk14 a)
  | |- hzk14 (set_ins_h ?a ?v) = _ => change (hzk14 (set_ins_h a v)) with (hzk14 a)
  | |- hzk14 (set_insert ?a ?v) = _ => change (hzk14 (set_insert a v)) with (hzk14 a)
  | |- hzk14 (set_l_max_code ?a ?v) = _ => change (hzk14 (set_l_max_code a v)) with (hzk14 a)
  | |- hzk14 (set_last_flush ?a ?v) = _ => change (hzk14 (set_last_flush a v)) with (hzk14 a)
  | |- hzk14 (set_level ?a ?v) = _ => change (hzk14 (set_level a v)) with (hzk14 a)
  | |- hzk14 (set_match_available ?a ?v) = _ => change (hzk14 (set_match_available a v)) with (hzk14 a)
  | |- hzk14 (set_match_length ?a ?v) = _ => change (hzk14 (set_match_length a v)) with (hzk14 a)
  | |- hzk14 (set_match_start ?a ?v) = _ => change (hzk14 (set_match_start a v)) with (hzk14 a)
  | |- hzk14 (set_matches ?a ?v) = _ => change (hzk14 (set_matches a v)) with (hzk14 a)
  | |- hzk14 (set_max_chain_length ?a ?v) = _ => change (hzk14 (set_max_chain_length a v)) with (hzk14 a)
  | |- hzk14 (set_max_lazy_match ?a ?v) = _ => change (hzk14 (set_max_lazy_match a v)) with (hzk14 a)
  | |- hzk14 (set_method ?a ?v) = _ => change (hzk14 (set_method a v)) with (hzk14 a)
  | |- hzk14 (set_nice_match ?a ?v) = _ => change (hzk14 (set_nice_match a v)) with (hzk14 a)
  | |- hzk14 (set_opt_len ?a ?v) = _ => change (hzk14 (set_opt_len a v)) with (hzk14 a)
  | |- hzk14 (set_pending ?a ?v) = _ => change (hzk14 (set_pending a v)) with (hzk14 a)
  | |- hzk14 (set_pending_buf ?a ?v) = _ => change (hzk14 (set_pending_buf a v)) with (hzk14 a)
  | |- hzk14 (set_pending_buf_size ?a ?v) = _ => change (hzk14 (set_pending_buf_size a v)) with (hzk14 a)
  | |- hzk14 (set_pending_out ?a ?v) = _ => change (hzk14 (set_pending_out a v)) with (hzk14 a)
  | |- hzk14 (set_prev ?a ?v) = _ => change (hzk14 (set_prev a v)) with (hzk14 a)
  | |- hzk14 (set_prev_length ?a ?v) = _ => change (hzk14 (set_prev_length a v)) with (hzk14 a)
  | |- hzk14 (set_prev_match ?a ?v) = _ => change (hzk14 (set_prev_match a v)) with (hzk14 a)
  | |- hzk14 (set_static_len ?a ?v) = _ => change (hzk14 (set_static_len a v)) with (hzk14 a)
  | |- hzk14 (set_status ?a ?v) = _ => change (hzk14 (set_status a v)) with (hzk14 a)
  | |- hzk14 (set_strategy ?a ?v) = _ => change (hzk14 (set_strategy a v)) with (hzk14 a)
  | |- hzk14 (set_strm ?a ?v) = _ => change (hzk14 (set_strm a v)) with (hzk14 a)
  | |- hzk14 (set_strstart ?a ?v) = _ => change (hzk14 (set_strstart a v)) with (hzk14 a)
  | |- hzk14 (set_sym_end ?a ?v) = _ => change (hzk14 (set_sym_end a v)) with (hzk14 a)
  | |- hzk14 (set_sym_next ?a ?v) = _ => change (hzk14 (set_sym_next a v)) with (hzk14 a)
  | |- hzk14 (set_w_bits ?a ?v) = _ => change (hzk14 (set_w_bits a v)) with (hzk14 a)
  | |- hzk14 (set_w_mask ?a ?v) = _ => change (hzk14 (set_w_mask a v)) with (hzk14 a)
  | |- hzk14 (set_window ?a ?v) = _ => change (hzk14 (set_window a v)) with (hzk14 a)
  | |- hzk14 (set_window_size ?a ?v) = _ => change (hzk14 (set_window_size a v)) with (hzk14 a)
  | |- hzk14 (set_wrap ?a ?v) = _ => change (hzk14 (set_wrap a v)) with (hzk14 a)
  | |- hzk14 (put_byte ?a ?v) = _ => change (hzk14 (put_byte a v)) with (hzk14 a)
  | |- hzk14 (putShortMSB ?a ?v) = _ => change (hzk14 (putShortMSB a v)) with (hzk14 a)
  | |- hzk14 (set_tree_fc ?a ?v ?w) = _ => change (hzk14 (set_tree_fc a v w)) with (hzk14 a)
  | |- hzk14 (set_tree_dl ?a ?v ?w) = _ => change (hzk14 (set_tree_dl a v w)) with (hzk14 a)
  | |- hzk14 (set_max_code ?a ?v ?w) = _ => change (hzk14 (set_max_code a v w)) with (hzk14 a)
  | |- hzk14 (sym_buf_set ?a ?v ?w) = _ => change (hzk14 (sym_buf_set a v w)) with (hzk14 a)
  | |- hzk14 (set_Freq ?a ?v ?w ?x) = _ => change (hzk14 (set_Freq a v w x)) with (hzk14 a)
  | |- hzk14 (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (hzk14_tr_stored_block a x0 x1 x2))
  | |- hzk14 (tr_align ?a ) = _ => apply (eq_trans (hzk14_tr_align a ))
  | |- hzk14 (flush_pending ?a ) = _ => apply (eq_trans (hzk14_flush_pending a ))
  | |- hzk14 (bi_flush ?a ) = _ => apply (eq_trans (hzk14_bi_flush a ))
  | |- hzk14 (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (hzk14_tr_tally_lit a x0))
  | |- hzk14 (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (hzk14_tr_tally_dist a x0 x1))
  | |- hzk14 (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (hzk14_read_buf a x0 x1))
  | |- hzk14 (match ?t with pair _ _ => _ end) = hzk14 ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : hzk14 (fst t) = hzk14 s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hzk14 (fst (match ?t with pair _ _ => _ end)) = hzk14 ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : hzk14 (fst t) = hzk14 s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- hzk14 (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- hzk14 (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk14 (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- hzk14 (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk14 (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- hzk14 (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk14 (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- hzk14 (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- hzk14 (if ?c then _ else _) = _ => destruct c
  | |- hzk14 (fst (if ?c then _ else _)) = _ => destruct c
  | |- hzk14 ?y = hzk14 _ => is_var y; assumption
  end.
Ltac hzk14goD := repeat hzk14goD1.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma hzk14_deflate_stored_body : forall s flush mb, hzk14 (fst (fst (deflate_stored_body s flush mb))) = hzk14 s.
Proof.
  intros. cbv beta delta [deflate_stored_body].
  (* [comment removed for export] *)
  repeat (hzk14goD1
          || lazymatch goal with
             | |- hzk14 (fst (fst (?a, ?b, ?c))) = _ => change (hzk14 (fst (fst (a, b, c)))) with (hzk14 a)
             | |- hzk14 (fst (fst (if ?c then _ else _))) = _ => destruct c
             | |- hzk14 (fst (fst (let x := ?t in @?E x))) = hzk14 ?s0 =>
                 first [ is_var t; change (hzk14 (fst (fst (E t))) = hzk14 s0); cbv beta
                       | lazymatch type of t with
                         | deflate_state => let H := fresh "Hbk" in assert (H : hzk14 t = hzk14 s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
                         | _ => generalize t; let y := fresh "v" in intros y
                         end ]
             | |- hzk14 (fst (fst (match ?t with pair _ _ => _ end))) = hzk14 ?s0 =>
                 let H := fresh "Hbk" in assert (H : hzk14 (fst t) = hzk14 s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
             end).
Qed.
Lemma hzk14_deflate_stored_loop : forall fuel s flush mb, hzk14 (fst (deflate_stored_loop fuel s flush mb)) = hzk14 s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_stored_loop].
  pose proof (hzk14_deflate_stored_body s flush mb) as X. destruct (deflate_stored_body s flush mb) as [[s1 last] broke]. cbn [fst] in X.
  destruct broke; [exact X|]. destruct (last =? 0); [rewrite IH|]; exact X.
Qed.
Lemma hzk14_deflate_stored_fin : forall s flush, hzk14 (fst (deflate_stored_fin s flush)) = hzk14 s.
Proof. intros. cbv beta delta [deflate_stored_fin]. hzk14goD. Qed.
