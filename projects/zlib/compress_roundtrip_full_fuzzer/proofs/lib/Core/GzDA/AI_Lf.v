(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzDA.AI_Lf: no block function writes ds_last_flush

    [rcf_ds_last_flush], generated from [GzDA.AI_Gen]'s status walk (its [ss_*] lemmas) with ds_last_flush in place of
    ds_status: fill_window keeps [fw_rest], flush_pending and flush_block_only keep [PF], tr_stored_block keeps it by
    the kit's [keeps] record, the rest are record updates.  For K3's arms ([GzDA.QZ_Arm]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.FillWinModel ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow2 ubsan_halts.Z.RefDeflSlow3
  ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeF ubsan_halts.Z.RefDeflSafeL2 ubsan_halts.Z.RefDeflSafeLF
  ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4 ubsan_halts.Z.RefDeflStored5
  ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzDA.AI_Gen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** ds_last_flush: the primitives *)

Lemma keeps_ds_last_flush : keeps ds_last_flush true true.
Proof.
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
    match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Lemma lf_fill_window : forall s, ds_last_flush (fill_window s) = ds_last_flush s.
Proof. intros s. destruct (fw_rest_fields _ _ (fw_rest_fill_window s)) as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & E & _) & _). exact E. Qed.

Lemma lf_insert_string : forall s x, ds_last_flush (fst (insert_string s x)) = ds_last_flush s.
Proof. intros s x. unfold insert_string. cbn [fst]. dsred. reflexivity. Qed.

Lemma lf_longest_match : forall s c, ds_last_flush (fst (longest_match s c)) = ds_last_flush s.
Proof. intros s c. destruct (longest_match_ms s c) as [ms E]. rewrite E. dsred. reflexivity. Qed.

Lemma lf_tally_lit : forall s c, ds_last_flush (fst (tr_tally_lit s c)) = ds_last_flush s.
Proof. intros s c. unfold tr_tally_lit, set_Freq, sym_buf_set. cbn [fst set_tree_fc]. dsred. reflexivity. Qed.

Lemma lf_tally_dist : forall s d l, ds_last_flush (fst (tr_tally_dist s d l)) = ds_last_flush s.
Proof. intros s d l. unfold tr_tally_dist, set_Freq, sym_buf_set. cbn [fst set_tree_fc]. dsred. reflexivity. Qed.

Lemma lf_flush_pending : forall s, ds_last_flush (flush_pending s) = ds_last_flush s.
Proof. intros s. destruct (PF_fields _ _ (PF_flush_pending s)) as (_ & _ & _ & (_ & _ & _ & _ & _ & E & _)). exact E. Qed.

Lemma lf_flush_block_only : forall s last, ds_last_flush (flush_block_only s last) = ds_last_flush s.
Proof.
  intros s last. rewrite flush_block_only_eq', lf_flush_pending.
  match goal with |- context [tr_flush_block ?a ?b ?c ?d] =>
    destruct (PF_fields _ _ (PF_tfb a b c d)) as (_ & _ & _ & (_ & _ & _ & _ & _ & E & _)); rewrite <- E; generalize (tr_flush_block a b c d) end.
  intros X. dsred. reflexivity.
Qed.

Lemma lf_flush_block : forall s last, ds_last_flush (fst (flush_block s last)) = ds_last_flush s.
Proof. intros s last. rewrite flush_block_eq'. cbn [fst]. apply lf_flush_block_only. Qed.

Lemma lf_tr_stored_block : forall s b l t, ds_last_flush (tr_stored_block s b l t) = ds_last_flush s.
Proof. intros s b l t. exact (k_tr_stored_block ds_last_flush true true keeps_ds_last_flush eq_refl s b l t). Qed.

Lemma lf_read_buf : forall s d n, ds_last_flush (fst (read_buf s d n)) = ds_last_flush s.
Proof. intros s d n. unfold read_buf. cbv zeta. destruct (_ =? 0); [reflexivity|]. destruct d; cbn [fst]; dsred; reflexivity. Qed.

Lemma lf_tail : forall s flush, ds_last_flush (fst (deflate_tail s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold deflate_tail. destruct (flush =? Z_FINISH).
  - rewrite flush_block_eq'. cbn [fst].
    match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end;
      cbn [fst]; apply lf_flush_block_only.
  - destruct (negb _); [| reflexivity].
    rewrite flush_block_eq'. cbn [fst].
    match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end;
      cbn [fst]; apply lf_flush_block_only.
Qed.

(** ** deflate_fast *)

Lemma lf_st_fill : forall s flush, ds_last_flush (fst (st_fill s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold st_fill. destruct (_ <? MIN_LOOKAHEAD); [| reflexivity]. cbv zeta.
  destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; apply lf_fill_window.
Qed.

Lemma lf_st_hash : forall s, ds_last_flush (fst (st_hash s)) = ds_last_flush s.
Proof. intros s. unfold st_hash. destruct (_ <=? _); [apply lf_insert_string | reflexivity]. Qed.

Lemma lf_st_match : forall s hh, ds_last_flush (st_match s hh) = ds_last_flush s.
Proof.
  intros s hh. unfold st_match. destruct (lm_cond s hh); [| reflexivity].
  pose proof (lf_longest_match s hh) as E. destruct (longest_match s hh) as [s' ml]. cbn [fst] in E. dsred. exact E.
Qed.

Lemma lf_fast_insert : forall n s, ds_last_flush (deflate_fast_insert n s) = ds_last_flush s.
Proof.
  induction n as [|n IH]; intros s; [reflexivity|]. cbn [deflate_fast_insert].
  match goal with |- context [insert_string ?a ?b] => pose proof (lf_insert_string a b) as E; destruct (insert_string a b) as [s1 x] end.
  cbn [fst] in E. dsred. dsred in E.
  destruct (negb _); [rewrite IH|]; dsred; exact E.
Qed.

Lemma lf_st_tally : forall s, ds_last_flush (fst (st_tally s)) = ds_last_flush s.
Proof.
  intros s. unfold st_tally, st_dist, st_lit. destruct (_ <=? _).
  - match goal with |- context [tr_tally_dist ?a ?b ?c] => pose proof (lf_tally_dist a b c) as E; destruct (tr_tally_dist a b c) as [s1 b1] end.
    cbn [fst] in E |- *. destruct (ins_cond _); unfold st_ins, st_noins; dsred; rewrite ?lf_fast_insert; dsred; exact E.
  - match goal with |- context [tr_tally_lit ?a ?b] => pose proof (lf_tally_lit a b) as E; destruct (tr_tally_lit a b) as [s1 b1] end.
    cbn [fst] in E |- *. dsred. exact E.
Qed.

Lemma lf_st_bflush : forall s b, ds_last_flush (fst (st_bflush s b)) = ds_last_flush s.
Proof.
  intros s b. unfold st_bflush. destruct b; [| reflexivity].
  pose proof (lf_flush_block s 0) as E. destruct (flush_block s 0) as [s1 [bs|]]; exact E.
Qed.

Lemma lf_st_body : forall s flush, ds_last_flush (fst (st_body s flush)) = ds_last_flush s.
Proof.
  intros s flush. rewrite st_body_eq2. destruct (snd (st_fill s flush)) as [o|]; cbn [fst]; [apply lf_st_fill|].
  unfold st_rest. rewrite lf_st_bflush, lf_st_tally, lf_st_match, lf_st_hash. apply lf_st_fill.
Qed.

Lemma lf_fast_loop : forall n s flush, ds_last_flush (fst (deflate_fast_loop n s flush)) = ds_last_flush s.
Proof.
  induction n as [|n IH]; intros s flush; [reflexivity|]. rewrite loop_step.
  destruct (snd (st_body s flush)); cbn [fst]; rewrite ?IH; apply lf_st_body.
Qed.

Lemma lf_fast : forall s flush, ds_last_flush (fst (deflate_fast s flush)) = ds_last_flush s.
Proof.
  intros s flush. rewrite deflate_fast_eq. destruct (snd (deflate_fast_loop (lz_fuel s) s flush)) as [bs|]; cbn [fst].
  - apply lf_fast_loop.
  - rewrite lf_tail. unfold tail_st. dsred. apply lf_fast_loop.
Qed.

(** ** deflate_slow *)

Lemma lf_st_lm : forall s hh, ds_last_flush (st_lm s hh) = ds_last_flush s.
Proof.
  intros s hh. unfold st_lm. destruct (sl_lm_cond s hh); [| reflexivity]. cbv zeta.
  destruct (sl_filter _); dsred; apply lf_longest_match.
Qed.

Lemma lf_slow_insert : forall n s mi, ds_last_flush (deflate_slow_insert n s mi) = ds_last_flush s.
Proof.
  induction n as [|n IH]; intros s mi; [reflexivity|]. cbn [deflate_slow_insert].
  destruct (_ <=? mi).
  - match goal with |- context [insert_string ?a ?b] => pose proof (lf_insert_string a b) as E end.
    dsred. dsred in E. destruct (negb _); [rewrite IH|]; dsred; exact E.
  - dsred. destruct (negb _); [rewrite IH|]; dsred; reflexivity.
Qed.

Lemma lf_st_sdist : forall s, ds_last_flush (fst (st_sdist s)) = ds_last_flush s.
Proof.
  intros s. unfold st_sdist. cbv zeta.
  match goal with |- context [tr_tally_dist ?a ?b ?c] => pose proof (lf_tally_dist a b c) as E; destruct (tr_tally_dist a b c) as [s1 b1] end.
  cbn [fst] in E |- *. dsred. rewrite lf_slow_insert. dsred. exact E.
Qed.

Lemma lf_st_decide : forall s, ds_last_flush (fst (st_decide s)) = ds_last_flush s.
Proof.
  intros s. unfold st_decide. destruct (dist_cond s); [rewrite lf_st_bflush; apply lf_st_sdist|].
  destruct (negb _).
  - unfold st_slit.
    match goal with |- context [tr_tally_lit ?a ?b] => pose proof (lf_tally_lit a b) as E; destruct (tr_tally_lit a b) as [s1 b1] end.
    cbn [fst] in E |- *. dsred. destruct b1; [rewrite lf_flush_block_only|]; exact E.
  - unfold st_avail. cbn [fst]. dsred. reflexivity.
Qed.

Lemma lf_st_sbody : forall s flush, ds_last_flush (fst (st_sbody s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold st_sbody. destruct (snd (st_fill s flush)) as [o|]; cbn [fst]; [apply lf_st_fill|].
  unfold st_srest. rewrite lf_st_decide, lf_st_lm. unfold prev_st. dsred. rewrite lf_st_hash. apply lf_st_fill.
Qed.

Lemma lf_slow_loop : forall n s flush, ds_last_flush (fst (deflate_slow_loop n s flush)) = ds_last_flush s.
Proof.
  induction n as [|n IH]; intros s flush; [reflexivity|]. rewrite sloop_step'.
  destruct (snd (st_sbody s flush)); cbn [fst]; rewrite ?IH; apply lf_st_sbody.
Qed.

Lemma lf_slow : forall s flush, ds_last_flush (fst (deflate_slow s flush)) = ds_last_flush s.
Proof.
  intros s flush. rewrite deflate_slow_eq. destruct (snd (deflate_slow_loop (lz_fuel s) s flush)) as [bs|]; cbn [fst].
  - apply lf_slow_loop.
  - cbv zeta. rewrite lf_tail. unfold tail_st. dsred.
    destruct (negb _); [unfold break1_st, slit1; cbv zeta; dsred|]; apply lf_slow_loop.
Qed.

(** ** deflate_huff and deflate_rle *)

Lemma lf_st_bflush0 : forall s b, ds_last_flush (fst (st_bflush0 s b)) = ds_last_flush s.
Proof.
  intros s b. unfold st_bflush0. destruct b; [| reflexivity].
  pose proof (lf_flush_block s 0) as E. destruct (flush_block s 0) as [s1 [bs|]]; exact E.
Qed.



Lemma lf_hf_fill : forall s flush, ds_last_flush (fst (hf_fill s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold hf_fill. destruct (_ =? 0); [| reflexivity]. cbv zeta.
  destruct (ds_lookahead (fill_window s) =? 0); [destruct (flush =? Z_NO_FLUSH)|]; cbn [fst]; apply lf_fill_window.
Qed.

Lemma lf_hf_tally : forall s, ds_last_flush (fst (hf_tally s)) = ds_last_flush s.
Proof.
  intros s. unfold hf_tally. cbv zeta.
  match goal with |- context [tr_tally_lit ?a ?b] => pose proof (lf_tally_lit a b) as E; destruct (tr_tally_lit a b) as [s1 b1] end.
  cbn [fst] in E |- *. dsred. dsred in E. exact E.
Qed.

Lemma lf_hf_body : forall s flush, ds_last_flush (fst (hf_body s flush)) = ds_last_flush s.
Proof.
  intros s flush. rewrite hf_body_eq3. destruct (snd (hf_fill s flush)) as [o|]; cbn [fst]; [apply lf_hf_fill|].
  rewrite lf_st_bflush0, lf_hf_tally. apply lf_hf_fill.
Qed.

Lemma lf_huff_loop : forall n s flush, ds_last_flush (fst (deflate_huff_loop n s flush)) = ds_last_flush s.
Proof.
  induction n as [|n IH]; intros s flush; [reflexivity|]. rewrite hloop_step.
  destruct (snd (hf_body s flush)); cbn [fst]; rewrite ?IH; apply lf_hf_body.
Qed.

Lemma lf_huff : forall s flush, ds_last_flush (fst (deflate_huff s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold deflate_huff. pose proof (lf_huff_loop (lz_fuel s) s flush) as E.
  destruct (deflate_huff_loop (lz_fuel s) s flush) as [s1 [bs|]]; cbn [fst] in E |- *; [exact E|].
  rewrite lf_tail. dsred. exact E.
Qed.

Lemma lf_rl_fill : forall s flush, ds_last_flush (fst (rl_fill s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold rl_fill. destruct (_ <=? MAX_MATCH); [| reflexivity]. cbv zeta.
  destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; apply lf_fill_window.
Qed.

Lemma lf_rl_run : forall s, ds_last_flush (rl_run s) = ds_last_flush s.
Proof.
  intros s. unfold rl_run. cbv zeta. destruct (_ && _); [| dsred; reflexivity].
  destruct (rle_cmpk _ _ _ _) as [sc ok]. destruct ok; [| dsred; reflexivity].
  destruct (_ <? _); dsred; reflexivity.
Qed.

Lemma lf_rl_tally : forall s, ds_last_flush (fst (rl_tally s)) = ds_last_flush s.
Proof.
  intros s. unfold rl_tally. destruct (_ <=? _).
  - match goal with |- context [tr_tally_dist ?a ?b ?c] => pose proof (lf_tally_dist a b c) as E; destruct (tr_tally_dist a b c) as [s1 b1] end.
    cbn [fst] in E |- *. dsred. exact E.
  - match goal with |- context [tr_tally_lit ?a ?b] => pose proof (lf_tally_lit a b) as E; destruct (tr_tally_lit a b) as [s1 b1] end.
    cbn [fst] in E |- *. dsred. exact E.
Qed.

Lemma lf_rl_body : forall s flush, ds_last_flush (fst (rl_body s flush)) = ds_last_flush s.
Proof.
  intros s flush. rewrite rl_body_eq3. destruct (snd (rl_fill s flush)) as [o|]; cbn [fst]; [apply lf_rl_fill|].
  rewrite lf_st_bflush0, lf_rl_tally, lf_rl_run. apply lf_rl_fill.
Qed.

Lemma lf_rle_loop : forall n s flush, ds_last_flush (fst (deflate_rle_loop n s flush)) = ds_last_flush s.
Proof.
  induction n as [|n IH]; intros s flush; [reflexivity|]. rewrite rloop_step.
  destruct (snd (rl_body s flush)); cbn [fst]; rewrite ?IH; apply lf_rl_body.
Qed.

Lemma lf_rle : forall s flush, ds_last_flush (fst (deflate_rle s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold deflate_rle. pose proof (lf_rle_loop (lz_fuel s) s flush) as E.
  destruct (deflate_rle_loop (lz_fuel s) s flush) as [s1 [bs|]]; cbn [fst] in E |- *; [exact E|].
  rewrite lf_tail. dsred. exact E.
Qed.

(** ** deflate_stored *)

(** Each step on a variable state, so the kernel never unfolds a composite one. *)
Lemma lf_st_emit1 : forall s flush, ds_last_flush (st_emit1 s flush) = ds_last_flush s.
Proof.
  intros s flush. unfold st_emit1. rewrite lf_flush_pending, <- (lf_tr_stored_block s None 0 (sb_lastv s flush)).
  generalize (tr_stored_block s None 0 (sb_lastv s flush)). intros X. unfold sb_patch. cbv zeta. dsred. reflexivity.
Qed.

Lemma lf_st_lcopy : forall X l, ds_last_flush (st_lcopy X l) = ds_last_flush X.
Proof. intros X l. unfold st_lcopy. dsred. reflexivity. Qed.

Lemma lf_st_copy : forall X l len, ds_last_flush (fst (st_copy X l len)) = ds_last_flush X.
Proof. intros X l len. unfold st_copy. destruct (negb _); [apply lf_st_lcopy | reflexivity]. Qed.

Lemma lf_st_rdo : forall X n, ds_last_flush (st_rdo X n) = ds_last_flush X.
Proof.
  intros X n. unfold st_rdo. destruct (negb _); [| reflexivity].
  pose proof (lf_read_buf X RB_next_out n) as E. destruct (read_buf X RB_next_out n) as [s1 m].
  cbn [fst] in E. dsred. exact E.
Qed.

Lemma lf_st_trip : forall s flush, ds_last_flush (st_trip s flush) = ds_last_flush s.
Proof. intros s flush. unfold st_trip. rewrite lf_st_rdo, lf_st_copy. apply lf_st_emit1. Qed.

Lemma lf_stored_loop : forall n s flush mb, ds_last_flush (fst (deflate_stored_loop n s flush mb)) = ds_last_flush s.
Proof.
  induction n as [|n IH]; intros s flush mb; [reflexivity|]. rewrite sloop_S'.
  destruct (sb_broke s flush mb); [reflexivity|].
  destruct (sb_lastv s flush =? 0); [rewrite IH|]; cbn [fst]; apply lf_st_trip.
Qed.

Lemma lf_st_wupd : forall s u, ds_last_flush (st_wupd s u) = ds_last_flush s.
Proof.
  intros s u. unfold st_wupd. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; dsred; reflexivity.
Qed.

Lemma lf_hw_st : forall s, ds_last_flush (hw_st s) = ds_last_flush s.
Proof. intros s. unfold hw_st. destruct (_ <? _); dsred; reflexivity. Qed.

Lemma lf_st_slide3 : forall s h, ds_last_flush (fst (st_slide3 s h)) = ds_last_flush s.
Proof.
  intros s h. unfold st_slide3. destruct (_ && _); [| reflexivity]. cbv zeta. cbn [fst].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; dsred; reflexivity.
Qed.

Lemma lf_st_fillw : forall s h, ds_last_flush (st_fillw s h) = ds_last_flush s.
Proof.
  intros s h. unfold st_fillw. destruct (negb _); [| reflexivity].
  match goal with |- context [read_buf ?a ?b ?c] => pose proof (lf_read_buf a b c) as E; destruct (read_buf a b c) as [s1 n1] end.
  cbn [fst] in E. dsred. exact E.
Qed.

Lemma lf_st_final : forall s flush, ds_last_flush (fst (st_final s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold st_final. cbv zeta. destruct (_ || _); [| reflexivity]. cbn [fst].
  rewrite lf_flush_pending.
  match goal with |- context [tr_stored_block ?a ?b ?c ?d] => rewrite <- (lf_tr_stored_block a b c d); generalize (tr_stored_block a b c d) end.
  intros X. dsred. reflexivity.
Qed.

Lemma lf_stored : forall s flush, ds_last_flush (fst (deflate_stored s flush)) = ds_last_flush s.
Proof.
  intros s flush. rewrite deflate_stored_eq. cbv zeta.
  assert (E2 : forall u, ds_last_flush (hw_st (st_wupd (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush
                     (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))) u)) = ds_last_flush s).
  { intros u. rewrite lf_hw_st, lf_st_wupd. apply lf_stored_loop. }
  destruct (negb _); [cbn [fst]; apply E2|]. destruct (_ && _); [cbn [fst]; apply E2|].
  rewrite lf_st_final, lf_hw_st, lf_st_fillw, lf_st_slide3. apply E2.
Qed.

(** ** The dispatch *)

Theorem rcf_ds_last_flush : forall s flush, ds_last_flush (fst (run_compress_func s flush)) = ds_last_flush s.
Proof.
  intros s flush. rewrite run_compress_func_dmode. pose proof (dmode_range s) as R.
  assert (C : dmode s = 0 \/ dmode s = 1 \/ dmode s = 2 \/ dmode s = 3 \/ dmode s = 4) by lia.
  destruct C as [C|[C|[C|[C|C]]]]; rewrite C; [apply lf_stored | apply lf_huff | apply lf_rle | apply lf_fast | apply lf_slow].
Qed.
