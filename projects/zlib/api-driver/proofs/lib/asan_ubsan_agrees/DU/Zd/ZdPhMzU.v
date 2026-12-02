(*                   (zlib 1.4; the row "the boundary fact across deflate() at a level <> 0", part 5): [matches]
   stays 0 through the four compressing strategies. 1.4 reads [matches] in deflateParams when the level leaves 0
   (1: slide the hash, 2: clear it), and only deflate_stored raises it. The strategies never raise it: the tally
   macros keep it, init_block (in every block flush) stores 0, and the hash inserts, the match search, fill_window
   and the field stores keep it. So a state with matches = 0 leaves a strategy with matches = 0.
   Purely syntactic over the model: no invariant of the state is used, and no fuel bound.
   Model-level, image free. A LEAF over the model; nothing that exists is edited. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateInvHash DeflateInvKeep OverlayFBS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflInvTally DeflInvFw DeflFastModel DeflSlowModel
  DeflRleModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvFast DeflInvSlow DeflInvSlow2 DeflInvRle DeflInvHuff.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* ===================================================================== *)
(** ** the field stores that keep [matches]: rewrite rules, so no step below is a conversion over a model function *)

Lemma mz_set_strstart : forall s v, ds_matches (set_strstart s v) = ds_matches s. Proof. intros [] v; reflexivity. Qed.
Lemma mz_set_lookahead : forall s v, ds_matches (set_lookahead s v) = ds_matches s. Proof. intros [] v; reflexivity. Qed.
Lemma mz_set_match_length : forall s v, ds_matches (set_match_length s v) = ds_matches s.
Proof. intros [] v; reflexivity. Qed.
Lemma mz_set_match_start : forall s v, ds_matches (set_match_start s v) = ds_matches s.
Proof. intros [] v; reflexivity. Qed.
Lemma mz_set_prev_length : forall s v, ds_matches (set_prev_length s v) = ds_matches s.
Proof. intros [] v; reflexivity. Qed.
Lemma mz_set_prev_match : forall s v, ds_matches (set_prev_match s v) = ds_matches s.
Proof. intros [] v; reflexivity. Qed.
Lemma mz_set_match_available : forall s v, ds_matches (set_match_available s v) = ds_matches s.
Proof. intros [] v; reflexivity. Qed.
Lemma mz_set_insert : forall s v, ds_matches (set_insert s v) = ds_matches s. Proof. intros [] v; reflexivity. Qed.
Lemma mz_set_ins_h : forall s v, ds_matches (set_ins_h s v) = ds_matches s. Proof. intros [] v; reflexivity. Qed.
Lemma mz_set_prev : forall s v, ds_matches (set_prev s v) = ds_matches s. Proof. intros [] v; reflexivity. Qed.
Lemma mz_set_head : forall s v, ds_matches (set_head s v) = ds_matches s. Proof. intros [] v; reflexivity. Qed.
Lemma mz_set_block_start : forall s v, ds_matches (set_block_start s v) = ds_matches s.
Proof. intros [] v; reflexivity. Qed.

Ltac mzs := repeat first
  [ rewrite mz_set_strstart | rewrite mz_set_lookahead | rewrite mz_set_match_length | rewrite mz_set_match_start
  | rewrite mz_set_prev_length | rewrite mz_set_prev_match | rewrite mz_set_match_available | rewrite mz_set_insert
  | rewrite mz_set_ins_h | rewrite mz_set_prev | rewrite mz_set_head | rewrite mz_set_block_start ].

(* ===================================================================== *)
(** ** the steps that keep [matches] *)

Lemma mz_ins : forall s p, ds_matches (fst (insert_string s p)) = ds_matches s.
Proof. intros s p. rewrite (insert_string_eq s p _ eq_refl). unfold ins_chain. mzs. reflexivity. Qed.

Lemma mz_lm : forall s h, ds_matches (fst (longest_match s h)) = ds_matches s.
Proof. intros s h. destruct (longest_match_shape s h) as (v & E). rewrite E. apply mz_set_match_start. Qed.

Lemma mz_tl : forall s c, ds_matches (fst (tr_tally_lit s c)) = ds_matches s.
Proof. intros s c. exact (kp_matches _ _ (kp_tr_tally_lit s c)). Qed.

Lemma mz_td : forall s d l, ds_matches (fst (tr_tally_dist s d l)) = ds_matches s.
Proof. intros s d l. exact (kp_matches _ _ (kp_tr_tally_dist s d l)). Qed.

Lemma mz_fw : forall s, ds_matches (fill_window s) = ds_matches s.
Proof. intros s. exact (fw_matches _ _ (fwz_fill_window s)). Qed.

Lemma mz_bi_flush : forall s, ds_matches (bi_flush s) = ds_matches s.
Proof. intros s. exact (kp_matches _ _ (kp_bi_flush s)). Qed.

Lemma mz_flush_pending : forall s, ds_matches (flush_pending s) = ds_matches s.
Proof.
  intros. unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (_ =? 0); [apply mz_bi_flush|]. rewrite <- (mz_bi_flush s). destruct (_ =? 0); reflexivity.
Qed.

(* ===================================================================== *)
(** ** a block flush stores 0 (init_block) *)

Lemma mz_flush_block_only : forall s last, ds_matches (flush_block_only s last) = 0.
Proof.
  intros s last. unfold flush_block_only. cbv zeta. rewrite mz_flush_pending, mz_set_block_start.
  rewrite (kp_matches _ _ (kp_tr_flush_block s _ _ last)). reflexivity.
Qed.

Lemma mz_flush_block : forall s last, ds_matches (fst (flush_block s last)) = 0.
Proof. intros s last. unfold flush_block. cbv zeta. destruct (_ =? 0); cbn [fst]; apply mz_flush_block_only. Qed.

Lemma mz_after_tally : forall s b, ds_matches s = 0 -> ds_matches (fst (after_tally s b)) = 0.
Proof.
  intros s b H. unfold after_tally. destruct b; [| exact H].
  pose proof (mz_flush_block s 0) as E. destruct (flush_block s 0) as [s1 r]. cbn [fst] in E. destruct r; exact E.
Qed.

Lemma mz_deflate_tail : forall s flush, ds_matches s = 0 -> ds_matches (fst (deflate_tail s flush)) = 0.
Proof.
  intros s flush H. rewrite deflate_tail_14_fst. unfold deflate_tail131.
  destruct (flush =? Z_FINISH).
  - pose proof (mz_flush_block s 1) as E. destruct (flush_block s 1) as [s1 r]. cbn [fst] in E. destruct r; exact E.
  - destruct (negb (ds_sym_next s =? 0)).
    + pose proof (mz_flush_block s 0) as E. destruct (flush_block s 0) as [s1 r]. cbn [fst] in E. destruct r; exact E.
    + exact H.
Qed.

(* ===================================================================== *)
(** ** deflate_fast *)

Lemma mz_istep : forall s, ds_matches (istep s) = ds_matches s.
Proof. intros s. unfold istep. cbv zeta. mzs. rewrite mz_ins. apply mz_set_strstart. Qed.

Lemma mz_fast_insert : forall n s, ds_matches (deflate_fast_insert n s) = ds_matches s.
Proof.
  induction n as [|n IH]; intros s; [reflexivity|].
  rewrite deflate_fast_insert_step. cbv zeta.
  destruct (negb (ds_match_length (istep s) =? 0)); [rewrite IH|]; apply mz_istep.
Qed.

Lemma mz_dispatch : forall s, ds_matches s = 0 -> ds_matches (fst (dispatch_spec s)) = 0.
Proof.
  intros s H. unfold dispatch_spec.
  destruct (MIN_MATCH <=? ds_match_length s).
  - pose proof (mz_td s (wrap32 (ds_strstart s - ds_match_start s)) (ds_match_length s - MIN_MATCH)) as E.
    destruct (tr_tally_dist s (wrap32 (ds_strstart s - ds_match_start s)) (ds_match_length s - MIN_MATCH)) as [t bf].
    cbn [fst] in E. cbv beta iota zeta.
    apply mz_after_tally.
    match goal with |- context [if ?c then _ else _] => destruct c end.
    + mzs. rewrite mz_fast_insert. mzs. congruence.
    + mzs. congruence.
  - pose proof (mz_tl s (arr_get (ds_window s) (ds_strstart s))) as E.
    destruct (tr_tally_lit s (arr_get (ds_window s) (ds_strstart s))) as [t bf]. cbn [fst] in E.
    cbv beta iota zeta. apply mz_after_tally. mzs. congruence.
Qed.

Lemma mz_p1 : forall s, ds_matches s = 0 -> ds_matches (fst (p1_spec s)) = 0.
Proof.
  intros s H. unfold p1_spec.
  assert (G : forall x hh, ds_matches x = 0 ->
     ds_matches (fst (dispatch_spec
        (if negb (hh =? NIL) && (wrap32 (ds_strstart x - hh) <=? ds_w_size x - MIN_LOOKAHEAD)
         then let '(s0, ml) := longest_match x hh in set_match_length s0 ml else x))) = 0).
  { intros x hh Hx. apply mz_dispatch. destruct (_ && _); [| exact Hx].
    pose proof (mz_lm x hh) as E. destruct (longest_match x hh) as [x1 ml]. cbn [fst] in E. cbv beta iota. mzs.
    congruence. }
  destruct (MIN_MATCH <=? ds_lookahead s).
  - pose proof (mz_ins s (ds_strstart s)) as E. destruct (insert_string s (ds_strstart s)) as [s1 hh]. cbn [fst] in E.
    cbv beta iota zeta. apply G. congruence.
  - cbv beta iota zeta. apply G. exact H.
Qed.

Lemma mz_fast_body : forall s flush, ds_matches s = 0 -> ds_matches (fst (deflate_fast_body s flush)) = 0.
Proof.
  intros s flush H. rewrite deflate_fast_body_eq.
  assert (H1 : ds_matches (fill_window s) = 0) by (rewrite mz_fw; exact H).
  destruct (ds_lookahead s <? MIN_LOOKAHEAD); [| exact (mz_p1 s H)].
  cbv zeta. destruct (_ && _); [exact H1|]. destruct (_ =? 0); [exact H1|]. exact (mz_p1 _ H1).
Qed.

Lemma mz_fast_loop : forall n s flush, ds_matches s = 0 -> ds_matches (fst (deflate_fast_loop n s flush)) = 0.
Proof.
  induction n as [|n IH]; intros s flush H; [exact H|].
  rewrite deflate_fast_loop_step.
  pose proof (mz_fast_body s flush H) as E. destruct (deflate_fast_body s flush) as [s1 o]. cbn [fst] in E.
  destruct o; [apply IH; exact E | exact E | exact E].
Qed.

Lemma mz_fast : forall s flush, ds_matches s = 0 -> ds_matches (fst (deflate_fast s flush)) = 0.
Proof.
  intros s flush H. unfold deflate_fast.
  pose proof (mz_fast_loop (lz_fuel s) s flush H) as E. destruct (deflate_fast_loop (lz_fuel s) s flush) as [s1 r].
  cbn [fst] in E. destruct r; [exact E|]. cbv zeta. apply mz_deflate_tail. mzs. exact E.
Qed.

(* ===================================================================== *)
(** ** deflate_slow *)

Lemma mz_sistep : forall s mi, ds_matches (sistep s mi) = ds_matches s.
Proof.
  intros s mi. unfold sistep. cbv zeta. rewrite mz_set_prev_length.
  destruct (_ <=? mi); [rewrite mz_ins|]; apply mz_set_strstart.
Qed.

Lemma mz_slow_insert : forall n s mi, ds_matches (deflate_slow_insert n s mi) = ds_matches s.
Proof.
  induction n as [|n IH]; intros s mi; [reflexivity|].
  rewrite deflate_slow_insert_step. cbv zeta.
  destruct (negb (ds_prev_length (sistep s mi) =? 0)); [rewrite IH|]; apply mz_sistep.
Qed.

Lemma mz_slow_front2 : forall s hh, ds_matches (DeflInvSlow2.slow_front2 s hh) = ds_matches s.
Proof.
  intros s hh. unfold DeflInvSlow2.slow_front2. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; [| mzs; reflexivity].
  match goal with |- context [longest_match ?x hh] =>
    pose proof (mz_lm x hh) as E; destruct (longest_match x hh) as [sx ml] end.
  cbn [fst] in E. revert E. mzs. intros E. cbv beta iota.
  match goal with |- context [if ?c then _ else _] => destruct c end; mzs; exact E.
Qed.

Lemma mz_slow_front : forall s, ds_matches (DeflInvSlow2.slow_front s) = ds_matches s.
Proof.
  intros s. unfold DeflInvSlow2.slow_front.
  destruct (MIN_MATCH <=? ds_lookahead s).
  - pose proof (mz_ins s (ds_strstart s)) as E. destruct (insert_string s (ds_strstart s)) as [s1 hh]. cbn [fst] in E.
    cbv beta iota zeta. rewrite mz_slow_front2. exact E.
  - cbv beta iota zeta. apply mz_slow_front2.
Qed.

Lemma mz_sdispatch : forall s, ds_matches s = 0 -> ds_matches (fst (sdispatch s)) = 0.
Proof.
  intros s H. unfold sdispatch.
  destruct (_ && _).
  - cbv zeta.
    match goal with |- context [tr_tally_dist s ?d ?l] =>
      pose proof (mz_td s d l) as E; destruct (tr_tally_dist s d l) as [t bf] end.
    cbn [fst] in E. cbv beta iota zeta.
    destruct bf.
    + match goal with |- context [flush_block ?x 0] =>
        pose proof (mz_flush_block x 0) as F; destruct (flush_block x 0) as [u r] end.
      cbn [fst] in F. destruct r; exact F.
    + cbn [fst]. mzs. rewrite mz_slow_insert. mzs. congruence.
  - destruct (negb (ds_match_available s =? 0)).
    + match goal with |- context [tr_tally_lit s ?c] =>
        pose proof (mz_tl s c) as E; destruct (tr_tally_lit s c) as [t bf] end.
      cbn [fst] in E. cbv beta iota zeta.
      assert (E' : ds_matches (if bf then flush_block_only t 0 else t) = 0)
        by (destruct bf; [apply mz_flush_block_only | congruence]).
      set (t' := if bf then flush_block_only t 0 else t) in *. clearbody t'.
      destruct (_ =? 0); cbn [fst]; mzs; exact E'.
    + cbv zeta. cbn [fst]. mzs. exact H.
Qed.

Lemma mz_slow_p1 : forall s, ds_matches s = 0 -> ds_matches (fst (slow_p1 s)) = 0.
Proof. intros s H. rewrite DeflInvSlow2.slow_p1_front. apply mz_sdispatch. rewrite mz_slow_front. exact H. Qed.

Lemma mz_slow_body : forall s flush, ds_matches s = 0 -> ds_matches (fst (deflate_slow_body s flush)) = 0.
Proof.
  intros s flush H. rewrite deflate_slow_body_eq.
  assert (H1 : ds_matches (fill_window s) = 0) by (rewrite mz_fw; exact H).
  destruct (ds_lookahead s <? MIN_LOOKAHEAD); [| exact (mz_slow_p1 s H)].
  cbv zeta. destruct (_ && _); [exact H1|]. destruct (_ =? 0); [exact H1|]. exact (mz_slow_p1 _ H1).
Qed.

Lemma mz_slow_loop : forall n s flush, ds_matches s = 0 -> ds_matches (fst (deflate_slow_loop n s flush)) = 0.
Proof.
  induction n as [|n IH]; intros s flush H; [exact H|].
  rewrite deflate_slow_loop_step.
  pose proof (mz_slow_body s flush H) as E. destruct (deflate_slow_body s flush) as [s1 o]. cbn [fst] in E.
  destruct o; [apply IH; exact E | exact E | exact E].
Qed.

Lemma mz_slow : forall s flush, ds_matches s = 0 -> ds_matches (fst (deflate_slow s flush)) = 0.
Proof.
  intros s flush H. unfold deflate_slow.
  pose proof (mz_slow_loop (lz_fuel s) s flush H) as E. destruct (deflate_slow_loop (lz_fuel s) s flush) as [s1 r].
  cbn [fst] in E. destruct r; [exact E|]. cbv zeta. apply mz_deflate_tail. rewrite mz_set_insert.
  destruct (negb (ds_match_available s1 =? 0)); [| exact E].
  match goal with |- context [tr_tally_lit s1 ?c] =>
    pose proof (mz_tl s1 c) as T; destruct (tr_tally_lit s1 c) as [t bf] end.
  cbn [fst] in T. cbv beta iota. mzs. congruence.
Qed.

(* ===================================================================== *)
(** ** deflate_rle, deflate_huff *)

Lemma mz_rscan : forall s, ds_matches (rscan s) = ds_matches s.
Proof.
  intros s. unfold rscan.
  destruct (_ && _); [| reflexivity]. cbv zeta.
  destruct (rle_cmpk _ _ _ _) as [sc ok]. destruct ok; [| reflexivity].
  destruct (_ <? _); mzs; reflexivity.
Qed.

Lemma mz_lit_core : forall s, ds_matches (fst (lit_core s)) = ds_matches s.
Proof.
  intros s. unfold lit_core.
  pose proof (mz_tl s (arr_get (ds_window s) (ds_strstart s))) as E.
  destruct (tr_tally_lit s (arr_get (ds_window s) (ds_strstart s))) as [t bf]. cbn [fst] in E |- *. mzs. exact E.
Qed.

Lemma mz_rtally_out : forall s, ds_matches (rtally_out s) = ds_matches s.
Proof. intros s. unfold rtally_out, rtally_core. mzs. apply mz_td. Qed.

Lemma mz_rbody : forall s, ds_matches s = 0 -> ds_matches (fst (rbody_spec s)) = 0.
Proof.
  intros s H. unfold rbody_spec, rdispatch.
  assert (H2 : ds_matches (rscan (set_match_length s 0)) = 0) by (rewrite mz_rscan, mz_set_match_length; exact H).
  destruct (_ <=? _); apply mz_after_tally; [rewrite mz_rtally_out | rewrite mz_lit_core]; exact H2.
Qed.

Lemma mz_hbody : forall s, ds_matches s = 0 -> ds_matches (fst (DeflInvHuff.hbody s)) = 0.
Proof.
  intros s H. unfold DeflInvHuff.hbody.
  pose proof (mz_lit_core (set_match_length s 0)) as E. rewrite mz_set_match_length in E.
  destruct (lit_core (set_match_length s 0)) as [s1 b]. cbn [fst] in E.
  apply mz_after_tally. rewrite E. exact H.
Qed.

Lemma mz_rle_body : forall s flush, ds_matches s = 0 -> ds_matches (fst (deflate_rle_body s flush)) = 0.
Proof.
  intros s flush H. rewrite deflate_rle_body_eq.
  assert (H1 : ds_matches (fill_window s) = 0) by (rewrite mz_fw; exact H).
  destruct (ds_lookahead s <=? MAX_MATCH); [| exact (mz_rbody s H)].
  cbv zeta. destruct (_ && _); [exact H1|]. destruct (_ =? 0); [exact H1|]. exact (mz_rbody _ H1).
Qed.

Lemma mz_huff_body : forall s flush, ds_matches s = 0 -> ds_matches (fst (deflate_huff_body s flush)) = 0.
Proof.
  intros s flush H. rewrite DeflInvHuff.deflate_huff_body_eq.
  assert (H1 : ds_matches (fill_window s) = 0) by (rewrite mz_fw; exact H).
  destruct (ds_lookahead s =? 0); [| exact (mz_hbody s H)].
  cbv zeta. destruct (ds_lookahead (fill_window s) =? 0); [destruct (flush =? Z_NO_FLUSH); exact H1|].
  exact (mz_hbody _ H1).
Qed.

Lemma mz_rle_loop : forall n s flush, ds_matches s = 0 -> ds_matches (fst (deflate_rle_loop n s flush)) = 0.
Proof.
  induction n as [|n IH]; intros s flush H; [exact H|].
  rewrite deflate_rle_loop_step.
  pose proof (mz_rle_body s flush H) as E. destruct (deflate_rle_body s flush) as [s1 o]. cbn [fst] in E.
  destruct o; [apply IH; exact E | exact E | exact E].
Qed.

Lemma mz_huff_loop : forall n s flush, ds_matches s = 0 -> ds_matches (fst (deflate_huff_loop n s flush)) = 0.
Proof.
  induction n as [|n IH]; intros s flush H; [exact H|].
  rewrite DeflInvHuff.deflate_huff_loop_step.
  pose proof (mz_huff_body s flush H) as E. destruct (deflate_huff_body s flush) as [s1 o]. cbn [fst] in E.
  destruct o; [apply IH; exact E | exact E | exact E].
Qed.

Lemma mz_rle : forall s flush, ds_matches s = 0 -> ds_matches (fst (deflate_rle s flush)) = 0.
Proof.
  intros s flush H. unfold deflate_rle.
  pose proof (mz_rle_loop (lz_fuel s) s flush H) as E. destruct (deflate_rle_loop (lz_fuel s) s flush) as [s1 r].
  cbn [fst] in E. destruct r; [exact E|]. cbv zeta. apply mz_deflate_tail. exact E.
Qed.

Lemma mz_huff : forall s flush, ds_matches s = 0 -> ds_matches (fst (deflate_huff s flush)) = 0.
Proof.
  intros s flush H. unfold deflate_huff.
  pose proof (mz_huff_loop (lz_fuel s) s flush H) as E. destruct (deflate_huff_loop (lz_fuel s) s flush) as [s1 r].
  cbn [fst] in E. destruct r; [exact E|]. cbv zeta. apply mz_deflate_tail. exact E.
Qed.

(* ===================================================================== *)
(** ** the strategy call of deflate() at a level <> 0 *)
Theorem mz_strategies : forall s flush, ds_level s <> 0 -> ds_matches s = 0 ->
  ds_matches (fst (run_compress_func s flush)) = 0.
Proof.
  intros s flush Hl H. unfold run_compress_func.
  destruct (Z.eqb_spec (ds_level s) 0) as [E|E]; [contradiction|].
  destruct (_ =? Z_HUFFMAN_ONLY); [apply mz_huff; exact H|].
  destruct (_ =? Z_RLE); [apply mz_rle; exact H|].
  destruct (_ <=? 3); [apply mz_fast | apply mz_slow]; exact H.
Qed.
