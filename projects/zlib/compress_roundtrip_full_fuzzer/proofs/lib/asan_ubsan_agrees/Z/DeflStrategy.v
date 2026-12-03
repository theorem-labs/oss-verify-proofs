(** * Z.DeflStrategy — deflate keeps the strategy (gzio overlay, learnings-courier,           )

    In gzio trees the taint invariant INV allows every strategy 0 .. Z_FIXED, so compress's call invariant (Z.ZApiOkC)
    carries [ds_strategy = 0] itself; this file shows that a deflate call keeps it.  [run_compress_func]'s half is
    GzDA.AI_Sg's [rcf_ds_strategy]; the rest is deflate_core's headers, flushes and trailer. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import FlushBlockModel TrSmallModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzDA Require Import AI_Sg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma sg_tr_align s : ds_strategy (tr_align s) = ds_strategy s.
Proof.
  rewrite tr_align_unfold, (k_bi_flush ds_strategy true true keeps_ds_strategy eq_refl),
    !(k_send_bits ds_strategy true true keeps_ds_strategy eq_refl). reflexivity.
Qed.

Lemma sg_put_byte s c : ds_strategy (put_byte s c) = ds_strategy s. Proof. reflexivity. Qed.
Lemma sg_putShortMSB s b : ds_strategy (putShortMSB s b) = ds_strategy s. Proof. reflexivity. Qed.
Lemma sg_set_last_flush s v : ds_strategy (set_last_flush s v) = ds_strategy s. Proof. reflexivity. Qed.
Lemma sg_set_status s v : ds_strategy (set_status s v) = ds_strategy s. Proof. reflexivity. Qed.
Lemma sg_set_strm s v : ds_strategy (set_strm s v) = ds_strategy s. Proof. reflexivity. Qed.
Lemma sg_set_wrap s v : ds_strategy (set_wrap s v) = ds_strategy s. Proof. reflexivity. Qed.
Lemma sg_set_strstart s v : ds_strategy (set_strstart s v) = ds_strategy s. Proof. reflexivity. Qed.
Lemma sg_set_block_start s v : ds_strategy (set_block_start s v) = ds_strategy s. Proof. reflexivity. Qed.
Lemma sg_set_insert s v : ds_strategy (set_insert s v) = ds_strategy s. Proof. reflexivity. Qed.
Lemma sg_clear_hash s : ds_strategy (clear_hash s) = ds_strategy s. Proof. reflexivity. Qed.
Lemma sg_err_return s e : ds_strategy (fst (err_return s e)) = ds_strategy s. Proof. reflexivity. Qed.

Local Ltac sg_rw :=
  repeat first [ rewrite sg_flush_pending | rewrite sg_tr_stored_block | rewrite sg_tr_align | rewrite sg_put_byte
               | rewrite sg_putShortMSB | rewrite sg_set_last_flush | rewrite sg_set_status | rewrite sg_set_strm
               | rewrite sg_set_wrap | rewrite sg_set_strstart | rewrite sg_set_block_start | rewrite sg_set_insert
               | rewrite sg_clear_hash | rewrite sg_err_return ].

(** [fst] of a closed if: split it *)
Local Ltac sg_fst_if :=
  repeat match goal with |- context [fst (if ?c then _ else _)] => destruct c; cbn [fst] end.

Lemma sg_zhdr s : ds_strategy (fst (deflate_zlib_header s)) = ds_strategy s.
Proof.
  unfold deflate_zlib_header. cbv zeta. sg_fst_if; sg_rw;
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; sg_rw; reflexivity.
Qed.

Lemma sg_gzhdr s : ds_strategy (fst (deflate_gzip_header s)) = ds_strategy s.
Proof.
  unfold deflate_gzip_header. cbv zeta. sg_fst_if; sg_rw;
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; sg_rw; reflexivity.
Qed.

Lemma sg_trailer s : ds_strategy (fst (deflate_trailer s)) = ds_strategy s.
Proof.
  unfold deflate_trailer. cbv zeta. cbn [fst]. sg_rw.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; sg_rw; reflexivity.
Qed.

(** close [ds_strategy t = ds_strategy s] along the chain of [ds_strategy t_k = ds_strategy (.. t_(k-1) ..)] facts *)
Local Ltac sg_close :=
  repeat (sg_rw; first [ reflexivity
                       | match goal with H : ds_strategy ?t = _ |- context [ds_strategy ?t] => rewrite H; clear H end
                       | match goal with |- context [ds_strategy (if ?c then _ else _)] => destruct c end ]).

Lemma sg_blocks s flush : ds_strategy (fst (deflate_blocks s flush)) = ds_strategy s.
Proof.
  unfold deflate_blocks.
  match goal with |- context [fst (if ?c then _ else _)] => destruct c end; [|reflexivity].
  pose proof (rcf_ds_strategy s flush) as HS.
  destruct (run_compress_func s flush) as [t b]. cbn [fst] in HS. cbv beta iota zeta.
  sg_fst_if; sg_close.
Qed.

Lemma sg_core s flush : ds_strategy (fst (deflate_core s flush)) = ds_strategy s.
Proof.
  unfold deflate_core, err_return.
  repeat first
    [ progress cbv beta iota zeta
    | progress cbn [fst snd]
    | match goal with |- context [fst (if ?c then _ else _)] => destruct c end
    | match goal with |- context [match (if ?c then _ else _) with pair _ _ => _ end] => destruct c end
    | match goal with |- context [match deflate_zlib_header ?x with pair _ _ => _ end] =>
        let H := fresh "HS" in pose proof (sg_zhdr x) as H; destruct (deflate_zlib_header x); cbn [fst] in H end
    | match goal with |- context [match deflate_gzip_header ?x with pair _ _ => _ end] =>
        let H := fresh "HS" in pose proof (sg_gzhdr x) as H; destruct (deflate_gzip_header x); cbn [fst] in H end
    | match goal with |- context [match deflate_blocks ?x ?f with pair _ _ => _ end] =>
        let H := fresh "HS" in pose proof (sg_blocks x f) as H; destruct (deflate_blocks x f); cbn [fst] in H end
    | match goal with |- context [fst (deflate_trailer ?x)] =>
        let H := fresh "HS" in pose proof (sg_trailer x) as H; destruct (deflate_trailer x); cbn [fst] in H end
    | match goal with |- context [match ?o with Some _ => _ | None => _ end] => destruct o end ];
  sg_close.
Qed.

Theorem sg_deflate_m s zc flush : ds_strategy (fst (deflate_m s zc flush)) = ds_strategy s.
Proof.
  unfold deflate_m. pose proof (sg_core (set_strm s (cstrm_of_call zc)) flush) as H.
  destruct (deflate_core _ flush). cbn [fst] in H |- *. rewrite H. reflexivity.
Qed.
