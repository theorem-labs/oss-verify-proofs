(** * spec/zmodel/DslModelEq — model facts about Deflate.v's deflate() pieces that the m1b kit's DslSpec cites
    (deflate part,             ,           ).

    The kit's DslSpec/ZDefStatus.v uses [proj2] of the two header facts: each header emitter stores BUSY_STATE,
    whatever it returns.  [proj1]: the emitter keeps the state's blocks ([DeflInvBk.bk]). *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters DeflInvBk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the pending-buffer writers never touch [status] *)
Lemma status_bi_flush : forall s, ds_status (bi_flush s) = ds_status s.
Proof. intros s. unfold bi_flush. destruct (_ =? 16); [|destruct (_ <=? _)]; reflexivity. Qed.

Lemma status_flush_pending : forall s, ds_status (flush_pending s) = ds_status s.
Proof.
  intros s. unfold flush_pending, tr_flush_bits. cbv zeta.
  rewrite <- (status_bi_flush s). generalize (bi_flush s). intros x.
  destruct (_ <? _); destruct (_ =? 0); try reflexivity; destruct (_ =? 0); reflexivity.
Qed.

Lemma deflate_zlib_header_facts : forall s,
  bk (fst (deflate_zlib_header s)) = bk s /\ ds_status (fst (deflate_zlib_header s)) = BUSY_STATE.
Proof.
  intros s. split; [apply bk_deflate_zlib_header|].
  unfold deflate_zlib_header. cbv zeta.
  lazymatch goal with |- context [flush_pending ?x] => pose proof (status_flush_pending x) as E end.
  destruct (negb (ds_pending (flush_pending _) =? 0)); cbn [fst]; rewrite ?status_set_last_flush; exact E || (rewrite E; reflexivity).
Qed.

Lemma deflate_gzip_header_facts : forall s,
  bk (fst (deflate_gzip_header s)) = bk s /\ ds_status (fst (deflate_gzip_header s)) = BUSY_STATE.
Proof.
  intros s. split; [apply bk_deflate_gzip_header|].
  unfold deflate_gzip_header. cbv zeta.
  lazymatch goal with |- context [flush_pending ?x] => pose proof (status_flush_pending x) as E end.
  destruct (negb (ds_pending (flush_pending _) =? 0)); cbn [fst]; rewrite ?status_set_last_flush; exact E || (rewrite E; reflexivity).
Qed.
