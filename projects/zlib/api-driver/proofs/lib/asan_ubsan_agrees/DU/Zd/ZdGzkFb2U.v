(*         (Part D, FG (C),           ): the gzhead transfer of DeflInst6x's SAFE predicates, part 3: FB6 itself
   (fb_safe, BINV, cty, tfb_keeps, FBS). NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel ScanModel SendModel CompressModel BuildTreeModel GenBitlenModel
  RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11 DeflateInvKeep OverlayFBS RefDeflFastOk FB6
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdGzkTac ZdGzkBtU ZdGzkFbU ZdGzkFbsU.
Import ListNotations.
Local Open Scope Z_scope.

Lemma cty_gz : forall s g, cty (set_gzhead s g) <-> cty s.
Proof. intros s g. split; intros H; destruct H; constructor; assumption. Qed.

Lemma FBS_gz : forall syms s g buf len last, FBS syms (set_gzhead s g) buf len last <-> FBS syms s buf len last.
Proof.
  intros syms s g buf len last. split; intros H; destruct H; constructor;
    first [ assumption | apply (proj1 (cty_gz s g)); assumption | apply (proj2 (cty_gz s g)); assumption ].
Qed.

Lemma tfb_keeps_gz : forall s t g, tfb_keeps (set_gzhead s g) (set_gzhead t g) <-> tfb_keeps s t.
Proof. intros. unfold tfb_keeps. autorewrite with gzsw. reflexivity. Qed.

#[export] Hint Rewrite fb_safe_gz cty_gz FBS_gz tfb_keeps_gz : gzk.

Lemma FB6_gz : forall s g buf len last, FB6 (set_gzhead s g) buf len last <-> FB6 s buf len last.
Proof. intros. cbv beta delta [FB6]. gzkf g. Qed.
#[export] Hint Rewrite FB6_gz : gzk.
