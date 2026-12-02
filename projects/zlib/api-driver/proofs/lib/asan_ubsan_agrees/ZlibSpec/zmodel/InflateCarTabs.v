(*                   (            's        of       , U-MODEL row 02's carrier). NEW, image-free, small.
   THE READER of CARw's fourth conjunct: InflateCarReq.CARt is InflateTabSame.TABS (      's table invariant) spelled
   out, so every inflate slot's carrier gives TABS of its state: carw_tabs. The original images' arm 23 (the issued
   inflateCopy) reads it and goes on with InflateTabSeq.seq_tabs and DU/Zi/ZiCopyTabsU.issued_dist_cp.
   A text of its own: it is the one place that loads both InflateCarReq (light, under every layer statement text)
   and InflateTabSame (on the kp frames). No open proof and no assumed statement. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarReq InflateTabSame.
Local Open Scope Z_scope.

(** the two are the same proposition, by unfolding *)
Lemma cart_tabs : forall s, InflateCarReq.CARt s <-> InflateTabSame.TABS s.
Proof. intros s. split; intros H; exact H. Qed.

Theorem carw_tabs : forall s, InflateCarReq.CARw s -> InflateTabSame.TABS s.
Proof. intros s H. exact (proj2 (proj2 (proj2 H))). Qed.

(** the step relation is InflateTabsCall's, restated over the carrier's copy *)
Lemma tabs_cart_tq : forall s t, InflateCarReq.ctq s t -> InflateTabSame.TABS s -> InflateTabSame.TABS t.
Proof. intros s t Q T. exact (InflateCarReq.cart_ctq s t Q T). Qed.
