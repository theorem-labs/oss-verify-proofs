(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarReq InflateTabSame.
Local Open Scope Z_scope.

 
Lemma cart_tabs : forall s, InflateCarReq.CARt s <-> InflateTabSame.TABS s.
Proof. intros s. split; intros H; exact H. Qed.

Theorem carw_tabs : forall s, InflateCarReq.CARw s -> InflateTabSame.TABS s.
Proof. intros s H. exact (proj2 (proj2 (proj2 H))). Qed.

 
Lemma tabs_cart_tq : forall s t, InflateCarReq.ctq s t -> InflateTabSame.TABS s -> InflateTabSame.TABS t.
Proof. intros s t Q T. exact (InflateCarReq.cart_ctq s t Q T). Qed.
