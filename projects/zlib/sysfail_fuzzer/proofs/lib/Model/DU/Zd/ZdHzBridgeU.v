(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateInvHash DeflateDeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflPend DeflPendFwPost.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdHzNewU.
Local Open Scope Z_scope.

Lemma pend_view_is : ZdHzNewU.pend_view = DeflPend.pend_view.
Proof. reflexivity. Qed.

Lemma HZn_is : ZdHzNewU.HZn = DeflPend.HZn.
Proof. reflexivity. Qed.

Lemma PH_is : ZdHzNewU.PH = DeflPend.PH.
Proof. reflexivity. Qed.

 
Lemma FWQ14_is : ZdHzNewU.FWQ14 = DeflPendFwPost.FWQ.
Proof. reflexivity. Qed.

 
Lemma HZn_dcpy14 : forall s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb',
  HZn s1 s2 -> dcoreq s2 = dcoreq s1 ->
  0 < ds_w_size s1 -> 0 <= ds_strstart s1 - ds_insert s1 < 2 ^ 32 ->
  HZn (DeflPend.dcpy14 s1 b0 bw bp bh bb gw gp gb) (DeflPend.dcpy14 s2 b0 bw bp bh bb gw' gp' gb').
Proof. rewrite HZn_is. exact DeflPend.HZn_dcpy14. Qed.

 
Lemma PH_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  PH s -> 0 < ds_w_size s -> 0 <= ds_strstart s - ds_insert s < 2 ^ 32 ->
  PH (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb).
Proof. rewrite PH_is. exact DeflPend.PH_dcpy14. Qed.

Lemma HZ14_dcpy14 : forall s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb',
  HZ14 s1 s2 -> dcoreq s2 = dcoreq s1 ->
  0 < ds_w_size s1 -> 0 <= ds_strstart s1 - ds_insert s1 < 2 ^ 32 ->
  HZ14 (DeflPend.dcpy14 s1 b0 bw bp bh bb gw gp gb) (DeflPend.dcpy14 s2 b0 bw bp bh bb gw' gp' gb').
Proof.
  intros s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb' (HN & HP & HM & HQ) C W R. split; [| split; [| split]].
  - exact (HZn_dcpy14 s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb' HN C W R).
  - exact (PH_dcpy14 s1 b0 bw bp bh bb gw gp gb HP W R).
  -   exact HM.
  -   intros L. exact (FWQ14_by s1 _ eq_refl eq_refl (HQ L)).
Qed.
