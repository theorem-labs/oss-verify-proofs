(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require InffastSafe.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Lemma dodist_ok_head : forall x s h IN ON WN k here f,
  InffastSafe.dodist_ok x (iset_head s h) IN ON WN k here f = InffastSafe.dodist_ok x s IN ON WN k here f.
Proof.
  intros x s h IN ON WN k. induction k as [|k IH]; intros here f; [reflexivity|].
  cbn [InffastSafe.dodist_ok]. rewrite ?InflatePHead.code_at_head, ?IH. reflexivity.
Qed.

Lemma dolen_ok_head : forall x s h IN ON WN k here f,
  InffastSafe.dolen_ok x (iset_head s h) IN ON WN k here f = InffastSafe.dolen_ok x s IN ON WN k here f.
Proof.
  intros x s h IN ON WN k. induction k as [|k IH]; intros here f; [reflexivity|].
  cbn [InffastSafe.dolen_ok]. rewrite ?InflatePHead.code_at_head, ?dodist_ok_head, ?IH. reflexivity.
Qed.

Lemma trip_ok_head : forall x s h IN ON WN f,
  InffastSafe.trip_ok x (iset_head s h) IN ON WN f = InffastSafe.trip_ok x s IN ON WN f.
Proof.
  intros x s h IN ON WN f. unfold InffastSafe.trip_ok. rewrite InflatePHead.code_at_head, dolen_ok_head. reflexivity.
Qed.

Lemma loop_ok_head : forall x s h IN ON WN fuel f0,
  InffastSafe.loop_ok x (iset_head s h) IN ON WN fuel f0 = InffastSafe.loop_ok x s IN ON WN fuel f0.
Proof.
  intros x s h IN ON WN fuel f0. unfold InffastSafe.loop_ok. apply InflatePHead.iterZ_ext.
  intros f. rewrite trip_ok_head, InflatePHead.fast_trip_head. reflexivity.
Qed.

Lemma ff_ok_head : forall s h c r, InffastSafe.ff_ok (iset_head s h) c r = InffastSafe.ff_ok s c r.
Proof. intros s h c r. unfold InffastSafe.ff_ok. rewrite loop_ok_head. reflexivity. Qed.
End FXG.
