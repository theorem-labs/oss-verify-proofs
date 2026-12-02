(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzZeroLiftF DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
Local Open Scope Z_scope.
Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

Definition progress (d dx:DS) :=
  DState.d_alloc_n d<=DState.d_alloc_n dx /\ GzZeroLiftF.gz_oldkeepF d dx.

Lemma same d : progress d d.
Proof. split;[lia|intros id value old h;exact h]. Qed.

Lemma trans d d1 dx : progress d d1 -> progress d1 dx -> progress d dx.
Proof.
  intros [first keep1] [last keep2]. split;[lia|].
  intros id value old h. apply (keep1 id value old), (keep2 id value);[lia|exact h].
Qed.
