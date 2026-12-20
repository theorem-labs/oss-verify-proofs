(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsInf2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsInf6S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Total Allocate Owned.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamInflate Require Spec.

Lemma push i : ZArmsInf2.gmodeW (StreamInflate.Spec.initial i) ->
  completes (StreamInflate.Spec.model i).
Proof. intro H. unfold StreamInflate.Spec.model. eapply allocating. apply ZArmsInf6S.inflate_hm_runN, H. Qed.

Definition implementation := Owned.implementation Spec.model.
Definition common {I} (providers : I -> implementation) i valid :=
  Owned.common Spec.model providers i (push i valid).
