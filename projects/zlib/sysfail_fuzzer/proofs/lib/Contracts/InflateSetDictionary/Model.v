(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsInf2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsInf3S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Total Owned Allocate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateSetDictionary Require Spec.

Lemma dictionary i : ZArmsInf2.gmodeW (InflateSetDictionary.Spec.initial i) ->
  completes (InflateSetDictionary.Spec.model i).
Proof. intro H. unfold InflateSetDictionary.Spec.model. eapply allocating. apply ZArmsInf3S.inflateSetDictionary_runN, H. Qed.

Definition implementation := Owned.implementation Spec.model.
Definition common {I} (providers : I -> implementation) i valid :=
  Owned.common Spec.model providers i (dictionary i valid).
