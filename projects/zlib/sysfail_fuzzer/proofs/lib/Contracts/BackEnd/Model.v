(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsInf5S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Total Release.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.BackEnd Require Spec.

Lemma complete i : completes (BackEnd.Spec.model i).
Proof. unfold BackEnd.Spec.model. destruct i. eapply releasing. apply ZArmsInf5S.inflateBackEnd_runF. Qed.

Definition implementation := Total.implementation Spec.model.
Definition common {I} (providers : I -> implementation) i :=
  Total.linked providers i (complete i).
