(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsInf5S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Total Allocate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.BackInit Require Spec.

Lemma complete i : completes (BackInit.Spec.model i).
Proof. unfold BackInit.Spec.model. eapply allocating. apply ZArmsInf5S.inflateBackInit_runN. Qed.

Definition implementation := Total.implementation Spec.model.
Definition common {I} (providers : I -> implementation) i :=
  Total.linked providers i (complete i).
