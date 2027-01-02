(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsInf2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Total Owned.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Sync Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Release.

Lemma sync i : completes (Sync.Spec.model i).
Proof. unfold Sync.Spec.model. eapply releasing. apply ZArmsInf2S.inflateSync14_runF. Qed.

Definition implementation := Owned.implementation Spec.model.
Definition common {I} (providers : I -> implementation) i :=
  Owned.common Spec.model providers i (sync i).
