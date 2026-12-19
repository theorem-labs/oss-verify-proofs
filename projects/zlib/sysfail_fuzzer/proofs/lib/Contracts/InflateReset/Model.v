(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsInf2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateReset Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Release.

Lemma reset i : completes (InflateReset.Spec.model i).
Proof.
  destruct i as [st z [|w]]; unfold InflateReset.Spec.model; cbn [InflateReset.Spec.operation].
  - eapply releasing. apply ZArmsInf2S.inflateResetH_runF.
  - eapply releasing. apply ZArmsInf2S.inflateReset2_runF.
Qed.

Definition implementation := Total.implementation Spec.model.
Definition common {I} (providers : I -> implementation) i :=
  Total.linked providers i (reset i).
