(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZDefStatus.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef ZArmsDef4S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Total Allocate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Copy Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateCopy Require Spec.

Lemma deflate_copy i : ZDefStatus.dleg (Copy.Spec.initial i) -> OIdef.dsz (Copy.Spec.initial i) ->
  completes (DeflateCopy.Spec.model i).
Proof.
  intros H D. unfold DeflateCopy.Spec.model, Copy.Spec.copy. eapply allocating.
  exact (ZArmsDef4S.deflateCopy_runN _ H D).
Qed.

Definition implementation := Total.implementation DeflateCopy.Spec.model.
Definition common {I} (providers : I -> implementation) i legal sized :=
  Total.linked providers i (deflate_copy i legal sized).
