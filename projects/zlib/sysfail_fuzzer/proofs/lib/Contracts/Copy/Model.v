(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef ZArmsInf5S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Total Allocate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Copy Require Spec.

Lemma inflate_copy i : OIdef.OI_D (DslZlibS.ZO_inf (Copy.Spec.stream i) (Copy.Spec.initial i)) ->
  completes (Copy.Spec.model i).
Proof.
  intro H. unfold Copy.Spec.model, Copy.Spec.copy. eapply allocating.
  exact (ZArmsInf5S.inflateCopy_runN _ _ H).
Qed.

Definition implementation := Total.implementation Copy.Spec.model.
Definition common {I} (providers : I -> implementation) i valid :=
  Total.linked providers i (inflate_copy i valid).
