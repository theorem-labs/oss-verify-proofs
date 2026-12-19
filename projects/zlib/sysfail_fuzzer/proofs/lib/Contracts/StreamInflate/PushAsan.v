(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Owned.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamInflate Require Spec Model Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require InflatePushNativeA.

Section Link.
Context {rc : runConstT}.
Variable reserved : list (Z * Z).

Definition image := StreamInflate.Asan.image InflatePushNativeA.Instance.AI_SA reserved.
Theorem verified : StreamInflate.Spec.contract image.
Proof.
  apply StreamInflate.Asan.lift.
  exact (InflatePushNativeA.inflate reserved).
Qed.

Definition provider : StreamInflate.Model.implementation :=
  Owned.link StreamInflate.Spec.model (StreamInflate.Spec.ports image) verified
    (StreamInflate.Asan.semantics InflatePushNativeA.Instance.AI_SA reserved).

Definition lower := StreamInflate.Asan.lower InflatePushNativeA.Instance.AI_SA reserved (Owned.verified provider).
End Link.
