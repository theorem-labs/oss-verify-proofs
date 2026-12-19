(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Owned.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamInflate Require Spec Model Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflatePushNativeA.

Section Link.
Context {rc : runConstT}.
Variable reserved : list (Z * Z).

Definition image := StreamInflate.Combined.image InflatePushNativeA.Instance.AI_SA reserved.
Theorem verified : StreamInflate.Spec.contract image.
Proof.
  apply StreamInflate.Combined.lift.
  exact (InflatePushNativeA.inflate reserved).
Qed.

Definition provider : StreamInflate.Model.implementation :=
  Owned.link StreamInflate.Spec.model (StreamInflate.Spec.ports image) verified
    (StreamInflate.Combined.semantics InflatePushNativeA.Instance.AI_SA reserved).

Definition lower := StreamInflate.Combined.lower InflatePushNativeA.Instance.AI_SA reserved (Owned.verified provider).
End Link.
