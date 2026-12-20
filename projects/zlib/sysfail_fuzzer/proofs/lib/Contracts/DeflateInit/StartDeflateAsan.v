(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateInit Require Spec Behavior Asan.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdInitTopA2.

Section Link.
Context {rc : runConstT}.
Variable reserved : list (Z * Z).

Theorem verified : DeflateInit.Spec.contract (DeflateInit.Asan.image (@AInstanceFSA.AI_SA rc) reserved).
Proof.
  exact (DeflateInit.Asan.lift _ _ (@A.Zd.ZdInitTopA2.deflateInit2_A rc _ reserved)).
Qed.

Definition provider : DeflateInit.Behavior.implementation :=
  Total.link DeflateInit.Spec.model (DeflateInit.Asan.image (@AInstanceFSA.AI_SA rc) reserved) verified
    (DeflateInit.Asan.semantics (@AInstanceFSA.AI_SA rc) reserved).

Definition lower := DeflateInit.Asan.lower (@AInstanceFSA.AI_SA rc) reserved (Total.verified provider).
End Link.
