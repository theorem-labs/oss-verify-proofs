(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateInit Require Spec Behavior Combined.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitTopA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require FreeShadowLaw.

Section Link.
Context {rc : runConstT}.
Variable reserved : list (Z * Z).

Theorem verified : DeflateInit.Spec.contract (DeflateInit.Combined.image (@AInstanceFSAU.AI_SA rc) reserved).
Proof.
  exact (DeflateInit.Combined.lift _ _ (@AU.Zd.ZdInitTopA2.deflateInit2_A rc _ FreeShadowLaw.free_shadow_driver reserved)).
Qed.

Definition provider : DeflateInit.Behavior.implementation :=
  Total.link DeflateInit.Spec.model (DeflateInit.Combined.image (@AInstanceFSAU.AI_SA rc) reserved) verified
    (DeflateInit.Combined.semantics (@AInstanceFSAU.AI_SA rc) reserved).

Definition lower := DeflateInit.Combined.lower (@AInstanceFSAU.AI_SA rc) reserved (Total.verified provider).
End Link.
