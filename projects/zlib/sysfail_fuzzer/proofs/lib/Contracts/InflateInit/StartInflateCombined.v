(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateInit Require Spec Behavior Combined.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i1wA A_i2wA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeF6a.

Section Link.
Context {rc : runConstT}.
Variable reserved : list (Z * Z).

Theorem verified : InflateInit.Spec.contract (InflateInit.Combined.image (@AInstanceFSAU.AI_SA rc) reserved).
Proof.
  exact (InflateInit.Combined.lift _ _
    (AU.Zi.A_i1wA.inflateInit_A _ _ AU.D6A.AsanCalleeF6a.asan_memset_run6aF_ok)
    (AU.Zi.A_i2wA.inflateInit2_A _ _ AU.D6A.AsanCalleeF6a.asan_memset_run6aF_ok)).
Qed.

Definition provider : InflateInit.Behavior.implementation :=
  Total.link InflateInit.Spec.model (InflateInit.Combined.image (@AInstanceFSAU.AI_SA rc) reserved) verified
    (InflateInit.Combined.semantics (@AInstanceFSAU.AI_SA rc) reserved).

Definition default := InflateInit.Combined.default (@AInstanceFSAU.AI_SA rc) reserved (Total.verified provider).
Definition window := InflateInit.Combined.window (@AInstanceFSAU.AI_SA rc) reserved (Total.verified provider).
End Link.
