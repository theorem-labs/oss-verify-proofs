(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateInit Require Spec Behavior Asan.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_i1wA A_i2wA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanCalleeF6a.

Section Link.
Context {rc : runConstT}.
Variable reserved : list (Z * Z).

Theorem verified : InflateInit.Spec.contract (InflateInit.Asan.image (@AInstanceFSA.AI_SA rc) reserved).
Proof.
  exact (InflateInit.Asan.lift _ _
    (A.Zi.A_i1wA.inflateInit_A _ _ A.D6A.AsanCalleeF6a.asan_memset_run6aF_ok)
    (A.Zi.A_i2wA.inflateInit2_A _ _ A.D6A.AsanCalleeF6a.asan_memset_run6aF_ok)).
Qed.

Definition provider : InflateInit.Behavior.implementation :=
  Total.link InflateInit.Spec.model (InflateInit.Asan.image (@AInstanceFSA.AI_SA rc) reserved) verified
    (InflateInit.Asan.semantics (@AInstanceFSA.AI_SA rc) reserved).

Definition default := InflateInit.Asan.default (@AInstanceFSA.AI_SA rc) reserved (Total.verified provider).
Definition window := InflateInit.Asan.window (@AInstanceFSA.AI_SA rc) reserved (Total.verified provider).
End Link.
