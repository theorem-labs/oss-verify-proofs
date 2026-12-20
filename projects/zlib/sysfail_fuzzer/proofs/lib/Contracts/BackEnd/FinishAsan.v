(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_ibewA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.BackEnd Require Spec Model Asan.

Section Link.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable reserved : list (Z * Z).

Theorem verified : BackEnd.Spec.contract (BackEnd.Asan.image AI reserved).
Proof. exact (BackEnd.Asan.lift AI reserved (A_ibewA.inflateBackEnd_A AI reserved)). Qed.

Definition provider : BackEnd.Model.implementation :=
  Total.link BackEnd.Spec.model (BackEnd.Asan.image AI reserved)
    verified (BackEnd.Asan.semantics AI reserved).

Definition lower := BackEnd.Asan.lower AI reserved (Total.verified provider).
End Link.
