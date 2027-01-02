(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_ibiwA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.BackInit Require Spec Model Asan.

Section Link.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable reserved : list (Z * Z).

Theorem verified : BackInit.Spec.contract (BackInit.Asan.image AI reserved).
Proof. exact (BackInit.Asan.lift AI reserved (A_ibiwA.inflateBackInit_A_ok AI reserved)). Qed.

Definition provider : BackInit.Model.implementation :=
  Total.link BackInit.Spec.model (BackInit.Asan.image AI reserved)
    verified (BackInit.Asan.semantics AI reserved).

Definition lower := BackInit.Asan.lower AI reserved (Total.verified provider).
End Link.
