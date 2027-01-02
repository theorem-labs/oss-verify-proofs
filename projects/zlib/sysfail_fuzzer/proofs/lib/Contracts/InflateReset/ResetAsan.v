(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_irwA A_ir2wA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateReset Require Spec Model Asan.

Section Reset.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable reserved : list (Z * Z).

Theorem verified : Spec.contract (Asan.image AI reserved).
Proof.
  exact (Asan.lift AI reserved
    (A_irwA.irw_A AI reserved)
    (A_ir2wA.ir2w_A AI reserved)).
Qed.

Definition provider : Model.implementation :=
  Total.link Spec.model (Asan.image AI reserved) verified (Asan.semantics AI reserved).

Definition reset := Asan.reset AI reserved (Total.verified provider).
Definition reset2 := Asan.reset2 AI reserved (Total.verified provider).
End Reset.
