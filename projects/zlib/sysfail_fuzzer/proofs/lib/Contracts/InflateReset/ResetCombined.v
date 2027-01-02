(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwA A_ir2wA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFreeIshzSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateReset Require Spec Model Combined.

Section Reset.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable reserved : list (Z * Z).
Variable free_shadow : AFreeIshzSAU.AFREE_ISHZ AI.

Theorem verified : Spec.contract (Combined.image AI reserved).
Proof.
  exact (Combined.lift AI reserved
    (A_irwA.irw_A AI reserved free_shadow)
    (A_ir2wA.ir2w_A AI reserved free_shadow)).
Qed.

Definition provider : Model.implementation :=
  Total.link Spec.model (Combined.image AI reserved) verified (Combined.semantics AI reserved).

Definition reset := Combined.reset AI reserved (Total.verified provider).
Definition reset2 := Combined.reset2 AI reserved (Total.verified provider).
End Reset.
