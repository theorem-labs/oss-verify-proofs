(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Owned.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateSetDictionary Require Spec Model Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_isdA.

Section Link.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable reserved : list (Z * Z).

Theorem verified : InflateSetDictionary.Spec.contract (InflateSetDictionary.Asan.image AI reserved).
Proof. exact (InflateSetDictionary.Asan.lift AI reserved (A_isdA.isd_A AI reserved)). Qed.

Definition provider : InflateSetDictionary.Model.implementation :=
  Owned.link InflateSetDictionary.Spec.model (InflateSetDictionary.Spec.ports (InflateSetDictionary.Asan.image AI reserved)) verified (InflateSetDictionary.Asan.semantics AI reserved).

Definition set_dictionary := InflateSetDictionary.Asan.lower AI reserved (Owned.verified provider).
End Link.
