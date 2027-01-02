(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Owned.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateSetDictionary Require Spec Model Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_isdA.

Section Link.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable reserved : list (Z * Z).

Theorem verified : InflateSetDictionary.Spec.contract (InflateSetDictionary.Combined.image AI reserved).
Proof. exact (InflateSetDictionary.Combined.lift AI reserved (A_isdA.isd_A AI reserved)). Qed.

Definition provider : InflateSetDictionary.Model.implementation :=
  Owned.link InflateSetDictionary.Spec.model (InflateSetDictionary.Spec.ports (InflateSetDictionary.Combined.image AI reserved)) verified (InflateSetDictionary.Combined.semantics AI reserved).

Definition set_dictionary := InflateSetDictionary.Combined.lower AI reserved (Owned.verified provider).
End Link.
