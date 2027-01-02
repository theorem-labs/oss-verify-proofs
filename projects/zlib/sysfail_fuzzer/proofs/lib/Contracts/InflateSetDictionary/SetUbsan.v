(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Owned.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateSetDictionary Require Spec Model Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiSetdictUProofE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE.

Section Link.
Context {rc : runConstT}.
Variable allocate : RMallocE.rmalloc_stmt_e.

Theorem verified : InflateSetDictionary.Spec.contract (InflateSetDictionary.Ubsan.image ZiRepU.srep_inf).
Proof. exact (InflateSetDictionary.Ubsan.lift _ (ZiSetdictUProofE.zi_setdictU_eM allocate)). Qed.

Definition provider : InflateSetDictionary.Model.implementation :=
  Owned.link InflateSetDictionary.Spec.model (InflateSetDictionary.Spec.ports (InflateSetDictionary.Ubsan.image ZiRepU.srep_inf)) verified (InflateSetDictionary.Ubsan.semantics ZiRepU.srep_inf).

Definition set_dictionary := InflateSetDictionary.Ubsan.lower _ (Owned.verified provider).
End Link.
