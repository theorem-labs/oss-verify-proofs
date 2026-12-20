(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Owned.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateSetDictionary Require Spec Model Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiSetdictPProofE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkLibP.

Section Link.
Context {rc : runConstT}.

Theorem verified : InflateSetDictionary.Spec.contract (InflateSetDictionary.Plain.image ZiRepP.srep_inf).
Proof. exact (InflateSetDictionary.Plain.lift _ (ZiSetdictPProofE.zi_setdictP_e (fun fx => @CkLibP.ck_libP fx))). Qed.

Definition provider : InflateSetDictionary.Model.implementation :=
  Owned.link InflateSetDictionary.Spec.model (InflateSetDictionary.Spec.ports (InflateSetDictionary.Plain.image ZiRepP.srep_inf)) verified (InflateSetDictionary.Plain.semantics ZiRepP.srep_inf).

Definition set_dictionary := InflateSetDictionary.Plain.lower _ (Owned.verified provider).
End Link.
