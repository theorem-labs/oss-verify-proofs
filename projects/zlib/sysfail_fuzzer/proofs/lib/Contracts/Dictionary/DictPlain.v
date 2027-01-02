(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiGetDictP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Dictionary Require Spec Plain.

Section Dictionary.
Context {rc : runConstT}.

Theorem verified : Spec.contract (Plain.image ZiRepP.srep_inf).
Proof. exact (Plain.lift _ ZiGetDictP.getdict_P). Qed.

Definition dictionary := Plain.lower _ verified.
End Dictionary.
