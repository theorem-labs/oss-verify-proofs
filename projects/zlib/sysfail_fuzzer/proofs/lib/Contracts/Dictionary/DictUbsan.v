(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiGetDictU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Dictionary Require Spec Ubsan.

Section Dictionary.
Context {rc : runConstT}.

Theorem verified : Spec.contract (Ubsan.image ZiRepU.srep_inf).
Proof. exact (Ubsan.lift _ ZiGetDictU.getdict_U). Qed.

Definition dictionary := Ubsan.lower _ verified.
End Dictionary.
