(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Copy Require Spec Model Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiCopyClosedUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE.

Section Link.
Context {rc : runConstT}.
Variable allocate : RMallocE.rmalloc_stmt_e.

Theorem verified : Copy.Spec.contract (Copy.Ubsan.image ZiRepU.srep_inf).
Proof. exact (Copy.Ubsan.lift _ (ZiCopyClosedUE.zi_copy_U_e_ok allocate)). Qed.

Definition provider : Copy.Model.implementation :=
  Total.link Copy.Spec.model (Copy.Ubsan.image ZiRepU.srep_inf) verified
    (Copy.Ubsan.semantics ZiRepU.srep_inf).

Definition copy := Copy.Ubsan.lower _ (Total.verified provider).
End Link.
