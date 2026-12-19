(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiReset2UClosedE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateReset Require Spec Model Ubsan.

Section Reset.
Context {rc : runConstT}.

Theorem verified : Spec.contract (Ubsan.image ZiRepU.srep_inf).
Proof.
  exact (Ubsan.lift _
    ZiReset2UClosedE.zi_resetHU_e ZiReset2UClosedE.zi_reset2U_e).
Qed.

Definition provider : Model.implementation :=
  Total.link Spec.model (Ubsan.image ZiRepU.srep_inf) verified (Ubsan.semantics ZiRepU.srep_inf).

Definition reset := Ubsan.reset _ (Total.verified provider).
Definition reset2 := Ubsan.reset2 _ (Total.verified provider).
End Reset.
