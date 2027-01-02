(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiReset2PClosedE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateReset Require Spec Model Plain.

Section Reset.
Context {rc : runConstT}.

Theorem verified : Spec.contract (Plain.image ZiRepP.srep_inf).
Proof.
  exact (Plain.lift _
    ZiReset2PClosedE.zi_resetH_e ZiReset2PClosedE.zi_reset2P_e).
Qed.

Definition provider : Model.implementation :=
  Total.link Spec.model (Plain.image ZiRepP.srep_inf) verified (Plain.semantics ZiRepP.srep_inf).

Definition reset := Plain.reset _ (Total.verified provider).
Definition reset2 := Plain.reset2 _ (Total.verified provider).
End Reset.
