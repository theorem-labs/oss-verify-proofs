(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateInit Require Spec Behavior Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiInitPE ZiInit2PE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_free_spec.

Section Link.
Context {rc : runConstT}.

Theorem verified : InflateInit.Spec.contract (InflateInit.Plain.image ZiRepP.srep_inf).
Proof.
  exact (InflateInit.Plain.lift _ ZiInitPE.init__P_e_ok
    (ZiInit2PE.init2_P_e_ok P.RF_free_spec.rfree_spec_proof)).
Qed.

Definition provider : InflateInit.Behavior.implementation :=
  Total.link InflateInit.Spec.model (InflateInit.Plain.image ZiRepP.srep_inf) verified
    (InflateInit.Plain.semantics ZiRepP.srep_inf).

Definition default := InflateInit.Plain.default ZiRepP.srep_inf (Total.verified provider).
Definition window := InflateInit.Plain.window ZiRepP.srep_inf (Total.verified provider).
End Link.
