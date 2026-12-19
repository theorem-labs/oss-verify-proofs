(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateInit Require Spec Behavior Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiInitUE ZiInit2UE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_free_spec.

Section Link.
Context {rc : runConstT}.

Theorem verified : InflateInit.Spec.contract (InflateInit.Ubsan.image ZiRepU.srep_inf).
Proof.
  exact (InflateInit.Ubsan.lift _ ZiInitUE.init__U_e_ok
    (ZiInit2UE.init2_U_e_ok U.RF_free_spec.rfree_spec_proof)).
Qed.

Definition provider : InflateInit.Behavior.implementation :=
  Total.link InflateInit.Spec.model (InflateInit.Ubsan.image ZiRepU.srep_inf) verified
    (InflateInit.Ubsan.semantics ZiRepU.srep_inf).

Definition default := InflateInit.Ubsan.default ZiRepU.srep_inf (Total.verified provider).
Definition window := InflateInit.Ubsan.window ZiRepU.srep_inf (Total.verified provider).
End Link.
