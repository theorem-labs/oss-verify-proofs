(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdInitClosedPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateInit Require Spec Behavior Plain.

Section Link.
Context {rc : runConstT}.
Theorem verified : DeflateInit.Spec.contract (DeflateInit.Plain.image ZdRepP.srep_def true).
Proof. exact (DeflateInit.Plain.lift _ true (ZdInitClosedPE.init2_closedPE rc)). Qed.

Definition provider : DeflateInit.Behavior.implementation :=
  Total.link DeflateInit.Spec.model (DeflateInit.Plain.image ZdRepP.srep_def true) verified
    (DeflateInit.Plain.semantics ZdRepP.srep_def true).

Definition lower := DeflateInit.Plain.lower ZdRepP.srep_def true (Total.verified provider).
End Link.
