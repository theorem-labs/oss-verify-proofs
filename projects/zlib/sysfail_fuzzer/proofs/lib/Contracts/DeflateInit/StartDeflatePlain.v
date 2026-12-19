(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateInit Require Spec Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdInitClosedP.

Section Link.
Context {rc : runConstT}.

Theorem verified : DeflateInit.Spec.contract (DeflateInit.Plain.image ZdRepP.srep_def false).
Proof.
  exact (DeflateInit.Plain.lift _ false (ZdInitClosedP.init2_closedP rc)).
Qed.

Definition provider : Total.implementation DeflateInit.Spec.model :=
  Total.link DeflateInit.Spec.model (DeflateInit.Plain.image ZdRepP.srep_def false) verified
    (DeflateInit.Plain.semantics ZdRepP.srep_def false).

Definition lower := DeflateInit.Plain.lower ZdRepP.srep_def false (Total.verified provider).
End Link.
