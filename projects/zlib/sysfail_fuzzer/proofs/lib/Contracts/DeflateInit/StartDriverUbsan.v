(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdInitClosedUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateInit Require Spec Behavior Ubsan.

Section Link.
Context {rc : runConstT}.
Theorem verified : DeflateInit.Spec.contract (DeflateInit.Ubsan.image ZdRepU.srep_def true).
Proof. exact (DeflateInit.Ubsan.lift _ true (ZdInitClosedUE.init2_closedUE rc)). Qed.

Definition provider : DeflateInit.Behavior.implementation :=
  Total.link DeflateInit.Spec.model (DeflateInit.Ubsan.image ZdRepU.srep_def true) verified
    (DeflateInit.Ubsan.semantics ZdRepU.srep_def true).

Definition lower := DeflateInit.Ubsan.lower ZdRepU.srep_def true (Total.verified provider).
End Link.
