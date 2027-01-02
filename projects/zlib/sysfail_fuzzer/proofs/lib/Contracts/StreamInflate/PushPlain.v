(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Owned.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamInflate Require Spec Model Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtHrepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiInflClosePE.

Section Link.
Context {rc : runConstT}.

Definition image := StreamInflate.Plain.image ZiRepP.srep_inf ZtHrepP.hrep ZtHrepP.hfp.
Theorem verified : StreamInflate.Spec.contract image.
Proof.
  apply StreamInflate.Plain.lift.
  exact ZiInflClosePE.inflate_stmtP_e_ok.
Qed.

Definition provider : StreamInflate.Model.implementation :=
  Owned.link StreamInflate.Spec.model (StreamInflate.Spec.ports image) verified
    (StreamInflate.Plain.semantics ZiRepP.srep_inf ZtHrepP.hrep ZtHrepP.hfp).

Definition lower := StreamInflate.Plain.lower ZiRepP.srep_inf ZtHrepP.hrep ZtHrepP.hfp (Owned.verified provider).
End Link.
