(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import zib_libDPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.BackInit Require Spec Model Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.BackEnd Require Spec Model Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Back Require Client Plain.

Section Library.
Context {rc : runConstT}.

Definition initialize native : BackInit.Model.implementation :=
  Total.link BackInit.Spec.model BackInit.Plain.image
    (BackInit.Plain.lift native) BackInit.Plain.semantics.
Definition finish native : BackEnd.Model.implementation :=
  Total.link BackEnd.Spec.model BackEnd.Plain.image
    (BackEnd.Plain.lift native) BackEnd.Plain.semantics.

Theorem assemble :
  brep_laws brep_infP ->
  BackInit.Spec.contract BackInit.Plain.image ->
  Back.Client.contract Back.Plain.image ->
  BackEnd.Spec.contract BackEnd.Plain.image ->
  zib_libDPS_stmt.
Proof.
  intros Laws Init Decode Release. constructor.
  - exact Laws.
  - exact (BackInit.Plain.lower Init).
  - exact (Back.Plain.lower Decode).
  - exact (BackEnd.Plain.lower Release).
Qed.
End Library.
