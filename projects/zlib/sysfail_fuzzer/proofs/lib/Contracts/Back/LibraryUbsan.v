(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import zib_libDUSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.BackInit Require Spec Model Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.BackEnd Require Spec Model Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Back Require Client Ubsan.

Section Library.
Context {rc : runConstT}.

Definition initialize native : BackInit.Model.implementation :=
  Total.link BackInit.Spec.model BackInit.Ubsan.image
    (BackInit.Ubsan.lift native) BackInit.Ubsan.semantics.
Definition finish native : BackEnd.Model.implementation :=
  Total.link BackEnd.Spec.model BackEnd.Ubsan.image
    (BackEnd.Ubsan.lift native) BackEnd.Ubsan.semantics.

Theorem assemble :
  brep_laws brep_infU ->
  BackInit.Spec.contract BackInit.Ubsan.image ->
  Back.Client.contract Back.Ubsan.image ->
  BackEnd.Spec.contract BackEnd.Ubsan.image ->
  zib_libDUSU_stmt.
Proof.
  intros Laws Init Decode Release. constructor.
  - exact Laws.
  - exact (BackInit.Ubsan.lower Init).
  - exact (Back.Ubsan.lower Decode).
  - exact (BackEnd.Ubsan.lower Release).
Qed.
End Library.
