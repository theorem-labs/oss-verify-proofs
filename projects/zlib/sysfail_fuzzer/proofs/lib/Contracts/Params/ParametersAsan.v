(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require DeflateParamsCalleeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Params Require Spec Asan.

Section Link.
Context {rc : runConstT}.

Definition image := Params.Asan.image (@AInstanceFSA.AI_SA rc).
Definition verified : Params.Spec.contract image :=
  Params.Asan.lift (@AInstanceFSA.AI_SA rc) DeflateParamsCalleeA.deflate_params.
Definition lower :=
  Params.Asan.lower (@AInstanceFSA.AI_SA rc) verified.
End Link.
