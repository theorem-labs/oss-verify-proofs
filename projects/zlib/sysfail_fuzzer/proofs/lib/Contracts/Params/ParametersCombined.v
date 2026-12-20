(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require DeflateParamsCalleeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Params Require Spec Combined.

Section Link.
Context {rc : runConstT}.

Definition image := Params.Combined.image (@AInstanceFSAU.AI_SA rc).
Definition verified : Params.Spec.contract image :=
  Params.Combined.lift (@AInstanceFSAU.AI_SA rc) DeflateParamsCalleeA.deflate_params.
Definition lower :=
  Params.Combined.lower (@AInstanceFSAU.AI_SA rc) verified.
End Link.
