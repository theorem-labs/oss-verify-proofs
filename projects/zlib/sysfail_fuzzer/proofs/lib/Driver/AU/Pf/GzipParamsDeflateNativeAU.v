(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsDeflateSpecAU GzipParamsDeflateWalkAU GzipDeflateCallAU.

Theorem checked {rc:runConstT} ni : GzipParamsDeflateSpecAU.native AInstanceFSAU.AI_SA ni.
Proof.
  apply GzipParamsDeflateWalkAU.from_empty.
  exact GzipDeflateCallAU.empty.
Qed.
