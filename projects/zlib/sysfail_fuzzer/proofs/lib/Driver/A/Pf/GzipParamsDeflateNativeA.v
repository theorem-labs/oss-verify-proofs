(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipParamsDeflateSpecA GzipParamsDeflateWalkA GzipDeflateCallA.

Theorem checked {rc:runConstT} ni : GzipParamsDeflateSpecA.native AInstanceFSA.AI_SA ni.
Proof.
  apply GzipParamsDeflateWalkA.from_empty.
  exact GzipDeflateCallA.hnz_at_SA.
Qed.
