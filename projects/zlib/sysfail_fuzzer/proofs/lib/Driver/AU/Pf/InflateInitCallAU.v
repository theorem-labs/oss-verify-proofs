(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateInit Require StartInflateCombined.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.

Theorem inflate_init_call {rc : runConstT} (resv : list (Z * Z)) :
  A_i2wStmt.inflateInit2_stmtA AInstanceFSAU.AI_SA resv.
Proof. exact (StartInflateCombined.window resv). Qed.
