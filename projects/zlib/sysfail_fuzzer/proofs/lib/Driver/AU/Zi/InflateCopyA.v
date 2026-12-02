(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_icwA A_icL2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.

Definition run {rc : runConstT} AI resv := A_icL2A.icopy_okA AI resv (A_icwA.copy_walkA_ok AI resv).
