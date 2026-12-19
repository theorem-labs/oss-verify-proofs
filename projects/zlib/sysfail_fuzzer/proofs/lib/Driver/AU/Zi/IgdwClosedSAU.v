(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Dictionary Require DictCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_igdwStmt.

Theorem igdw_closedSAU {rc : runConstT} : A_igdwStmt.inflateGetDictionary_stmtA.
Proof. exact (DictCombined.dictionary AsanCalleeR6a.asan_memcpy_run6aR_ok). Qed.
