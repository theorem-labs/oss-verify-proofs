(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Dictionary Require DictAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_igdwStmt.

Theorem igdw_closedSA {rc : runConstT} : A_igdwStmt.inflateGetDictionary_stmtA.
Proof. exact (DictAsan.dictionary AsanCalleeR6a.asan_memcpy_run6aR_ok). Qed.
