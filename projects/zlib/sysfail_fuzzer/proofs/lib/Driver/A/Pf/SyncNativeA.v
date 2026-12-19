(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Sync Require SyncAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_isyncStmt A_irwA.
Theorem call {rc:runConstT} resv : A_isyncStmt.inflateSync_stmtA AI resv.
Proof. apply SyncAsan.sync;first [apply A_irwA.irw_cur_A|CoreCallsA.operation_frame|CoreCallsA.operation_runtime]. Qed.
