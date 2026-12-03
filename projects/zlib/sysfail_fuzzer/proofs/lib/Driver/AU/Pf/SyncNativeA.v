(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_isyncA A_isyncStmt A_irwA FreeShadowLaw.
Theorem call {rc:runConstT} resv : A_isyncStmt.inflateSync_stmtA AI resv.
Proof. apply A_isyncA.isync_okA,A_irwA.irw_cur_A,FreeShadowLaw.free_shadow_driver. Qed.
