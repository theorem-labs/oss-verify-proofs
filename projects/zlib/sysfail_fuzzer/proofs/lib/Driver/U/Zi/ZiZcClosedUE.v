(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE.                             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookUE ZcHkStmtIUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtHkU ZiInflHkUE ZiInflZcUE ZiInitZcUE.

Section ZiZcClosedUE.
  Context {rc : runConstT}.
  Hypothesis MALLOC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocE.rmalloc_stmt_e.

  Theorem init__zc_closed_e : ZcHkStmtIUE.inflateInit__zcU_e.
  Proof using MALLOC.
    exact (ZiInitZcUE.init__zc_e ZcHookUE.zc_zalloc_denied_e_proof (ZcHookUE.zc_zalloc_granted_e_ok MALLOC)).
  Qed.

  Theorem dinf0_zc_closed_e : ZiInflHkUE.infl_stmt_at (hi := ZiStmtHkU.HI_ZC) (fun _ => Z_to_bv 64 12) 0.
  Proof using MALLOC.
    exact (ZiInflZcUE.dinf0_zcE (ZcHookUE.zc_zalloc_granted_e_ok MALLOC) ZcHookUE.zc_zalloc_denied_e_proof).
  Qed.
End ZiZcClosedUE.

                                                                                                      
Section ZiZcClosedUE2.
  Context {rc : runConstT}.

  Theorem init__zc_closed_e_full : ZcHkStmtIUE.inflateInit__zcU_e.
  Proof.
    exact (init__zc_closed_e OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e).
  Qed.

  Theorem dinf0_zc_closed_e_full : ZiInflHkUE.infl_stmt_at (hi := ZiStmtHkU.HI_ZC) (fun _ => Z_to_bv 64 12) 0.
  Proof.
    exact (dinf0_zc_closed_e OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e).
  Qed.
End ZiZcClosedUE2.
