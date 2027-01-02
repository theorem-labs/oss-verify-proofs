(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcRep0P ZcStmtDP ZcLibDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdC1P ZdPblSmallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zc_libDPS.

Section ZcLibDPSProof.
  Context {rc : runConstT}.
  Hypothesis DEF : ZdStmt2DP.deflate_stmtP ZcRep0P.srep_def_zc0P (fun _ _ _ _ => True).

  Theorem zc_libDPS_ok : zc_libDPS.zc_libDPS.
  Proof using rc DEF.
    destruct (@ZcLibDP.zc_libDP_of rc DEF) as [C2 U2 C U].
    exact (zc_libDPS.mkZcLibDPS C2 U2 C U).
  Qed.
End ZcLibDPSProof.

 
Theorem zc_libDPS_closed {rc : runConstT} : zc_libDPS.zc_libDPS.
Proof. exact (zc_libDPS_ok (ZdC1P.c1p_rdi rc ZdPblSmallP.pbl_small0_ZcP)). Qed.
