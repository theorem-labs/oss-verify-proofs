(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZtGzP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLiftP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdBoundP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitClosedP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqSmallU.

Section LibDP.
Context {rc : runConstT}.
Hypothesis INIT2 : @ZdStmtDP.deflateInit2_stmtP rc ZdRepP.srep_def.

Theorem zd_libDP_of : @ZdStmtDP.zd_libDP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
  constructor.
  - exact INIT2.
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLiftP.deflatePending_stmtP_r11.
    exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqSmallU.deq_pend14_ok.
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLiftP.deflateBound_lift.
    + exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqSmallU.deq_bound_ok.
    + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdBoundP.deflateBound_stmtP0_holds _
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZtGzP.trep_gz_r2P_ok).
Qed.
End LibDP.

Theorem zd_libDP_ok : forall rc : runConstT, @ZdStmtDP.zd_libDP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
  intros rc.
  exact (@zd_libDP_of rc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdInitClosedP.init2_closedP rc)).
Qed.
