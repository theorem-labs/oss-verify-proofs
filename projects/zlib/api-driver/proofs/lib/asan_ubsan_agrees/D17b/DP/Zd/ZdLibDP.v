(*              (Part D, ZD_P,           ): ZdStmtDP.zd_libDP for the concrete srep_def / trep, the top's ZD_P, the P twin
   of DU/Zd/ZdLibDU. Wiring only:
   - init2:        's deflateInit2_ P walk, a Section premise (INIT2) in zd_libDP_of; zd_libDP_ok discharges it with
            's ZdInitClosedP.init2_closedP (r2);
   - pending:        's ZdLiftP.deflatePending_stmtP_r11 with ZdDeqSmallU.deq_pend_ok (image free);
   - bound: ZdLiftP.deflateBound_lift (ZdDeqSmallU.deq_bound_ok) of        's ZdBoundP.deflateBound_stmtP0_holds at
     ZtRepP.trep, whose header law is ZtGzP.trep_gz_r2P_ok (unit-d's ZtGzU on P). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZtGzP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdLiftP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdBoundP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitClosedP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqSmallU.

Section LibDP.
Context {rc : runConstT}.
Hypothesis INIT2 : @ZdStmtDP.deflateInit2_stmtP rc ZdRepP.srep_def.

Theorem zd_libDP_of : @ZdStmtDP.zd_libDP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
  constructor.
  - exact INIT2.
  - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLiftP.deflatePending_stmtP_r11.
    exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_pend14_ok.
  - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLiftP.deflateBound_lift.
    + exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_bound_ok.
    + exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdBoundP.deflateBound_stmtP0_holds _
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.ZtGzP.trep_gz_r2P_ok).
Qed.
End LibDP.

Theorem zd_libDP_ok : forall rc : runConstT, @ZdStmtDP.zd_libDP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
  intros rc.
  exact (@zd_libDP_of rc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdInitClosedP.init2_closedP rc)).
Qed.
