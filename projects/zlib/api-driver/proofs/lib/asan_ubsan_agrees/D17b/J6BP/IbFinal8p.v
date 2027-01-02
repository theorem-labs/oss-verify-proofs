(* ZIB_P, P-TOP with LEN, TABLE and memcpy wired in (g-residue): IbFinal7p.inf_back_P2 with its MEMCPY_ALL premise
   discharged by        's D6P/CalleeKits6p.memcpy_run6p_ok (         A) and its TAB_P premise by mmap-port's
   IbA_TabArm2p.tab_step_P (over        's          B J6P/Itab6p). What is left: DIST (unit-d's dist_arm_stmt). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiBackStmtDP ZiBackRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require CalleeKits6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbA_DistSp IbA_TabArm2p IbFinal7p.

Section Final8.
  Context {rc : runConstT}.
  (*            u2 (as       's IbFinal7p): the top-level PropExec, fully qualified (on 7706b902 the short name
     resolves to another PropExec) *)
  Hypothesis DIST_ALL : forall (fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState) (v : ibcv), ibctx v -> @dist_arm_stmt fx v.

  Theorem inf_back_P3 : ZiBackStmtDP.inflateBack_stmtP ZiBackRepP.brep_infP.
  Proof. exact (@inf_back_P2 rc (fun fx => @CalleeKits6p.memcpy_run6p_ok fx) DIST_ALL tab_step_P). Qed.
End Final8.
