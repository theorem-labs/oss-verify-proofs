(* ZIB_P, P-TOP with LEN wired in (g-residue): IbFinal6p.inf_back_P with its LEN premise discharged by        's
   IbA_LenInvp.LEN_ARM_P_of over my IbA_LenFastCasep.len_fast_case (the fast path) and the distance half. What is
   left: DIST (unit-d's dist_arm_stmt), TABLE (mmap-port's TAB_STEP_P) and P's memcpy contract (       ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiBackStmtDP ZiBackRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbArmStmt6p IbA_DistSp IbA_LenInvp IbA_LenFastCasep
  IbFinal6p.

Section Final7.
  Context {rc : runConstT}.
  (*         the top-level PropExec, fully qualified (on 7706b902 the short name resolves to another PropExec) *)
  Hypothesis MEMCPY_ALL : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, @Callee6p.memcpy_run6p fx.
  Hypothesis DIST_ALL : forall (fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState) (v : ibcv), ibctx v -> @dist_arm_stmt fx v.
  Hypothesis TAB_P : TAB_STEP_P.

  Theorem LEN_ARM_P_ok : LEN_ARM_P.
  Proof. exact (LEN_ARM_P_of (fun fx v C W => @len_fast_case fx v C W) DIST_ALL). Qed.

  Theorem inf_back_P2 : ZiBackStmtDP.inflateBack_stmtP ZiBackRepP.brep_infP.
  Proof. exact (@inf_back_P rc MEMCPY_ALL LEN_ARM_P_ok TAB_P). Qed.
End Final7.
