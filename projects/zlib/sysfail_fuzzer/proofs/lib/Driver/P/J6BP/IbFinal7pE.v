(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiBackStmtDP ZiBackRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Callee6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbCtx6p IbArmStmt6p IbA_DistSp IbA_LenInvp IbA_LenFastCasep IbFinal6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zib_libDPS.

Section Final7E.
  Context {rc : runConstT}.
   
  Hypothesis MEMCPY_ALL : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, @Callee6p.memcpy_run6p fx.
  Hypothesis DIST_ALL : forall (fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState) (v : ibcv), ibctx v -> @dist_arm_stmt fx v.
  Hypothesis TAB_P : TAB_STEP_P.

  Theorem LEN_ARM_P_okE : LEN_ARM_P.
  Proof. exact (LEN_ARM_P_of (fun fx v C W => @len_fast_case fx v C W) DIST_ALL). Qed.

  Theorem inf_back_P2E : zib_libDPS.inflateBack_stmtS zib_libDPS.brep_infP.
  Proof. exact (@inf_back_PE rc MEMCPY_ALL LEN_ARM_P_okE TAB_P). Qed.
End Final7E.
