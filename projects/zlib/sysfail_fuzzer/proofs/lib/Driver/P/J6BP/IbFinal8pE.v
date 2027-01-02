(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiBackStmtDP ZiBackRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require CalleeKits6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbCtx6p IbA_DistSp IbA_TabArm2p IbFinal7pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zib_libDPS.

Section Final8E.
  Context {rc : runConstT}.
  

  Hypothesis DIST_ALL : forall (fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState) (v : ibcv), ibctx v -> @dist_arm_stmt fx v.

  Theorem inf_back_P3E : zib_libDPS.inflateBack_stmtS zib_libDPS.brep_infP.
  Proof. exact (@inf_back_P2E rc (fun fx => @CalleeKits6p.memcpy_run6p_ok fx) DIST_ALL tab_step_P). Qed.
End Final8E.
