(* ZIB_P, IbA_TabArm2p (mmap-port): P-TOP's TABLE contract closed: IbArmStmt6p.TAB_STEP_P from IbA_TabArmp's
   tab_step_P_of and        's J6P/Itab6p.itable_run6p_ok (inflate_table on P, out10; it lays with ZI_INFLATE_P). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6ip Itab6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbArmStmt6p IbA_TabArmp.

Theorem tab_step_P : TAB_STEP_P.
Proof. exact (tab_step_P_of (fun fx => @itable_run6p_ok fx)). Qed.
