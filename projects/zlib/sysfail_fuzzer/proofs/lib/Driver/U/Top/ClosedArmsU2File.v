(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU LibRepP RF_mallocE keep_capSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require zalloc_siteA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require KeepGzS33.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_30 AsmArmsU_33 ClosedArmsU27.
Open Scope Z_scope.

Section FileArms.
Context {rc : runConstT}.

Lemma arena_U : ArmStmtSU.LR_ARENA_lawSU LIBU.
Proof. hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_arena_ok; first [repkit | eassumption]. Qed.

Lemma keep_cap_U : @AsmArmsU_30.P_30_KEEPCAP rc.
Proof.
  eapply keep_capSU_proof.keep_capSU_gen;
    first [ exact (zalloc_siteA_r2_proof.zalloc_siteA_r2_proof LIBU HPU)
          | exact asm_vm | exact arena_U | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof | exact ClosedArmsU27.slotw_U ].
Qed.

Definition arm_30_U := @AsmArmsU_30.arm_30_U rc keep_cap_U
  ClosedArmsU27.kill_U ClosedArmsU27.keep_file_U.

Definition file_fd_U : @AsmArmsU_33.P_33_FILE_FD rc :=
  asm_file_fd 20480 ClosedArmsU27.def_kill_U ClosedArmsU27.inf_kill_U ClosedArmsU27.gz_kill_U.
Definition arm_33_U := @AsmArmsU_33.arm_33_U rc file_fd_U
  (KeepGzS33.bud_keep_gz20S SCU SD SI SG SF 33%N eq_refl)
  (KeepGzS33.blk_keep_gz20S SCU SD SI SG SF 33%N eq_refl).
End FileArms.
