(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_24 AsmArmsU_26 AsmArmsU_28 AsmArmsU_29 AsmArmsU_31 AsmArmsU_32 AsmArmsU_34 AsmArmsU_37.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkLibDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepWin_r2_proof CkCallDP_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtLawsPfU LR_FD_RANGE_PU.

Section Arms.
Context {rc : runConstT}.
Local Ltac win_law := first [ repkit | exact ZtLawsPfU.trep_win_get_ok
                            | exact ZtLawsPfU.trep_win_set_ok | exact ZtLawsPfU.trep_win_tfp_ok ].

Lemma arm_24_U : ArmStmtSU.arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 24%N.
Proof.
  apply AsmArmsU_24.arm_24_U.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepWin_r2_proof.LR_WIN_GET_ok; win_law.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepWin_r2_proof.LR_WIN_SET_ok; win_law.
Qed.

Definition arm_26_U := @AsmArmsU_26.arm_26_U rc
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.CkCallDP_r2_proof.CkCallDP_r2_proof CkLibDU.ck_libDU_all).
Definition arm_28_U := @AsmArmsU_28.arm_28_U rc.
Definition arm_29_U := @AsmArmsU_29.arm_29_U rc.
Definition arm_31_U := @AsmArmsU_31.arm_31_U rc.
Definition arm_32_U := @AsmArmsU_32.arm_32_U rc.
Definition arm_34_U := @AsmArmsU_34.arm_34_U rc
  (LR_FD_RANGE_PU.lr_fd_range_okSU SDEF SINF TREP TFP).
Definition arm_37_U := @AsmArmsU_37.arm_37_U rc.
End Arms.
