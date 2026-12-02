(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require Import GzModeTieKeepS GzTieKeepRS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require DriverWalk.
Open Scope Z_scope.
Section Mode.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc : Z).
  #[local] Abbreviation keep k := (dT TIE (DriverWalk.arm resv sc k) (fun _ => TIE)).
  Lemma mode_0 : keep 0%N.
  Proof. apply KG_T, KG_op0. Qed.
  Lemma mode_1 : keep 1%N.
  Proof. apply KG_T, KG_op1. Qed.
  Lemma mode_2 : keep 2%N.
  Proof. apply KG_T, KG_op2. Qed.
  Lemma mode_3 : keep 3%N.
  Proof. apply KG_T, KG_op3. Qed.
  Lemma mode_4 : keep 4%N.
  Proof. apply KG_T, KG_op4. Qed.
  Lemma mode_5 : keep 5%N.
  Proof. apply KG_T, KG_op5. Qed.
  Lemma mode_6 : keep 6%N.
  Proof. apply KG_T, KG_op6. Qed.
  Lemma mode_7 : keep 7%N.
  Proof. apply KG_T, KG_op7. Qed.
  Lemma mode_8 : keep 8%N.
  Proof. apply KG_T, KG_op8. Qed.
  Lemma mode_9 : keep 9%N.
  Proof. apply KG_T, KG_op9. Qed.
  Lemma mode_10 : keep 10%N.
  Proof. apply KG_T, KG_op10. Qed.
  Lemma mode_11 : keep 11%N.
  Proof. apply KG_T, KG_op11. Qed.
  Lemma mode_12 : keep 12%N.
  Proof. apply KG_T, KG_op12. Qed.
  Lemma mode_13 : keep 13%N.
  Proof. apply KG_T, KG_op13. Qed.
  Lemma mode_14 : keep 14%N.
  Proof. apply KG_T, KG_op14. Qed.
  Lemma mode_15 : keep 15%N.
  Proof. apply KG_T, KG_op15. Qed.
  Lemma mode_16 : keep 16%N.
  Proof. apply KG_T, KG_op16. Qed.
  Lemma mode_17 : keep 17%N.
  Proof. apply KG_T, KG_op17. Qed.
  Lemma mode_18 : keep 18%N.
  Proof. apply KG_T, KG_op18. Qed.
  Lemma mode_19 : keep 19%N.
  Proof. apply KG_T, KG_op19. Qed.
  Lemma mode_20 : keep 20%N.
  Proof. apply KG_T, KG_op20. Qed.
  Lemma mode_21 : keep 21%N.
  Proof. apply KG_T, KG_op21. Qed.
  Lemma mode_22 : keep 22%N.
  Proof. apply KG_T, KG_op22. Qed.
  Lemma mode_23 : keep 23%N.
  Proof. apply KG_T, KG_op23. Qed.
  Lemma mode_24 : keep 24%N.
  Proof. apply KG_T, KG_op24. Qed.
  Lemma mode_25 : keep 25%N.
  Proof. apply KG_T, KG_op25. Qed.
  Lemma mode_26 : keep 26%N.
  Proof. apply KG_T, KG_op26. Qed.
  Lemma mode_28 : keep 28%N.
  Proof. apply KG_T. change (KG (@SysArmsS.op_sys_plan PStateA aptr psa_so set_so_psa)). unfold SysArmsS.op_sys_plan. kg_sys. Qed.
  Lemma mode_29 : keep 29%N.
  Proof. apply KG_T. change (KG (@SysArmsS.op_file_set PStateA aptr psa_so set_so_psa)). unfold SysArmsS.op_file_set. kg_sys. Qed.
  Lemma mode_30 : keep 30%N.
  Proof. apply KG_T. change (KG (@SysArmsS.op_file_get PStateA aptr (amallocD resv) afreeD psa_so set_so_psa)). unfold SysArmsS.op_file_get. kg_sys. Qed.
  Lemma mode_31 : keep 31%N.
  Proof. apply KG_T. change (KG (@SysArmsS.op_file_unlink PStateA aptr psa_so set_so_psa)). unfold SysArmsS.op_file_unlink. kg_sys. Qed.
  Lemma mode_32 : keep 32%N.
  Proof. apply KG_T. change (KG (@SysArmsS.op_sys_stat PStateA aptr psa_so set_so_psa)). unfold SysArmsS.op_sys_stat. kg_sys. Qed.
  Lemma mode_33 : keep 33%N.
  Proof. apply KG_T. change (KG (@SysArmsS.op_fd_open PStateA aptr (amallocD resv) afreeD psa_so set_so_psa)). unfold SysArmsS.op_fd_open. kg_sys. Qed.
  Lemma mode_34 : keep 34%N.
  Proof. apply KG_T. change (KG (@SysArmsS.op_fd_close PStateA aptr psa_so set_so_psa)). unfold SysArmsS.op_fd_close. kg_sys. Qed.
  Lemma mode_58 : keep 58%N.
  Proof. apply KG_T. change (KG (@GzCloseArmS.op_gz_close PStateA aptr (amallocD resv) afreeD psa_so set_so_psa)). unfold GzCloseArmS.op_gz_close. kg_sys. Qed.
  Lemma mode_27 : keep 27%N.
  Proof. apply KG_T. exact (KG_op27 (amallocD resv) afreeD psa_so set_so_psa). Qed.
End Mode.
