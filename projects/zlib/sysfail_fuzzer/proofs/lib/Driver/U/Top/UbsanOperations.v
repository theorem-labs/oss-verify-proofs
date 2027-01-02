(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_52 AsmArmsU_53 AsmArmsU_54 AsmArmsU_56 AsmArmsU_57
  CloseGzipArmsU CloseGzipFlushU ClosedArmsU000 ClosedArmsU001 ClosedArmsU003
  ClosedArmsU004 ClosedArmsU005 ClosedArmsU008 ClosedArmsU009 ClosedArmsU010
  ClosedArmsU012 ClosedArmsU015 ClosedArmsU016 ClosedArmsU018 ClosedArmsU20
  ClosedArmsU21 ClosedArmsU22 ClosedArmsU235 ClosedArmsU238 ClosedArmsU239
  ClosedArmsU24 ClosedArmsU27 ClosedArmsU2File ClosedArmsU40Read.

Definition operation (rc : runConstT) (k : N) :=
  @ArmStmtSU.arm_stmtSUxB rc ZS KD KI KG SD SI SG SF LIBU HPU k.

Lemma ubsan_operations
    (write44 : forall rc, operation rc 44%N)
    (write45 : forall rc, operation rc 45%N)
    (write46 : forall rc, operation rc 46%N)
    (write47 : forall rc, operation rc 47%N)
    (write48 : forall rc, operation rc 48%N)
    : forall rc k, (k < 59)%N -> operation rc k.
Proof.
  intros rc k bound.
  assert (cases : In k (map N.of_nat (seq 0 59))).
  { apply in_map_iff. exists (N.to_nat k). split; [apply N2Nat.id | apply in_seq; lia]. }
  vm_compute in cases.
  repeat match type of cases with
  | _ \/ _ => destruct cases as [<- | cases]
  | False => destruct cases
  end.
  all: lazymatch goal with |- operation _ ?i =>
    let k := eval vm_compute in i in change (operation rc k);
    lazymatch k with
    | 0%N => exact (@ClosedArmsU000.closed_arm_00_U rc)
    | 1%N => exact (@ClosedArmsU001.closed_arm_01_U rc)
    | 2%N => exact (@ClosedArmsU001.closed_arm_02_U rc)
    | 3%N => exact (@ClosedArmsU003.closed_arm_03_U rc)
    | 4%N => exact (@ClosedArmsU004.closed_arm_04_U rc)
    | 5%N => exact (@ClosedArmsU005.closed_arm_05_U rc)
    | 6%N => exact (@ClosedArmsU005.closed_arm_06_U rc)
    | 7%N => exact (@ClosedArmsU005.closed_arm_07_U rc)
    | 8%N => exact (@ClosedArmsU008.closed_arm_08_U rc)
    | 9%N => exact (@ClosedArmsU009.closed_arm_09_U rc)
    | 10%N => exact (@ClosedArmsU010.closed_arm_10_U rc)
    | 11%N => exact (@ClosedArmsU005.closed_arm_11_U rc)
    | 12%N => exact (@ClosedArmsU012.closed_arm_12_U rc)
    | 13%N => exact (@ClosedArmsU009.closed_arm_13_U rc)
    | 14%N => exact (@ClosedArmsU003.closed_arm_14_U rc)
    | 15%N => exact (@ClosedArmsU015.closed_arm_15_U rc)
    | 16%N => exact (@ClosedArmsU016.closed_arm_16_U rc)
    | 17%N => exact (@ClosedArmsU016.closed_arm_17_U rc)
    | 18%N => exact (@ClosedArmsU018.closed_arm_18_U rc)
    | 19%N => exact (@ClosedArmsU016.closed_arm_19_U rc)
    | 20%N => exact (@ClosedArmsU20.arm_20_U rc)
    | 21%N => exact (@ClosedArmsU21.arm_21_U rc)
    | 22%N => exact (@ClosedArmsU22.arm_22_U rc)
    | 23%N => exact (@ClosedArmsU21.arm_23_U rc)
    | 24%N => exact (@ClosedArmsU24.arm_24_U rc)
    | 25%N => exact (@ClosedArmsU27.arm_25_U rc)
    | 26%N => exact (@ClosedArmsU24.arm_26_U rc)
    | 27%N => exact (@ClosedArmsU27.arm_27_U rc)
    | 28%N => exact (@ClosedArmsU24.arm_28_U rc)
    | 29%N => exact (@ClosedArmsU24.arm_29_U rc)
    | 30%N => exact (@ClosedArmsU2File.arm_30_U rc)
    | 31%N => exact (@ClosedArmsU24.arm_31_U rc)
    | 32%N => exact (@ClosedArmsU24.arm_32_U rc)
    | 33%N => exact (@ClosedArmsU2File.arm_33_U rc)
    | 34%N => exact (@ClosedArmsU24.arm_34_U rc)
    | 35%N => exact (@ClosedArmsU235.arm_35_U rc)
    | 36%N => exact (@ClosedArmsU235.arm_36_U rc)
    | 37%N => exact (@ClosedArmsU24.arm_37_U rc)
    | 38%N => exact (@ClosedArmsU238.arm_38_U rc)
    | 39%N => exact (@ClosedArmsU239.arm_39_U rc)
    | 40%N => exact (@ClosedArmsU40Read.arm_40_U rc)
    | 41%N => exact (@ClosedArmsU40Read.arm_41_U rc)
    | 42%N => exact (@ClosedArmsU40Read.arm_42_U rc)
    | 43%N => exact (@ClosedArmsU40Read.arm_43_U rc)
    | 44%N => exact (write44 rc)
    | 45%N => exact (write45 rc)
    | 46%N => exact (write46 rc)
    | 47%N => exact (write47 rc)
    | 48%N => exact (write48 rc)
    | 49%N => exact (@CloseGzipFlushU.arm_49_U rc)
    | 50%N => exact (@CloseGzipArmsU.arm_50_U rc)
    | 51%N => exact (@CloseGzipArmsU.arm_51_U rc)
    | 52%N => exact (@AsmArmsU_52.arm_52_U rc)
    | 53%N => exact (@AsmArmsU_53.arm_53_U rc)
    | 54%N => exact (@AsmArmsU_54.arm_54_U rc)
    | 55%N => exact (@CloseGzipArmsU.arm_55_U rc)
    | 56%N => exact (@AsmArmsU_56.arm_56_U rc)
    | 57%N => exact (@AsmArmsU_57.arm_57_U rc)
    | 58%N => exact (@CloseGzipArmsU.arm_58_U rc)
    end
  end.
Qed.
