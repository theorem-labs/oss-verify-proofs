(* SPDX-License-Identifier: MIT *)
(* The start-up hole states for CONFIG_RSEQ = false, stages A to D: each the settled hole map of its stage's
   pieces (StartupHSAsan<stage>f1). *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan StartupHSAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan StartupHS2Asan AsanRelayout AsanHoleStates.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require StartupHSAsanAf1 StartupHSAsanBf1 StartupHSAsanCf1 StartupHSAsanDf1.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Definition HSA_f : list (nat * acs) := Eval vm_compute in StartupHSAsanAf1.fin.
Definition HSB_f : list (nat * acs) := Eval vm_compute in StartupHSAsanBf1.fin.
Definition HSC_f : list (nat * acs) := Eval vm_compute in StartupHSAsanCf1.fin.
Definition HSD_f : list (nat * acs) := Eval vm_compute in StartupHSAsanDf1.fin.
