(* SPDX-License-Identifier: MIT *)
(* The start-up hole states for CONFIG_RSEQ = true, stages A to D: each the settled hole map of its stage's
   pieces (StartupHSAsan<stage>t1). *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan StartupHSAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan StartupHS2Asan AsanRelayout AsanHoleStates.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require StartupHSAsanAt1 StartupHSAsanBt1 StartupHSAsanCt1 StartupHSAsanDt1.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Definition HSA_t : list (nat * acs) := Eval vm_compute in StartupHSAsanAt1.fin.
Definition HSB_t : list (nat * acs) := Eval vm_compute in StartupHSAsanBt1.fin.
Definition HSC_t : list (nat * acs) := Eval vm_compute in StartupHSAsanCt1.fin.
Definition HSD_t : list (nat * acs) := Eval vm_compute in StartupHSAsanDt1.fin.
