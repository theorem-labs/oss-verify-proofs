(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require Import AsanPlanCore AsanPlan StartupPlanAsan StartupHSAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require Import StartupPlan2Asan StartupHS2Asan AsanRelayout AsanHoleStates.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require StartupHSAsanAf1 StartupHSAsanBf1 StartupHSAsanCf1 StartupHSAsanDf1.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Definition HSA_f : list (nat * acs) := Eval vm_compute in StartupHSAsanAf1.fin.
Definition HSB_f : list (nat * acs) := Eval vm_compute in StartupHSAsanBf1.fin.
Definition HSC_f : list (nat * acs) := Eval vm_compute in StartupHSAsanCf1.fin.
Definition HSD_f : list (nat * acs) := Eval vm_compute in StartupHSAsanDf1.fin.
