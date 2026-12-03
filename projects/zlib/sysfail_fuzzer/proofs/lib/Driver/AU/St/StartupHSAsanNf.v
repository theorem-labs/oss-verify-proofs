(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlan. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import StartupPlanAsan. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import StartupHSAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import StartupPlan2Asan. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import StartupHS2Asan. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanRelayout. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanHoleStates.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSAsanAf1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSAsanBf1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSAsanCf1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSAsanDf1.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Definition HSA_f : list (nat * acs) := Eval vm_compute in StartupHSAsanAf1.fin.
Definition HSB_f : list (nat * acs) := Eval vm_compute in StartupHSAsanBf1.fin.
Definition HSC_f : list (nat * acs) := Eval vm_compute in StartupHSAsanCf1.fin.
Definition HSD_f : list (nat * acs) := Eval vm_compute in StartupHSAsanDf1.fin.
