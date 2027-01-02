(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require Import AsanPlanCore AsanPlan StartupPlanAsan StartupHSAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require Import StartupPlan2Asan StartupHS2Asan AsanRelayout AsanHoleStates.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require StartupHSAsan2f7.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Definition HS2_f : list (nat * acs) := StartupHSAsan2f7.fin.
