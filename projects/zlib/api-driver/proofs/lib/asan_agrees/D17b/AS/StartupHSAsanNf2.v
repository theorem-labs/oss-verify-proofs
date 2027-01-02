(* SPDX-License-Identifier: MIT *)
(* The start-up hole states for CONFIG_RSEQ = false, stage 2: the settled hole map of the stage's pieces
   (StartupHSAsan2f1 .. 7), as the last part's rebuild over its literal parts. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan StartupPlanAsan StartupHSAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import StartupPlan2Asan StartupHS2Asan AsanRelayout AsanHoleStates.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require StartupHSAsan2f7.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Definition HS2_f : list (nat * acs) := StartupHSAsan2f7.fin.
