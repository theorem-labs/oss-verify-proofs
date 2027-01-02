(* SPDX-License-Identifier: MIT *)
(* The start-up hole states for CONFIG_RSEQ = false, stage 2 (holes 1 and 2), as the ASan+UBSan run reaches them.
   [settleX] first REPLACES each handed-off hole's state by the state the run reaches there (from the initial map
   of the stage 2 states at main), then the usual settle runs from that map. Both maps are computed by the stage's
   pieces (StartupHSAsan2f1 .. 5): [HS2X_f] is the map after the replace rounds, [HS2_f] the settled map, each
   the last part's rebuild over its literal parts. Data only: the certificates check it. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHS2Asan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanRelayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSAsanNf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require StartupHSAsan2f5.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Fixpoint hs_setX (m : list (nat * acs)) (h : nat) (cs : acs) : list (nat * acs) :=
  match m with
  | [] => []
  | (h', c) :: r => if Nat.eqb h h' then (h', cs) :: r else (h', c) :: hs_setX r h cs
  end.
Fixpoint settleX (fuel : nat) (run : (nat -> option acs) -> cres) (m : list (nat * acs)) : list (nat * acs) :=
  match fuel with
  | O => m
  | S f => match run (hs_get m) with
           | CErr 3 (PHandoff h) cs => settleX f run (hs_setX m h cs)
           | _ => m
           end
  end.
Definition HS2X_f : list (nat * acs) := StartupHSAsan2f5.finx.
Definition HS2_f : list (nat * acs) := StartupHSAsan2f5.fin.
