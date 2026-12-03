(* SPDX-License-Identifier: MIT *)
(* The ONE home of the stage-2 start-up decode table: IT2n of AsanHoleStates as a chain of chunks, as plain
   Definitions with NO Eval (a user file computes the chain one chunk per sentence; the VM keeps a constant's value
   once computed). Range 0 in 38 chunks and range 1 in 7 (HSM.chunk), the rest of the range list in one.
   IT2v_eq : IT2v = IT2n, by HSM.acc_two and HSM.chunks_fuel (no table is computed). No layout value is in this text. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan StartupHSAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan StartupHS2Asan AsanRelayout AsanHoleStates.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import StartupHSMach.
Import ListNotations. Import AX2. Import APC. Import AP. Import AHS.
Open Scope Z_scope.

Module HST2.

Definition rs2 : list (Z * nat) := startup2_plan_ranges ++ EXTRA.
Definition c0 : nat := Nat.div (snd (nth 0 rs2 (0, 0%nat)) + 38 - 1) 38.
Definition c1 : nat := Nat.div (snd (nth 1 rs2 (0, 0%nat)) + 7 - 1) 7.
Definition T2_0_0 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 0 PTLeaf.
Definition T2_0_1 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 1 T2_0_0.
Definition T2_0_2 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 2 T2_0_1.
Definition T2_0_3 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 3 T2_0_2.
Definition T2_0_4 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 4 T2_0_3.
Definition T2_0_5 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 5 T2_0_4.
Definition T2_0_6 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 6 T2_0_5.
Definition T2_0_7 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 7 T2_0_6.
Definition T2_0_8 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 8 T2_0_7.
Definition T2_0_9 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 9 T2_0_8.
Definition T2_0_10 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 10 T2_0_9.
Definition T2_0_11 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 11 T2_0_10.
Definition T2_0_12 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 12 T2_0_11.
Definition T2_0_13 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 13 T2_0_12.
Definition T2_0_14 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 14 T2_0_13.
Definition T2_0_15 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 15 T2_0_14.
Definition T2_0_16 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 16 T2_0_15.
Definition T2_0_17 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 17 T2_0_16.
Definition T2_0_18 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 18 T2_0_17.
Definition T2_0_19 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 19 T2_0_18.
Definition T2_0_20 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 20 T2_0_19.
Definition T2_0_21 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 21 T2_0_20.
Definition T2_0_22 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 22 T2_0_21.
Definition T2_0_23 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 23 T2_0_22.
Definition T2_0_24 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 24 T2_0_23.
Definition T2_0_25 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 25 T2_0_24.
Definition T2_0_26 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 26 T2_0_25.
Definition T2_0_27 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 27 T2_0_26.
Definition T2_0_28 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 28 T2_0_27.
Definition T2_0_29 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 29 T2_0_28.
Definition T2_0_30 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 30 T2_0_29.
Definition T2_0_31 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 31 T2_0_30.
Definition T2_0_32 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 32 T2_0_31.
Definition T2_0_33 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 33 T2_0_32.
Definition T2_0_34 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 34 T2_0_33.
Definition T2_0_35 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 35 T2_0_34.
Definition T2_0_36 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 36 T2_0_35.
Definition T2_0_37 : itab := HSM.chunk SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 37 T2_0_36.
Definition T2_1_0 : itab := HSM.chunk SEGS (fst (nth 1 rs2 (0, 0%nat))) c1 (snd (nth 1 rs2 (0, 0%nat))) 0 T2_0_37.
Definition T2_1_1 : itab := HSM.chunk SEGS (fst (nth 1 rs2 (0, 0%nat))) c1 (snd (nth 1 rs2 (0, 0%nat))) 1 T2_1_0.
Definition T2_1_2 : itab := HSM.chunk SEGS (fst (nth 1 rs2 (0, 0%nat))) c1 (snd (nth 1 rs2 (0, 0%nat))) 2 T2_1_1.
Definition T2_1_3 : itab := HSM.chunk SEGS (fst (nth 1 rs2 (0, 0%nat))) c1 (snd (nth 1 rs2 (0, 0%nat))) 3 T2_1_2.
Definition T2_1_4 : itab := HSM.chunk SEGS (fst (nth 1 rs2 (0, 0%nat))) c1 (snd (nth 1 rs2 (0, 0%nat))) 4 T2_1_3.
Definition T2_1_5 : itab := HSM.chunk SEGS (fst (nth 1 rs2 (0, 0%nat))) c1 (snd (nth 1 rs2 (0, 0%nat))) 5 T2_1_4.
Definition T2_1_6 : itab := HSM.chunk SEGS (fst (nth 1 rs2 (0, 0%nat))) c1 (snd (nth 1 rs2 (0, 0%nat))) 6 T2_1_5.
Definition IT2v : itab := mk_itab_ranges_acc SEGS (skipn 2 rs2) T2_1_6.

(* the named chains are the chunk chains: unfold the names and unroll HSM.chunks, then both sides are the same term
   (a bare reflexivity would let unification reduce the chunks and their unary slot counts) *)
Lemma T2_0_eq : T2_0_37 = HSM.chunks SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 38 PTLeaf.
Proof. unfold T2_0_37, T2_0_36, T2_0_35, T2_0_34, T2_0_33, T2_0_32, T2_0_31, T2_0_30, T2_0_29, T2_0_28, T2_0_27, T2_0_26, T2_0_25, T2_0_24, T2_0_23, T2_0_22, T2_0_21, T2_0_20, T2_0_19, T2_0_18, T2_0_17, T2_0_16, T2_0_15, T2_0_14, T2_0_13, T2_0_12, T2_0_11, T2_0_10, T2_0_9, T2_0_8, T2_0_7, T2_0_6, T2_0_5, T2_0_4, T2_0_3, T2_0_2, T2_0_1, T2_0_0. cbn [HSM.chunks]. reflexivity. Qed.
Lemma T2_1_eq : T2_1_6 = HSM.chunks SEGS (fst (nth 1 rs2 (0, 0%nat))) c1 (snd (nth 1 rs2 (0, 0%nat))) 7 T2_0_37.
Proof. unfold T2_1_6, T2_1_5, T2_1_4, T2_1_3, T2_1_2, T2_1_1, T2_1_0. cbn [HSM.chunks]. reflexivity. Qed.
Lemma IT2v_eq : IT2v = IT2n.
Proof.
  unfold IT2n, mk_itab_ranges. fold rs2.
  rewrite (HSM.acc_two SEGS rs2 (0, 0%nat) PTLeaf) by (apply Nat.leb_le; vm_compute; reflexivity).
  rewrite <- (HSM.chunks_fuel SEGS (fst (nth 0 rs2 (0, 0%nat))) c0 (snd (nth 0 rs2 (0, 0%nat))) 38 PTLeaf)
    by (apply Nat.leb_le; vm_compute; reflexivity).
  rewrite <- T2_0_eq.
  rewrite <- (HSM.chunks_fuel SEGS (fst (nth 1 rs2 (0, 0%nat))) c1 (snd (nth 1 rs2 (0, 0%nat))) 7 T2_0_37)
    by (apply Nat.leb_le; vm_compute; reflexivity).
  rewrite <- T2_1_eq. unfold IT2v. reflexivity.
Qed.

End HST2.
