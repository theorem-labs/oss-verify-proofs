(* SPDX-License-Identifier: MIT *)
(* Part 1 of 3 of the LITERAL stage-2 decode table: IT2v of StartupHSTab2_1 (HST2) read back as its subtrees at
   depth HST2K.D, one subtree per sentence, after the chunks of HST2 are forced one per sentence. This part also holds the cut / fill kit HST2K. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import StartupHSMach.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSTab2_1.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Module HST2K.

(* the depth of the cut: the table is read back as its subtrees at this depth, plus the skeleton above them *)
Definition D : nat := 10%nat.

Fixpoint t2cut (d : nat) (t : itab) {struct d} : itab :=
  match d with
  | O => PTLeaf
  | S d' => match t with PTLeaf => PTLeaf | PTNode l o r => PTNode (t2cut d' l) o (t2cut d' r) end
  end.

Fixpoint t2leaves (d : nat) (t : itab) {struct d} : list itab :=
  match d with
  | O => [t]
  | S d' => match t with PTLeaf => [] | PTNode l _ r => t2leaves d' l ++ t2leaves d' r end
  end.

Fixpoint t2fill (d : nat) (s : itab) (ps : list itab) {struct d} : itab * list itab :=
  match d with
  | O => match ps with p :: ps' => (p, ps') | [] => (PTLeaf, []) end
  | S d' =>
      match s with
      | PTLeaf => (PTLeaf, ps)
      | PTNode l o r =>
          let (l', ps1) := t2fill d' l ps in
          let (r', ps2) := t2fill d' r ps1 in (PTNode l' o r', ps2)
      end
  end.

Lemma t2fill_ok : forall d t ps, t2fill d (t2cut d t) (t2leaves d t ++ ps) = (t, ps).
Proof.
  induction d as [|d IH]; intros t ps.
  - reflexivity.
  - destruct t as [|l o r].
    + reflexivity.
    + cbn [t2cut t2leaves t2fill]. rewrite <- app_assoc, IH. cbn beta iota zeta. rewrite IH. reflexivity.
Qed.

Definition t2top (p : itab * list itab) : itab := match p with (u, _) => u end.

(* over a variable table, so that no conversion ever has to unfold a concrete table *)
Lemma t2fill_fst : forall d t, t2top (t2fill d (t2cut d t) (t2leaves d t)) = t.
Proof. intros d t. rewrite <- (app_nil_r (t2leaves d t)), t2fill_ok. reflexivity. Qed.

End HST2K.

Module HST2P2.

Definition t2w_0_0 : bool := Eval vm_compute in HSM.warm HST2.T2_0_0.
Definition t2w_0_1 : bool := Eval vm_compute in HSM.warm HST2.T2_0_1.
Definition t2w_0_2 : bool := Eval vm_compute in HSM.warm HST2.T2_0_2.
Definition t2w_0_3 : bool := Eval vm_compute in HSM.warm HST2.T2_0_3.
Definition t2w_0_4 : bool := Eval vm_compute in HSM.warm HST2.T2_0_4.
Definition t2w_0_5 : bool := Eval vm_compute in HSM.warm HST2.T2_0_5.
Definition t2w_0_6 : bool := Eval vm_compute in HSM.warm HST2.T2_0_6.
Definition t2w_0_7 : bool := Eval vm_compute in HSM.warm HST2.T2_0_7.
Definition t2w_0_8 : bool := Eval vm_compute in HSM.warm HST2.T2_0_8.
Definition t2w_0_9 : bool := Eval vm_compute in HSM.warm HST2.T2_0_9.
Definition t2w_0_10 : bool := Eval vm_compute in HSM.warm HST2.T2_0_10.
Definition t2w_0_11 : bool := Eval vm_compute in HSM.warm HST2.T2_0_11.
Definition t2w_0_12 : bool := Eval vm_compute in HSM.warm HST2.T2_0_12.
Definition t2w_0_13 : bool := Eval vm_compute in HSM.warm HST2.T2_0_13.
Definition t2w_0_14 : bool := Eval vm_compute in HSM.warm HST2.T2_0_14.
Definition t2w_0_15 : bool := Eval vm_compute in HSM.warm HST2.T2_0_15.
Definition t2w_0_16 : bool := Eval vm_compute in HSM.warm HST2.T2_0_16.
Definition t2w_0_17 : bool := Eval vm_compute in HSM.warm HST2.T2_0_17.
Definition t2w_0_18 : bool := Eval vm_compute in HSM.warm HST2.T2_0_18.
Definition t2w_0_19 : bool := Eval vm_compute in HSM.warm HST2.T2_0_19.
Definition t2w_0_20 : bool := Eval vm_compute in HSM.warm HST2.T2_0_20.
Definition t2w_0_21 : bool := Eval vm_compute in HSM.warm HST2.T2_0_21.
Definition t2w_0_22 : bool := Eval vm_compute in HSM.warm HST2.T2_0_22.
Definition t2w_0_23 : bool := Eval vm_compute in HSM.warm HST2.T2_0_23.
Definition t2w_0_24 : bool := Eval vm_compute in HSM.warm HST2.T2_0_24.
Definition t2w_0_25 : bool := Eval vm_compute in HSM.warm HST2.T2_0_25.
Definition t2w_0_26 : bool := Eval vm_compute in HSM.warm HST2.T2_0_26.
Definition t2w_0_27 : bool := Eval vm_compute in HSM.warm HST2.T2_0_27.
Definition t2w_0_28 : bool := Eval vm_compute in HSM.warm HST2.T2_0_28.
Definition t2w_0_29 : bool := Eval vm_compute in HSM.warm HST2.T2_0_29.
Definition t2w_0_30 : bool := Eval vm_compute in HSM.warm HST2.T2_0_30.
Definition t2w_0_31 : bool := Eval vm_compute in HSM.warm HST2.T2_0_31.
Definition t2w_0_32 : bool := Eval vm_compute in HSM.warm HST2.T2_0_32.
Definition t2w_0_33 : bool := Eval vm_compute in HSM.warm HST2.T2_0_33.
Definition t2w_0_34 : bool := Eval vm_compute in HSM.warm HST2.T2_0_34.
Definition t2w_0_35 : bool := Eval vm_compute in HSM.warm HST2.T2_0_35.
Definition t2w_0_36 : bool := Eval vm_compute in HSM.warm HST2.T2_0_36.
Definition t2w_0_37 : bool := Eval vm_compute in HSM.warm HST2.T2_0_37.
Definition t2w_1_0 : bool := Eval vm_compute in HSM.warm HST2.T2_1_0.
Definition t2w_1_1 : bool := Eval vm_compute in HSM.warm HST2.T2_1_1.
Definition t2w_1_2 : bool := Eval vm_compute in HSM.warm HST2.T2_1_2.
Definition t2w_1_3 : bool := Eval vm_compute in HSM.warm HST2.T2_1_3.
Definition t2w_1_4 : bool := Eval vm_compute in HSM.warm HST2.T2_1_4.
Definition t2w_1_5 : bool := Eval vm_compute in HSM.warm HST2.T2_1_5.
Definition t2w_1_6 : bool := Eval vm_compute in HSM.warm HST2.T2_1_6.
Definition t2w_v : bool := Eval vm_compute in HSM.warm HST2.IT2v.
Definition t2s_0 : itab := Eval vm_compute in nth 0 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_1 : itab := Eval vm_compute in nth 1 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_2 : itab := Eval vm_compute in nth 2 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_3 : itab := Eval vm_compute in nth 3 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_4 : itab := Eval vm_compute in nth 4 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_5 : itab := Eval vm_compute in nth 5 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_6 : itab := Eval vm_compute in nth 6 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_7 : itab := Eval vm_compute in nth 7 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_8 : itab := Eval vm_compute in nth 8 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_9 : itab := Eval vm_compute in nth 9 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_10 : itab := Eval vm_compute in nth 10 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_11 : itab := Eval vm_compute in nth 11 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_12 : itab := Eval vm_compute in nth 12 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_13 : itab := Eval vm_compute in nth 13 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_14 : itab := Eval vm_compute in nth 14 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_15 : itab := Eval vm_compute in nth 15 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_16 : itab := Eval vm_compute in nth 16 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_17 : itab := Eval vm_compute in nth 17 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_18 : itab := Eval vm_compute in nth 18 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_19 : itab := Eval vm_compute in nth 19 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_20 : itab := Eval vm_compute in nth 20 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_21 : itab := Eval vm_compute in nth 21 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_22 : itab := Eval vm_compute in nth 22 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_23 : itab := Eval vm_compute in nth 23 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_24 : itab := Eval vm_compute in nth 24 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_25 : itab := Eval vm_compute in nth 25 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_26 : itab := Eval vm_compute in nth 26 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_27 : itab := Eval vm_compute in nth 27 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_28 : itab := Eval vm_compute in nth 28 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_29 : itab := Eval vm_compute in nth 29 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_30 : itab := Eval vm_compute in nth 30 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_31 : itab := Eval vm_compute in nth 31 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_32 : itab := Eval vm_compute in nth 32 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_33 : itab := Eval vm_compute in nth 33 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_34 : itab := Eval vm_compute in nth 34 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_35 : itab := Eval vm_compute in nth 35 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_36 : itab := Eval vm_compute in nth 36 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_37 : itab := Eval vm_compute in nth 37 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_38 : itab := Eval vm_compute in nth 38 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_39 : itab := Eval vm_compute in nth 39 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_40 : itab := Eval vm_compute in nth 40 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_41 : itab := Eval vm_compute in nth 41 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_42 : itab := Eval vm_compute in nth 42 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_43 : itab := Eval vm_compute in nth 43 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_44 : itab := Eval vm_compute in nth 44 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_45 : itab := Eval vm_compute in nth 45 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_46 : itab := Eval vm_compute in nth 46 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_47 : itab := Eval vm_compute in nth 47 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_48 : itab := Eval vm_compute in nth 48 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_49 : itab := Eval vm_compute in nth 49 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_50 : itab := Eval vm_compute in nth 50 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_51 : itab := Eval vm_compute in nth 51 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_52 : itab := Eval vm_compute in nth 52 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_53 : itab := Eval vm_compute in nth 53 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_54 : itab := Eval vm_compute in nth 54 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_55 : itab := Eval vm_compute in nth 55 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_56 : itab := Eval vm_compute in nth 56 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_57 : itab := Eval vm_compute in nth 57 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_58 : itab := Eval vm_compute in nth 58 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_59 : itab := Eval vm_compute in nth 59 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_60 : itab := Eval vm_compute in nth 60 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_61 : itab := Eval vm_compute in nth 61 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_62 : itab := Eval vm_compute in nth 62 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_63 : itab := Eval vm_compute in nth 63 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_64 : itab := Eval vm_compute in nth 64 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_65 : itab := Eval vm_compute in nth 65 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_66 : itab := Eval vm_compute in nth 66 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_67 : itab := Eval vm_compute in nth 67 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_68 : itab := Eval vm_compute in nth 68 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_69 : itab := Eval vm_compute in nth 69 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_70 : itab := Eval vm_compute in nth 70 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_71 : itab := Eval vm_compute in nth 71 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_72 : itab := Eval vm_compute in nth 72 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_73 : itab := Eval vm_compute in nth 73 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_74 : itab := Eval vm_compute in nth 74 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_75 : itab := Eval vm_compute in nth 75 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_76 : itab := Eval vm_compute in nth 76 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_77 : itab := Eval vm_compute in nth 77 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_78 : itab := Eval vm_compute in nth 78 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_79 : itab := Eval vm_compute in nth 79 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_80 : itab := Eval vm_compute in nth 80 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_81 : itab := Eval vm_compute in nth 81 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_82 : itab := Eval vm_compute in nth 82 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_83 : itab := Eval vm_compute in nth 83 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_84 : itab := Eval vm_compute in nth 84 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.
Definition t2s_85 : itab := Eval vm_compute in nth 85 (HST2K.t2leaves HST2K.D HST2.IT2v) PTLeaf.

End HST2P2.

