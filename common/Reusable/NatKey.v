(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Unary numbers read sixteen steps at a time: a tree key made from a number ([vkeyF], equal to
   YK09.v's [vkey]) and the test "less than" ([ltb16], equal to [Nat.ltb]); and a list kept at
   a key of a tree ([bkt]).

   WHY: a variable of the symbolic checker is a unary number, several hundred steps long in a
   start-up run, and the checker compares it or makes a key of it millions of times. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK09.
Import ListNotations.
Import AX2. Import APC.
Open Scope Z_scope.
(* the list at key [k] of a tree of lists *)
Definition bkt {A : Type} (t : ptree (list A)) (k : positive) : list A := match pt_get t k with Some l => l | None => []
end.
(* the key of [n] with [k] above its low four bits: the number 16 k + n + 1 *)
Fixpoint vk16 (n : nat) (k : positive) : positive :=
match n with
| S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (m)))))))))))))))) => vk16 m (Pos.succ k)
| 0 => xI (xO (xO (xO k)))
| 1 => xO (xI (xO (xO k)))
| 2 => xI (xI (xO (xO k)))
| 3 => xO (xO (xI (xO k)))
| 4 => xI (xO (xI (xO k)))
| 5 => xO (xI (xI (xO k)))
| 6 => xI (xI (xI (xO k)))
| 7 => xO (xO (xO (xI k)))
| 8 => xI (xO (xO (xI k)))
| 9 => xO (xI (xO (xI k)))
| 10 => xI (xI (xO (xI k)))
| 11 => xO (xO (xI (xI k)))
| 12 => xI (xO (xI (xI k)))
| 13 => xO (xI (xI (xI k)))
| 14 => xI (xI (xI (xI k)))
| 15 => xO (xO (xO (xO (Pos.succ k))))
end%nat.
Definition vkeyF (n : nat) : positive :=
match n with S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (m)))))))))))))))) => vk16 m 1 | _ => Pos.of_succ_nat n end.
Fixpoint ltb16 (n m : nat) : bool :=
match n, m with
| S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (n')))))))))))))))), S
(S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (m')))))))))))))))) => ltb16 n' m'
| _, _ => Nat.ltb n m end.
Lemma nat16 : forall P : nat -> Prop, (forall n, (n < 16)%nat -> P n) -> (forall m, P m -> P (16 + m)%nat) -> forall n,
P n.
Proof.
intros P H0 HS n. induction n as [n IH] using lt_wf_ind. destruct (Nat.lt_ge_cases n 16) as [L|G]; [exact (H0 n L)|].
replace n with (16 + (n - 16))%nat by lia. apply HS. apply IH. lia.
Qed.
Local Ltac small16 L tac :=
do 16 (match type of L with (?x < _)%nat => destruct x as [|x]; [solve [tac ()]|apply PeanoNat.Nat.succ_lt_mono in L]
end); exfalso; inversion L.
Lemma vk16_eq : forall n k, Zpos (vk16 n k) = 16 * Zpos k + Z.of_nat n + 1.
Proof.
intros n. induction n as [n L|m IH] using nat16; intros k.
- small16 L ltac:(fun _ => cbn [vk16]; lia).
- change (vk16 (16 + m) k) with (vk16 m (Pos.succ k)). rewrite IH. lia.
Qed.
Lemma vkeyF_eq : forall n, vkeyF n = vkey n.
Proof.
intros n. unfold vkey. destruct (Nat.lt_ge_cases n 16) as [L|G].
- small16 L ltac:(fun _ => reflexivity).
- replace n with (16 + (n - 16))%nat by lia. change (vkeyF (16 + (n - 16))) with (vk16 (n - 16) 1).
apply Pos2Z.inj. rewrite vk16_eq. lia.
Qed.
Lemma ltb16_eq : forall n m, ltb16 n m = Nat.ltb n m.
Proof.
intros n. induction n as [n L|n IH] using nat16; intros m.
- small16 L ltac:(fun _ => reflexivity).
- destruct (Nat.lt_ge_cases m 16) as [L|G].
+ small16 L ltac:(fun _ => reflexivity).
+ replace m with (16 + (m - 16))%nat by lia. change (ltb16 (16 + n) (16 + (m - 16))) with (ltb16 n (m - 16)).
rewrite IH.
apply eq_true_iff_eq. rewrite !Nat.ltb_lt. lia.
Qed.
