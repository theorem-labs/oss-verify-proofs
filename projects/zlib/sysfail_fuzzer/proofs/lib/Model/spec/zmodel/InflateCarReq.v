(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateInvW InflateCarDef.
Local Open Scope Z_scope.



Definition CARq (s : inflate_state) : Prop :=
  WBH (is_reqbits s)
  /\ (is_reqbits s = 0 -> is_reqwrap s <> 0)
  /\ is_reqbits s <= 15
  /\ (Z.land (is_reqwrap s) 3 = 0 -> is_reqwrap s = 0).







Definition CARt (s : inflate_state) : Prop :=
  (match is_lencode s with CDyn _ => true | _ => false end) = (match is_distcode s with CDyn _ => true | _ => false end)
  /\ (is_mode s = CODELENS ->
      (match is_lencode s with CDyn _ => true | _ => false end) = true
      /\ (match is_distcode s with CDyn _ => true | _ => false end) = true).

Definition ctq (s t : inflate_state) : Prop :=
  is_lencode t = is_lencode s /\ is_distcode t = is_distcode s /\ (is_mode t = is_mode s \/ is_mode t <> CODELENS).

Lemma ctq_refl : forall s, ctq s s.
Proof. intros s. refine (conj eq_refl (conj eq_refl (or_introl eq_refl))). Qed.

Lemma ctq_trans : forall s t u, ctq s t -> ctq t u -> ctq s u.
Proof.
  intros s t u (L1 & D1 & M1) (L2 & D2 & M2). unfold ctq. rewrite L2, D2.
  refine (conj L1 (conj D1 _)).
  destruct M2 as [M2|M2]; [| right; exact M2].
  destruct M1 as [M1|M1]; [left; rewrite M2; exact M1| right; rewrite M2; exact M1].
Qed.

Lemma cart_ctq : forall s t, ctq s t -> CARt s -> CARt t.
Proof.
  intros s t (L & D & M) [S C]. unfold CARt. rewrite L, D.
  split; [exact S|]. intros E. destruct M as [M|M]; [apply C; rewrite <- M; exact E| exfalso; exact (M E)].
Qed.



Ltac ctq_c := unfold ctq; refine (conj _ (conj _ _));
  [ reflexivity | reflexivity
  | first [ left; reflexivity
          | right; let H := fresh "H" in intro H; lazy in H; discriminate H ] ].

Definition CARw (s : inflate_state) : Prop :=
  0 <= is_reqwrap s < 8
  /\ (is_wrap s = 0 \/ Z.land (is_wrap s) 3 = Z.land (is_reqwrap s) 3)
  /\ (Z.land (is_wrap s) 3 = 0 -> is_flags s = -1)
  /\ CARt s.
