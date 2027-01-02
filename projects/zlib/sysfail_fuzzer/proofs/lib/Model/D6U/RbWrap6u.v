(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
Local Open Scope Z_scope.

Definition rb_wrap (w : Z) : Prop := w = 0 \/ w = 1 \/ w = 2.

Lemma rb_wrap_1 : rb_wrap 1.
Proof. right; left; reflexivity. Qed.

Lemma rb_wrap_0 : rb_wrap 0.
Proof. left; reflexivity. Qed.

Lemma rb_wrap_2 : rb_wrap 2.
Proof. right; right; reflexivity. Qed.

Lemma rb_wrap_of_1 : forall w, w = 1 -> rb_wrap w.
Proof. intros w ->; exact rb_wrap_1. Qed.

 
Lemma rb_wrap_cases : forall w, rb_wrap w -> w = 0 \/ w = 1 \/ w = 2.
Proof. intros w H; exact H. Qed.
