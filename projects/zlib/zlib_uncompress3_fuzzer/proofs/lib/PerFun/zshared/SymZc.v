(* SymZc.v (shared walk): a callee's shared lemma applied in a caller's shared walk (zc_<tag>).  A callee variable can
   be the caller's anchor + offset (RipPShared's s__ZN6__asan11kHighMemEndE is s__ZN6__asanL11asan_initedE + 0x8 in
   ImsPShared), so the callee's
   [s__ZN6__asan11kHighMemEndE + 0x8] becomes [s__ZN6__asanL11asan_initedE + 0x8 + 0x8], where the caller writes
   [s__ZN6__asanL11asan_initedE + 0x10]; the two do not convert.
   [zc_norm H] folds each [v + k + d] (v a variable, k and d literals) in H's type to [v + (k+d)]. *)
From Stdlib Require Import ZArith.
Open Scope Z_scope.

Lemma zc_assoc : forall a k d, a + k + d = a + (k + d).
Proof. intros. symmetry. apply Z.add_assoc. Qed.

Ltac zc_is_lit k := lazymatch k with Zpos _ => idtac | Zneg _ => idtac | Z0 => idtac end.

Ltac zc_norm H :=
  repeat match type of H with context [Z.add (Z.add ?v ?k) ?d] =>
    is_var v; zc_is_lit k; zc_is_lit d;
    rewrite (zc_assoc v k d) in H;
    let k' := eval vm_compute in (Z.add k d) in change (Z.add k d) with k' in H
  end.
