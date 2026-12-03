(*         (the PBL threading,          ;           ): the overlay need at every FBS state. FBS's fbs_Lpow gives
   lit_bufsize = 2^k with 7 <= k <= 15, so LS is 128, 256 or at least 512: PblA3.dyn_need_LS covers the first two,
   OverlayNeed.dyn_need_ge512 the rest. dyn_need_128 keeps the shape of        's census       (a `128 <= LS` premise)
   so that the weakened statements keep their arity; the premise is not needed. *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState OverlayFBS OverlayFlush OverlayNeed
  PblA3.
Local Open Scope Z_scope.

Theorem dyn_need_FBS : forall syms s buf len last, FBS syms s buf len last -> dyn_need syms s last.
Proof.
  intros syms s buf len last FB.
  destruct (fbs_Lpow _ _ _ _ _ FB) as (k & Hk & E).
  change (fbs_L syms s buf len last FB) with (ds_lit_bufsize s) in E.
  assert (C : k = 7 \/ k = 8 \/ 9 <= k) by lia.
  destruct C as [->|[->|C]].
  - apply (dyn_need_LS syms s buf len last FB). left. unfold LS. rewrite E. reflexivity.
  - apply (dyn_need_LS syms s buf len last FB). right. unfold LS. rewrite E. reflexivity.
  - apply (dyn_need_ge512 syms s buf len last FB). unfold LS. rewrite E.
    replace 512 with (2 ^ 9) by reflexivity. apply Z.pow_le_mono_r; lia.
Qed.

Theorem dyn_need_128 : forall syms s buf len last, FBS syms s buf len last -> 128 <= LS s -> dyn_need syms s last.
Proof. intros syms s buf len last FB _. exact (dyn_need_FBS syms s buf len last FB). Qed.
