(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool Lia.
Local Open Scope Z_scope.

Definition mask := Z.ones 64.
Definition word (n : Z) := Z.land n mask.
Definition saturate (n v : Z) := if word v <? n then mask else word v.
Definition overhead w start :=
  if Z.abs w =? 0 then 0
  else if Z.abs w =? 1 then 6 + (if negb (start =? 0) then 4 else 0)
  else 18.

Definition model n wb hb level w start :=
  let fixed := saturate n (n + Z.shiftr n 3 + Z.shiftr n 8 + Z.shiftr n 9 + 4) in
  let stored := saturate n (n + Z.shiftr n 5 + Z.shiftr n 7 + Z.shiftr n 11 + 7) in
  let extra := overhead w start in
  if negb (wb =? 15) || negb (hb =? 15) then
    let base := if (wb <=? hb) && negb (level =? 0) then fixed else stored in
    saturate base (base + extra)
  else saturate n (n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13 - 6 + extra).

Definition bound n wb hb level w start :=
  let fixed := n + Z.shiftr n 3 + (Z.shiftr n 8 + Z.shiftr n 9) + 4 in
  let stored := n + 7 + Z.shiftr n 5 + (Z.shiftr n 7 + Z.shiftr n 11) in
  let extra := overhead w start in
  if negb (wb =? 15) || negb (hb =? 15)
  then (if (wb <=? hb) && negb (level =? 0) then fixed else stored) + extra
  else n + 7 + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + extra.

Lemma shift n k : 0 <= n -> 0 <= k -> 0 <= Z.shiftr n k <= n.
Proof.
  intros N K. rewrite Z.shiftr_div_pow2 by lia.
  assert (P : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia|].
  rewrite <- (Z.div_1_r n) at 2. apply Z.div_le_compat_l; lia.
Qed.

Lemma small x : 0 <= x < 2^64 -> word x = x.
Proof. intros H. unfold word, mask. rewrite Z.land_ones by lia. now apply Z.mod_small. Qed.

Lemma exact_bound n v : 0 <= n <= v -> v < 2^64 -> saturate n v = v.
Proof. intros N V. unfold saturate. rewrite small by lia. destruct (Z.ltb_spec v n); lia. Qed.

(* A 32-bit source count cannot reach either saturating branch. *)
Theorem agree n wb hb level w start :
  0 <= n < 2^32 ->
  model n wb hb level w start = word (bound n wb hb level w start).
Proof.
  intros N. assert (E : 0 <= overhead w start <= 18).
  { unfold overhead. repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia. }
  pose proof (shift n 3 ltac:(lia) ltac:(lia)).
  pose proof (shift n 5 ltac:(lia) ltac:(lia)).
  pose proof (shift n 7 ltac:(lia) ltac:(lia)).
  pose proof (shift n 8 ltac:(lia) ltac:(lia)).
  pose proof (shift n 9 ltac:(lia) ltac:(lia)).
  pose proof (shift n 11 ltac:(lia) ltac:(lia)).
  pose proof (shift n 12 ltac:(lia) ltac:(lia)).
  pose proof (shift n 14 ltac:(lia) ltac:(lia)).
  pose proof (shift n 25 ltac:(lia) ltac:(lia)).
  unfold model, bound. cbv zeta.
  destruct (negb (wb =? 15) || negb (hb =? 15)), ((wb <=? hb) && negb (level =? 0)).
  all: repeat match goal with
       | |- context [saturate ?source ?v] => rewrite (exact_bound source v) by lia
       end.
  all: rewrite ?exact_bound, small by lia; lia.
Qed.
