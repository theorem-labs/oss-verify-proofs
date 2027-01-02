(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Scalar.
Local Open Scope Z_scope.

Definition valid n := 0 <= n < 2^30.
Definition size n := n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13.
Definition sum n := n + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + 13.
Definition wrap n := Z.land n 18446744073709551615.

Lemma range n : valid n -> n <= size n < 2^64.
Proof.
  unfold valid, size. rewrite !Z.shiftr_div_pow2 by lia.
  cbn [Z.pow Z.pow_pos Pos.iter Z.mul]. lia.
Qed.

Lemma wrapped n : valid n -> wrap (size n) = size n.
Proof.
  intro V. pose proof (range n V). unfold valid in V.
  unfold wrap. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones, Z.mod_small by lia. reflexivity.
Qed.

Lemma saturated n overflow : valid n ->
  (if wrap (size n) <? n then overflow else wrap (size n)) = size n.
Proof.
  intro V. rewrite (wrapped n V), (proj2 (Z.ltb_ge _ _) (proj1 (range n V))). reflexivity.
Qed.

(* The machine compares the wrapped sum with the input, then broadcasts
   the carry bit to every bit of the result. *)
Lemma encoded n : valid n ->
  let r := sum n mod 18446744073709551616 in
  Z.lor ((0 + - Z.b2z (r <? n)) mod 18446744073709551616) r = size n.
Proof.
  intros V r. pose proof (range n V) as H. unfold valid in V.
  assert (E : r = size n).
  { unfold r, sum.
    replace (n + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25))
      with (n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25) by lia.
    change (size n mod 2^64 = size n). apply Z.mod_small. lia. }
  rewrite E, (proj2 (Z.ltb_ge _ _) (proj1 H)). exact (Z.lor_0_l _).
Qed.

Definition short n := 0 <= n < 2^20.
Lemma extend n : short n -> valid n.
Proof. unfold short, valid. lia. Qed.

Lemma small n : short n ->
  wrap (size n) = size n /\ 0 <= wrap (size n) < 2^21.
Proof.
  intro V. rewrite (wrapped n (extend n V)). split; [reflexivity|].
  unfold size. unfold short in V. rewrite !Z.shiftr_div_pow2 by lia.
  cbn [Z.pow Z.pow_pos Pos.iter Z.mul]. lia.
Qed.

(* A site may require a smaller input range or more precise clobbers.
   Both forms borrow no memory and return with the same heap. *)
Section Bound.
Context {S : Type} (memory : S -> heap) (domain : Z -> Prop)
  (inv : heap -> Prop) (run : S -> Z -> Z -> Prop).

Definition args (p : S * Z) n := domain n /\ snd p = n.
Definition outcome (p : S * Z) r m := m = memory (fst p) /\ run (fst p) (snd p) r.
Definition abi : machine Z Z := Scalar.abi (fun p => memory (fst p)) (fun _ _ => False)
  (fun p => inv (memory (fst p))) outcome args.
Definition contract := implements abi size.

Theorem link f : (forall s n, domain n -> inv (memory s) -> run s n (f n)) -> implements abi f.
Proof.
  intro Run. apply Scalar.lift.
  - intros p r m _ [-> _] x _. reflexivity.
  - intros [s n] q V [Valid <-]. exists (memory s). exact (conj eq_refl (Run s n Valid V)).
Qed.

Theorem call f (H : implements abi f) s n F :
  domain n -> inv (memory s) -> holds F (memory s) ->
  run s n (f n) /\ holds F (memory s).
Proof.
  intros V M Frame.
  destruct (Scalar.call _ _ H (s,n) n F eq_refl (conj M (conj V eq_refl))
    (fun _ x _ => x) Frame) as (m & [-> Run] & Post).
  exact (conj Run Post).
Qed.
End Bound.
