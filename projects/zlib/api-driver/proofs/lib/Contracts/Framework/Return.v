(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.

Open Scope Z_scope.

(* A JALR return that preserves its target already has bit zero clear. *)
Lemma aligned (ra : word) :
  Z_to_bv 64 (Z.land (bv_unsigned ra + 0) (-2)) = ra ->
  Z.land (bv_unsigned ra) (-2) = bv_unsigned ra.
Proof.
  intros E. rewrite Z.add_0_r in E.
  pose proof (bv_unsigned_in_range 64 ra) as H.
  change (bv_modulus 64) with (2 ^ 64) in H.
  assert (B : 0 <= Z.land (bv_unsigned ra) (-2)) by (apply Z.land_nonneg; lia).
  pose proof (proj1 (Z.bounded_iff_bits_nonneg 64 _ ltac:(lia) (proj1 H)) (proj2 H)) as High.
  apply (f_equal bv_unsigned) in E.
  rewrite Z_to_bv_unsigned, bv_wrap_small in E; [exact E|].
  split; [exact B|].
  change (bv_modulus 64) with (2 ^ 64).
  apply (proj2 (Z.bounded_iff_bits_nonneg 64 _ ltac:(lia) B)).
  intros i Hi. rewrite Z.land_spec, High by exact Hi. reflexivity.
Qed.

Lemma even (ra : word) :
  Z_to_bv 64 (Z.land (bv_unsigned ra + 0) (-2)) = ra ->
  bv_unsigned ra mod 2 = 0.
Proof.
  intros H.
  assert (E : Z.testbit (bv_unsigned ra) 0 = false).
  { rewrite <- (aligned ra H), Z.land_spec.
    change (Z.testbit (-2) 0) with false. apply Bool.andb_false_r. }
  rewrite <- Z.bit0_mod, E. reflexivity.
Qed.
