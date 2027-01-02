(** * MgU.Lib.UbChk — UBSan check sites that never fire, as rewrites (       , H-ubsan U4, 2026-11-04)

    UBSan's pointer-overflow check on `p + k` (k >= 0) is `not t, p; bltu t, k, trap`: it traps when ~p < k, that is
    when p + k wraps.  For a pointer below 2^63 and a small k it never does.  The lemmas state it on the stepper's
    words, so the walk rewrites the branch condition instead of evaluating it (vm_compute on a condition over a
    symbolic sp blows up).  [ubchk_lxor_ltu] is stated in the form the stepper leaves: it computes `not` as an lxor
    with the all-ones literal.  No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.Riscv Require Import Prelude.
Local Open Scope Z_scope.

Lemma ubchk_lxor_ones : forall x, 0 <= x < 2 ^ 64 -> Z.lxor x 18446744073709551615 = 2 ^ 64 - 1 - x.
Proof.
  intros x Hx. change 18446744073709551615 with (Z.ones 64).
  assert (E : Z.lxor x (Z.ones 64) = Z.land (Z.lnot x) (Z.ones 64)).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.lxor_spec, Z.land_spec, Z.lnot_spec by lia.
    destruct (Z.lt_ge_cases n 64) as [Hlt | Hge].
    - rewrite Z.ones_spec_low by lia. destruct (Z.testbit x n); reflexivity.
    - rewrite Z.ones_spec_high by lia.
      replace (Z.testbit x n) with false; [reflexivity |].
      symmetry. rewrite <- (Z.mod_small x (2 ^ 64)) by lia. apply Z.mod_pow2_bits_high. lia. }
  rewrite E, Z.land_ones by lia. rewrite Z.lnot_eq_pred_opp.
  symmetry. apply (Z.mod_unique _ _ (-1)); lia.
Qed.

Lemma ubchk_lxor_ltu : forall x k, 0 <= x < 2 ^ 63 -> 0 <= k < 2 ^ 62 ->
  bv_ltu (Z_to_bv 64 (Z.lxor x 18446744073709551615)) (Z_to_bv 64 k) = false.
Proof.
  intros x k Hx Hk. rewrite ubchk_lxor_ones by lia. unfold bv_ltu. apply Z.ltb_ge.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
  rewrite (Z.mod_small k (2 ^ 64)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

(** The other form, `li t,-k; bgeu p,t, trap` / `li t,-k; bltu t,p, trap` (p + k - 1 wraps iff p >= 2^64 - k): the
    stepper keeps `li`'s negative immediate as a negative Z.  The two constants LLVMFuzzerTestOneInput's mode build
    uses (mode + 2 against -2, mode + 3 against -4). *)
Lemma ubchk_ltu_m2 : forall x, 0 <= x < 2 ^ 63 -> bv_ltu (Z_to_bv 64 x) (Z_to_bv 64 (-2)) = true.
Proof.
  intros x Hx. unfold bv_ltu. apply Z.ltb_lt. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 64) with (2 ^ 64). rewrite (Z.mod_small x) by lia.
  change ((-2) mod 2 ^ 64) with 18446744073709551614. lia.
Qed.

Lemma ubchk_m4_ltu : forall x, 0 <= x < 2 ^ 63 -> bv_ltu (Z_to_bv 64 (-4)) (Z_to_bv 64 x) = false.
Proof.
  intros x Hx. unfold bv_ltu. apply Z.ltb_ge. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 64) with (2 ^ 64). rewrite (Z.mod_small x) by lia.
  change ((-4) mod 2 ^ 64) with 18446744073709551612. lia.
Qed.
