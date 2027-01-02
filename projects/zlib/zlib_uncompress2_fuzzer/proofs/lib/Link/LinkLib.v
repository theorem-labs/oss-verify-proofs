(* SPDX-License-Identifier: MIT *)
(** For the links: the 64-bit bitvector literal [BV 64 z H] is [Z_to_bv 64 z] (the contracts' [zw z]), but not
    by conversion (the well-formedness proofs differ); [lits64_in l] rewrites the goal's literals whose value
    is in [l]. *)
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.

Lemma bv64_lit : forall (z : Z) (H : BvWf 64 z), @BV 64 z H = Z_to_bv 64 z.
Proof.
  intros z H. pose proof (bv_unsigned_in_range 64 (@BV 64 z H)) as R. cbn [bv_unsigned] in R.
  apply bv_eq. rewrite Z_to_bv_unsigned. cbn [bv_unsigned]. symmetry. apply bv_wrap_small. exact R.
Qed.

Ltac lits64_in l :=
  repeat match goal with |- context [@BV 64 ?z ?H] =>
    let b := eval vm_compute in (existsb (Z.eqb z) l) in
    lazymatch b with true => rewrite (bv64_lit z H) end
  end.
