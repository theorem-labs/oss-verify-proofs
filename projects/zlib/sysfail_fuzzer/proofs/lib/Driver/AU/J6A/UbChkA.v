(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate UbChkA to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/If6_1.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymAux.
Local Open Scope Z_scope.

 
Lemma negmask_mod64 : forall e, 0 <= e < 32 -> Z.lxor (zaluw ALU_SLL (-1) e) (-1) mod 2 ^ 64 = 2 ^ e - 1.
Proof.
  intros e He. rewrite zaluw_sll_m1 by lia. rewrite Z.lxor_m1_r. unfold Z.lnot, Z.pred.
  pose proof (Z.pow_le_mono_r 2 e 31 ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)).
  change (2 ^ 31) with 2147483648 in *. change (2 ^ 64) with 18446744073709551616 in *.
  Z.to_euclidean_division_equations; lia.
Qed.

 
Lemma land7_mod8 : forall x, 0 <= x -> Z.land x 7 = x mod 8.
Proof. intros x Hx. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land1_mod2 : forall x, 0 <= x -> Z.land x 1 = x mod 2.
Proof. intros x Hx. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.

 
Lemma lxor_lt1_eq : forall o k, 0 <= o -> 0 <= k -> Z.lxor o k < 1 -> o = k.
Proof.
  intros o k Ho Hk H. apply Z.lxor_eq.
  assert (0 <= Z.lxor o k) by (apply Z.lxor_nonneg; split; intros _; assumption). lia.
Qed.

Ltac ub_mlia := Z.to_euclidean_division_equations; lia.



Ltac ub_nullkeep :=
  lazymatch goal with
  | |- Z.lxor (if 0 <? ?a then 1 else 0) (if ?b <? 1 then 1 else 0) <> 0 =>
      destruct (Z.ltb_spec 0 a); [| exfalso; ub_mlia]; destruct (Z.ltb_spec b 1); [exfalso| discriminate];
      first [ ub_mlia
            | match goal with H0 : Z.lxor ?o ?k < 1 |- _ =>
                let HE := fresh "HE" in
                assert (HE : o = k) by (apply lxor_lt1_eq; [ub_mlia | ub_mlia | exact H0]); clear H0; ub_mlia end ]
  | |- Z.lxor 1 (if ?b <? 1 then 1 else 0) <> 0 =>
      destruct (Z.ltb_spec b 1); [exfalso; ub_mlia | discriminate]
  end.
