(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the launch-extra reserved intervals of the vDSO in the start state's ledger). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_init.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 88 of its 117 lines of code are new or changed and 957 lines of the source are left out. *)

From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_libiface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition MCB : Z := 1198784.

Definition MEMK_D : Z := 64.

Definition loop_cost (cap : Z) : Z := MEMK_D * (5 * cap + MCB * (Z.log2 cap - 15)).

Definition LOOPMAX : Z := MEMK_D * (5 * 67108864 + MCB * 11).
Definition COPYMAX : Z := MEMK_D * (2 * 67108864 + MCB).

(* Helpers: the two branches of mcost, with the 1.4 constants from RT_iface. *)
Lemma mcost_lo : forall n, n <= 64512 -> mcost n = 134217728.
Proof.
  intros n H. unfold mcost.
  assert (E : (n <=? 64512) = true) by (rewrite Z.leb_le; lia).
  rewrite E. try reflexivity.
Qed.

Lemma mcost_hi : forall n, 64512 < n -> mcost n = 64 * (2 * n + 1196032).
Proof.
  intros n H. unfold mcost.
  assert (E : (n <=? 64512) = false) by (first [rewrite Z.leb_gt | rewrite Z.leb_nle]; lia).
  rewrite E. try reflexivity.
Qed.

Lemma CREDIT_DRV_val : CREDIT_DRV = 111669149696.
Proof. unfold CREDIT_DRV. reflexivity. Qed.

Lemma FUZZ_COST_val : FUZZ_COST = 17179869184.
Proof. unfold FUZZ_COST. reflexivity. Qed.

Lemma mcost_nonneg_d : forall n, 0 <= mcost n.
Proof.
  intro n.
  destruct (Z.le_gt_cases n 64512) as [h|h].
  - rewrite mcost_lo by lia. lia.
  - rewrite mcost_hi by lia. lia.
Qed.

Lemma FUZZ_COST_nonneg : 0 <= FUZZ_COST.
Proof. rewrite FUZZ_COST_val. lia. Qed.

Lemma mcost_init_le : mcost 65536 <= loop_cost 65536.
Proof.
  rewrite mcost_hi by lia.
  unfold loop_cost, MEMK_D, MCB.
  replace (Z.log2 65536) with 16 by reflexivity.
  lia.
Qed.

Lemma loop_cost_double : forall cap, 0 < cap -> loop_cost (2 * cap) = loop_cost cap + MEMK_D * (5 * cap + MCB).
Proof.
  intros cap H.
  assert (Hl : Z.log2 (2 * cap) = Z.log2 cap + 1).
  { first [ rewrite Z.log2_double by lia; reflexivity
          | rewrite Z.log2_double by lia
          | (rewrite Z.log2_double; [reflexivity | lia]) ]. }
  unfold loop_cost, MEMK_D, MCB.
  rewrite Hl. ring.
Qed.

Lemma mcost_double_le : forall cap, 65536 <= cap -> mcost (2 * cap) <= MEMK_D * (5 * cap + MCB).
Proof.
  intros cap H.
  rewrite mcost_hi by lia.
  unfold MEMK_D, MCB. lia.
Qed.

Lemma loop_cost_le_max : forall cap, cap <= 67108864 -> loop_cost cap <= LOOPMAX.
Proof.
  intros cap H.
  assert (L0 : Z.log2 cap <= Z.log2 67108864) by (apply Z.log2_le_mono; lia).
  replace (Z.log2 67108864) with 26 in L0 by reflexivity.
  unfold loop_cost, LOOPMAX, MEMK_D, MCB.
  lia.
Qed.

Lemma mcost_copy_le : forall n, n < 67108864 -> mcost n <= COPYMAX.
Proof.
  intros n H.
  destruct (Z.le_gt_cases n 64512) as [h|h].
  - rewrite mcost_lo by lia. unfold COPYMAX, MEMK_D, MCB. lia.
  - rewrite mcost_hi by lia. unfold COPYMAX, MEMK_D, MCB. lia.
Qed.

Lemma COPYMAX_nonneg : 0 <= COPYMAX.
Proof. unfold COPYMAX, MEMK_D, MCB. lia. Qed.

Lemma credit_drv_fits : LOOPMAX + COPYMAX + 4 * FUZZ_COST <= CREDIT_DRV.
Proof.
  rewrite CREDIT_DRV_val, FUZZ_COST_val.
  unfold LOOPMAX, COPYMAX, MEMK_D, MCB.
  lia.
Qed.

Lemma drv_credit_init : forall cr, CREDIT_DRV <= cr -> mcost 65536 <= cr /\ CREDIT_DRV - loop_cost 65536 <= cr - mcost 65536.
Proof.
  intros cr H.
  pose proof mcost_init_le as M1.
  assert (M2 : loop_cost 65536 <= LOOPMAX) by (apply loop_cost_le_max; lia).
  pose proof credit_drv_fits as F1.
  pose proof COPYMAX_nonneg as F2.
  pose proof FUZZ_COST_nonneg as F3.
  split; lia.
Qed.

Lemma drv_credit_grow : forall cap cr, 65536 <= cap -> 2 * cap <= 67108864 -> CREDIT_DRV - loop_cost cap <= cr ->
  mcost (2 * cap) <= cr /\ CREDIT_DRV - loop_cost (2 * cap) <= cr - mcost (2 * cap).
Proof.
  intros cap cr H1 H2 H3.
  assert (D : loop_cost (2 * cap) = loop_cost cap + MEMK_D * (5 * cap + MCB)) by (apply loop_cost_double; lia).
  assert (M : mcost (2 * cap) <= MEMK_D * (5 * cap + MCB)) by (apply mcost_double_le; lia).
  assert (L : loop_cost (2 * cap) <= LOOPMAX) by (apply loop_cost_le_max; lia).
  pose proof credit_drv_fits as F1.
  pose proof COPYMAX_nonneg as F2.
  pose proof FUZZ_COST_nonneg as F3.
  unfold LOOPMAX, COPYMAX, MEMK_D, MCB in *.
  split; lia.
Qed.

Lemma drv_credit_calls : forall cap cr plen k, cap <= 67108864 -> CREDIT_DRV - loop_cost cap <= cr -> plen < 67108864 -> 0 <= k <= 4 ->
  mcost plen <= cr /\ k * FUZZ_COST <= cr - mcost plen /\ k * FUZZ_COST <= cr.
Proof.
  intros cap cr plen k H1 H2 H3 H4.
  assert (L : loop_cost cap <= LOOPMAX) by (apply loop_cost_le_max; lia).
  assert (C : mcost plen <= COPYMAX) by (apply mcost_copy_le; lia).
  pose proof credit_drv_fits as F1.
  pose proof COPYMAX_nonneg as F2.
  pose proof FUZZ_COST_nonneg as F3.
  assert (K1 : k * FUZZ_COST <= 4 * FUZZ_COST) by nia.
  assert (K2 : 0 <= k * FUZZ_COST) by nia.
  unfold LOOPMAX, COPYMAX, MEMK_D, MCB in *.
  split; [|split]; lia.
Qed.
