(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface D_defs D_libiface.
Open Scope Z_scope.

Definition MCB : Z := 1196032.

Definition MEMK_D : Z := 64.

Definition loop_cost (cap : Z) : Z := MEMK_D * (5 * cap + MCB * (Z.log2 cap - 15)).

Definition LOOPMAX : Z := MEMK_D * (5 * 67108864 + MCB * 11).
Definition COPYMAX : Z := MEMK_D * (2 * 67108864 + MCB).

Lemma mcost_nonneg_d : forall n, 0 <= mcost n.
Proof.
  intros n. unfold mcost. destruct (Z.leb_spec n 64512); lia.
Qed.

Lemma FUZZ_COST_nonneg : 0 <= FUZZ_COST.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Lemma mcost_init_le : mcost 65536 <= loop_cost 65536.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Lemma loop_cost_double : forall cap, 0 < cap -> loop_cost (2 * cap) = loop_cost cap + MEMK_D * (5 * cap + MCB).
Proof.
  intros cap H. unfold loop_cost. rewrite (Z.log2_double cap H). unfold Z.succ. ring.
Qed.

Lemma mcost_double_le : forall cap, 65536 <= cap -> mcost (2 * cap) <= MEMK_D * (5 * cap + MCB).
Proof.
  intros cap H. unfold mcost, MEMK_D, MCB.
  destruct (Z.leb_spec (2 * cap) 64512); lia.
Qed.

Lemma loop_cost_le_max : forall cap, cap <= 67108864 -> loop_cost cap <= LOOPMAX.
Proof.
  intros cap H.
  assert (L : Z.log2 cap <= Z.log2 67108864) by (apply Z.log2_le_mono; exact H).
  change (Z.log2 67108864) with 26 in L.
  unfold loop_cost, LOOPMAX, MEMK_D, MCB. lia.
Qed.

Lemma mcost_copy_le : forall n, n < 67108864 -> mcost n <= COPYMAX.
Proof.
  intros n H. unfold mcost, COPYMAX, MEMK_D, MCB.
  destruct (Z.leb_spec n 64512); lia.
Qed.

Lemma COPYMAX_nonneg : 0 <= COPYMAX.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Lemma credit_drv_fits : LOOPMAX + COPYMAX + 4 * FUZZ_COST <= CREDIT_DRV.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Lemma drv_credit_init : forall cr, CREDIT_DRV <= cr -> mcost 65536 <= cr /\ CREDIT_DRV - loop_cost 65536 <= cr - mcost 65536.
Proof.
  intros cr H.
  pose proof mcost_init_le as L1.
  assert (L2 : loop_cost 65536 <= CREDIT_DRV) by (apply Z.leb_le; vm_compute; reflexivity).
  split; lia.
Qed.

Lemma drv_credit_grow : forall cap cr, 65536 <= cap -> 2 * cap <= 67108864 -> CREDIT_DRV - loop_cost cap <= cr ->
  mcost (2 * cap) <= cr /\ CREDIT_DRV - loop_cost (2 * cap) <= cr - mcost (2 * cap).
Proof.
  intros cap cr H1 H2 H3.
  pose proof (mcost_double_le cap H1) as M1.
  pose proof (loop_cost_double cap ltac:(lia)) as M2.
  pose proof (loop_cost_le_max (2 * cap) H2) as M3.
  pose proof credit_drv_fits as M4. pose proof COPYMAX_nonneg as M5. pose proof FUZZ_COST_nonneg as M6.
  set (D := MEMK_D * (5 * cap + MCB)) in *.
  split; lia.
Qed.

Lemma drv_credit_calls : forall cap cr plen k, cap <= 67108864 -> CREDIT_DRV - loop_cost cap <= cr -> plen < 67108864 -> 0 <= k <= 4 ->
  mcost plen <= cr /\ k * FUZZ_COST <= cr - mcost plen /\ k * FUZZ_COST <= cr.
Proof.
  intros cap cr plen k H1 H2 H3 H4.
  pose proof (loop_cost_le_max cap H1) as M1.
  pose proof (mcost_copy_le plen H3) as M2.
  pose proof (mcost_nonneg_d plen) as M3.
  pose proof credit_drv_fits as M4. pose proof FUZZ_COST_nonneg as M5.
  assert (M6 : k * FUZZ_COST <= 4 * FUZZ_COST) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (M7 : 0 <= k * FUZZ_COST) by (apply Z.mul_nonneg_nonneg; lia).
  split; [lia|]. split; lia.
Qed.
