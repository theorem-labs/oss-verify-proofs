(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/A/D_cost.v from W5D/A/D_cost.v, stage md5                                  *)
(*        cap29 (          ,           s2): the round trip's input cap 2^29 (srl 0x1d at        ) in place of gzio-asan's 2^26 *)
(* w5a-carry (            ): A/D_cost.v, source md5                                 , kr md5                                  *)
(*        cap29 r2: the replayed lia certificates (KReplay, over gzio's constants) are replaced by tactic proofs;
   LOOPMAX's doubling count is 14 at 2^29 (log2 2^29 - 15; gzio's 2^26 gave 11).  credit_drv_fits needs
   CREDIT_DRV >= 310385836032, which today's W5A CREDIT_DRV (111669149696) is not: pending the   's       
   (note                  ). *)

From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition MCB : Z := 1198784.

Definition MEMK_D : Z := 64.

Definition loop_cost (cap : Z) : Z := MEMK_D * (5 * cap + MCB * (Z.log2 cap - 15)).

Definition LOOPMAX : Z := MEMK_D * (5 * 536870912 + MCB * 14).
Definition COPYMAX : Z := MEMK_D * (2 * 536870912 + MCB).

Lemma mcost_nonneg_d : forall n, 0 <= mcost n.
Proof. intros n. unfold mcost. destruct (Z.leb_spec n 64512); lia. Qed.

Lemma FUZZ_COST_nonneg : 0 <= FUZZ_COST.
Proof. unfold FUZZ_COST. apply Z.pow_nonneg. lia. Qed.

Lemma mcost_init_le : mcost 65536 <= loop_cost 65536.
Proof. unfold mcost, loop_cost, MEMK_D, MCB. vm_compute. congruence. Qed.

Lemma loop_cost_double : forall cap, 0 < cap -> loop_cost (2 * cap) = loop_cost cap + MEMK_D * (5 * cap + MCB).
Proof. intros cap H. unfold loop_cost. rewrite Z.log2_double by lia. unfold MEMK_D, MCB. ring. Qed.

Lemma mcost_double_le : forall cap, 65536 <= cap -> mcost (2 * cap) <= MEMK_D * (5 * cap + MCB).
Proof. intros cap H. unfold mcost, MEMK_D, MCB. destruct (Z.leb_spec (2 * cap) 64512); lia. Qed.

Lemma loop_cost_le_max : forall cap, cap <= 536870912 -> loop_cost cap <= LOOPMAX.
Proof.
  intros cap H. unfold loop_cost, LOOPMAX, MEMK_D, MCB.
  assert (L : Z.log2 cap <= 29).
  { destruct (Z.le_gt_cases cap 0) as [N|P].
    - rewrite Z.log2_nonpos by exact N. lia.
    - rewrite <- (Z.log2_pow2 29) by lia. apply Z.log2_le_mono. change (2 ^ 29) with 536870912. exact H. }
  lia.
Qed.

Lemma mcost_copy_le : forall n, n < 536870912 -> mcost n <= COPYMAX.
Proof. intros n H. unfold mcost, COPYMAX, MEMK_D, MCB. destruct (Z.leb_spec n 64512); lia. Qed.

Lemma COPYMAX_nonneg : 0 <= COPYMAX.
Proof. unfold COPYMAX, MEMK_D, MCB. lia. Qed.

(*        cap29 r3 (                 ): credit_drv_fits is FALSE at 2^29 with today's CREDIT_DRV (           the
   credit model is fixed by road (c),           ,           /       ).  Until then it is a NAMED PREMISE (          /
               's advice), the Section hypothesis below, so the lemmas that read it take it as their first argument;
   the vm_compute proof goes back when CREDIT_DRV / FUZZ_COST are restated. *)
Section CreditDrv.
Hypothesis credit_drv_fits : LOOPMAX + COPYMAX + 4 * FUZZ_COST <= CREDIT_DRV.

Lemma drv_credit_init : forall cr, CREDIT_DRV <= cr -> mcost 65536 <= cr /\ CREDIT_DRV - loop_cost 65536 <= cr - mcost 65536.
Proof using credit_drv_fits.
  intros cr H. pose proof credit_drv_fits as CF. pose proof mcost_init_le as MI.
  pose proof FUZZ_COST_nonneg as FN. pose proof COPYMAX_nonneg as CN.
  assert (LM : loop_cost 65536 <= LOOPMAX) by (apply loop_cost_le_max; lia).
  pose proof (mcost_nonneg_d 65536) as M0. lia.
Qed.

Lemma drv_credit_grow : forall cap cr, 65536 <= cap -> 2 * cap <= 536870912 -> CREDIT_DRV - loop_cost cap <= cr ->
  mcost (2 * cap) <= cr /\ CREDIT_DRV - loop_cost (2 * cap) <= cr - mcost (2 * cap).
Proof using credit_drv_fits.
  intros cap cr H1 H2 H3. pose proof credit_drv_fits as CF. pose proof FUZZ_COST_nonneg as FN.
  pose proof COPYMAX_nonneg as CN.
  rewrite (loop_cost_double cap) by lia. pose proof (mcost_double_le cap H1) as MD.
  assert (LM : loop_cost (2 * cap) <= LOOPMAX) by (apply loop_cost_le_max; lia).
  rewrite (loop_cost_double cap) in LM by lia. unfold MEMK_D, MCB in *. lia.
Qed.

Lemma drv_credit_calls : forall cap cr plen k, cap <= 536870912 -> CREDIT_DRV - loop_cost cap <= cr -> plen < 536870912 -> 0 <= k <= 4 ->
  mcost plen <= cr /\ k * FUZZ_COST <= cr - mcost plen /\ k * FUZZ_COST <= cr.
Proof using credit_drv_fits.
  intros cap cr plen k H1 H2 H3 H4. pose proof credit_drv_fits as CF. pose proof FUZZ_COST_nonneg as FN.
  pose proof (loop_cost_le_max cap H1) as LM. pose proof (mcost_copy_le plen H3) as MC.
  pose proof (mcost_nonneg_d plen) as M0.
  assert (K : k * FUZZ_COST <= 4 * FUZZ_COST) by nia. lia.
Qed.
End CreditDrv.

(*        credit chain (                 ,           s4 /        s3): road (c) put CREDIT0 = 2^39 + 2^38 in c13
   (RT_state), W5A's D_defs now reads CREDIT_DRV = 2^39 + 2^38 - 2^34 and D_libiface FUZZ_COST = 2^37 (the harness
   run share, about 7.06e10,                      ).  The premise above is then a THEOREM: 241666359296 +
   4 * 2^37 = 791422173184 <= 807453851648.  The Section keeps its hypothesis so no caller changes; a top passes
   [credit_drv_fits_ok] for it. *)
Lemma credit_drv_fits_ok : LOOPMAX + COPYMAX + 4 * FUZZ_COST <= CREDIT_DRV.
Proof. unfold LOOPMAX, COPYMAX, MEMK_D, MCB, FUZZ_COST, CREDIT_DRV. lia. Qed.
