(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma mulhu_div18 : forall D K x, 0 < D <= 1024 -> 0 <= x < 65536 -> 2^64 <= D * K < 2^64 + 2^32 ->
  (x * K) / 2^64 = x / D.
Proof.
  intros D K x HD Hx HK.
  assert (KP : 0 < K) by nia.
  assert (K54 : 2^64 <= 1024 * K) by nia.
  pose proof (Z.div_mod x D ltac:(lia)) as E. pose proof (Z.mod_pos_bound x D ltac:(lia)) as R.
  assert (Q0 : 0 <= x / D) by (apply Z.div_pos; lia).
  assert (Q1 : x / D <= 65535) by (apply Z.div_le_upper_bound; [lia| nia]).
  remember (x / D) as q eqn:Eq. remember (x mod D) as r eqn:Er.
  assert (E1 : 0 <= q * (D * K - 2^64)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (E2 : q * (D * K - 2^64) <= 65535 * (D * K - 2^64)) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (E3 : 0 <= r * K) by (apply Z.mul_nonneg_nonneg; lia).
  assert (E4 : r * K <= (D - 1) * K) by (apply Z.mul_le_mono_nonneg_r; lia).
  symmetry. apply (Z.div_unique (x * K) (2^64) q (q * (D * K - 2^64) + r * K)).
  - left. split; [lia|]. lia.
  - rewrite E. ring.
Qed.
Lemma mulhu_shr18 : forall D K x, 0 < D <= 1024 -> 0 <= x < 65536 -> 2^64 <= D * K < 2^64 + 2^32 ->
  Z.shiftr (x * K) 64 = x / D.
Proof.
  intros D K x HD Hx HK. rewrite Z.shiftr_div_pow2 by lia. apply (mulhu_div18 D K x HD Hx HK).
Qed.
Lemma recip_range18 : forall D K, 1 < D <= 1024 -> 2^64 <= D * K < 2^64 + 2^32 -> 0 <= K < 2^64.
Proof.
  intros D K HD HK. assert (KP : 0 < K) by nia. assert (K2 : 2 * K <= D * K) by nia. lia.
Qed.
Lemma shr3_off18 : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.
Ltac vsh18 x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_off18 x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).
