(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ASecSlog to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/ASecSlog.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require Import APrimFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_acache3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASecFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Section CANSEC1. Context {rc : runConstT}.
  Local Lemma forallb_range_app_true : forall f n1 n2 lo, forallb_range f lo n1 = true -> forallb_range f (lo + Z.of_nat n1) n2 = true -> forallb_range f lo (n1 + n2) = true. Proof. intros f n1. induction n1 as [|k IH]; intros n2 lo H1 H2. - cbn [Nat.add Z.of_nat] in *. rewrite Z.add_0_r in H2. exact H2. - cbn [Nat.add forallb_range] in *. destruct (f lo) eqn:E; cbv iota in H1 |- *; [| discriminate]. apply IH; [exact H1 |]. replace (lo + 1 + Z.of_nat k) with (lo + Z.of_nat (S k)) by lia. exact H2. Qed.
Definition slogT (j : Z) : bool := Z.eqb (cb_sm (4096 * j)) (smtbl (Z.log2 (4096 * j))).
Lemma slogT_all : forallb_range slogT 18 (Z.to_nat (131060 - 18 + 1)) = true.
Proof. match goal with |- forallb_range _ _ (Z.to_nat ?z) = true => replace z with (z / 2 + (z - z / 2)) by lia end. rewrite Z2Nat.inj_add by lia. apply forallb_range_app_true. - abstract (vm_cast_no_check (eq_refl true)). - abstract (vm_cast_no_check (eq_refl true)). Qed.
Definition slclzT (l : Z) : bool :=
  let y := smtbl l in let k := cb_clzF y in ((34 <=? k) && (k <=? 47) && (0 <=? y) && (y <? 18446744073709551616))%bool.
Lemma slclzT_all : forallb_range slclzT 16 (Z.to_nat (28 - 16 + 1)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma log2_slog : forall z, 18 <= z <= 131060 -> 16 <= Z.log2 (4096 * z) <= 28.
Proof.
  intros z R. split.
  - change 16 with (Z.log2 73728). apply Z.log2_le_mono. lia.
  - change 28 with (Z.log2 536821760). apply Z.log2_le_mono. lia.
Qed.

Local Opaque cb_sm cb_clz cb_clzF.
Lemma slog_range : forall z, 18 <= z <= 131060 ->
  0 <= cb_sm (4096 * z) < 2^64 /\ 34 <= cb_clz (cb_sm (4096 * z)) <= 47.
Proof.
  intros z R.
  pose proof (forallb_range_spec slogT _ 18 slogT_all z ltac:(lia)) as H1. unfold slogT in H1. apply Z.eqb_eq in H1.
  pose proof (log2_slog z R) as L.
  pose proof (forallb_range_spec slclzT _ 16 slclzT_all (Z.log2 (4096 * z)) ltac:(lia)) as H2. unfold slclzT in H2. cbv zeta in H2.
  rewrite !Bool.andb_true_iff in H2. destruct H2 as [[[A B] C] D].
  apply Z.leb_le in A. apply Z.leb_le in B. apply Z.leb_le in C. apply Z.ltb_lt in D.
  rewrite cb_clzF_eq in A, B. rewrite H1. change (2 ^ 64) with 18446744073709551616. repeat split; assumption.
Qed.
Local Transparent cb_sm cb_clz cb_clzF.

Lemma slog_facts : forall ms, 73728 <= ms <= 536821760 -> ms mod 4096 = 0 ->
  0 <= cb_sm ms < 2^64 /\ 34 <= cb_clz (cb_sm ms) <= 47.
Proof.
  intros ms R M.
  assert (E : ms = 4096 * (ms / 4096)) by (Z.div_mod_to_equations; lia). rewrite E.
  apply slog_range. Z.div_mod_to_equations; lia.
Qed.
End CANSEC1.
