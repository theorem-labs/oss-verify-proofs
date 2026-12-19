(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: relate the two Adler-32 models, including seeds outside the reduced range. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.cks Require Import CkTables CkModel CkMathCrc CkMathAdler.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require ZChecksum ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Adler Require Import Spec.
Import ListNotations.
Local Open Scope Z_scope.

(* The first complete block reduces both halves even if the initial
   seed is not canonical. No input bound is needed for this identity. *)
Lemma complete_blocks n a b xs :
  adler_blocks (S n) (a,b) xs =
  adler_sums (a mod BASE,b mod BASE) (firstn (S n * Z.to_nat NMAX) xs).
Proof.
  rewrite adler_blocks_S_front. cbv zeta.
  rewrite adler_blocks_sums by apply mod_BASE_range.
  rewrite <- adler_fold_sums, <- adler_sums_app.
  f_equal. change (S n * Z.to_nat NMAX)%nat with (Z.to_nat NMAX + n * Z.to_nat NMAX)%nat.
  rewrite <- firstn_add_skipn. reflexivity.
Qed.

Definition pack (ab : Z * Z) := adler_comb (fst ab) (snd ab).
Definition combine (ab : Z * Z) :=
  pack (fst ab mod BASE, snd ab mod BASE).

Lemma block_digest n a b xs : xs <> [] ->
  (let s := adler_blocks n (a,b) xs in
   let rest := skipn (n * Z.to_nat NMAX) xs in
   match rest with
   | [] => adler_comb (fst s) (snd s)
   | _ => combine (adler_fold s rest)
   end) = combine (adler_fold (a,b) xs).
Proof.
  intro Nonempty. cbv zeta. destruct n as [|n].
  - destruct xs; [contradiction|reflexivity].
  - rewrite complete_blocks.
    set (k := (S n * Z.to_nat NMAX)%nat).
    unfold combine. rewrite <- (adler_fold_sums xs a b).
    destruct (skipn k xs) as [|x r] eqn:E.
    + assert (All : firstn k xs = xs).
      { rewrite <- (firstn_skipn k xs) at 2. now rewrite E, app_nil_r. }
      now rewrite All.
    + rewrite <- E.
      pose proof (adler_sums_range (firstn k xs) (a mod BASE) (b mod BASE)
        (mod_BASE_range a) (mod_BASE_range b)) as Bounds.
      remember (adler_sums _ (firstn k xs)) as st. destruct st as [u v].
      cbn [fst snd] in Bounds. destruct Bounds as [U V].
      rewrite <- (adler_fold_sums_small _ _ _ U V).
      rewrite Heqst, <- adler_sums_app, firstn_skipn. reflexivity.
Qed.

Lemma multiple_bytes a xs : bytes xs -> Zlen xs <> 1 ->
  adler32_z_model a xs = combine (adler_fold (lo16 a,hi16 a) xs).
Proof.
  intros B Length. unfold adler32_z_model. rewrite (proj2 (Z.eqb_neq _ _) Length).
  pose proof (lo16_range a) as Low.
  destruct (Z.ltb_spec (Zlen xs) 16) as [Small|Large].
  - pose proof (adler_fold_fst_bound xs _ (hi16 a) (proj1 Low) B).
    unfold combine. rewrite csub_mod by (unfold BASE in *; lia). reflexivity.
  - set (n := Zlen xs / NMAX).
    assert (N : 0 <= n) by (unfold n; apply Z.div_pos; unfold NMAX; lia).
    replace (Z.to_nat (NMAX * n)) with (Z.to_nat n * Z.to_nat NMAX)%nat by (unfold NMAX; lia).
    apply block_digest. intro E. subst xs. unfold Zlen in Large. cbn in Large. lia.
Qed.

Lemma as_bytes d : bytes (ZChkAdl.bZ d).
Proof.
  unfold ZChkAdl.bZ, bytes. apply Forall_forall. intros z H.
  apply in_map_iff in H as (w & <- & _). exact (bv_unsigned_in_range 8 w).
Qed.

Lemma as_fold d a b : ZChecksum.adl_raw d a b = adler_fold (a,b) d.
Proof. revert a b. induction d; intros; [reflexivity|apply IHd]. Qed.

Lemma same_sub x : AdlerModel.csub x = csub x.
Proof.
  unfold AdlerModel.csub, csub, BASE.
  destruct (Z.ltb_spec 65520 x), (Z.leb_spec 65521 x); trivial; lia.
Qed.

Lemma packed u v : Z.lor (v * 2^16) u = adler_comb u v.
Proof. unfold adler_comb. rewrite Z.shiftl_mul_pow2 by lia. apply Z.lor_comm. Qed.

Theorem checksum_value a p d : 0 <= a -> 0 < p ->
  AdlerModel.adler32_z_spec a p d = checksum (Build_input a p (ZChkAdl.bZ d)).
Proof.
  intros A P. unfold checksum. cbn [seed contents].
  unfold AdlerModel.adler32_z_spec, AdlerModel.lo16, AdlerModel.hi16.
  rewrite AdlerModel.mod32_div16 by assumption.
  change (2 ^ 16) with 65536.
  rewrite <- lo16_mod, <- hi16_div_mod.
  assert (Len : Zlen (ZChkAdl.bZ d) = Z.of_nat (length d)).
  { unfold Zlen, ZChkAdl.bZ. now rewrite length_map. }
  destruct (Z.eqb_spec (Z.of_nat (length d)) 1) as [One|Many].
  - unfold adler32_z_model. rewrite Len, One, Z.eqb_refl.
    destruct d as [|c rest]; [discriminate|].
    change (ZChkAdl.bnth (c :: rest) 0) with (bv_unsigned c).
    cbn [ZChkAdl.bZ map hd]. rewrite !same_sub.
    rewrite (Z.add_comm (csub _) (hi16 a)). apply packed.
  - rewrite multiple_bytes by (try apply as_bytes; lia).
    rewrite (proj2 (Z.eqb_neq p 0) ltac:(lia)), as_fold.
    unfold combine. destruct (adler_fold _ _). apply packed.
Qed.
