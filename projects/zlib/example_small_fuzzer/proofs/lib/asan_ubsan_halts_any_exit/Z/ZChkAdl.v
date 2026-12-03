(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZChecksum.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ZChkArith.
Module ZChkArith := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ZChkArith.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ZChkArith.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ZSeqExecP.BvAux.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition b0 : byte := Z_to_bv 8 0.
Definition bZ (d : list byte) : list Z := map bv_unsigned d.
Definition bnth (d : list byte) (k : nat) : Z := bv_unsigned (nth k d b0).

Lemma bZ_length : forall d, length (bZ d) = length d.
Proof. intro d. apply length_map. Qed.

Lemma bZ_nth : forall d k, nth k (bZ d) 0 = bnth d k.
Proof.
  intros d k. unfold bZ, bnth.
  replace 0 with (bv_unsigned b0) by reflexivity.
  apply map_nth.
Qed.

(* [comment removed for export] *)
Lemma firstn_S_snoc : forall {A} (l : list A) (dflt : A) k, (k < length l)%nat ->
  firstn (S k) l = firstn k l ++ [nth k l dflt].
Proof.
  intros A l dflt k. revert l. induction k as [|k IH]; intros l Hk.
  - destruct l as [|x l]; cbn in Hk |- *; [lia | reflexivity].
  - destruct l as [|x l]; cbn [length] in Hk; [lia|].
    cbn [firstn nth app]. f_equal. apply IH. cbn [length] in Hk. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition A1 (d : list byte) (s1 s2 : Z) (k : nat) : Z :=
  fst (adl_raw (firstn k (bZ d)) s1 s2).
Definition A2 (d : list byte) (s1 s2 : Z) (k : nat) : Z :=
  snd (adl_raw (firstn k (bZ d)) s1 s2).

Lemma adl_raw_app : forall xs ys s1 s2,
  adl_raw (xs ++ ys) s1 s2
  = adl_raw ys (fst (adl_raw xs s1 s2)) (snd (adl_raw xs s1 s2)).
Proof.
  induction xs as [|x xs IH]; intros ys s1 s2; cbn [app adl_raw fst snd].
  - reflexivity.
  - apply IH.
Qed.

(* [comment removed for export] *)
Lemma adl_raw1_fst : forall b u v, fst (adl_raw [b] u v) = u + b.
Proof. reflexivity. Qed.
Lemma adl_raw1_snd : forall b u v, snd (adl_raw [b] u v) = v + (u + b).
Proof. reflexivity. Qed.

Lemma A1_0 : forall d s1 s2, A1 d s1 s2 0 = s1.
Proof. reflexivity. Qed.
Lemma A2_0 : forall d s1 s2, A2 d s1 s2 0 = s2.
Proof. reflexivity. Qed.

(* [comment removed for export] *)
Lemma A_step : forall d s1 s2 k, (k < length d)%nat ->
  A1 d s1 s2 (S k) = A1 d s1 s2 k + bnth d k
  /\ A2 d s1 s2 (S k) = A2 d s1 s2 k + A1 d s1 s2 (S k).
Proof.
  intros d s1 s2 k Hk.
  assert (Hf : firstn (S k) (bZ d) = firstn k (bZ d) ++ [bnth d k]).
  { rewrite <- bZ_nth.
    apply (firstn_S_snoc (bZ d) 0 k). rewrite bZ_length. exact Hk. }
  unfold A1, A2. rewrite Hf, adl_raw_app.
  split; [apply adl_raw1_fst|].
  rewrite adl_raw1_snd, adl_raw1_fst. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma A1_step : forall d s1 s2 k, (k < length d)%nat ->
  A1 d s1 s2 (S k) = A1 d s1 s2 k + bnth d k.
Proof. intros. apply A_step. assumption. Qed.

Lemma A2_step : forall d s1 s2 k, (k < length d)%nat ->
  A2 d s1 s2 (S k) = A2 d s1 s2 k + A1 d s1 s2 (S k).
Proof. intros. apply A_step. assumption. Qed.

(* [comment removed for export] *)
Lemma A_full : forall d s1 s2,
  A1 d s1 s2 (length d) = fst (adl_raw (bZ d) s1 s2)
  /\ A2 d s1 s2 (length d) = snd (adl_raw (bZ d) s1 s2).
Proof.
  intros d s1 s2. unfold A1, A2.
  rewrite firstn_all2 by (rewrite bZ_length; lia). split; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition IS1 (init : Z) : Z := Z.land init 65535.
Definition IS2 (init : Z) : Z := Z.land (Z.shiftr init 16) 65535.

Lemma IS1_range : forall init, 0 <= init -> 0 <= IS1 init < 65536.
Proof.
  intros init H. unfold IS1.
  replace 65535 with (Z.ones 16) by reflexivity.
  rewrite Z.land_ones by lia. change (2 ^ 16) with 65536.
  apply Z.mod_pos_bound. lia.
Qed.

Lemma IS2_range : forall init, 0 <= init -> 0 <= IS2 init < 65536.
Proof.
  intros init H. unfold IS2.
  replace 65535 with (Z.ones 16) by reflexivity.
  rewrite Z.land_ones by lia. change (2 ^ 16) with 65536.
  apply Z.mod_pos_bound. lia.
Qed.

(* [comment removed for export] *)
Lemma adler32_model_raw : forall init d, 0 <= init ->
  adler32_model init (bZ d)
  = Z.lxor (Z.shiftl (snd (adl_raw (bZ d) (IS1 init) (IS2 init)) mod ABASE) 16)
           (fst (adl_raw (bZ d) (IS1 init) (IS2 init)) mod ABASE).
Proof.
  intros init d Hi. unfold adler32_model, IS1, IS2.
  rewrite adl_raw_mod. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma lor_lxor_disj : forall a b, Z.land a b = 0 -> Z.lor a b = Z.lxor a b.
Proof.
  intros a b H. apply Z.bits_inj'. intros n Hn.
  assert (Hb : andb (Z.testbit a n) (Z.testbit b n) = false)
    by (rewrite <- Z.land_spec, H, Z.bits_0; reflexivity).
  rewrite Z.lor_spec, Z.lxor_spec.
  destruct (Z.testbit a n), (Z.testbit b n); cbn in Hb |- *; congruence.
Qed.

Lemma combine_lor : forall a s, 0 <= a < 65536 -> 0 <= s ->
  Z.lor (Z.shiftl s 16) a = Z.lxor (Z.shiftl s 16) a.
Proof.
  intros a s Ha Hs. apply lor_lxor_disj. rewrite Z.land_comm.
  apply (land_shiftl_disj a s 16); [change (2 ^ 16) with 65536; lia|lia|lia].
Qed.

(* [comment removed for export] *)
Lemma condsub : forall x, 0 <= x < 2 * ABASE ->
  (if Z.leb x 65520 then x else x - ABASE) = x mod ABASE.
Proof.
  intros x Hx. unfold ABASE in *.
  destruct (Z.leb_spec x 65520) as [H|H].
  - symmetry. apply Z.mod_small. lia.
  - rewrite <- (Z.mod_add x (-1) 65521) by lia.
    symmetry. apply Z.mod_small. lia.
Qed.

(* [comment removed for export] *)
Lemma condsub_small : forall x, 0 <= x <= 69360 -> 0 <= x < 2 * ABASE.
Proof. unfold ABASE. lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition RQ (x : Z) : Z := Z.shiftr (x * AMAGIC_IMAGE) 64.
Definition RD (x : Z) : Z := x - RQ x.
Definition RH (x : Z) : Z := Z.shiftr (RD x) 1.
Definition RT (x : Z) : Z := Z.shiftr (RQ x + RH x) 15.

(* [comment removed for export] *)
Definition RLIM : Z := 1099511627776.

Lemma RQ_mulhu : forall x, RQ x = mulhu x AMAGIC_IMAGE.
Proof.
  intro x. unfold RQ, mulhu. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma RQ_bound : forall x, 0 <= x < RLIM -> 0 <= RQ x <= x.
Proof.
  intros x Hx. unfold RLIM in Hx. rewrite RQ_mulhu, mulhu_eq by lia.
  split; [apply Z.div_pos; [lia | unfold ABASE; lia]|].
  apply Z.div_le_upper_bound; [unfold ABASE; lia | unfold ABASE; lia].
Qed.

Lemma RD_bound : forall x, 0 <= x < RLIM -> 0 <= RD x <= x.
Proof.
  intros x Hx. pose proof (RQ_bound x Hx). unfold RD. lia.
Qed.

Lemma RH_bound : forall x, 0 <= x < RLIM -> 0 <= RH x <= x.
Proof.
  intros x Hx. pose proof (RD_bound x Hx). unfold RH.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
  split; [apply Z.div_pos; lia|].
  apply Z.le_trans with (RD x); [apply Z.div_le_upper_bound; lia | lia].
Qed.

Lemma RT_div : forall x, 0 <= x < RLIM -> RT x = x / ABASE.
Proof.
  intros x Hx. unfold RT, RH, RD. rewrite !RQ_mulhu.
  apply mdiv_image_correct. exact Hx.
Qed.

Lemma RT_bound : forall x, 0 <= x < RLIM -> 0 <= RT x <= x.
Proof.
  intros x Hx. rewrite RT_div by exact Hx. unfold RLIM in Hx.
  split; [apply Z.div_pos; [lia | unfold ABASE; lia]|].
  apply Z.div_le_upper_bound; unfold ABASE; lia.
Qed.

(* [comment removed for export] *)
Lemma red_mulback : forall q, (q * 4096 - q) * 16 + q = ABASE * q.
Proof. intro q. unfold ABASE. ring. Qed.

Lemma red_final : forall x, 0 <= x < RLIM ->
  x - ((RT x * 4096 - RT x) * 16 + RT x) = x mod ABASE.
Proof.
  intros x Hx. rewrite red_mulback, RT_div by exact Hx.
  symmetry. apply Z.mod_eq. unfold ABASE. lia.
Qed.

Lemma IS1_eq : forall z, 0 <= z < 2 ^ 64 -> IS1 z = Z.land z 65535.
Proof. reflexivity. Qed.

Lemma IS2_eq : forall z, 0 <= z < 2 ^ 32 -> IS2 z = Z.shiftr z 16.
Proof.
  intros z Hz. unfold IS2.
  replace 65535 with (Z.ones 16) by reflexivity.
  rewrite Z.land_ones by lia. rewrite Z.shiftr_div_pow2 by lia.
  apply Z.mod_small. split; [apply Z.div_pos; lia|].
  change (2 ^ 16) with 65536. apply Z.div_lt_upper_bound; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

Lemma firstn_split : forall (A : Type) (k j : nat) (l : list A),
  firstn (k + j) l = firstn k l ++ firstn j (skipn k l).
Proof.
  intros A. induction k as [|k IH]; intros j l; cbn [firstn skipn Nat.add app].
  - reflexivity.
  - destruct l as [|x l]; cbn [firstn skipn app].
    + rewrite firstn_nil. reflexivity.
    + f_equal. apply IH.
Qed.

(* [comment removed for export] *)
Lemma A_split : forall d s1 s2 k j,
  (A1 d s1 s2 (k + j), A2 d s1 s2 (k + j))
  = adl_raw (firstn j (skipn k (bZ d))) (A1 d s1 s2 k) (A2 d s1 s2 k).
Proof.
  intros d s1 s2 k j. unfold A1, A2.
  rewrite firstn_split, adl_raw_app.
  destruct (adl_raw (firstn k (bZ d)) s1 s2) as [a b]. cbn [fst snd].
  destruct (adl_raw (firstn j (skipn k (bZ d))) a b). reflexivity.
Qed.

(* [comment removed for export] *)
Theorem A_rebase : forall d s1 s2 k j,
  adl (firstn j (skipn k (bZ d)))
      (A1 d s1 s2 k mod ABASE) (A2 d s1 s2 k mod ABASE)
  = (A1 d s1 s2 (k + j) mod ABASE, A2 d s1 s2 (k + j) mod ABASE).
Proof.
  intros d s1 s2 k j.
  rewrite (adl_raw_mod (firstn j (skipn k (bZ d))) (A1 d s1 s2 k) (A2 d s1 s2 k)).
  rewrite <- (A_split d s1 s2 k j). cbn [fst snd]. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma A_rebase_reduces : forall d s1 s2 k,
  fst (adl (firstn 0 (skipn k (bZ d)))
           (A1 d s1 s2 k mod ABASE) (A2 d s1 s2 k mod ABASE)) < ABASE.
Proof.
  intros d s1 s2 k. cbn [firstn adl fst].
  apply Z.mod_pos_bound. unfold ABASE. lia.
Qed.
