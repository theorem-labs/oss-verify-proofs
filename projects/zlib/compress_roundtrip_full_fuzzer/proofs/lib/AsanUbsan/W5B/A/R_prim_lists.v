(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/R_prim_lists.v, from W5A md5                                  *)
(* w5a-carry (            ): A/R_prim_lists.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Walk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_popfree_T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_getfrom.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_return.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma carve_nth_new : forall ws total auser size (i j : nat),
  (j < i)%nat -> Z.of_nat i <= total -> total <= Z.of_nat (length ws) ->
  nth_error (carve ws total auser size i) (Z.to_nat (total - 1 - Z.of_nat j)) =
  Some (Z_to_bv 64 ((auser + Z.of_nat j * size) / 16)).
Proof.
  intros ws total auser size i. induction i as [|i IH]; intros j Hj Hi Hl; [lia|].
  cbn [carve]. destruct (Nat.eq_dec j i) as [->|Hne].
  - apply nth_error_upd_same. rewrite carve_length. lia.
  - rewrite nth_error_upd_other by lia. apply IH; lia.
Qed.

Lemma carve_nth_other : forall ws total auser size (i : nat) (k : nat),
  Z.of_nat i <= total -> (Z.of_nat k < total - Z.of_nat i \/ total <= Z.of_nat k) ->
  nth_error (carve ws total auser size i) k = nth_error ws k.
Proof.
  intros ws total auser size i. induction i as [|i IH]; intros k Hi Hk; [reflexivity|].
  cbn [carve]. rewrite nth_error_upd_other by lia. apply IH; lia.
Qed.

Lemma dest_nth_copied : forall ws chs base (i j : nat),
  (j < i)%nat -> (i <= length chs)%nat ->
  nth_error (dest ws chs base i) j = Some (sx32 (nth (Z.to_nat base + j) ws (Z_to_bv 64 0))).
Proof.
  intros ws chs base i. induction i as [|i IH]; intros j Hj Hi; [lia|].
  cbn [dest]. destruct (Nat.eq_dec j i) as [->|Hne].
  - apply nth_error_upd_same. rewrite dest_length. lia.
  - rewrite nth_error_upd_other by lia. apply IH; lia.
Qed.

Lemma dest2_nth_lo : forall ws chs nf cb (i k : nat), (k < Z.to_nat nf)%nat ->
  nth_error (dest2 ws chs nf cb i) k = nth_error ws k.
Proof.
  intros ws chs nf cb i. induction i as [|i IH]; intros k Hk; [reflexivity|].
  cbn [dest2]. rewrite nth_error_upd_other by lia. apply IH; lia.
Qed.

Lemma dest2_nth_mid : forall ws chs nf cb (i j : nat), (j < i)%nat -> (Z.to_nat nf + i <= length ws)%nat ->
  nth_error (dest2 ws chs nf cb i) (Z.to_nat nf + j) = Some (sx32 (nth (Z.to_nat cb + j) chs (Z_to_bv 64 0))).
Proof.
  intros ws chs nf cb i. induction i as [|i IH]; intros j Hj Hl; [lia|].
  cbn [dest2]. destruct (Nat.eq_dec j i) as [->|Hne].
  - apply nth_error_upd_same. rewrite dest2_length. lia.
  - rewrite nth_error_upd_other by lia. apply IH; lia.
Qed.

Lemma sx32_zw : forall z, 0 <= z < 2^31 -> sx32 (Z_to_bv 64 z) = Z_to_bv 64 z.
Proof.
  intros z Hz. unfold sx32. rewrite unsigned_lit by lia. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
  rewrite Z.mod_small by lia. lia.
Qed.

