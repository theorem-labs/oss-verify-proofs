(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5AR.A.ZAr_daaKitG — small facts for the G4 move of W5A/GzDAA (       ,           ;           s1).
      At the fixed geometry these were literals (65534, 32767, ..); at every geometry they stay symbolic in the
      sizes.  [head_clearedG] is mmap-port's W5AR/A/Zr_dresetAR4.head_clearedA (CLEAR_HASH at hash size HS), copied
      so that the deflate() block_done arm does not load the deflateReset walk.  NEW. *)
(* A.ZG_dview is Imported after P.Z_dview (as in Zr_dresetAR4, where head_clearedA builds), so u8arr_app is the
   segment-generic one, not P.Z_dview's psegs one; P.Z_dinit_kit is Required only, for av16_zero by its full name *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dinit_kit.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).

(** [head[hash_size - 1]]'s byte offset: lw hash_size; addiw -1; slli 32; srli 31 *)
Lemma idx2_norm : forall h, 1 <= h <= 2 ^ 31 ->
  Z.shiftr (Z.land (Z.shiftl (Z.land (h + -1) 18446744073709551615) 32) 18446744073709551615) 31 = 2 * (h - 1).
Proof.
  intros h Hh.
  change 18446744073709551615 with (Z.ones 64).
  rewrite !Z.land_ones by lia.
  rewrite (Z.mod_small (h + -1)) by (change (2 ^ 64) with 18446744073709551616; change (2 ^ 31) with 2147483648 in Hh; lia).
  rewrite Z.shiftl_mul_pow2 by lia.
  change (2 ^ 32) with 4294967296. change (2 ^ 31) with 2147483648 in Hh.
  rewrite Z.mod_small by (change (2 ^ 64) with 18446744073709551616; nia).
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 31) with 2147483648.
  replace ((h + -1) * 4294967296) with ((2 * (h - 1)) * 2147483648) by lia.
  rewrite Z.div_mul by lia. reflexivity.
Qed.

(** memset(head, 0, (hash_size - 1) * sizeof(Pos))'s length: slli 1 of the 32-bit (hash_size - 1) *)
Lemma idx2_shl : forall h, 1 <= h <= 2 ^ 31 ->
  Z.shiftl (Z.land (Z.land (h + -1) 18446744073709551615) 4294967295) 1 = 2 * h - 2.
Proof.
  intros h Hh.
  change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32).
  rewrite !Z.land_ones by lia.
  change (2 ^ 31) with 2147483648 in Hh.
  rewrite (Z.mod_small (h + -1)) by (change (2 ^ 64) with 18446744073709551616; lia).
  rewrite (Z.mod_small (h + -1)) by (change (2 ^ 32) with 4294967296; lia).
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. lia.
Qed.

Section Heads.
Variable segs : list Segment.
(** CLEAR_HASH at hash size [HS]: [2 * HS - 2] zero bytes, then the last entry NIL (Zr_dresetAR4.head_clearedA) *)
Lemma head_clearedG : forall (m : mem) A (a : arr) HS, 1 <= HS ->
  u8arr segs m A (repeat (Z_to_bv 8 0) (Z.to_nat (2 * HS - 2))) ->
  rw_cells segs m (A + (2 * HS - 2)) [C2 (wz 0)] -> arr_len a = HS ->
  u16arr segs m A (av16 (arr_fill (arr_set a (HS - 1) DeflateState.NIL) 0 (HS - 1) 0) HS).
Proof.
  intros m A a HS HHS H1 H2 LEN. apply c2_u8arr in H2.
  unfold u16arr. rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.P.Z_dinit_kit.av16_zero _ HS) by
    (first [lia | intros i Hi; apply RefDeflSafeI5b.cleared_get; [exact LEN| exact Hi]]).
  replace (repeat b0 (Z.to_nat (2 * HS))) with (repeat (Z_to_bv 8 0) (Z.to_nat (2 * HS - 2)) ++ le2 (wz 0)).
  - apply u8arr_app. split; [exact H1|]. rewrite repeat_length.
    replace (A + Z.of_nat (Z.to_nat (2 * HS - 2))) with (A + (2 * HS - 2)) by lia. exact H2.
  - change (le2 (wz 0)) with (repeat b0 2). rewrite <- repeat_app.
    replace (Z.to_nat (2 * HS)) with (Z.to_nat (2 * HS - 2) + 2)%nat by lia. reflexivity.
Qed.
End Heads.
