(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , N6: gzip and auto-detect). NEW. A small machine kit for inflate's gzip header on rt292:
   CRC2 / CRC4 (inflate.c) store the hold's bytes at inflate's sp + 116.. (the frame's 8-byte junk cell at +112) and
   pass them to crc32. bytes_at_rd2 / bytes_at_rd4 turn zs's byte reads of that cell into crc32_callK's bytes_at;
   frame_merge4 / frame_merge5 put the cell back together after zs split it for the byte stores. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** zs stores a register's low byte as le1 of the word, which its cell update (Step.cell_of_bytes) does not read; this
    rewrites it to the one-byte list it reads *)
Lemma le1_byte : forall v : word, le1 v = [Z_to_bv 8 (bv_unsigned v)].
Proof. intros v. unfold le1. cbn [Z_to_le_bytes]. reflexivity. Qed.

(** zs's byte / half-word loads of a cell give zx8 / zx16 of the cell's word *)
Lemma zx8_lit : forall z, 0 <= z < 2^64 -> bv_unsigned (zx8 (Z_to_bv 64 z)) = z mod 2^8.
Proof.
  intros z Hz. unfold zx8. rewrite (unsigned_lit z) by lia.
  pose proof (Z.mod_pos_bound z (2^8) ltac:(lia)). apply unsigned_lit. lia.
Qed.

Lemma zx16_lit : forall z, 0 <= z < 2^64 -> bv_unsigned (zx16 (Z_to_bv 64 z)) = z mod 2^16.
Proof.
  intros z Hz. unfold zx16. rewrite (unsigned_lit z) by lia.
  pose proof (Z.mod_pos_bound z (2^16) ltac:(lia)). apply unsigned_lit. lia.
Qed.

Lemma zx32_lit : forall z, 0 <= z < 2^64 -> bv_unsigned (zx32 (Z_to_bv 64 z)) = z mod 2^32.
Proof.
  intros z Hz. unfold zx32. rewrite (unsigned_lit z) by lia.
  pose proof (Z.mod_pos_bound z (2^32) ltac:(lia)). apply unsigned_lit. lia.
Qed.

Lemma rd1_mrd : forall m a b, ov_read_bytes psegs m a 1 = Some [b] -> mrd psegs m a = Some b.
Proof.
  intros m a b R. rewrite ov_rdn, rdn_unfold in R.
  destruct (mrd psegs m a) as [x|]; cbv iota beta in R; [|discriminate R].
  rewrite rdn_unfold in R. cbv iota beta in R. injection R as ->. reflexivity.
Qed.

Lemma bytes_at_rd2 : forall m A k b0 b1, 0 <= A + k -> A + k + 2 <= 2^64 ->
  ov_read_bytes psegs m (wa (A + k)) 1 = Some [b0] -> ov_read_bytes psegs m (wa (A + (k + 1))) 1 = Some [b1] ->
  bytes_at psegs m (A + k) [b0; b1].
Proof.
  intros m A k b0 b1 H0 H1 R0 R1. split; [exact H0|]. split; [cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
  intros i Hi. cbn [length] in Hi.
  destruct i as [|[|i]]; [| | lia]; cbn [nth_error].
  - replace (A + k + Z.of_nat 0) with (A + k) by lia. exact (rd1_mrd _ _ _ R0).
  - replace (A + k + Z.of_nat 1) with (A + (k + 1)) by lia. exact (rd1_mrd _ _ _ R1).
Qed.

Lemma bytes_at_rd4 : forall m A k b0 b1 b2 b3, 0 <= A + k -> A + k + 4 <= 2^64 ->
  ov_read_bytes psegs m (wa (A + k)) 1 = Some [b0] -> ov_read_bytes psegs m (wa (A + (k + 1))) 1 = Some [b1] ->
  ov_read_bytes psegs m (wa (A + (k + 2))) 1 = Some [b2] -> ov_read_bytes psegs m (wa (A + (k + 3))) 1 = Some [b3] ->
  bytes_at psegs m (A + k) [b0; b1; b2; b3].
Proof.
  intros m A k b0 b1 b2 b3 H0 H1 R0 R1 R2 R3. split; [exact H0|]. split; [cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
  intros i Hi. cbn [length] in Hi.
  destruct i as [|[|[|[|i]]]]; [| | | | lia]; cbn [nth_error].
  - replace (A + k + Z.of_nat 0) with (A + k) by lia. exact (rd1_mrd _ _ _ R0).
  - replace (A + k + Z.of_nat 1) with (A + (k + 1)) by lia. exact (rd1_mrd _ _ _ R1).
  - replace (A + k + Z.of_nat 2) with (A + (k + 2)) by lia. exact (rd1_mrd _ _ _ R2).
  - replace (A + k + Z.of_nat 3) with (A + (k + 3)) by lia. exact (rd1_mrd _ _ _ R3).
Qed.

(** inflate's frame (Z_infl_defs.iframe_cells): 14 words, then the 8-byte junk cell at +112. zs splits it for CRC2's
    two byte stores at +116 / +117 into CB 4; C1; C1; CB 2 (frame_merge4), for CRC4's four into CB 4; C1 x4
    (frame_merge5); the merge puts back one CB 8 *)
Ltac frame_merge4 FRM :=
  lazymatch type of FRM with
  | rw_cells ?sg ?mm ?AA (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?c10 :: ?c11 :: ?c12 :: ?c13
                           :: ?d0 :: ?d1 :: ?d2 :: ?d3 :: ?rest) =>
      apply (rw_cells_merge sg mm AA [c0; c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13] [d0; d1; d2; d3] rest) in FRM;
      cbn [cells_size csize cells_bytes cbytes app Nat.add] in FRM
  end.

Ltac frame_merge5 FRM :=
  lazymatch type of FRM with
  | rw_cells ?sg ?mm ?AA (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?c10 :: ?c11 :: ?c12 :: ?c13
                           :: ?d0 :: ?d1 :: ?d2 :: ?d3 :: ?d4 :: ?rest) =>
      apply (rw_cells_merge sg mm AA [c0; c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13] [d0; d1; d2; d3; d4] rest) in FRM;
      cbn [cells_size csize cells_bytes cbytes app Nat.add] in FRM
  end.
