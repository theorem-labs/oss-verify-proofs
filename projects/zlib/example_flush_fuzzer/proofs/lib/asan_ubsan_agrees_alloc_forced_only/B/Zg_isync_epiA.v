(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Checksum/Lib/TacDiet2.v, lines 7-9, 12-15, 99-532, 632-635, 657-661, 693-763, 885-912, 1050-1151, comments removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/ubsan_halts_any_exit/Lib/Tac.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Zg_adler32_loops.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_isync_defsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma isy_wX : forall (usp lo rc : Z) (j : list byte) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (x1 gp tp x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) F fc (m : mem),
  stk bsegs m lo (usp + -144) -> lo <= usp - 144 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> mem_inv bsegs m ->
  rw_cells bsegs m (usp + -144) (CB 40 j :: isy_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evt bsegs (fun ms =>
      ms = MS (mkR ra (wz usp) gp tp x5 x6 x7 s0 s1 (wz rc) (wz rc) x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (ret_pc ra) fc None m (seg_rom bsegs)
      /\ stk bsegs m lo usp)
    (MS (mkR x1 (wz (usp + -144)) gp tp x5 x6 x7 x8 x9 x10 (wz rc) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ISY_X) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros ST LO LOS SPH MI FR.
  unfold ISY_X, isy_saved in *.
  assert (EUB : bv_unsigned (wz (usp + -144)) = usp + -144) by (apply unsigned_lit; lia).
  (* mv a0,a1 ; the 13 restores ; add sp,sp,144 *)
  zstep. do 13 zstep. zstep.
  release_frame FR ST usp.
  (* ret *)
  zstep.
  try (replace (usp + -144 + 144) with usp by lia).
  apply evt_done. split; [first [reflexivity | zreg_eq]| exact ST].
Qed.
