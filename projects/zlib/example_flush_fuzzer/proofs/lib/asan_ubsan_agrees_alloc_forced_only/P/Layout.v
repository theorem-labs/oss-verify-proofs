(* reloc-r3 a5a6c0266a2ce3bace458ae787f7ca63 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Notation psegs := Image.psegs.

Notation RGP := 0x10800%Z (only parsing).
Notation RLIBC := 0x5a9e8%Z (only parsing).
Notation RTLL := 0x5a768%Z (only parsing).
Notation RTD := 0x3a698%Z (only parsing).
Notation RTP := 0x3a760%Z (only parsing).
Notation RSYSINFO := 0x5a9d0%Z (only parsing).
Notation RDEFSTACK := 0x2a5f8%Z (only parsing).
Notation RGOT_DYNAMIC := 0x29358%Z (only parsing).
Notation RGOT_SSP := 0x293d8%Z (only parsing).
Notation RGUARD := 0x5a9c8%Z (only parsing).
Notation RENVIRON := 0x3a690%Z (only parsing).
Notation RPROGNAME := 0x5a9d8%Z (only parsing).
Notation RHWCAP := 0x5aa50%Z (only parsing).
Notation RGOT3 := 0x293b0%Z (only parsing).

Definition file_cells (flags : word) (wend wpos wbase writefn buf bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) : list cell :=
  [C4 flags; C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0x22bdc);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 wbase); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 0x22d98); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 lbf); C4 (Z_to_bv 64 0);
   CB 80 tail].

Notation RSTDOUT := 0x2a508%Z (only parsing).
Notation RSTDOUT_BUF := 0x5ae30%Z (only parsing).
Notation RSTDERR := 0x2a418%Z (only parsing).
Notation F_STDOUT_WRITE := 0x22da0%Z (only parsing).
Notation F_STDIO_WRITE := 0x22c08%Z (only parsing).

Definition GLOBALS_TOP : Z := 0x5c000.
Definition STATIC_SPLIT : Z := 0x29000.

Definition got_ssp := 0x293d8%Z.
Definition ssp_guard := 0x5a9c8%Z.
Definition ssp_cells (m : word -> option byte) (canary : word) : Prop :=
  rw_cells psegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells psegs m ssp_guard [C8 canary].
