(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; a comment that says nothing about the proof is taken out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Notation usegs := Image.usegs.

Notation RGP := 0x10800%Z (only parsing).
Notation RLIBC := 0x5de38%Z (only parsing).
Notation RTLL := 0x5dbb8%Z (only parsing).
Notation RTD := 0x3dae8%Z (only parsing).
Notation RTP := 0x3dbb0%Z (only parsing).
Notation RSYSINFO := 0x5de20%Z (only parsing).
Notation RDEFSTACK := 0x2da38%Z (only parsing).
Notation RGOT_DYNAMIC := 0x2c798%Z (only parsing).
Notation RGOT_SSP := 0x2c818%Z (only parsing).
Notation RGUARD := 0x5de18%Z (only parsing).
Notation RENVIRON := 0x3dae0%Z (only parsing).
Notation RPROGNAME := 0x5de28%Z (only parsing).
Notation RHWCAP := 0x5dea0%Z (only parsing).
Notation RGOT3 := 0x2c7f0%Z (only parsing).

Definition file_cells (flags : word) (wend wpos wbase writefn buf bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) : list cell :=
  [C4 flags; C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0x25fec);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 wbase); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 0x261a8); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 lbf); C4 (Z_to_bv 64 0);
   CB 80 tail].

Notation RSTDOUT := 0x2d948%Z (only parsing).
Notation RSTDOUT_BUF := 0x5e280%Z (only parsing).
Notation RSTDERR := 0x2d858%Z (only parsing).
Notation F_STDOUT_WRITE := 0x261b0%Z (only parsing).
Notation F_STDIO_WRITE := 0x26018%Z (only parsing).

Definition GLOBALS_TOP : Z := 0x5f000.
Definition STATIC_SPLIT : Z := 0x2c000.

Definition got_ssp := 0x2c818%Z.
Definition ssp_guard := 0x5de18%Z.
Definition ssp_cells (m : word -> option byte) (canary : word) : Prop :=
  rw_cells usegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells usegs m ssp_guard [C8 canary].
