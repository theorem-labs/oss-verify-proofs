(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Notation psegs := Image.psegs.

Notation RGP := 0x10800%Z (only parsing).
Notation RLIBC := 0x5adc8%Z (only parsing).
Notation RTLL := 0x5ab48%Z (only parsing).
Notation RTD := 0x3aa78%Z (only parsing).
Notation RTP := 0x3ab40%Z (only parsing).
Notation RSYSINFO := 0x5adb0%Z (only parsing).
Notation RDEFSTACK := 0x2a9c8%Z (only parsing).
Notation RGOT_DYNAMIC := 0x29728%Z (only parsing).
Notation RGOT_SSP := 0x297a8%Z (only parsing).
Notation RGUARD := 0x5ada8%Z (only parsing).
Notation RENVIRON := 0x3aa70%Z (only parsing).
Notation RPROGNAME := 0x5adb8%Z (only parsing).
Notation RHWCAP := 0x5ae30%Z (only parsing).
Notation RGOT3 := 0x29780%Z (only parsing).

Definition file_cells (flags : word) (wend wpos wbase writefn buf bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) : list cell :=
  [C4 flags; C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0x22f7c);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 wbase); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 0x23138); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 lbf); C4 (Z_to_bv 64 0);
   CB 80 tail].

Notation RSTDOUT := 0x2a8d8%Z (only parsing).
Notation RSTDOUT_BUF := 0x5b210%Z (only parsing).
Notation RSTDERR := 0x2a7e8%Z (only parsing).
Notation F_STDOUT_WRITE := 0x23140%Z (only parsing).
Notation F_STDIO_WRITE := 0x22fa8%Z (only parsing).

Definition GLOBALS_TOP : Z := 0x5c000.
Definition STATIC_SPLIT : Z := 0x29000.

Definition got_ssp := 0x297a8%Z.
Definition ssp_guard := 0x5ada8%Z.
Definition ssp_cells (m : word -> option byte) (canary : word) : Prop :=
  rw_cells psegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells psegs m ssp_guard [C8 canary].
