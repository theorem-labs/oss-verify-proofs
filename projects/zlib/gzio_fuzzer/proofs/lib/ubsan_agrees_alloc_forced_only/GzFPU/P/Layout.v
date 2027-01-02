(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Layout.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import Tac Image.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Notation usegs := Image.usegs.

Notation RGP := 0x10800%Z (only parsing).
Notation RLIBC := 0x31f30%Z (only parsing).
Notation RTLL := 0x312a0%Z (only parsing).
Notation RTD := 0x312d8%Z (only parsing).
Notation RTP := 0x31e80%Z (only parsing).
Notation RSYSINFO := 0x623e0%Z (only parsing).
Notation RDEFSTACK := 0x21acc%Z (only parsing).
Notation RGOT_DYNAMIC := 0x20844%Z (only parsing).
Notation RGOT_SSP := 0x30df8%Z (only parsing).
Notation RGUARD := 0x623d8%Z (only parsing).
Notation RENVIRON := 0x31298%Z (only parsing).
Notation RPROGNAME := 0x31f20%Z (only parsing).
Notation RHWCAP := 0x31f98%Z (only parsing).
Notation RGOT3 := 0x2088c%Z (only parsing).

Definition file_cells (flags : word) (wend wpos wbase writefn buf bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) : list cell :=
  [C4 flags; C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0x19908);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 wbase); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 0x19b0c); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 lbf); C4 (Z_to_bv 64 0);
   CB 80 tail].

Notation RSTDOUT := 0x219d8%Z (only parsing).
Notation RSTDOUT_BUF := 0x32370%Z (only parsing).
Notation RSTDERR := 0x218d8%Z (only parsing).
Notation F_STDOUT_WRITE := 0x19b14%Z (only parsing).
Notation F_STDIO_WRITE := 0x19458%Z (only parsing).

Definition GLOBALS_TOP : Z := 0x63000.
Definition STATIC_SPLIT : Z := 0x1f0f0.

Definition got_ssp := 0x30df8%Z.
Definition ssp_guard := 0x623d8%Z.
Definition ssp_cells (m : word -> option byte) (canary : word) : Prop :=
  rw_cells usegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells usegs m ssp_guard [C8 canary].
