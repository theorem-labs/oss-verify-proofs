(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2027-01: the licence lines above are added from the deleted file
   projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Layout.v,
   SHA-256 8205c0ba1cab07154f7737f01456c2ed6f709b86d7447e7bb23a63da757bfade, with the same code but for folder names. *)
(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Notation psegs := Image.psegs.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Notation RGP := 0x10800%Z (only parsing).        (* [comment removed for export] *)
Notation RLIBC := 0x5aa38%Z (only parsing).      (* [comment removed for export] *)
Notation RTLL := 0x5a7b8%Z (only parsing).       (* [comment removed for export] *)
Notation RTD := 0x3a6e8%Z (only parsing).        (* [comment removed for export] *)
Notation RTP := 0x3a7b0%Z (only parsing).        (* [comment removed for export] *)
Notation RSYSINFO := 0x5aa20%Z (only parsing).
Notation RDEFSTACK := 0x2a640%Z (only parsing).  (* [comment removed for export] *)
Notation RGOT_DYNAMIC := 0x293a0%Z (only parsing). (* [comment removed for export] *)
Notation RGOT_SSP := 0x29420%Z (only parsing).   (* [comment removed for export] *)
Notation RGUARD := 0x5aa18%Z (only parsing).     (* [comment removed for export] *)
Notation RENVIRON := 0x3a6e0%Z (only parsing).
Notation RPROGNAME := 0x5aa28%Z (only parsing).   (* [comment removed for export] *)
Notation RHWCAP := 0x5aaa0%Z (only parsing).
Notation RGOT3 := 0x293f8%Z (only parsing).       (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition file_cells (flags : word) (wend wpos wbase writefn buf bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) : list cell :=
  [C4 flags; C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0x22c28);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 wbase); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 0x22de4); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 lbf); C4 (Z_to_bv 64 0);
   CB 80 tail].

Notation RSTDOUT := 0x2a550%Z (only parsing).       (* [comment removed for export] *)
Notation RSTDOUT_BUF := 0x5ae80%Z (only parsing).   (* [comment removed for export] *)
Notation RSTDERR := 0x2a460%Z (only parsing).       (* [comment removed for export] *)
Notation F_STDOUT_WRITE := 0x22dec%Z (only parsing).
Notation F_STDIO_WRITE := 0x22c54%Z (only parsing).

(* [comment removed for export] *)
Definition GLOBALS_TOP : Z := 0x5c000.   (* [comment removed for export] *)
Definition STATIC_SPLIT : Z := 0x29000.  (* [comment removed for export] *)

(* [comment removed for export] *)
Definition got_ssp := 0x29420%Z.     (* [comment removed for export] *)
Definition ssp_guard := 0x5aa18%Z.   (* [comment removed for export] *)
Definition ssp_cells (m : word -> option byte) (canary : word) : Prop :=
  rw_cells psegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells psegs m ssp_guard [C8 canary].
