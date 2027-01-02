(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Layout.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 11 of its 50 lines of code are new or changed. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/P/Layout.v of this fuzz target, with its module paths changed. *)
(* reloc-zl14g5 e0ff723b6a35ce1b854bdd166ff8fc51 *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Notation psegs := Image.psegs.

Notation RGP := 0x10800%Z (only parsing).
Notation RLIBC := 0x5ed58%Z (only parsing).
Notation RTLL := 0x5ead8%Z (only parsing).
Notation RTD := 0x3ea08%Z (only parsing).
Notation RTP := 0x3ead0%Z (only parsing).
Notation RSYSINFO := 0x5ed40%Z (only parsing).
Notation RDEFSTACK := 0x2e978%Z (only parsing).
Notation RGOT_DYNAMIC := 0x2d6d8%Z (only parsing).
Notation RGOT_SSP := 0x2d758%Z (only parsing).
Notation RGUARD := 0x5ed38%Z (only parsing).
Notation RENVIRON := 0x3ea00%Z (only parsing).
Notation RPROGNAME := 0x5ed48%Z (only parsing).
Notation RHWCAP := 0x5edc0%Z (only parsing).
Notation RGOT3 := 0x2d730%Z (only parsing).

Definition file_cells (flags : word) (wend wpos wbase writefn buf bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) : list cell :=
  [C4 flags; C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0x26b4c);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 wbase); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 0x26d08); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 lbf); C4 (Z_to_bv 64 0);
   CB 80 tail].

(* gzio c3: the same FILE with its close and seek functions as parameters: vsnprintf's FILE has neither (0) *)
Definition file_cells_cs (closefn seekfn : Z) (flags : word) (wend wpos wbase writefn buf bufsize fd : Z) (mode : word)
    (lbf : Z) (tail : list byte) : list cell :=
  [C4 flags; C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 closefn);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 wbase); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 seekfn); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 lbf); C4 (Z_to_bv 64 0);
   CB 80 tail].

Lemma file_cells_cs_stdio : forall flags wend wpos wbase writefn buf bufsize fd mode lbf tail,
  file_cells flags wend wpos wbase writefn buf bufsize fd mode lbf tail
  = file_cells_cs 0x26b4c 0x26d08 flags wend wpos wbase writefn buf bufsize fd mode lbf tail.
Proof. reflexivity. Qed.

Notation RSTDOUT := 0x2e888%Z (only parsing).
Notation RSTDOUT_BUF := 0x5f1a0%Z (only parsing).
Notation RSTDERR := 0x2e798%Z (only parsing).
Notation F_STDOUT_WRITE := 0x26d10%Z (only parsing).
Notation F_STDIO_WRITE := 0x26b78%Z (only parsing).

Definition GLOBALS_TOP : Z := 0x60000.
Definition STATIC_SPLIT : Z := 0x2d000.

Definition got_ssp := 0x2d758%Z.
Definition ssp_guard := 0x5ed38%Z.
Definition ssp_cells (m : word -> option byte) (canary : word) : Prop :=
  rw_cells psegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells psegs m ssp_guard [C8 canary].
