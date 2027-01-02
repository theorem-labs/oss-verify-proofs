(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 e0ff723b6a35ce1b854bdd166ff8fc51 *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.


Notation RGP := 0x10800%Z (only parsing).
Notation RLIBC := 0x3edb8%Z (only parsing).
Notation RTLL := 0x3e9e8%Z (only parsing).
Notation RTD := 0x3ea20%Z (only parsing).
Notation RTP := 0x3eae8%Z (only parsing).
Notation RSYSINFO := 0x3eda0%Z (only parsing).
Notation RDEFSTACK := 0x2e958%Z (only parsing).
Notation RGOT_DYNAMIC := 0x2d6b8%Z (only parsing).
Notation RGOT_SSP := 0x2d738%Z (only parsing).
Notation RGUARD := 0x3ed98%Z (only parsing).
Notation RENVIRON := 0x3e9e0%Z (only parsing).
Notation RPROGNAME := 0x3eda8%Z (only parsing).
Notation RHWCAP := 0x3ee20%Z (only parsing).
Notation RGOT3 := 0x2d710%Z (only parsing).

Definition file_cells (flags : word) (wend wpos wbase writefn buf bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) : list cell :=
  [C4 flags; C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0x26b2c);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 wbase); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 0x26ce8); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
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
  = file_cells_cs 0x26b2c 0x26ce8 flags wend wpos wbase writefn buf bufsize fd mode lbf tail.
Proof. reflexivity. Qed.

Notation RSTDOUT := 0x2e868%Z (only parsing).
Notation RSTDOUT_BUF := 0x3f200%Z (only parsing).
Notation RSTDERR := 0x2e778%Z (only parsing).
Notation F_STDOUT_WRITE := 0x26cf0%Z (only parsing).
Notation F_STDIO_WRITE := 0x26b58%Z (only parsing).

Definition GLOBALS_TOP : Z := 0x40000.
Definition STATIC_SPLIT : Z := 0x2d000.

Definition got_ssp := 0x2d738%Z.
Definition ssp_guard := 0x3ed98%Z.
