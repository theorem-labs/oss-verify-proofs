(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* rt14-reloc g14 (                       ): 1.3.1 -> 1.4 round-trip image addresses; source md5                                  *)
(* unit-d            (diagnostics route (B),                 ): W5P/P/G/Layout, the round trip's Layout + gzio c3's file_cells_cs; only the diagnostics' printf stack reads the G set (no live reader of W5P/P/Layout moves). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export ubsan_halts.W5P.P.Layout.
Import ListNotations.
Open Scope Z_scope.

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
  = file_cells_cs (symaddr Symbols.Plain.s___stdio_close) (symaddr Symbols.Plain.s___stdio_seek) flags wend wpos wbase writefn buf bufsize fd mode lbf tail.
Proof. reflexivity. Qed.
