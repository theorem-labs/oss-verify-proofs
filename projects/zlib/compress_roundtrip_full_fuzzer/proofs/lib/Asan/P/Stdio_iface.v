(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 21e88f1169477b35a480eeaed6443a47 *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.SysStep ubsan_halts.Lib.Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Asan.P.Exit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).

Section StdioRules.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

End StdioRules.

Definition STDIO_WRITE : Z := 0x26b58.
Definition STDIO_WRITE_DEPTH : Z := 112.

Section StdioWrite.
  Context {St : Type}.


End StdioWrite.

Definition wfn_of (so : stdout_st) : Z := if so_first so then F_STDOUT_WRITE else F_STDIO_WRITE.
Definition lbf_of (so : stdout_st) : Z := if so_lbf_nl so then 10 else 0xffffffff.
Definition stdout_cells (so : stdout_st) (flags mode : word) (tail : list byte) : list cell :=
  file_cells flags (RSTDOUT_BUF + 1024) (RSTDOUT_BUF + zlength (so_buf so)) RSTDOUT_BUF (wfn_of so) RSTDOUT_BUF 1024 1 mode (lbf_of so) tail.

Definition STDOUT_WRITE_DEPTH : Z := 144.

Section StdoutWrite.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  Definition so_after (so : stdout_st) : stdout_st :=
    mkStdout true [] (if so_first so then false else so_lbf_nl so) false.


End StdoutWrite.



Definition FWRITE_DEPTH : Z := 240.

Section Fwrite.
  Context {St : Type}.


End Fwrite.
