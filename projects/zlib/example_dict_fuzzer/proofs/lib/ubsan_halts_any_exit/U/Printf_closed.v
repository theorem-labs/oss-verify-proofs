(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.SFModel
  asan_agrees_alloc_forced_only.Lib.Arr asan_agrees_alloc_forced_only.Lib.ITree asan_agrees_alloc_forced_only.Lib.Nodes
  asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.PrintfModel asan_agrees_alloc_forced_only.Spec.PrintfFormats
  asan_agrees_alloc_forced_only.Spec.Stdio asan_agrees_alloc_forced_only.Spec.Driver.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Printf_lib F_printf_iface Printf_stdio_iface F_stdio_write F_stdout_write F_fwritex_stderr F_fwritex_stdout F_stdio_flush F_vfprintf_stdout F_fprintf.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Export Printf_stdio_iface F_vsnprintf F_vfprintf_stdout F_fprintf.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma fwritex_stderr_ok : fwritex_stderr_stmt.
Proof. apply fwritex_stderr_proof. intros St. apply (@stdio_write_proof St). Qed.

Lemma stdio_write_flush_ok : stdio_write_flush_stmt.
Proof. apply stdio_write_flush_proof. intros St. apply (@stdio_write_proof St). Qed.

Lemma fwritex_stdout_ok : fwritex_stdout_stmt.
Proof. apply fwritex_stdout_proof. intros St get_so set_so GS SS. apply (stdout_writefn_proof get_so set_so GS SS). Qed.

Section Closed.
  Context {St : Type}.

  Context (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis GS : forall x so, get_so (set_so so x) = so.
  Hypothesis SS : forall x so so', set_so so' (set_so so x) = set_so so' x.

End Closed.
