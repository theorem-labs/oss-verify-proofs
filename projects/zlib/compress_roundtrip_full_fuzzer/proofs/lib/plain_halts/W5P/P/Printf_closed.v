(* w5-carry r2 (unit-d): P/Printf_closed.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.SFModel asan_agrees.Lib.Arr asan_agrees.Lib.ITree asan_agrees.Lib.Nodes asan_agrees.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.Prelim asan_agrees.Spec.Monad plain_halts.Spec.PrintfModel plain_halts.Spec.PrintfFormats asan_agrees.Spec.Stdio asan_agrees.Spec.Driver.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.G.Printf_lib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.G.F_printf_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.G.Printf_stdio_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.G.F_stdio_write.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.G.F_stdout_write.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.F_fwritex_stderr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.F_fwritex_stdout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.F_stdio_flush.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.F_vfprintf_stdout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.F_fprintf.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.G.Printf_stdio_iface.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.F_vsnprintf.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.F_vfprintf_stdout.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.F_fprintf.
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
