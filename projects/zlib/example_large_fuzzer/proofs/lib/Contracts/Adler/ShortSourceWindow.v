(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Image.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.P Require Import Z_adler32.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Adler Require Import Short.

Definition abi : layout :=
  ltac:(ordinary psegs Z_ADLER32 msteps mem_inv adler32_post).

Theorem verified : contract (image abi).
Proof. prove_ordinary Z_adler32.adler32_null_spec. Qed.

Theorem adler32_null_spec : ltac:(let t := type of Z_adler32.adler32_null_spec in exact t).
Proof. lower_null abi verified. Qed.
