(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_adler32.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.Contracts.Adler Require Import Short.

Definition abi : layout :=
  ltac:(ordinary psegs Z_ADLER32 msteps bytes_at mem_inv adler32_post).

Theorem verified : contract (image abi).
Proof. prove_ordinary Z_adler32.adler32_len1_spec Z_adler32.adler32_null_spec. Qed.

Theorem adler32_len1_spec : ltac:(let t := type of Z_adler32.adler32_len1_spec in exact t).
Proof. lower_one abi verified. Qed.

Theorem adler32_null_spec : ltac:(let t := type of Z_adler32.adler32_null_spec in exact t).
Proof. lower_null abi verified. Qed.
