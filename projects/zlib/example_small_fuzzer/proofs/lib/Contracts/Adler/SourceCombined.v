(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_adler32 Zg_adler32_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zg_adler32.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.Contracts.Adler Require Import Event Entry.

Definition abi : @layout word :=
  ltac:(ordinary_layout psegs Z_ADLER32 msteps stk bytes_at mem_inv adler32_postS).

Theorem verified : contract (image abi).
Proof. lift_ordinary Zg_adler32.adler32_g. Qed.

Theorem adler32_g : adler32_stmt.
Proof. lower_ordinary abi verified. Qed.
