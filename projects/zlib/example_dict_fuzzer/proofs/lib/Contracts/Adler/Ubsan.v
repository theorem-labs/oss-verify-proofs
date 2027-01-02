(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_adler32 Zg_adler32_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Adler Require Import Event Entry.

Definition abi : @layout word :=
  ltac:(ordinary_layout usegs 128 Z_ADLER32 msteps stk bytes_at mem_inv adler32_postS).

Theorem verified (native : adler32_stmt) : contract (image abi).
Proof. lift_ordinary native. Qed.

Theorem link (certificate : contract (image abi)) : adler32_stmt.
Proof. lower_ordinary abi certificate. Qed.
