(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs RT_iface Z_adler32 Zg_adler32_ifaceA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Adler Require Import Event Entry.

Definition abi : @layout Z :=
  ltac:(shadow_layout bsegs 176 ZA_ADLER32 msteps stk bytes_at acc client_consts mem_inv adler32_postAS).

Theorem verified (native : adler32_specA) : contract (image abi).
Proof. lift_shadow native. Qed.

Theorem link (certificate : contract (image abi)) : adler32_specA.
Proof. lower_shadow abi certificate. Qed.
