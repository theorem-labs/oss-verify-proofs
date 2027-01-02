(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs RT_iface Z_adler32 Zg_adler32_ifaceA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Adler Require Import Event Entry.

Definition abi : @layout Z :=
  ltac:(shadow_layout bsegs 176 ZA_ADLER32 msteps stk bytes_at acc client_consts mem_inv
    (fun _ : bv 32 => True) adler32_postAS (fun (post : bv 32 -> mem -> machine_state -> Prop) (fc : bv 32) => post fc)).

Theorem verified (native : adler32_specA) : contract (image abi).
Proof. lift_shadow native (fun (fc : bv 32) (_ : True) => fc). Qed.

Theorem link (certificate : contract (image abi)) : adler32_specA.
Proof. lower_shadow abi certificate (fun _ : bv 32 => I). Qed.
