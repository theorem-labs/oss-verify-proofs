(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.CkA Require Import CkAImg CkAIface FuzzA_d.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Checksum Require Import CombineAsan.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Crc Require Import Asan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem ck_fuzz_A : ck_fuzz_stmtA.
Proof.
  exact (ck_fuzz_proofA crc32_z_proofA crc32_proofA crc32_null_proofA crc32_combine_proofA crc32_combine_gen_proofA crc32_combine_op_proofA).
Qed.

