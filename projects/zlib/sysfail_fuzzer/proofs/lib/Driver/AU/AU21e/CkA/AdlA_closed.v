(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate AdlA_closed to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/CkA/AdlA_closed.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require Import CkAIface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require Import AdlA_wrap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require Import AdlA_z. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require Import AdlA_comb.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem adler32_z_A : adler32_z_stmtA. Proof. exact adler32_z_proofA. Qed.
Theorem adler32_z_null_A : adler32_z_null_stmtA. Proof. exact adler32_z_null_proofA. Qed.
Theorem adler32_A : adler32_stmtA. Proof. exact (adler32_proofA adler32_z_proofA). Qed.
Theorem adler32_null_A : adler32_null_stmtA. Proof. exact (adler32_null_proofA adler32_z_null_proofA). Qed.
Theorem adler32_combine_A : adler32_combine_stmtA. Proof. exact adler32_combine_proofA. Qed.
