(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Stmt DA_Top4 Hf_closed.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Stmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzDP Require Import DP_Slide DP_Proof.


Theorem deflateParams_g4 : deflateParams_in_stmtg4.
Proof. exact (deflateParams_spec4 deflate_in_g4 slide_hash_spec). Qed.
