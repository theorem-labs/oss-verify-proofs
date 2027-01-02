(* SPDX-License-Identifier: MIT *)
(** * GzDP.DP_Closed: deflateParams on gzio's image with every callee closed

    deflate(Z_BLOCK) is ' [DA_Top4.deflate_in_g4] (deflate_huff and, since, deflate_rle
    closed: [Hf_closed.deflate_huff_g], [Rl_closed.deflate_rle_g]).  [deflateParams_g4_r] is the form before row 6
    closed, kept for callers that state it so. *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzDA Require Import DA_Stmt DA_Top4 Hf_closed.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzDP Require Import DP_Stmt DP_Slide DP_Proof.

Theorem deflateParams_g4_r : deflate_rle_stmtg -> deflateParams_in_stmtg4.
Proof. intros HR. exact (deflateParams_spec4 (deflate_in_g4_hr deflate_huff_g HR) slide_hash_spec). Qed.

Theorem deflateParams_g4 : deflateParams_in_stmtg4.
Proof. exact (deflateParams_spec4 deflate_in_g4 slide_hash_spec). Qed.
