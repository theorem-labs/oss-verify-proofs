(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ubsan_agrees_alloc_forced_only Require U0Fuzz_adlc U0Fuzz_comb U0Fuzz_gen U0Fuzz_cop.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import U0FuzzBase U0FuzzIface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Checksum Require Import Direct CombineABI CombineDirect.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.plain_halts_any_exit Require Import PropExec RunCtx.
#[local] Existing Instance fx0.
Section Link.
Context {rc : RunCtx}.

Definition layout_for op : layout :=
  match op with
  | Adler => ltac:(derive_leaf (@U0Fuzz_adlc.u0_adler32_combine rc) img_ok)
  | Crc => ltac:(derive_leaf (@U0Fuzz_comb.u0_crc32_combine rc) img_ok)
  | Generate => ltac:(derive_leaf (@U0Fuzz_gen.u0_crc32_combine_gen rc) img_ok)
  | ApplyOp => ltac:(derive_leaf (@U0Fuzz_cop.u0_crc32_combine_op rc) img_ok)
  end.

Theorem verified op : contract op (image (layout_for op) op).
Proof.
  destruct op.
  - connect (@U0Fuzz_adlc.u0_adler32_combine rc).
  - connect (@U0Fuzz_comb.u0_crc32_combine rc).
  - connect (@U0Fuzz_gen.u0_crc32_combine_gen rc).
  - connect (@U0Fuzz_cop.u0_crc32_combine_op rc).
Qed.

Theorem u0_adler32_combine : U0_adler32_combine_stmt.
Proof. unpack (verified Adler). Qed.

Theorem u0_crc32_combine : U0_crc32_combine_stmt.
Proof. unpack (verified Crc). Qed.

Theorem u0_crc32_combine_gen : U0_crc32_combine_gen_stmt.
Proof. unpack (verified Generate). Qed.

Theorem u0_crc32_combine_op : U0_crc32_combine_op_stmt.
Proof. unpack (verified ApplyOp). Qed.
End Link.
