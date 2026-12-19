(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ubsan_agrees_alloc_forced_only Require S0Fuzz_adlc S0Fuzz_comb S0Fuzz_gen S0Fuzz_cop.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import S0FuzzBase S0FuzzIface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Checksum Require Import Direct CombineABI CombineDirect.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.plain_halts_any_exit Require Import PropExec RunCtx.
#[local] Existing Instance fx0.
Section Link.
Context {rc : RunCtx}.

Definition layout_for op : layout :=
  match op with
  | Adler => ltac:(derive_leaf (@S0Fuzz_adlc.s0_adler32_combine rc) img_ok)
  | Crc => ltac:(derive_leaf (@S0Fuzz_comb.comb_run rc) img_ok)
  | Generate => ltac:(derive_leaf (@S0Fuzz_gen.gen_run rc) img_ok)
  | ApplyOp => ltac:(derive_leaf (@S0Fuzz_cop.cop_run rc) img_ok)
  end.

Theorem verified op : contract op (image (layout_for op) op).
Proof.
  destruct op.
  - connect (@S0Fuzz_adlc.s0_adler32_combine rc).
  - connect_plain (@S0Fuzz_comb.comb_run rc).
  - connect_plain (@S0Fuzz_gen.gen_run rc).
  - connect_plain (@S0Fuzz_cop.cop_run rc).
Qed.

Theorem s0_adler32_combine : S0_adler32_combine_stmt.
Proof. unpack (verified Adler). Qed.

Theorem comb_run : ltac:(let ty := type of (@S0Fuzz_comb.comb_run rc) in exact ty).
Proof. unpack_plain_crc (verified Crc). Qed.

Theorem gen_run : ltac:(let ty := type of (@S0Fuzz_gen.gen_run rc) in exact ty).
Proof. unpack_plain_gen (verified Generate). Qed.

Theorem cop_run : ltac:(let ty := type of (@S0Fuzz_cop.cop_run rc) in exact ty).
Proof. unpack_plain_op (verified ApplyOp). Qed.
End Link.
