(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require U8Memset7176R.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Memory Require Fill FillDirect.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec RunCtx.
#[local] Existing Instance fx0.
Section Link.
Context {rc : RunCtx}.

Definition image : FillDirect.image := ltac:(FillDirect.derive (@U8Memset7176R.memset7176_run rc)).
Theorem verified : Fill.contract (FillDirect.direct image).
Proof. apply FillDirect.lift. exact U8Memset7176R.memset7176_run. Qed.

Theorem memset7176_run : ltac:(let t := type of (@U8Memset7176R.memset7176_run rc) in exact t).
Proof. exact (FillDirect.lower image verified). Qed.
End Link.
