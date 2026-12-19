(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.plain_halts_any_exit Require S9Memset7168R.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Memory Require Fill FillDirect.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.plain_halts_any_exit Require Import PropExec RunCtx.
#[local] Existing Instance fx0.
Section Link.
Context {rc : RunCtx}.

Definition image : FillDirect.image := ltac:(FillDirect.derive (@S9Memset7168R.memset7168_run rc)).
Theorem verified : Fill.contract (FillDirect.direct image).
Proof. apply FillDirect.lift. exact S9Memset7168R.memset7168_run. Qed.

Theorem memset7168_run : ltac:(let t := type of (@S9Memset7168R.memset7168_run rc) in exact t).
Proof. exact (FillDirect.lower image verified). Qed.
End Link.
