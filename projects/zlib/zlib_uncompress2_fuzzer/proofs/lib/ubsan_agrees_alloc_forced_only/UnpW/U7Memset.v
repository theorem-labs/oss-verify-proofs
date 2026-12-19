(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U7MemsetMachine.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.Contracts.Memory Require Fill FillDirect.
Notation memset_clob := U7MemsetMachine.memset_clob.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.plain_halts_any_exit Require Import PropExec RunCtx.
#[local] Existing Instance fx0.
Section Link.
Context {rc : RunCtx}.

Definition image : FillDirect.image := ltac:(FillDirect.derive (@U7MemsetMachine.memset304_run rc)).
Theorem verified : Fill.contract (FillDirect.direct image).
Proof. apply FillDirect.lift. exact U7MemsetMachine.memset304_run. Qed.

Theorem memset304_run : ltac:(let t := type of (@U7MemsetMachine.memset304_run rc) in exact t).
Proof. exact (FillDirect.lower image verified). Qed.
End Link.
