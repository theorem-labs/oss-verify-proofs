(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U7MemcpyBase U7MemcpyMachine.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.Contracts.Memory Require Spec Direct.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.plain_halts_any_exit Require Import PropExec RunCtx.
#[local] Existing Instance fx0.
Section Link.
Context {rc : RunCtx}.

Definition image : Spec.layout := ltac:(Direct.derive (@U7MemcpyMachine.ref_memcpy rc)).
Theorem verified : Spec.contract image.
Proof. unfold image. Direct.connect (@U7MemcpyMachine.ref_memcpy rc). Qed.

Definition ref_memcpy m d p n bs r (H : U7MemcpyBase.mcH m d p n bs) :=
  Direct.lower _ _ verified m d p n bs r
    (U7MemcpyBase.Hn _ _ _ _ _ H) (U7MemcpyBase.Hlen _ _ _ _ _ H) (U7MemcpyBase.Hsrc _ _ _ _ _ H)
    (U7MemcpyBase.Hdst _ _ _ _ _ H) (U7MemcpyBase.Hdisj _ _ _ _ _ H)
    (U7MemcpyBase.Hnws _ _ _ _ _ H) (U7MemcpyBase.Hnwd _ _ _ _ _ H).
End Link.
