(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require U8MemcpyBase U8Memcpy.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Memory Require Spec Direct.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec RunCtx.
#[local] Existing Instance fx0.
Section Link.
Context {rc : RunCtx}.

Definition image : Spec.layout := ltac:(Direct.derive (@U8Memcpy.ref_memcpy rc)).
Theorem verified : Spec.contract image.
Proof. unfold image. Direct.connect (@U8Memcpy.ref_memcpy rc). Qed.

Theorem ref_memcpy : ltac:(let t := type of (@U8Memcpy.ref_memcpy rc) in exact t).
Proof.
  intros m d p n bs r H.
  exact (Direct.lower _ _ _ verified m d p n bs r
    (U8MemcpyBase.Hn _ _ _ _ _ H) (U8MemcpyBase.Hlen _ _ _ _ _ H) (U8MemcpyBase.Hsrc _ _ _ _ _ H)
    (U8MemcpyBase.Hdst _ _ _ _ _ H) (U8MemcpyBase.Hdisj _ _ _ _ _ H)
    (U8MemcpyBase.Hnws _ _ _ _ _ H) (U8MemcpyBase.Hnwd _ _ _ _ _ H)).
Qed.
End Link.
