(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require S8MemcpyBase S8Memcpy.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Memory Require Spec Direct.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec RunCtx.
#[local] Existing Instance fx0.
Section Link.
Context {rc : RunCtx}.

Definition image : Spec.layout := ltac:(Direct.derive (@S8Memcpy.ref_memcpy rc)).
Theorem verified : Spec.contract image.
Proof. unfold image. Direct.connect (@S8Memcpy.ref_memcpy rc). Qed.

Theorem ref_memcpy : ltac:(let t := type of (@S8Memcpy.ref_memcpy rc) in exact t).
Proof.
  intros m d p n bs r H.
  exact (Direct.lower _ _ _ verified m d p n bs r
    (S8MemcpyBase.Hn _ _ _ _ _ H) (S8MemcpyBase.Hlen _ _ _ _ _ H) (S8MemcpyBase.Hsrc _ _ _ _ _ H)
    (S8MemcpyBase.Hdst _ _ _ _ _ H) (S8MemcpyBase.Hdisj _ _ _ _ _ H)
    (S8MemcpyBase.Hnws _ _ _ _ _ H) (S8MemcpyBase.Hnwd _ _ _ _ _ H)).
Qed.
End Link.
