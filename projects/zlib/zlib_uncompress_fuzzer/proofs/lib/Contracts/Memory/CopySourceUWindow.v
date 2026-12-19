(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S9MemcpyBase S9Memcpy.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Memory Require Spec Direct.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec RunCtx.
#[local] Existing Instance fx0.
Section Link.
Context {rc : RunCtx}.
#[local] Instance direct_fp : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.plain_halts_any_exit.PropExec.FPState :=
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.plain_halts_any_exit.PropExec.fx0.

Definition image : Spec.layout := ltac:(Direct.derive (@S9Memcpy.ref_memcpy rc)).
Theorem verified : Spec.contract image.
Proof. unfold image. Direct.connect (@S9Memcpy.ref_memcpy rc). Qed.

Theorem ref_memcpy : ltac:(let T := type of (@S9Memcpy.ref_memcpy rc) in exact T).
Proof.
  intros m d p n bs r H.
  exact (Direct.lower _ _ _ verified m d p n bs r
    (S9MemcpyBase.Hn _ _ _ _ _ H) (S9MemcpyBase.Hlen _ _ _ _ _ H) (S9MemcpyBase.Hsrc _ _ _ _ _ H)
    (S9MemcpyBase.Hdst _ _ _ _ _ H) (S9MemcpyBase.Hdisj _ _ _ _ _ H)
    (S9MemcpyBase.Hnws _ _ _ _ _ H) (S9MemcpyBase.Hnwd _ _ _ _ _ H)).
Qed.
End Link.
