(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U9MemcpyBase U9Memcpy.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Memory Require Spec Direct.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec RunCtx.
#[local] Existing Instance fx0.
Section Link.
Context {rc : RunCtx}.
#[local] Instance direct_fp : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.plain_halts_any_exit.PropExec.FPState :=
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.plain_halts_any_exit.PropExec.fx0.

Definition image : Spec.layout := ltac:(Direct.derive (@U9Memcpy.ref_memcpy rc)).
Theorem verified : Spec.contract image.
Proof. unfold image. Direct.connect (@U9Memcpy.ref_memcpy rc). Qed.

Theorem ref_memcpy : ltac:(let T := type of (@U9Memcpy.ref_memcpy rc) in exact T).
Proof.
  intros m d p n bs r H.
  exact (Direct.lower _ _ _ verified m d p n bs r
    (U9MemcpyBase.Hn _ _ _ _ _ H) (U9MemcpyBase.Hlen _ _ _ _ _ H) (U9MemcpyBase.Hsrc _ _ _ _ _ H)
    (U9MemcpyBase.Hdst _ _ _ _ _ H) (U9MemcpyBase.Hdisj _ _ _ _ _ H)
    (U9MemcpyBase.Hnws _ _ _ _ _ H) (U9MemcpyBase.Hnwd _ _ _ _ _ H)).
Qed.
End Link.
