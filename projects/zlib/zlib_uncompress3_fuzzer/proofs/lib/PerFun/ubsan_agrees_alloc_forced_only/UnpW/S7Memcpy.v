(* SPDX-License-Identifier: MIT *)
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.S7MemcpyBase.
Require
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.S7MemcpyMISAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Memory Require SpecAndFill Direct.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Section Link.
Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
#[local] Instance direct_fp :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec.FPState :=
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec.mkFP fp_regs fp_csr.

Definition image : SpecAndFill.Spec.layout := ltac:(Direct.derive (@S7MemcpyMISAnd4More.S7MemcpyMachine.ref_memcpy fx)).
Theorem verified : SpecAndFill.Spec.contract image.
Proof. unfold image. Direct.connect (@S7MemcpyMISAnd4More.S7MemcpyMachine.ref_memcpy fx). Qed.

Definition ref_memcpy m d p n bs r (H : S7MemcpyBase.mcH m d p n bs) :=
  Direct.lower _ _ verified m d p n bs r
    (S7MemcpyBase.Hn _ _ _ _ _ H) (S7MemcpyBase.Hlen _ _ _ _ _ H) (S7MemcpyBase.Hsrc _ _ _ _ _ H)
    (S7MemcpyBase.Hdst _ _ _ _ _ H) (S7MemcpyBase.Hdisj _ _ _ _ _ H)
    (S7MemcpyBase.Hnws _ _ _ _ _ H) (S7MemcpyBase.Hnwd _ _ _ _ _ H).
End Link.
