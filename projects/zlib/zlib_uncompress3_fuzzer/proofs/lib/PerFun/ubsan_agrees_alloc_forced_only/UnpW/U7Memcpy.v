(* SPDX-License-Identifier: MIT *)
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.U7MemcpyBase.
Require
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.U7MemcpyMISAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Memory Require SpecAndFill Direct.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Section Link.
Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
#[local] Instance direct_fp :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec.FPState :=
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec.mkFP fp_regs fp_csr.

Definition image : SpecAndFill.Spec.layout := ltac:(Direct.derive (@U7MemcpyMISAnd4More.U7MemcpyMachine.ref_memcpy fx)).
Theorem verified : SpecAndFill.Spec.contract image.
Proof. unfold image. Direct.connect (@U7MemcpyMISAnd4More.U7MemcpyMachine.ref_memcpy fx). Qed.

Definition ref_memcpy m d p n bs r (H : U7MemcpyBase.mcH m d p n bs) :=
  Direct.lower _ _ verified m d p n bs r
    (U7MemcpyBase.Hn _ _ _ _ _ H) (U7MemcpyBase.Hlen _ _ _ _ _ H) (U7MemcpyBase.Hsrc _ _ _ _ _ H)
    (U7MemcpyBase.Hdst _ _ _ _ _ H) (U7MemcpyBase.Hdisj _ _ _ _ _ H)
    (U7MemcpyBase.Hnws _ _ _ _ _ H) (U7MemcpyBase.Hnwd _ _ _ _ _ H).
End Link.
