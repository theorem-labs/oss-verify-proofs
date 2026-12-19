(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require I_asan_memset.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Memory Require Fill Instrumented FillInstrumented.

Section Link.
Context {rc : runConstT}.
Definition image : Instrumented.runtime.
Proof.
  Instrumented.derive I_asan_memset.asan_memset_spec
    OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA.ExecF.mstepsF
    (fun m => rt_got m /\ rt_got_ric m /\ rt_shbase m /\ rt_inited m /\ rt_layout m /\ rt_real_mem m)
    (fun r => rng_aimg r).
Defined.
Theorem verified : Fill.contract (FillInstrumented.instrumented image).
Proof. unfold image. FillInstrumented.connect I_asan_memset.asan_memset_spec. Qed.
End Link.
