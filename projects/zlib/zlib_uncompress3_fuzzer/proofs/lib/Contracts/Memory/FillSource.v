(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require S8Memset7168R.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Memory Require Fill FillDirect.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require Import PropExec.
Section Link.
Context {fx : FPState}.
#[local] Instance direct_fp : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec.FPState :=
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec.mkFP fp_regs fp_csr.

Definition image : FillDirect.image := ltac:(FillDirect.derive (@S8Memset7168R.memset7168_run fx)).
Theorem verified : Fill.contract (FillDirect.direct image).
Proof. apply FillDirect.lift. exact S8Memset7168R.memset7168_run. Qed.

Theorem memset7168_run : ltac:(let t := type of (@S8Memset7168R.memset7168_run fx) in exact t).
Proof. exact (FillDirect.lower image verified). Qed.
End Link.
