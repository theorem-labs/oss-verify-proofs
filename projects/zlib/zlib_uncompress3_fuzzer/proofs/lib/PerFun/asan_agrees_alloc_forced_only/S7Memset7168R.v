(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require
  S7Memset7168RMachine.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Memory Require SpecAndFill FillDirect.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require Import PropExec.
Section Link.
Context {fx : FPState}.
#[local] Instance direct_fp :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec.FPState :=
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec.mkFP fp_regs fp_csr.

Definition image : FillDirect.image := ltac:(FillDirect.derive (@S7Memset7168RMachine.memset7168_run fx)).
(* Compare the two recursive stores before specializing them to the long zero block. *)
Local Lemma same_store :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.wbytes =
    StreamSimAnd8More.CatExec.wbytes.
Proof. reflexivity. Qed.

Theorem verified : SpecAndFill.Fill.contract (FillDirect.direct image).
Proof.
  apply FillDirect.lift. unfold FillDirect.native. rewrite <- same_store.
  exact S7Memset7168RMachine.memset7168_run.
Qed.

Theorem memset7168_run : ltac:(let t := type of (@S7Memset7168RMachine.memset7168_run fx) in exact t).
Proof. rewrite same_store. exact (FillDirect.lower image verified). Qed.
End Link.
