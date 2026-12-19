(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only Require S7Memset7168RMachine.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.Contracts.Memory Require Fill FillDirect.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only Require Import PropExec.
Section Link.
Context {fx : FPState}.
#[local] Instance direct_fp : OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.plain_halts_any_exit.PropExec.FPState :=
  OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.plain_halts_any_exit.PropExec.mkFP fp_regs fp_csr.

Definition image : FillDirect.image := ltac:(FillDirect.derive (@S7Memset7168RMachine.memset7168_run fx)).
(* Compare the two recursive stores before specializing them to the long zero block. *)
Local Lemma same_store : OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.CatExec.wbytes =
    OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.plain_halts_any_exit.CatExec.wbytes.
Proof. reflexivity. Qed.

Theorem verified : Fill.contract (FillDirect.direct image).
Proof.
  apply FillDirect.lift. unfold FillDirect.native. rewrite <- same_store.
  exact S7Memset7168RMachine.memset7168_run.
Qed.

Theorem memset7168_run : ltac:(let t := type of (@S7Memset7168RMachine.memset7168_run fx) in exact t).
Proof. rewrite same_store. exact (FillDirect.lower image verified). Qed.
End Link.
