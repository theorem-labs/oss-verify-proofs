(* SPDX-License-Identifier: MIT *)
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.U7Memset7176RMachine.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Memory Require SpecAndFill FillDirect.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Section Link.
Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
#[local] Instance direct_fp :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec.FPState :=
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec.mkFP fp_regs fp_csr.

Definition image : FillDirect.image := ltac:(FillDirect.derive (@U7Memset7176RMachine.memset7176_run fx)).
(* Compare the two recursive stores before specializing them to the long zero block. *)
Local Lemma same_store :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.wbytes =
    StreamSimAnd8More.CatExec.wbytes.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []). reflexivity. Qed.

Theorem verified : SpecAndFill.Fill.contract (FillDirect.direct image).
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  apply FillDirect.lift. unfold FillDirect.native. rewrite <- same_store.
  exact U7Memset7176RMachine.memset7176_run.
Qed.

Theorem memset7176_run : ltac:(let t := type of (@U7Memset7176RMachine.memset7176_run fx) in exact t).
Proof using . ltac2:(ZArithSel.PinC.pin_clear []). rewrite same_store. exact (FillDirect.lower image verified). Qed.
End Link.
