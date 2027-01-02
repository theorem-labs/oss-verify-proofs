(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only Require S7MemsetMachine.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.Contracts.Memory Require SpecAndFill FillDirect.
Notation memset_clob := S7MemsetMachine.memset_clob.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only Require Import PropExec.
Section Link.
Context {fx : FPState}.
#[local] Instance direct_fp : OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.plain_halts_any_exit.PropExec.FPState :=
  OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.plain_halts_any_exit.PropExec.mkFP fp_regs fp_csr.

End Link.
