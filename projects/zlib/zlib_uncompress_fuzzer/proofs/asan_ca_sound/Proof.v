(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ca_sound], from [lib/PerFun/ck/InstOrigAsanCa]: the two programs without the patch agree, which
    the older library proves ([lib/asan_agrees_alloc_forced_only/UnpW/BaseAsanU1]), and the classifier program accepts
    every input. *)
From OSSVerify.zlib.zlib_uncompress_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck Require InstOrigAsanCa.

Theorem asan_ca_sound_holds : Statements.asan_ca_sound.
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck.InstOrigAsanCa.asan_ca_sound_holds. Qed.
