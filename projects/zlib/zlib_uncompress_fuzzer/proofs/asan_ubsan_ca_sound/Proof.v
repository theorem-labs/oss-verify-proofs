(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_ca_sound], from [lib/PerFun/ck/InstOrigAsanUbsanCa]: the two programs without the patch agree,
    which the older library proves ([lib/asan_ubsan_agrees_alloc_forced_only/UnpW/BaseBothU1]), and the classifier
    program accepts every input. *)
From OSSVerify.zlib.zlib_uncompress_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck Require InstOrigAsanUbsanCa.

Theorem asan_ubsan_ca_sound_holds : Statements.asan_ubsan_ca_sound.
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck.InstOrigAsanUbsanCa.asan_ubsan_ca_sound_holds. Qed.
