(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_cb_sound], from [lib/PerFun/ck/InstOrigAsanCb]: the four programs have the traces of one
    model, and the classifier program accepts every input. *)
From OSSVerify.zlib.zlib_uncompress_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck Require InstOrigAsanCb.

Theorem asan_ubsan_cb_sound_holds : Statements.asan_ubsan_cb_sound.
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck.InstOrigAsanCb.asan_ubsan_cb_sound_holds. Qed.
