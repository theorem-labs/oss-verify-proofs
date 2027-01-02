(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_cb_sound], from [lib/PerFun/ck/InstOrigUbsan]: the walks of the four programs over one model, and
    the classifier program accepts every input. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require InstOrigUbsan.

Theorem ubsan_cb_sound_holds : Statements.ubsan_cb_sound.
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck.InstOrigUbsan.ubsan_cb_sound_holds. Qed.
