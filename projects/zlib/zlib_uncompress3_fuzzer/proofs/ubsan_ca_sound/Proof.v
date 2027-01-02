(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_ca_sound], from [lib/PerFun/ck/InstOrigUbsan]: the walks of the two programs without the patch
    over one model, and the classifier program accepts every input. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require InstOrigUbsan.

Theorem ubsan_ca_sound_holds : Statements.ubsan_ca_sound.
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck.InstOrigUbsan.ubsan_ca_sound_holds. Qed.
