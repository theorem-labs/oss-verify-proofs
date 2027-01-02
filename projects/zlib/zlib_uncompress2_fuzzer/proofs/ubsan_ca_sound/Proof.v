(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_ca_sound], from [lib/ck/InstOrig]: the walks of the two programs without the patch over one
    model, and the classifier program accepts every input. *)
From OSSVerify.zlib.zlib_uncompress2_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck Require InstOrig.

Theorem ubsan_ca_sound_holds : Statements.ubsan_ca_sound.
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck.InstOrig.ubsan_ca_sound_holds. Qed.
