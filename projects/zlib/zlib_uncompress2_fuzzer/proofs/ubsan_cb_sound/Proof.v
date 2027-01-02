(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_cb_sound], from [lib/ck/InstOrig]: the walks of the four programs over one model, and the
    classifier program accepts every input. *)
From OSSVerify.zlib.zlib_uncompress2_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck Require InstOrig.

Theorem ubsan_cb_sound_holds : Statements.ubsan_cb_sound.
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck.InstOrig.ubsan_cb_sound_holds. Qed.
