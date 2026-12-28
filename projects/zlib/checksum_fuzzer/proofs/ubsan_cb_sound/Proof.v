(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_cb_sound], from [ck/Inst]: the top of [ck/Tops] for this statement, applied to the walk
    statements it reads. *)
From OSSVerify.zlib.checksum_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Inst.

Theorem ubsan_cb_sound_holds : Statements.ubsan_cb_sound.
Proof. exact OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.Inst.ubsan_cb_sound_holds. Qed.
