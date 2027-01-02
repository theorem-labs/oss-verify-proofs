(* SPDX-License-Identifier: MIT *)
(** * ck/InstOrigUbsan: the soundness of the two UBSan classifiers, proved

    [ck/InstOrig] proves both statements from the walks of four programs: the plain and the UBSan program, each with
    the zlib patch and without it.  Here the proved walks are put in.

    This file declares no axiom and no parameter, and no proof is left open. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require
  PlainWalkToday UbsanWalk OrigPlainWalk OrigUbsanWalk InstOrig.

Theorem ubsan_ca_sound_holds : Statements.ubsan_ca_sound.
Proof. exact (InstOrig.ubsan_ca_sound_ok OrigPlainWalk.orig_plain_walk OrigUbsanWalk.orig_ubsan_walk). Qed.
Theorem ubsan_cb_sound_holds : Statements.ubsan_cb_sound.
Proof.
  exact (InstOrig.ubsan_cb_sound_ok PlainWalkToday.plain_walk_today UbsanWalk.ubsan_walk OrigPlainWalk.orig_plain_walk
           OrigUbsanWalk.orig_ubsan_walk).
Qed.
