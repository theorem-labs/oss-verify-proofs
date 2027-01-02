(* SPDX-License-Identifier: MIT *)
(** * ck/InstPU: three statements about the plain and the UBSan program, proved

    Each theorem below is one theorem of [ck/TopsPU] applied to the proved walks that it reads:
    [PlainWalkToday.plain_walk_today] (the plain program) and [UbsanWalk.ubsan_walk] (the UBSan program).
    The Proof.v files cite these theorems; those of the two statements with any exit code cite [ck/HaltsCore]. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require TopsPU PlainWalkToday UbsanWalk.

Theorem plain_halts_holds : Statements.plain_halts.
Proof. exact (TopsPU.plain_halts_ok PlainWalkToday.plain_walk_today). Qed.
Theorem ubsan_halts_holds : Statements.ubsan_halts.
Proof. exact (TopsPU.ubsan_halts_ok UbsanWalk.ubsan_walk). Qed.
Theorem ubsan_agrees_alloc_forced_only_holds : Statements.ubsan_agrees_alloc_forced_only.
Proof. exact (TopsPU.ubsan_agrees_alloc_forced_only_ok PlainWalkToday.plain_walk_today UbsanWalk.ubsan_walk). Qed.
