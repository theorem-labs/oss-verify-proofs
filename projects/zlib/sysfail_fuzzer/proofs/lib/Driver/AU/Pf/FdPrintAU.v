(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A33_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FdOpenWalkAU GzipNoteAU SAU_A54_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Definition args (acc:N) fb fd en := [PA_u (Z.of_N acc); PA_u fb; PA_i fd; PA_i en].
Lemma format : GzipNoteAU.format_ok FdOpenWalkAU.fmt SU_A33_proof.FMT_fdopenSU.
Proof. vm_compute;reflexivity. Qed.
Lemma print_calls acc fb fd en :
 fp_calls (length SU_A33_proof.FMT_fdopenSU) SU_A33_proof.FMT_fdopenSU (args acc fb fd en)=[].
Proof. reflexivity. Qed.
Lemma arguments acc fb fd en a6 a7 :
 Z.of_N acc<3 -> 0<=fb<64 -> -2^31<=fd<2^31 -> -2^31<=en<2^31 ->
 A_nsiteS.args_staticA [wz (Z.of_N acc);wz fb;wz fd;wz en;a6;a7] (args acc fb fd en).
Proof.
 intros AC FB FD EN. cbn [args A_nsiteS.args_staticA].
 split;[unfold A_nsiteS.arg_staticA;rewrite unsigned_lit by lia;rewrite Z.mod_small by lia;lia|].
 split;[unfold A_nsiteS.arg_staticA;rewrite unsigned_lit by lia;rewrite Z.mod_small by lia;lia|].
 split;[now apply SAU_A54_note.arg_i54A|]. split;[now apply SAU_A54_note.arg_i54A|exact I].
Qed.
