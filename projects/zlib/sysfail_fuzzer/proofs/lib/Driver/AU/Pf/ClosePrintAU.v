(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A58_k0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CloseTailWalkAU GzipNoteAU SAU_A54_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Definition args v r cl nf := [PA_u (Z.of_N v); PA_i r; PA_i cl; PA_i nf].
Lemma format : GzipNoteAU.format_ok CloseTailWalkAU.fmt SU_A58_k0.Fmt58U.FMT58U.
Proof. vm_compute;reflexivity. Qed.
Lemma arguments v r cl nf a6 a7 :
 (v<3)%N -> -2^31<=r<2^31 -> -2^31<=cl<2^31 -> -2^31<=nf<2^31 ->
 A_nsiteS.args_staticA [wz (Z.of_N v);wz r;wz cl;wz nf;a6;a7] (args v r cl nf).
Proof.
 intros V R C N. cbn [args A_nsiteS.args_staticA].
 split;[unfold A_nsiteS.arg_staticA;rewrite unsigned_lit by lia;rewrite Z.mod_small by lia;lia|].
 repeat first [split;[apply SAU_A54_note.arg_i54A;assumption|]|exact I].
Qed.
