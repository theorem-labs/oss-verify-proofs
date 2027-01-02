(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6AF Require IffspecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_LenXa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_LenA6a.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Theorem len_armA_LK : lenext_nzA -> lenext_ztailA -> arm_stmtA_L LEN.
Proof. intros LNZ LZT. exact (len_armA_L LNZ LZT IffspecF.inflate_fast_spec6aF_ok). Qed.

Theorem len__armA_LK : lenext_nzA -> lenext_ztailA -> arm_stmtA_L LEN_.
Proof. intros LNZ LZT. exact (len__armA_L LNZ LZT IffspecF.inflate_fast_spec6aF_ok). Qed.



Theorem len_armA_L7K : lenext_nzA -> lenext_ztailA -> arm_stmtA_L7 LEN.
Proof. intros LNZ LZT. exact (len_armA_L7 LNZ LZT IffspecF.inflate_fast_spec6aF_ok). Qed.

Theorem len__armA_L7K : lenext_nzA -> lenext_ztailA -> arm_stmtA_L7 LEN_.
Proof. intros LNZ LZT. exact (len__armA_L7 LNZ LZT IffspecF.inflate_fast_spec6aF_ok). Qed.

Theorem len_armAK : lenext_nzA -> lenext_ztailA -> arm_stmtA LEN.
Proof. intros LNZ LZT. exact (arm_stmtA_of_L LEN (len_armA_LK LNZ LZT)). Qed.

Theorem len__armAK : lenext_nzA -> lenext_ztailA -> arm_stmtA LEN_.
Proof. intros LNZ LZT. exact (arm_stmtA_of_L LEN_ (len__armA_LK LNZ LZT)). Qed.
End FXG.
