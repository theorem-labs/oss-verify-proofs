(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6AF Require IffspecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_LenXa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_LenA6a.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Theorem len_armA_LK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenXa.lenext_nzA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenXa.lenext_ztailA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenWa.arm_stmtA_L OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN.
Proof. intros LNZ LZT. exact (len_armA_L LNZ LZT IffspecF.inflate_fast_spec6aF_ok). Qed.

Theorem len__armA_LK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenXa.lenext_nzA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenXa.lenext_ztailA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenWa.arm_stmtA_L OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN_.
Proof. intros LNZ LZT. exact (len__armA_L LNZ LZT IffspecF.inflate_fast_spec6aF_ok). Qed.

                                                                                                            
                                                                                                                  
                                                                                                  
Theorem len_armA_L7K : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenXa.lenext_nzA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenXa.lenext_ztailA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenWa.arm_stmtA_L7 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN.
Proof. intros LNZ LZT. exact (len_armA_L7 LNZ LZT IffspecF.inflate_fast_spec6aF_ok). Qed.

Theorem len__armA_L7K : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenXa.lenext_nzA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenXa.lenext_ztailA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenWa.arm_stmtA_L7 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN_.
Proof. intros LNZ LZT. exact (len__armA_L7 LNZ LZT IffspecF.inflate_fast_spec6aF_ok). Qed.

Theorem len_armAK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenXa.lenext_nzA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenXa.lenext_ztailA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.arm_stmtA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN.
Proof. intros LNZ LZT. exact (arm_stmtA_of_L LEN (len_armA_LK LNZ LZT)). Qed.

Theorem len__armAK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenXa.lenext_nzA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_LenXa.lenext_ztailA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.arm_stmtA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN_.
Proof. intros LNZ LZT. exact (arm_stmtA_of_L LEN_ (len__armA_LK LNZ LZT)). Qed.
End FXG.
