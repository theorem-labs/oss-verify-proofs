(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipTableInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInflateSource.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6AF Require IffspecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipBoundaryCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipBoundaryEntryA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipBoundaryLengthContextA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipBoundaryLenA6aA.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.





Theorem len_armA_L7K : lenext_nzA -> lenext_ztailA -> GzipTableInputA.length_entry LEN.
Proof. intros LNZ LZT. exact (len_armA_L7 LNZ LZT IffspecF.inflate_fast_spec6aF_ok). Qed.

Theorem len__armA_L7K : lenext_nzA -> lenext_ztailA -> GzipTableInputA.length_entry LEN_.
Proof. intros LNZ LZT. exact (len__armA_L7 LNZ LZT IffspecF.inflate_fast_spec6aF_ok). Qed.


End FXG.
