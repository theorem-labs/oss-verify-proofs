(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateState DeflateBlk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflBlkApi6p Defl6ApipE Defl6p_callsE DeflFast6p_ME.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflBlkApi6pE.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Lemma lz_arm6p_fast : forall RM SAFE, deflate_fast_run6p RM SAFE -> lz_arm6p RM AddrPS.f_deflate_fast deflate_fast SAFE.
Proof. intros RM SAFE H. exists DFAST_FRAME6p. split; [unfold DFAST_FRAME6p, DEFL_K6p, DEFL_FR6p; lia | exact H]. Qed.

End FXG.
