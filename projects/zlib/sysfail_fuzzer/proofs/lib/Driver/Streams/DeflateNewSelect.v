(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
Lemma select_run {rc:runConstT} resv lv ml st wb d s0 :
 DeflateNewModel.select resv lv ml st wb d s0=DeflateNewModel.allocate resv lv ml st wb (fst (FlagModel.flagD d)) (snd (FlagModel.flagD d)) s0.
Proof.
 unfold DeflateNewModel.select,DslMonad.bindD,mbind. rewrite FlagModel.dsl_flag_run.
 destruct (FlagModel.flagD d);reflexivity.
Qed.
