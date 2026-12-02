(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import u8_pre_ofA_r2.    

Theorem u8_pre_ofA_r2_proof {rc : runConstT} : forall (hp : option DslZlibS.zobj -> BinNums.Z -> Prop), u8_pre_ofA_r2_stmt hp.
Proof. intros hp. unfold u8_pre_ofA_r2_stmt. exact (PA_lib.u8_pre_ofA hp). Qed.
