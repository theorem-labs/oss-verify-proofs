(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Back Require Client Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require InflateBackDecoderA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.

Section Link.
Context {rc : runConstT}.

Definition image := Back.Asan.image AInstanceFSA.AI_SA.
Theorem verified : Back.Client.contract image.
Proof. exact (Back.Asan.lift AInstanceFSA.AI_SA InflateBackDecoderA.inflateBack). Qed.

Definition lower := Back.Asan.lower AInstanceFSA.AI_SA verified.
End Link.
