(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Back Require Client Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackDecoderA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.

Section Link.
Context {rc : runConstT}.

Definition image := Back.Combined.image AInstanceFSAU.AI_SA.
Theorem verified : Back.Client.contract image.
Proof. exact (Back.Combined.lift AInstanceFSAU.AI_SA InflateBackDecoderA.inflateBack). Qed.

Definition lower := Back.Combined.lower AInstanceFSAU.AI_SA verified.
End Link.
