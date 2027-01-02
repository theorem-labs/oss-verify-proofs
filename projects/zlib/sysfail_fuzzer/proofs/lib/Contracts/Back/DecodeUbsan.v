(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Back Require Client Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6B Require IbFinal6E.

Section Link.
Context {rc : runConstT}.

Definition image := Back.Ubsan.image.
Theorem verified : Back.Client.contract image.
Proof. exact (Back.Ubsan.lift IbFinal6E.inf_back_UE). Qed.

Definition lower := Back.Ubsan.lower verified.
End Link.
