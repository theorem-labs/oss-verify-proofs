(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Back Require Client Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require IbFinal9pE.

Section Link.
Context {rc : runConstT}.

Definition image := Back.Plain.image.
Theorem verified : Back.Client.contract image.
Proof. exact (Back.Plain.lift IbFinal9pE.inf_back_P_okE). Qed.

Definition lower := Back.Plain.lower verified.
End Link.
