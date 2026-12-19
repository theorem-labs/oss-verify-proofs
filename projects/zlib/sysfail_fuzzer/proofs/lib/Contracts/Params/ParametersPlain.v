(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdParamsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Params Require Spec Plain.

Section Link.
Context {rc : runConstT}.

Definition image := Params.Plain.image ZdRepP.srep_def ZtRepP.trep.
Definition verified block switch byx : Params.Spec.contract image :=
  Params.Plain.lift ZdRepP.srep_def ZtRepP.trep (ZdParamsP.deflateParams_stmtP_ok ZtRepP.trep block switch byx).
Definition lower block switch byx :=
  Params.Plain.lower ZdRepP.srep_def ZtRepP.trep (verified block switch byx).
End Link.
