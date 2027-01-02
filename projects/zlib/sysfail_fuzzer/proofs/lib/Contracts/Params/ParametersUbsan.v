(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdParamsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Params Require Spec Ubsan.

Section Link.
Context {rc : runConstT}.

Definition image := Params.Ubsan.image ZdRepU.srep_def ZtRepU.trep.
Definition verified block room switch byx : Params.Spec.contract image :=
  Params.Ubsan.lift ZdRepU.srep_def ZtRepU.trep (ZdParamsU.deflateParams_stmtU_ok ZtRepU.trep block room switch byx).
Definition lower block room switch byx :=
  Params.Ubsan.lower ZdRepU.srep_def ZtRepU.trep (verified block room switch byx).
End Link.
