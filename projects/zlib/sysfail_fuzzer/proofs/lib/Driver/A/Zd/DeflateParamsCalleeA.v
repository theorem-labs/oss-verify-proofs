(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamDeflate Require PumpAsan.
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdParamsStmtSA ZdParamsA14 ZdParamsAv0I.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHzPswU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiBsU.
Local Open Scope Z_scope.

Section Callee.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSA.AI_SA rc).

Theorem deflate_params : ZdParamsStmtSA.deflateParams_stmtSA AI.
Proof.
  apply ZdParamsA14.deflateParams_stmtA_ok.
  - exact PumpAsan.lower.
  - intros m L HA pv z ds (normalized & _ & _ & _ & _ & _ & rdi).
    exact (ZdRdiBsU.bsroom_rdi ds z rdi).
  - exact ZdParamsAv0I.av0_paI.
  - exact ZdHzPswU.rdi_params_switch14.
Qed.
End Callee.
