(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamDeflate Require PumpCombined.
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsStmtA ZdParamsA14 ZdParamsAv0I.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHzPswU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiBsU.
Local Open Scope Z_scope.

Section Callee.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).

Theorem deflate_params : ZdParamsStmtA.deflateParams_stmtA AI.
Proof.
  apply ZdParamsA14.deflateParams_stmtA_ok.
  - exact PumpCombined.lower.
  - intros m L HA pv z ds (normalized & _ & _ & _ & _ & _ & rdi).
    exact (ZdRdiBsU.bsroom_rdi ds z rdi).
  - exact ZdParamsAv0I.av0_paI.
  - exact ZdHzPswU.rdi_params_switch14.
Qed.
End Callee.
