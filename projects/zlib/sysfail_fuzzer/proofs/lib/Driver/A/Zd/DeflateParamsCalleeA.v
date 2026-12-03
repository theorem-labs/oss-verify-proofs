(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflW4A ZdParamsStmtSA ZdDeflW4TopGA ZdParamsA14 ZdParamsAv0I.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require SmFk6a DeflInstWSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFkwrInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHzPswU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiBsU.
Local Open Scope Z_scope.

Section Callee.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSA.AI_SA rc).

Theorem header_deflate hk :
  0 < ZRepA.hka_za hk < 2^64 -> 0 < ZRepA.hka_zf hk < 2^64 -> 0 <= ZRepA.hka_hdr hk ->
  ZdDeflW4A.deflate_hkGA AI hk.
Proof.
  apply (ZdDeflW4TopGA.deflate_hkGA_of AI).
  - exact DeflInstWSA.deflate_run6agF_AIw_SA.
  - intro fx. rewrite AInstanceFSA.AI_SA_E. exact SmFk6a.stack_malloc_run6aPFk_1.
  - exact GzFkwrInstSA.gzv_frel_SA.
Qed.

Theorem deflate_params : ZdParamsStmtSA.deflateParams_stmtSA AI.
Proof.
  apply ZdParamsA14.deflateParams_stmtA_ok.
  - apply header_deflate.
    + split; apply Z.ltb_lt; reflexivity.
    + split; apply Z.ltb_lt; reflexivity.
    + apply Z.leb_le; reflexivity.
  - intros m L HA pv z ds (normalized & _ & _ & _ & _ & _ & rdi).
    exact (ZdRdiBsU.bsroom_rdi ds z rdi).
  - exact ZdParamsAv0I.av0_paI.
  - exact ZdHzPswU.rdi_params_switch14.
Qed.
End Callee.
