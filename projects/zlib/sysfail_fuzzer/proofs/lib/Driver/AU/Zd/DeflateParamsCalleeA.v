(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ParamsDeflateHookA ZdParamsStmtA ZdDeflW4TopGA ZdParamsA14 ZdParamsAv0I.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require SmFk6a DeflInstWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FakeHeapAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHzPswU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiBsU.
Local Open Scope Z_scope.

Section Callee.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).

Theorem header_deflate hk :
  0 < ZRepA.hka_za hk < 2^64 -> 0 < ZRepA.hka_zf hk < 2^64 -> 0 <= ZRepA.hka_hdr hk ->
  ParamsDeflateHookA.deflate_hkGA AI hk.
Proof.
  apply (ZdDeflW4TopGA.deflate_hkGA_of AI).
  - intro fx. apply (DeflInstWA.deflate_run6agF_AIw AI).
    + intros L R st bs m heap. rewrite AInstanceFSAU.AI_SA_E in heap. exact (AInstanceFSAU.AHI_fake_geo L R st bs m heap).
    + apply Z.leb_le; reflexivity.
  - intro fx. rewrite AInstanceFSAU.AI_SA_E. exact SmFk6a.stack_malloc_run6aPFk_1.
  - exact FakeHeapAU.gzv_frel_SA.
Qed.

Theorem deflate_params : ZdParamsStmtA.deflateParams_stmtA AI.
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
