(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA RelroCellsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require CurrentStringSiteA CurrentStringCallA.

#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation LR := LibRepFullA.librepFullA.
#[local] Abbreviation HP := LibRepA.hpA.

Section Call.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Local Ltac covered := apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
Definition framed librep frame vm arena :=
  CurrentStringCallA.cstr_siteSA resv librep HP AI frame vm arena GlobalShadowAU.gs_frame_AI_SA
    ltac:(covered) ltac:(covered) RelroCellsAS.got_std_lawA_ok RelroCellsAS.stdc_lawA_ok
    ltac:(covered) ltac:(covered) ltac:(covered) ltac:(covered) ltac:(covered) ltac:(covered).

Lemma call : CurrentStringSiteA.cstr_siteSA_stmt resv LR HP AI.
Proof.
  apply framed; first [exact (LibRepA.ll_frameA _ _ LibRepFullA.lib_lawsA_full)
                     |exact (LibRepA.ll_vmA _ _ LibRepFullA.lib_lawsA_full)
                     |exact (LibRepA.ll_arenaA _ _ LibRepFullA.lib_lawsA_full)].
Qed.
End Call.
