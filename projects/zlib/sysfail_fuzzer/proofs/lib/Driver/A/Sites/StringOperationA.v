(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA RelroCellsAS AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA GlobalShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require CurrentStringSiteA CurrentStringCallA.

#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation LR := LibRepFullA.librepFullA.
#[local] Abbreviation HP := LibRepA.hpA.

Section Call.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Local Ltac covered := apply AciRowsSA.covb_ok; vm_compute; reflexivity.
Definition framed librep frame vm arena :=
  CurrentStringCallA.cstr_siteSA resv librep HP AI frame vm arena GlobalShadowA.gs_frame_AI_SA
    ltac:(covered) ltac:(covered) RelroCellsAS.got_std_lawA_ok RelroCellsAS.stdc_lawA_ok
    ltac:(covered) ltac:(covered) ltac:(covered) ltac:(covered) ltac:(covered) ltac:(covered).

Lemma call : CurrentStringSiteA.cstr_siteSA_stmt resv LR HP AI.
Proof.
  apply framed; first [exact (LibRepA.ll_frameA _ _ LibRepFullA.lib_lawsA_full)
                     |exact (LibRepA.ll_vmA _ _ LibRepFullA.lib_lawsA_full)
                     |exact (LibRepA.ll_arenaA _ _ LibRepFullA.lib_lawsA_full)].
Qed.
End Call.
