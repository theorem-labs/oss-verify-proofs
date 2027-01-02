(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA RelroCellsAS NewStreamCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require NewStreamSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.

Theorem new_stream_call {rc : runConstT} (resv : list (Z * Z)) :
  NewStreamSiteAU.new_stream_siteA_r2_stmt resv LibRepFullA.librepFullA LibRepA.hpA AInstanceFSAU.AI_SA.
Proof.
  unfold NewStreamSiteAU.new_stream_siteA_r2_stmt.
  refine (NewStreamCallAU.new_stream_siteA resv LibRepFullA.librepFullA LibRepA.hpA
    AInstanceFSAU.AI_SA _ _ _ _ _ _ _ _ _ _ _).
  all: first [exact AsanCalleeF6a.asan_memset_run6aF_ok
             |exact (LibRepA.ll_arenaA _ _ LibRepFullA.lib_lawsA_full)
             |exact (LibRepA.ll_fa_readyA _ _ LibRepFullA.lib_lawsA_full)
             |exact RelroCellsAS.got_std_lawA_ok |exact RelroCellsAS.stdc_lawA_ok
             |CoreCallsAU.operation_frame |CoreCallsAU.operation_cell].
Qed.
