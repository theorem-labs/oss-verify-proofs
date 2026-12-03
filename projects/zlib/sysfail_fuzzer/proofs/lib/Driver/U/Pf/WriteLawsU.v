(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRpresFreshU GzReadFrameHU GzFpResultU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRclientSplitU GzRpresLawsU.
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface GzBmapLawsInstP GzRpresFreshP GzFpResultInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzReadFrameU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRclientSplitP GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require WriteStateU.

Section WriteLawsU.
  Context {rc : runConstT}.

  Lemma gzw_laws_c : @WriteStateU.Hnd.GZW_LAWS rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
    GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
    GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Proof.
    exact ((conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rheap_frameU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rheap_belowU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rauxv_frameU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_sched_frameU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_sched_belowU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rpres_stkU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rpres_weakenU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rpres_transU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rpres_listU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rpres_clientU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rclient_aboveU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rclient_monoU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzRclientSplitU.gz_rclient_splitU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_prelro_frameU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzRpresLawsU.gz_tls_belowU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_prelro_rpresU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_tls_clientU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzRpresLawsU.gz_rheap_tls_U
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rheap_hstoreU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rauxv_hstoreU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rpres_xU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_heap_apart_xsysU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzRpresLawsU.gz_rpres_shiftU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRpresFreshU.gz_rpres_restrictU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRpresFreshU.gz_rclient_freshU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap_In
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_bmap_keepU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsInstP.bmap_lookup_inst
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsInstP.rheap_nodup_U
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rheap_disjU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.gzc_rheap_posU
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzReadFrameHU.gz_defrepC_heap_frame
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzReadFrameHU.gz_infrepC_heap_frame
      GzFpResultU.gz_fp_keepU   )))))))))))))))))))))))))))))))))).
  Qed.
End WriteLawsU.
