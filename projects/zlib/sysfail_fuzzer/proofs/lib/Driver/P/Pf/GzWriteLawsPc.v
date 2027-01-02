(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface GzCallConcP GzRepsC GzBmapLawsInstP GzRpresFreshP
  GzReadFrameP GzFpResultInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRclientSplitP GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWriteIfacePc.

Section GzWriteLawsPc.
  Context {rc : runConstT}.

  Lemma gzw_laws_c : @GzWriteIfacePc.Hnd.GZW_LAWS rc GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel
    GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
    GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzRepsC.gz_defrepC GzRepsC.gz_infrepC.
  Proof.
    exact ((conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_frame    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_below    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_frame    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_frame    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_below    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_stk    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_weaken    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_trans    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_list    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_client    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rclient_above    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rclient_mono    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzRclientSplitP.gz_rclient_splitP    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro_frame    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzRpresLawsP.gz_tls_belowP    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro_rpres    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_tls_client    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzRpresLawsP.gz_rheap_tls_P    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_hstore    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_hstore    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_x    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_heap_apart_xsys    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzRpresLawsP.gz_rpres_shiftP    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRpresFreshP.gz_rpres_restrictP    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRpresFreshP.gz_rclient_freshP    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap_In    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_bmap_keep    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsInstP.bmap_lookup_inst    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsInstP.rheap_nodup_P    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_disj    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_pos    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadFrameP.gz_defrepC_heap_frame    
      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadFrameP.gz_infrepC_heap_frame    
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzFpResultInstP.gz_fp_keep_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_disj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsInstP.rheap_nodup_P)    )))))))))))))))))))))))))))))))))).
  Qed.
End GzWriteLawsPc.
