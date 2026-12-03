(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg RMalloc_iface RMallocTree RMallocRep SchedRepS ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres PSpPresStk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallInstS GzRheapLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDpostSeqP.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRpresLawsP.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzTsysLawsP.       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeep.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.                      
Open Scope Z_scope.

 
Abbreviation gzc_psegs := DPSImg.psegsS.                                     
Abbreviation gzc_SYS_B := AddrPS.d_fabsent.                                   
Abbreviation gzc_RHEAP := RMalloc_iface.RHEAP.                                
Abbreviation gzc_rpres := PSpPres.rpres.                                      
Abbreviation gzc_lbl_rel := LibBlkMap.lbl_rel.                                
Abbreviation gzc_sched_rep := (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj).  
Abbreviation gzc_sched_fp := SchedRepS.sched_fpS.                             
Abbreviation gzc_rauxv_ok := RMallocTree.rauxv_ok.                            
Abbreviation gzc_str_out F LA := (ArmStmtS.str_out F LA).                     
Abbreviation gzc_RATP := RMallocRep.RATP.                                     
Abbreviation gzc_prelro0 := ArmStmtS.prelro_cells0.                           
Abbreviation gzc_rclient := RMalloc_iface.rclient_addr.                       
Abbreviation gzc_bmap := LibBlkMap.bmap.                                      

 
Section GzCallConc.
Context {rc : runConstT}.
Lemma gzc_rheap_frame : @GzCallP.GZ_RHEAP_FRAME rc gzc_psegs gzc_RHEAP.
Proof. exact (@GzRheapLawsP.gz_rheap_frame_P rc). Qed.
Lemma gzc_rheap_below : @GzCallP.GZ_RHEAP_BELOW rc gzc_RHEAP.
Proof. exact (@GzRheapLawsP.gz_rheap_below_P rc). Qed.
Lemma gzc_rpres_stk : @GzCallP.GZ_RPRES_STK rc gzc_psegs gzc_rpres.
Proof. exact (@PSpPresStk.gz_rpres_stkP rc). Qed.
Lemma gzc_rauxv_frame : @GzCallP.GZ_RAUXV_FRAME rc gzc_psegs gzc_rauxv_ok.
Proof. exact (@GzRheapLawsP.gz_rauxv_frame_P rc). Qed.
Lemma gzc_sched_frame : GzCallP.GZ_SCHED_FRAME gzc_psegs gzc_sched_rep gzc_sched_fp.
Proof. exact GzCallInstS.gz_sched_frameS. Qed.
Lemma gzc_sched_below : @GzCallP.GZ_SCHED_BELOW rc gzc_sched_fp.
Proof. exact (@GzCallInstS.gz_sched_belowS rc). Qed.
Lemma gzc_prelro_frame : @GzCallP.GZ_PRELRO_FRAME rc gzc_psegs gzc_prelro0.
Proof. exact (@GzCallInstS.gz_prelro_frameS_arm rc). Qed.
 
Lemma gzc_prelro_hstore : @GzCallP.GZ_PRELRO_HSTORE rc gzc_psegs gzc_RHEAP gzc_prelro0.
Proof. exact (@GzCallInstS.gz_prelro_hstoreS rc). Qed.
Lemma gzc_rpres_trans : GzDpostSeqP.GZ_RPRES_TRANS gzc_rpres.
Proof. exact GzRpresLawsP.gz_rpres_trans_P. Qed.
Lemma gzc_rpres_weaken : GzDpostSeqP.GZ_RPRES_WEAKEN gzc_rpres.
Proof. exact GzRpresLawsP.gz_rpres_weaken_P. Qed.
Lemma gzc_rpres_list : GzDpostSeqP.GZ_RPRES_LIST gzc_rpres.
Proof. exact GzRpresLawsP.gz_rpres_list_P. Qed.
Lemma gzc_rpres_x : @GzCallP.GZ_RPRES_X rc gzc_psegs gzc_rpres.
Proof. exact (@GzRpresLawsP.gz_rpres_xP rc). Qed.
 
Lemma gzc_rheap_hstore : @GzCallP.GZ_RHEAP_HSTORE rc gzc_psegs gzc_RHEAP.
Proof. exact (@GzRheapLawsP.gz_rheap_hstore_P rc). Qed.
Lemma gzc_rauxv_hstore : @GzCallP.GZ_RAUXV_HSTORE rc gzc_psegs gzc_RHEAP gzc_rauxv_ok.
Proof. exact (@GzRheapLawsP.gz_rauxv_hstore_P rc). Qed.
Lemma gzc_heap_apart_xsys : GzCallP.GZ_HEAP_APART_XSYS gzc_SYS_B gzc_RHEAP gzc_sched_fp gzc_RATP.
Proof. exact GzRheapLawsP.gz_heap_apart_xsys_P. Qed.
 
Lemma gzc_rheap_tsys : @GzCallP.GZ_RHEAP_TSYS rc gzc_psegs gzc_SYS_B gzc_RHEAP gzc_RATP.
Proof. exact (@GzTsysLawsP.gz_rheap_tsys_P rc). Qed.
Lemma gzc_rauxv_tsys : @GzCallP.GZ_RAUXV_TSYS rc gzc_psegs gzc_SYS_B gzc_RHEAP gzc_rauxv_ok gzc_RATP.
Proof. exact (@GzTsysLawsP.gz_rauxv_tsys_P rc). Qed.
Lemma gzc_prelro_tsys : @GzCallP.GZ_PRELRO_TSYS rc gzc_psegs gzc_SYS_B gzc_RHEAP gzc_RATP gzc_prelro0.
Proof. exact (@GzTsysLawsP.gz_prelro_tsys_P rc). Qed.
Lemma gzc_sched_apart_tsys : GzCallP.GZ_SCHED_APART_TSYS gzc_SYS_B gzc_sched_fp gzc_RATP.
Proof. exact GzTsysLawsP.gz_sched_apart_tsys_P. Qed.
Lemma gzc_rpres_blk : GzCallP.GZ_RPRES_BLK gzc_psegs gzc_rpres.
Proof. exact GzRpresLawsP.gz_rpres_blkP. Qed.
Lemma gzc_sched_dstate : GzCallP.GZ_SCHED_DSTATE gzc_sched_rep.
Proof.
  intros m d d' H E1 E2 E3. exact (@SchedRepS.sched_repS_dstate DslZlibS.zt DslZlibS.zobj m d d' E1 E2 E3 H).
Qed.
 
Lemma gzc_tsys_below : @GzCallP.GZ_TSYS_BELOW rc gzc_SYS_B gzc_RATP.
Proof.
  intros a H. pose proof (@ATOP_lo rc) as HA. destruct H as [H|H].
  - pose proof (GzCallInstS.gz_sys_imageS a H) as I. lia.
  - pose proof (GzCallInstS.gz_errno_imageS a H) as I. lia.
Qed.
Lemma gzc_rheap_pos : GzCallP.GZ_RHEAP_POS gzc_RHEAP.
Proof. first [ exact (@GzRheapLawsP.gz_rheap_pos_P rc) | exact GzRheapLawsP.gz_rheap_pos_P ]. Qed.
 
Lemma gzc_prelro_rpres : GzCallP.GZ_PRELRO_RPRES gzc_SYS_B gzc_RHEAP gzc_rpres gzc_sched_fp gzc_RATP gzc_prelro0.
Proof. first [ exact (@GzRpresLawsP.gz_prelro_rpresP rc) | exact GzRpresLawsP.gz_prelro_rpresP ]. Qed.
Lemma gzc_rpres_client : GzCallP.GZ_RPRES_CLIENT gzc_psegs gzc_rpres gzc_rclient.
Proof. first [ exact (@GzRpresLawsP.gz_rpres_clientP rc) | exact GzRpresLawsP.gz_rpres_clientP ]. Qed.
Lemma gzc_rclient_above : GzCallP.GZ_RCLIENT_ABOVE gzc_rclient.
Proof. first [ exact (@GzRpresLawsP.gz_rclient_aboveP rc) | exact GzRpresLawsP.gz_rclient_aboveP ]. Qed.
Lemma gzc_rclient_mono : GzCallP.GZ_RCLIENT_MONO gzc_rclient.
Proof. first [ exact (@GzRpresLawsP.gz_rclient_monoP rc) | exact GzRpresLawsP.gz_rclient_monoP ]. Qed.
Lemma gzc_tls_client : GzCallP.GZ_TLS_CLIENT gzc_SYS_B gzc_sched_fp gzc_RATP gzc_rclient.
Proof. first [ exact (@GzRpresLawsP.gz_tls_clientP rc) | exact GzRpresLawsP.gz_tls_clientP ]. Qed.
 
Lemma gzc_rheap_disj : GzCallP.GZ_RHEAP_DISJ gzc_RHEAP.
Proof. first [ exact (@GzRheapLawsP.gz_rheap_disj_P rc) | exact GzRheapLawsP.gz_rheap_disj_P ]. Qed.
Lemma gzc_bmap_keep : GzCallP.GZ_BMAP_KEEP gzc_lbl_rel gzc_bmap.
Proof. exact LibBlkMapKeep.bmap_keep. Qed.
 
Lemma gzc_locale_rom : forall i, 0 <= i < 8 -> seg_rom gzc_psegs (Mem.wa (RMallocRep.RLIBC + 0x38 + 40 + i)) <> None.
Proof. first [ exact (@GzRpresLawsP.gz_locale_romP rc) | exact GzRpresLawsP.gz_locale_romP ]. Qed.
End GzCallConc.
