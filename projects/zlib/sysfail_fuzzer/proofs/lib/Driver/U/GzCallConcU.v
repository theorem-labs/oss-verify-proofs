(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg RMalloc_iface RMallocTree RMallocRep SchedRepSU ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres USpPresStk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallInstSU GzRheapLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDpostSeqP.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzTsysLawsU.       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeep.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.                      
Open Scope Z_scope.

 
Abbreviation gzc_psegsU := DUSImg.psegsUS.                                    
Abbreviation gzc_SYS_BU := AddrUS.d_fabsent.                                  
Abbreviation gzc_RHEAPU := RMalloc_iface.RHEAP.                               
Abbreviation gzc_rpresU := USpPres.rpres.                                     
Abbreviation gzc_lbl_relU := LibBlkMap.lbl_rel.                               
Abbreviation gzc_sched_repU := (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).  
Abbreviation gzc_sched_fpU := SchedRepSU.sched_fpSU.                          
Abbreviation gzc_rauxv_okU := RMallocTree.rauxv_ok.                           
Abbreviation gzc_str_outU F LA := (ArmStmtSU.str_outSU F LA).                 
Abbreviation gzc_RATPU := RMallocRep.RATP.                                    
Abbreviation gzc_prelro0U := ArmStmtSU.prelro_cells0.                         
Abbreviation gzc_rclientU := RMalloc_iface.rclient_addr.                      
Abbreviation gzc_bmapU := LibBlkMap.bmap.                                     

 
Section GzCallConcU.
Context {rc : runConstT}.
Lemma gzc_rheap_frameU : @GzCallP.GZ_RHEAP_FRAME rc gzc_psegsU gzc_RHEAPU.
Proof. exact (@GzRheapLawsU.gz_rheap_frame_U rc). Qed.
Lemma gzc_rheap_belowU : @GzCallP.GZ_RHEAP_BELOW rc gzc_RHEAPU.
Proof. exact (@GzRheapLawsU.gz_rheap_below_U rc). Qed.
Lemma gzc_rpres_stkU : @GzCallP.GZ_RPRES_STK rc gzc_psegsU gzc_rpresU.
Proof. exact (@USpPresStk.gz_rpres_stkU rc). Qed.
Lemma gzc_rauxv_frameU : @GzCallP.GZ_RAUXV_FRAME rc gzc_psegsU gzc_rauxv_okU.
Proof. exact (@GzRheapLawsU.gz_rauxv_frame_U rc). Qed.
Lemma gzc_sched_frameU : GzCallP.GZ_SCHED_FRAME gzc_psegsU gzc_sched_repU gzc_sched_fpU.
Proof. exact GzCallInstSU.gz_sched_frameSU. Qed.
Lemma gzc_sched_belowU : @GzCallP.GZ_SCHED_BELOW rc gzc_sched_fpU.
Proof. exact (@GzCallInstSU.gz_sched_belowSU rc). Qed.
Lemma gzc_prelro_frameU : @GzCallP.GZ_PRELRO_FRAME rc gzc_psegsU gzc_prelro0U.
Proof. exact (@GzCallInstSU.gz_prelro_frameSU_arm rc). Qed.
 
Lemma gzc_prelro_hstoreU : @GzCallP.GZ_PRELRO_HSTORE rc gzc_psegsU gzc_RHEAPU gzc_prelro0U.
Proof. exact (@GzCallInstSU.gz_prelro_hstoreSU rc). Qed.
Lemma gzc_rpres_transU : GzDpostSeqP.GZ_RPRES_TRANS gzc_rpresU.
Proof. exact GzRpresLawsU.gz_rpres_trans_U. Qed.
Lemma gzc_rpres_weakenU : GzDpostSeqP.GZ_RPRES_WEAKEN gzc_rpresU.
Proof. exact GzRpresLawsU.gz_rpres_weaken_U. Qed.
Lemma gzc_rpres_listU : GzDpostSeqP.GZ_RPRES_LIST gzc_rpresU.
Proof. exact GzRpresLawsU.gz_rpres_list_U. Qed.
Lemma gzc_rpres_xU : @GzCallP.GZ_RPRES_X rc gzc_psegsU gzc_rpresU.
Proof. exact (@GzRpresLawsU.gz_rpres_xU rc). Qed.
Lemma gzc_rheap_hstoreU : @GzCallP.GZ_RHEAP_HSTORE rc gzc_psegsU gzc_RHEAPU.
Proof. exact (@GzRheapLawsU.gz_rheap_hstore_U rc). Qed.
Lemma gzc_rauxv_hstoreU : @GzCallP.GZ_RAUXV_HSTORE rc gzc_psegsU gzc_RHEAPU gzc_rauxv_okU.
Proof. exact (@GzRheapLawsU.gz_rauxv_hstore_U rc). Qed.
Lemma gzc_heap_apart_xsysU : GzCallP.GZ_HEAP_APART_XSYS gzc_SYS_BU gzc_RHEAPU gzc_sched_fpU gzc_RATPU.
Proof. exact GzRheapLawsU.gz_heap_apart_xsys_U. Qed.
 
Lemma gzc_rheap_tsysU : @GzCallP.GZ_RHEAP_TSYS rc gzc_psegsU gzc_SYS_BU gzc_RHEAPU gzc_RATPU.
Proof. exact (@GzTsysLawsU.gz_rheap_tsys_U rc). Qed.
Lemma gzc_rauxv_tsysU : @GzCallP.GZ_RAUXV_TSYS rc gzc_psegsU gzc_SYS_BU gzc_RHEAPU gzc_rauxv_okU gzc_RATPU.
Proof. exact (@GzTsysLawsU.gz_rauxv_tsys_U rc). Qed.
Lemma gzc_prelro_tsysU : @GzCallP.GZ_PRELRO_TSYS rc gzc_psegsU gzc_SYS_BU gzc_RHEAPU gzc_RATPU gzc_prelro0U.
Proof. exact (@GzTsysLawsU.gz_prelro_tsys_U rc). Qed.
Lemma gzc_sched_apart_tsysU : GzCallP.GZ_SCHED_APART_TSYS gzc_SYS_BU gzc_sched_fpU gzc_RATPU.
Proof. exact GzTsysLawsU.gz_sched_apart_tsys_U. Qed.
Lemma gzc_rpres_blkU : GzCallP.GZ_RPRES_BLK gzc_psegsU gzc_rpresU.
Proof. exact GzRpresLawsU.gz_rpres_blkU. Qed.
Lemma gzc_sched_dstateU : GzCallP.GZ_SCHED_DSTATE gzc_sched_repU.
Proof.
  intros m d d' H E1 E2 E3. exact (@SchedRepSU.sched_repSU_dstate DslZlibS.zt DslZlibS.zobj m d d' E1 E2 E3 H).
Qed.
 
Lemma gzc_tsys_belowU : @GzCallP.GZ_TSYS_BELOW rc gzc_SYS_BU gzc_RATPU.
Proof.
  intros a H. pose proof (@ATOP_lo rc) as HA. destruct H as [H|H].
  - pose proof (GzCallInstSU.gz_sys_imageSU a H) as I. lia.
  - pose proof (GzCallInstSU.gz_errno_imageSU a H) as I. lia.
Qed.
Lemma gzc_rheap_posU : GzCallP.GZ_RHEAP_POS gzc_RHEAPU.
Proof. first [ exact (@GzRheapLawsU.gz_rheap_pos_U rc) | exact GzRheapLawsU.gz_rheap_pos_U ]. Qed.
 
Lemma gzc_prelro_rpresU : GzCallP.GZ_PRELRO_RPRES gzc_SYS_BU gzc_RHEAPU gzc_rpresU gzc_sched_fpU gzc_RATPU gzc_prelro0U.
Proof. first [ exact (@GzRpresLawsU.gz_prelro_rpresU rc) | exact GzRpresLawsU.gz_prelro_rpresU ]. Qed.
Lemma gzc_rpres_clientU : GzCallP.GZ_RPRES_CLIENT gzc_psegsU gzc_rpresU gzc_rclientU.
Proof. first [ exact (@GzRpresLawsU.gz_rpres_clientU rc) | exact GzRpresLawsU.gz_rpres_clientU ]. Qed.
Lemma gzc_rclient_aboveU : GzCallP.GZ_RCLIENT_ABOVE gzc_rclientU.
Proof. first [ exact (@GzRpresLawsU.gz_rclient_aboveU rc) | exact GzRpresLawsU.gz_rclient_aboveU ]. Qed.
Lemma gzc_rclient_monoU : GzCallP.GZ_RCLIENT_MONO gzc_rclientU.
Proof. first [ exact (@GzRpresLawsU.gz_rclient_monoU rc) | exact GzRpresLawsU.gz_rclient_monoU ]. Qed.
Lemma gzc_tls_clientU : GzCallP.GZ_TLS_CLIENT gzc_SYS_BU gzc_sched_fpU gzc_RATPU gzc_rclientU.
Proof. first [ exact (@GzRpresLawsU.gz_tls_clientU rc) | exact GzRpresLawsU.gz_tls_clientU ]. Qed.
 
Lemma gzc_rheap_disjU : GzCallP.GZ_RHEAP_DISJ gzc_RHEAPU.
Proof. first [ exact (@GzRheapLawsU.gz_rheap_disj_U rc) | exact GzRheapLawsU.gz_rheap_disj_U ]. Qed.
Lemma gzc_bmap_keepU : GzCallP.GZ_BMAP_KEEP gzc_lbl_relU gzc_bmapU.
Proof. exact LibBlkMapKeep.bmap_keep. Qed.
 
Lemma gzc_locale_romU : forall i, 0 <= i < 8 -> seg_rom gzc_psegsU (Mem.wa (RMallocRep.RLIBC + 0x38 + 40 + i)) <> None.
Proof. first [ exact (@GzRpresLawsU.gz_locale_romU rc) | exact GzRpresLawsU.gz_locale_romU ]. Qed.
End GzCallConcU.
