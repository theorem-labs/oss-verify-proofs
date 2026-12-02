(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap DslZlibS StrError GzReadM GzReadRun GzStateS GzEAKeepLoad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS GzCloseS DPSImg AddrPS RMalloc_iface SchedRepS RMallocTree
  RMallocRep GzCallConcP GzRdOpsP GzReadP GzReadPW2 GzRocDS GzqStmtPSK GzWriteSc GzPutStmtPS GzWriteDS LibRepP GzRepsC
  GzRheapLawsP GzReadFrameP GzZrPrem GzZrPremF RF_mallocE RF_freeE F_tramp_sys_close.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres ZtRepP ZtRepLawsP ZCurBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepCurDef_r2 LibRepCurDef_r2_proof SnprintfDynSL_proof
  strlen_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzDirectPfP Gz_writeProofP GzLookInstP Gz_initProofSP GzCompAtCPg
  GzErrorSpecDP GzZeroDBridgeP GzCompAtPBind GzCompBodyTopP GzDinitBridgeSP GzCloseRInstP_d1 GzCloseLeafP GzReadClose3P
  GzUngetcTopC GzPutsFwConcP.
Open Scope Z_scope.

 
#[local] Ltac arith :=
  pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.depths_values_P;
  pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.ticks_values_D;
  try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZINIT_TICKS_D,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZCOMP_TICKS_D in *;
  lia.
 
#[local] Ltac cmpc := vm_compute; first [ discriminate | (let H := fresh "H" in intro H; discriminate H) ].
 
#[local] Ltac closers := first
  [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_map_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_map_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_fp_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZCurBridgeP.SDC
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZCurBridgeP.SDCF
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRheapLawsP.gz_rheap_below_P
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadFrameP.gz_defrepC_heap_frame
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadFrameP.gz_infrepC_heap_frame
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_below
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzLookInstP.look_inst_P ].

Section WriteCallees.
  Context {rc : runConstT}.

   
  Lemma w_hcomp : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCompAtCP.zcomp_at5_c rc
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZCOMP_DEPTH_P OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZCOMP_TICKS_D.
  Proof.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompAtCPg.zcomp_at5_c_general.
    all: try exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompAtPBind.zinit_at5_P_closed.
    all: try exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompBodyTopP.zcomp_body_at5_c_ok rc 16576 1 ltac:(lia) ltac:(lia)).
    all: arith.
  Qed.

   
  Lemma w_hzero : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzZeroDBridgeP.ZZERO_D.
  Proof.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzZeroDBridgeP.gz_zero_stmtD_at
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZCOMP_DEPTH_P
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZINIT_DEPTH_P
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZINIT_TICKS_D).
    all: try exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompAtPBind.zcomp_at5_P.
    all: try exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompAtPBind.zinit_at5_P_closed.
    all: try exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzZrPremF.f2g8.
    all: try exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzZrPrem.want8.
    all: arith.
  Qed.

   
  Definition w_gze (so : Z -> Z -> Prop) :=
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzErrorSpecDP.gz_error_spec_s_stmtD_P rc
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.strlen_spec_r2_proof.strlen_spec_r2
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SnprintfDynSL_proof.snprintf_dyn_proofSL
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_freeE.rfree_spec_e so
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZERROR_DEPTH_P ltac:(cmpc).
End WriteCallees.

Lemma cl_lrc_cells : forall (rc : runConstT),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2.LibRepCur_def_cells_r2_stmt LIBP HPP.
Proof.
  intros rc.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2_proof.LibRepCur_def_cells_r2_ok.
  all: closers.
Qed.

Lemma cl_lrc_frame : forall (rc : runConstT),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2.LibRepCur_def_frame_r2_stmt LIBP HPP.
Proof.
  intros rc.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2_proof.LibRepCur_def_frame_r2_ok.
  all: closers.
Qed.

Lemma cl_gzclose_r : forall (rc : runConstT),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_r_spec_s_stmt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzclose_r
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap DR IR RH.
Proof.
  intros rc.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCloseRInstP_d1.gzclose_r_inst_d1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_tramp_sys_close.tramp_sys_close_spec).
Qed.

Lemma cl_gzclose_r_mis : forall (rc : runConstT),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_r_mis_spec_s_stmt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzclose_r DR IR RH.
Proof.
  intros rc.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCloseLeafP.gzclose_r_mis_spec_s DR IR RH).
Qed.

Lemma cl_gzclose_w_mis : forall (rc : runConstT),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_w_mis_spec_s_stmt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzclose_w DR IR RH.
Proof.
  intros rc.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCloseLeafP.gzclose_w_mis_spec_s DR IR RH).
Qed.

Lemma cl_gzread : forall (rc : runConstT),
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadPW2.gz_read_stmtPW2 rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_psegs
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_SYS_B OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_lbl_rel
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_fp
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RATP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rclient
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_bmap DR IR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gz_read
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZREAD_DEPTH_P.
Proof.
  intros rc.
  exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzReadClose3P.gz_read_PZ.
Qed.

Lemma cl_gzu : forall (rc : runConstT),
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRdOpsP.gzungetc_stmtWRK rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap DR IR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzungetc
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZUNGETC_DEPTH_P.
Proof.
  intros rc.
  exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzUngetcTopC.gzungetc_top_C.
Qed.

Lemma cl_gzd : forall (rc : runConstT),
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzqStmtPSK.gzdirect_stmtPSK rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap DR IR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZLOOK_DEPTH_P.
Proof.
  intros rc.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzDirectPfP.gzdirect_stmtPSK_proof.
  all: try closers.
  all: match goal with |- 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZLOOK_DEPTH_P => cmpc end.
Qed.

Lemma cl_gzw : forall (rc : runConstT),
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteSc.gzwrite_stmtPc rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr DR IR RH.
Proof.
  intros rc.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.Gz_writeProofP.gzwrite_proofPc.
  all: try exact w_hcomp.
  all: try exact w_hzero.
  all: try exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.Gz_initProofSP.gz_init_proofP rc
                    (fun _ _ => True) (fun _ _ _ _ => I) (@w_gze rc (fun _ _ => True))
                    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzDinitBridgeSP.dinit_gz_spec_zSP rc)).
  all: try exact (fun (a n : Z) (_ : 0 <= n) _ => I).
  all: exact (@w_gze rc (fun _ _ => True)).
Qed.

Lemma cl_gzfw : forall (rc : runConstT), forall (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.actxS)
      (LA : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.MallocBlocks.block),
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzPutStmtPS.gzfwrite_stmtPS rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_lbl_rel
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_fp
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_str_out F LA)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rclient OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_bmap DR IR
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZERROR_DEPTH_P.
Proof.
  intros rc.
  exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzPutsFwConcP.gzfwrite_stmtPS_concP.
Qed.

Lemma cl_gzputs : forall (rc : runConstT), forall (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.actxS)
      (LA : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.MallocBlocks.block),
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzPutStmtPS.gzputs_stmtPS rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_lbl_rel
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_fp
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_str_out F LA)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rclient OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_bmap DR IR
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZERROR_DEPTH_P 0.
Proof.
  intros rc.
  exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzPutsFwConcP.gzputs_stmtPS_concP.
Qed.
