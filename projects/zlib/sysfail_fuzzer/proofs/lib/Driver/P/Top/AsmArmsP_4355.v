(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ProgD ZArmsModelS BudLift BlkLift KeepGzS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require KeepGzRdS KeepGzMiscS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS SSpFrame ArmStmtS LibRepP GzRepsC LawTsysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzBufferStmtP GzqStmtPS GzBufferLawsS GzHinvMsgP GzReadFrameP
  GzBufferWalkP GzCallP GzCallConcP RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP ZtRepLawsP ZtTfpS A_noteGO.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS hget0_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface F_vfprintf GzqLeafPf GzClearerrPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A43_proof S_A55_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require gzgets_siteP report_siteGPS report_siteGPS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzqStmtPSK GzRocDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg RMallocRep RMallocTree RMalloc_iface SchedRepS GzSetparamsS GzCloseS
  GzCloseHinvP TrampSysStmtS F_tramp_sysm_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf GzCompRunNoWf GzRunNoWf GzSetparamsRun GzSetparamsRunPf
  StrError LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
Open Scope Z_scope.

 
#[local] Ltac repkit := first
  [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_map_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_HA_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_map_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_HA_ok
  | exact asm_srep_inf_mono
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_fp_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_arena_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_cells_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_begin_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_t_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.tfp_t_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.hfp_tfp_ok ].

 
#[local] Ltac lawP X := first [ exact X | (hnf; intros; eapply X; first [eassumption | repkit])
                              | (eapply X; first [eassumption | repkit]) ].

 
#[local] Ltac gzckit := first
  [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_frame
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_below
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_stk
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_frame
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_frame
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_below
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro_frame
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro_hstore
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_trans
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_weaken
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_list
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_x
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_hstore
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_hstore
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_heap_apart_xsys
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_tsys
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_tsys
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro_tsys
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_apart_tsys
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_blk
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_dstate
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_tsys_below
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_pos
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro_rpres
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_disj
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_freeE.rfree_spec_e
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_zero_run_fine
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_comp_run_bufs
   
  | (let HR := fresh "HR" in let Hi := fresh "Hi" in let HX := fresh "HX" in let H := fresh "H" in
     intros ? ? ? ? HR Hi HX; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_heap_apart_xsys _ _ _ _ HR Hi);
     destruct HX as [[H|H]|H]; [left; exact H | right; left; exact H | right; right; exact H])
   
  | (lazymatch goal with |- ?x + 4 <= ?A =>
       let TB := fresh "TB" in pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_tsys_below as TB;
       cbv beta delta [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.GZ_TSYS_BELOW
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.gz_tsys] in TB;
       assert (x + 3 < A); [ apply TB; right; split; first [lia | (cbn; lia)] | lia ] end) ].

 
#[local] Ltac armk := lazymatch goal with
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_FRAME_lawS] =>
      lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_VM_lawS] =>
      lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_KINDS_lawS] =>
      lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_NZ_lawS] =>
      lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_SOME_lawS] =>
      lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_REFILE_GZ_lawS] =>
      lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_refile_gz_ok
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_ZTINV_lawS] =>
      lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_BLKS_lawS] =>
      lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LawTsysS.LR_TSYS_lawS] =>
      lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_tsys_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_iface.towrite_stmt =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.note_siteGS.note_siteGS_stmt =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.hget0_siteS.hget0_siteS_stmt =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.hget0_siteS_proof.hget0_siteS_proof
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS _ _ = _ => reflexivity
   
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.bud_keep _ _ _ _ _ _ _ _ _ 43%N =>
      (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzRdS.bud_keep_rdS; lia)
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkLift.blk_keep _ _ _ _ _ _ _ _ _ 43%N =>
      (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzRdS.blk_keep_rdS; lia)
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.bud_keep _ _ _ _ _ _ _ _ _ 55%N =>
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzMiscS.bud_keep_gz55S
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkLift.blk_keep _ _ _ _ _ _ _ _ _ 55%N =>
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzMiscS.blk_keep_gz55S
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.bud_keep] =>
      (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzS.bud_keep_gzS; reflexivity)
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkLift.blk_keep] =>
      (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzS.blk_keep_gzS; reflexivity)
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.GZ_DEFREP_HEAP_FRAME] =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadFrameP.gz_defrepC_heap_frame
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.GZ_INFREP_HEAP_FRAME] =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadFrameP.gz_infrepC_heap_frame
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBufferLawsS.GZ_HINV_WANT_lawS] => exact asm_hinv_want
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBufferStmtP.gzbuffer_stmtPS] =>
      first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBufferWalkP.gzbuffer_walk
            | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBufferWalkP.gzbuffer_walk ]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzqStmtPS.gzerror_stmtPS =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqLeafPf.gzerror_stmtPS_proof
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzqStmtPS.gzeof_stmtPS =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqLeafPf.gzeof_stmtPS_proof
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzqStmtPS.gzclearerr_stmtPS] =>
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzClearerrPf.gzclearerr_stmtPS_proof
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzHinvMsgP.GZ_HINV_ERRMSG] =>
      first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzHinvMsgP.gz_hinv_errmsgC
            | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzHinvMsgP.gz_hinv_errmsgC ]
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_FRAME_S_lawS] =>
      lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_s_ok
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_NONE_lawS] =>
      lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_none_ok
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_DROP_GZ_lawS] =>
      lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_drop_gz_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.gz_comp_run_L_stmt_nowf =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_L_nowf
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.gz_comp_run_bufs_stmt_nowf =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_bufs_nowf
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.gz_zero_run_fine_stmt_nowf =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_zero_run_fine_nowf
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmtS.tramp_sysm_nfds_stmtS =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_tramp_sysm_get.tramp_sysm_nfds_spec
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseHinvP.GZ_HINV_CLOSEOK] =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseHinvP.GZ_HINV_CLOSEOK_C
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzSetparamsRun.gzsetparams_run_mode_stmt =>
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzSetparamsRunPf.gzsetparams_run_mode
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_zero_run_fine
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_comp_run_bufs)
  | _ => first [ gzckit | repkit ]
  end.

 
#[local] Ltac errno_t :=
  let m := fresh "m" in let d := fresh "d" in let ps := fresh "ps" in let LA := fresh "LA" in let LBL := fresh "LBL" in
  let H := fresh "H" in let LZ := fresh "LZ" in let Z := fresh "Z" in
  intros m d ps LA LBL H;
  assert (LZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_ZTINV_lawS LIBP)
    by (lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok);
  pose proof (LZ m d ps LA LBL H) as Z;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv in Z;
  destruct Z as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Z); exact Z.

Section ArmsP4355.
  Context {rc : runConstT}.

   
   
  Hypothesis H_GZS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.gzgets_siteP.gzgets_siteP_stmt.
   
  Hypothesis H_GZD : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzqStmtPSK.gzdirect_stmtPSK rc
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap DR IR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZLOOK_DEPTH_P.

   
  #[local] Ltac armd := lazymatch goal with
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.gzgets_siteP.gzgets_siteP_stmt] => exact H_GZS
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzqStmtPSK.gzdirect_stmtPSK] => exact H_GZD
    | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.report_siteGPS.report_siteGPS_stmt =>
        exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.report_siteGPS_proof.report_siteGPS_proof
    | _ => first [ armk | errno_t ]
    end.

  Lemma arm_43_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 43%N.
  Proof using H_GZS.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A43_proof.S_A43_proof rc ZS KD KI KG SD SI SG SF LIBP HPP).
    all: try armd.
    all: try armd.
  Qed.

  Lemma arm_55_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 55%N.
  Proof using H_GZD.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A55_proof.S_A55_proof rc ZS KD KI KG SD SI SG SF LIBP HPP).
    all: try armd.
    all: try armd.
  Qed.
End ArmsP4355.
