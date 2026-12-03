(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap GzCompRunNoWf GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift KeepGzS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS LibRepP GzRepsC GzCloseS DPSImg AddrPS SchedRepS RMalloc_iface
  RMallocTree RMallocRep RF_free_spec GzRocDS GzCallConcP GzOpenWrapSB TrampSysStmtS F_tramp_sysm_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepLawsP ZtTfpS PSpPres A_noteGDO ZdKillP ZiKillP AmKillGzX
  LR_FD_RANGE_lawS LR_FD_RANGE_P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require gzopen_siteOS gzdopen_siteOS gzopen_siteOS_proof gzdopen_siteOS_proof
  note_siteGDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A35_proof S_A36_proof GzDopenTopP GzDopenConcP GzOpenTopP.
Open Scope Z_scope.

 
#[local] Ltac repkit := first
  [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_map_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_HA_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_map_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_HA_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_fp_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_arena_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_cells_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_begin_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_t_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.tfp_t_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.hfp_tfp_ok ].
 
#[local] Ltac law1 X := first [ exact X | (hnf; intros; eapply X; first [eassumption | repkit])
                              | (eapply X; first [eassumption | repkit]) ].
 
#[local] Ltac hd t := lazymatch t with ?f _ => hd f | _ => t end.

 
Lemma asm_d35_le : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZOPEN_DEPTH_P <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S.
Proof. split; vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.
Lemma asm_d35_nn : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZOPEN_DEPTH_P.
Proof. vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.
Lemma asm_d36_le : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzDopenConcP.GZDOPEN_STACK_P <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S.
Proof. split; vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.
Lemma asm_d36_nn : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzDopenConcP.GZDOPEN_STACK_P.
Proof. vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.



Definition H_GZOPEN_T {rc : runConstT} : Prop :=
  forall (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.actxS) (LA : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.MallocBlocks.block),
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzOpenWrapSB.gzopen_spec_s_stmtB rc
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_SYS_B OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_lbl_rel
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_fp
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_str_out F LA)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rclient OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_bmap
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZOPEN_DEPTH_P.

Section ArmsP3536.
  Context {rc : runConstT}.
   
  Hypothesis H_GZCLOSE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_spec_s_stmt
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzclose
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC.

   
  #[local] Ltac sitek := first
    [ repkit
    | exact asm_d35_nn | exact asm_d36_nn
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf
    | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdKillP.kill_def_P_ok;
         first [ repkit | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof ])
    | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiKillP.kill_inf_P_ok;
         first [ repkit | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof ])
    | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.AmKillGzX.am_kill_gzx;
         first [ repkit | exact H_GZCLOSE
               | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_L_nowf
               | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_bufs_nowf
               | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_zero_run_fine_nowf ]) ].
   
  #[local] Ltac opc := eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.gzopen_siteOS_proof.gzopen_siteOS_proof rc
                                 SDEF SINF TREP TFP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZOPEN_DEPTH_P);
    first [ exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzOpenTopP.gzopen_spec_s_Ptop rc) | sitek ].
   
  #[local] Ltac dopc := eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.gzdopen_siteOS_proof.gzdopen_siteOS_proof rc
                                  SDEF SINF TREP TFP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzDopenConcP.GZDOPEN_STACK_P);
    first [ exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzDopenTopP.gzdopen_spec_s_Ptop rc) | sitek ].
   
  #[local] Ltac d3536 := lazymatch goal with |- ?G =>
    let h := hd G in
    lazymatch h with
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_FRAME_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_VM_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_KINDS_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_NZ_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_NONE_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_none_ok
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_SOME_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_ARENA_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_arena_ok
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_FRAME_S_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_s_ok
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_ZTINV_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.LR_FD_RANGE_lawS.LR_FD_RANGE_lawS =>
        law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.LR_FD_RANGE_P.lr_fd_range_ok
    | @eq => reflexivity
    | @and => first [ exact asm_d35_le | exact asm_d36_le ]
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.bud_keep =>
        first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzS.bud_keep_gzS SCP SD SI SG SF 35%N eq_refl)
              | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzS.bud_keep_gzS SCP SD SI SG SF 36%N eq_refl) ]
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkLift.blk_keep =>
        first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzS.blk_keep_gzS SCP SD SI SG SF 35%N eq_refl)
              | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzS.blk_keep_gzS SCP SD SI SG SF 36%N eq_refl) ]
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.gzopen_siteOS.gzopen_siteOS_stmt => opc
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.gzdopen_siteOS.gzdopen_siteOS_stmt => dopc
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.note_siteGDS.note_siteGDS_stmt =>
        exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGDO.note_siteGDS_proof
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmtS.tramp_sysm_nfds_stmtS =>
        exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_tramp_sysm_get.tramp_sysm_nfds_spec
    end end.

   
  Lemma arm_35_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 35%N.
  Proof.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A35_proof.S_A35_proof rc ZS KD KI KG SD SI SG SF LIBP HPP)
      with (GZOPEN_STACK_S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZOPEN_DEPTH_P).
    all: d3536.
  Qed.

   
  Lemma arm_36_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 36%N.
  Proof.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A36_proof.S_A36_proof rc ZS KD KI KG SD SI SG SF LIBP HPP)
      with (GZDOPEN_STACK_S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzDopenConcP.GZDOPEN_STACK_P).
    all: d3536.
  Qed.
End ArmsP3536.
