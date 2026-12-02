(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunNoWf GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillPendCS ZKillPendGzS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require blk_deflate_gm_r2 blk_deflate_gm_r2_proofS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiPostTPU ZdRdiRkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU ZdRdiPostU ZdHzPswU ZdRdiSdStmtU ZdRdiSdU ZdDeqCopy14U
  ZdRdiCopy14U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS LibRepP GzCloseS RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdLawsP ZdDeflUnionP ZdPblSmallP ZdParamsP ZdCopyClosedP
  ZdCopyClosedPE ZdLib3DPok.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiLawsP ZiInit2PE ZiInitPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP ZtRepLawsP ZtTfpS ZdStmt2DP ZdStmt2DPE ZiStmt2DPE ZdKillP ZiKillP
  AmKillGzX LibRepNoWin13.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCloseTopP_c.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require dcopy_call_siteS dcopy_call_siteS_proof deflate_push_siteOS
  deflate_push_siteO_r2_proofS deflateReset_siteOS deflateReset_siteOS_proof inflateInit2_siteOS inflateInit2_siteOS_proof
  inflateInit__siteOS inflateInit__siteOS_proof deflateSetDictionary_siteOS.
Open Scope Z_scope.

 
#[local] Ltac hd t := lazymatch t with ?f _ => hd f | _ => t end.

 
#[local] Ltac repkit := first
  [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_map_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_map_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_fp_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_arena_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_t_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.tfp_t_ok ].

 
#[local] Ltac law1 X := first [ exact X | (hnf; intros; eapply X; first [eassumption | repkit])
                              | (eapply X; first [eassumption | repkit]) ].

 
#[local] Ltac kleaf rc := first
  [ repkit
  | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCloseTopP_c.gzclose_top_c rc)
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_L_nowf
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_bufs_nowf
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_zero_run_fine_nowf
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof ].

 
#[local] Ltac kk rc := first
  [ kleaf rc
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendCS.zkillD_def_pend_okT
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendCS.zkillD_inf_pend_okT
  | (let nb := fresh "nb" in let g := fresh "g" in let OK := fresh "OK" in let FA := fresh "FA" in
     intros nb g OK FA;
     exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendGzS.zkillD_gz_pend_okT_on nb
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf g OK FA))
  | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdKillP.kill_def_P_ok; kleaf rc)
  | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiKillP.kill_inf_P_ok; kleaf rc)
  | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.AmKillGzX.am_kill_gzx; kleaf rc) ].

 
#[local] Ltac zrow := lazymatch goal with |- ?G => let h := hd G in lazymatch h with
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdDeflUnionP.pbl_small0_stmtP =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdPblSmallP.pbl_small0_P
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdDeflUnionP.pbl_smallG_stmtP =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdPblSmallP.pbl_smallG_P
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiStmtU.rdi_apisU =>
      exact (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiPostTPU.rdi_tune
            (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiPostU.rdi_sethdr
            (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiRkU.rdi_resetkeep
            (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiRkU.rdi_reset
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiPostTPU.rdi_prime))))
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdHzPswU.RDI_PARAMS_SWITCH14 =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdHzPswU.rdi_params_switch14
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdParamsP.gsn_stmtP =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdParamsP.gsn_okP
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiSdStmtU.RDI_SETDICT =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiSdU.rdi_setdict
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdCopyClosedP.DEQ_DC14_row =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqCopy14U.deqs_flip_dcpy14
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdCopyClosedP.RDI_DC14_row =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiCopy14U.rdi_dcpy14
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdCopyClosedP.PH_DEQ_row =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqCopy14U.ph_of_deqs_flip
  end end.



#[local] Ltac sk rc := lazymatch goal with |- ?G => let h := hd G in lazymatch h with
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DPE.deflateCopy_stmtP_e =>
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdCopyClosedPE.copy_closedP_e rc
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqCopy14U.deqs_flip_dcpy14
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiCopy14U.rdi_dcpy14
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqCopy14U.ph_of_deqs_flip)
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmt2DPE.inflateInit2_stmtP_e =>
      exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInit2PE.init2_P_e_ok rc
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof)
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmt2DPE.inflateInit__stmtP_e =>
      exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInitPE.init__P_e_ok rc)
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zd_lib2DP =>
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLib3DPok.zd_lib3DP_ok; zrow
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateSetDictionary_siteOS.SREP_DEF_RDI_S =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.LibRepNoWin13.srep_def_rdi_P
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.blk_deflate_gm_r2.blk_deflate_gm_r2_stmt =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.blk_deflate_gm_r2_proofS.blk_deflate_gm_r2_proofS
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_FRAME_lawS =>
      law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_SLOT_DEF_lawS =>
      law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_def_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_BLKS_lawS =>
      law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_ZTINV_lawS =>
      law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_SOME_lawS =>
      law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_NZ_lawS =>
      law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_ZSTRM_lawS =>
      law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok
  | _ => kk rc
  end end.

Lemma st_dc : forall (rc : runConstT),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.dcopy_call_siteS.dcopy_call_siteS_stmt KD KI KG DR IR RH WH LIBP HPP.
Proof.
  intros rc.
  eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.dcopy_call_siteS_proof.dcopy_call_siteS_proof rc).
  all: sk rc.
Qed.

Lemma st_dpush : forall (rc : runConstT),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflate_push_siteOS.deflate_push_siteOS_stmt LIBP HPP SDEF.
Proof.
  intros rc.
  eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflate_push_siteO_r2_proofS.deflate_push_siteO_r2_proofS rc).
  all: sk rc.
Qed.

Lemma st_dres : forall (rc : runConstT),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateReset_siteOS.deflateReset_siteOS_body LIBP HPP.
Proof.
  intros rc.
  refine (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateReset_siteOS_proof.deflateReset_siteOS_proof rc LIBP HPP SDEF TREP _ _ _ _ _ _ _ _).
  all: sk rc.
Qed.

Lemma st_init2 : forall (rc : runConstT),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflateInit2_siteOS.inflateInit2_siteOS_stmt KD KI KG DR IR RH WH LIBP HPP.
Proof.
  intros rc.
  eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflateInit2_siteOS_proof.inflateInit2_siteOS_proof rc).
  all: sk rc.
Qed.

Lemma st_init_ : forall (rc : runConstT),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflateInit__siteOS.inflateInit__siteOS_stmt KD KI KG DR IR RH WH LIBP HPP.
Proof.
  intros rc.
  eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflateInit__siteOS_proof.inflateInit__siteOS_proof rc).
  all: sk rc.
Qed.
