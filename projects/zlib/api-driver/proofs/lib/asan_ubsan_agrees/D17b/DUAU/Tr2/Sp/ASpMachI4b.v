(*                         (claim             ,                   ; I1 of the r2 AU instance layer, split to me from            
             by            's offer          ). EDITION 2 of D17b/DUAU/Tr2/Sp/ASpMachI4b.v (supersedes ed.1         ). PROVISIONAL
   (    , a library text: over     byte copies of PUBLISHED AU texts, listed in the INDEX row). THE AU arms 10 .. 18 at THE instance,
   in the form of            's AU ASpMachI4a ed.1 (        ; the A twin is          's A ASpMachI4b ed.1         ).
   STUBS: 2
   STUB LIST: PS_deflateInit2_stmtA PS_deflate_push_siteA_r2
   - Wired arms: 10 .. 18 (ALL). Each is the row's Seg/AU_Akk.AU_Akk_stmt, proved by the row's own top Pf/AU_Akk_proof (its last
     Theorem AU_Akk_proof; arm 10 =          's AU_A10_proof 32b95bd8), whose Section premises close at the instance: Zk by
     reflexivity (the     's        wiring rule); the keep facts (bkI); KEEP through A_ksiteL.keep_siteA_of_C with
     ASpMachKC.KEEPC_I; HookCiInstA.hook_ciA_drv; RTSL; HSITE by          's hset_siteA_r2_proof_ed1; deflateSetHeader by
     ZdSetHeaderA3; the published / placed site proofs of these rows (deflateBound, deflateReset, stage, inflateGetDictionary,
     igethdr, keep_cur_defA, note_counters, hset munch, inflateSetDictionary); then the AU ASpMachTac.discJ (ed.1 5381e929), which
     meets the instance facts (factsI: ASpMachI4a's 17 + 17 here) and the stubs in the context by eassumption. One closing sentence
     per goal (   ), then `all: closeA.`.
   - ED.2 against ed.1: arm 10 wired (ST_AU_A10 gone), with          's Sp/GlobShzImg3A rows GS_FL10_I / GS_RC10_I posed in
     arm 10 ONLY (their shape `forall m, GSZ m -> ..` would be a candidate at every GSZ goal of the other arms); PS_inflateReset_stmtA
     / PS_inflateReset2_stmtA gone (         's Zi/A_irwA.irw_A          / Zi/A_ir2wA.ir2w_A          in factsI);
     PS_deflateBound_stmtA gone (the placed                           in factsI); PS_dcopy_call_site_r2 gone: arm 12 eapplies
              's AU_A12_proof ED.3         , whose ONE changed premise (DC := Sites/dcopy_call_site_r2R,                    ) closes
     by          's dcopy_call_site_r2R_proof e70ee6a1 at the anchor values of          's AU Zd/A_dcInstC ED.2 764ad3e0 (dcR:
     deflateCopy_AI_closed, tkD 5, A_dcMidC.DC_STACK_C, A_dcTopC.TRS_DC;            's route (a),       ;       's      build of
     ed.1 failed at arm 12 over ED.3); every arm opens with `Proof using rc RESV <its stubs>` (the     's        pin);
     ErrMsgsTopA.errmsgs_topA in factsI (arm 10's
     errmsgs law); NEW stub PS_deflate_push_siteA_r2 (arm 10's push site;                             ; typed word for word at
     the placed                                                       , checked by a build; its AU proof is          's route,
     the deflate_push site proof's            row).
   - PS stubs: a premise of a wired top (first level) or of a placed / published site proof it calls (second level) whose AU proof
     is NOT placed at the round (first level) or not published (second level), typed at the instance; one shared stub per statement
     (           's     list d4          and                ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsModel.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA A_d2wStmt A_dbStmt ZdStmt2A ZdSetHeaderA3 A_dbA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA A_i1wStmt A_i2wStmt A_irwStmt A_igdwStmt A_ighStmt A_i2wA A_igdwA A_ighA A_irwA A_ir2wA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeF6a AsanCalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobRelroHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DslSpec Require BudConcA BlkConcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP GlobShzTopA ASpMachI HookCiInstA A_ksiteL ASpMachKC A_hclearA A_killXS MsgsTopTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpMachI3 ASpMachTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4a A_fkshwI A14QLawsI.   (* the instance facts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzImg3A ErrMsgsTopA ErrMsgsA A_kcurDS A_kcurDA.   (* arm 10 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require hset_siteA_r2 hset_siteA_r2_munch hset_siteA_r2_munch_proof note_siteA_r2 want_def_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcMidC A_dcTopC A_dcKit2C A_dcInstC.   (* arm 12: the AU deflateCopy instance *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdReset2A5 ZdPendingA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i1wA.   (* over      *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require deflatePending_siteO_r2_proof.   (* over       the ED.3 set *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dcopy_call_site_r2R dcopy_call_site_r2R_proof.   (* arm 12's R site (AU_A12_proof ED.3) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require deflatePending_siteO_r2 deflateBound_siteO_r2 deflateReset_siteO_r2
  stage_siteAo_r2 inflateGetDictionary_siteA_r2 igethdr_siteA_r2 inflateSetDictionary_siteA_r2 deflate_push_siteA_r2 note_counters_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require deflateBound_siteO_r2_proof deflateReset_siteO_r2_proof stage_siteAo_r2_proof
  inflateGetDictionary_siteA_r2_proof igethdr_siteA_r2_proof inflateSetDictionary_siteA_r2_proof note_counters_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A10 AU_A11 AU_A12 AU_A13 AU_A14 AU_A15 AU_A16 AU_A17 AU_A18.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A10_proof AU_A11_proof AU_A12_proof AU_A13_proof AU_A14_proof AU_A15_proof AU_A16_proof AU_A17_proof AU_A18_proof.   (* the wired tops *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZArmsD ZArmsGen DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
#[local] Abbreviation LIBH := (LibRepA.librepAH ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
#[local] Abbreviation GSZ := GlobShzTopA.glob_shzTopA.
#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (AsanCtrl.aptr * Z * Z)%type.

Section MachI4.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation ZSA := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  #[local] Abbreviation ZKDA := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKIA := (zkillD_inf (amallocD RESV) afreeD).
  #[local] Abbreviation AI := (@ASpMachI.AI_I rc).

  (** PS STUBS (   ): typed at the instance; one shared stub per statement *)
  Hypothesis PS_deflateInit2_stmtA : A_d2wStmt.deflateInit2_stmtA AI RESV.
  Hypothesis PS_deflate_push_siteA_r2 : deflate_push_siteA_r2.deflate_push_siteA_r2_stmt LIB LibRepA.hpA AI GSZ.

  (* THE INSTANCE FACTS: ASpMachI4a ed.1's 17 (they take rc / RESV only) and 17 more, each a placed or     lemma or an iff_refl
     term; factsI puts them in the context, so ASpMachTac.discJ's first rule (eassumption) meets them at every depth *)
  Local Ltac factsI :=
    pose proof (@ASpMachI4a.LAWS_I rc);
    pose proof (@ASpMachI4a.FREL_I rc);
    pose proof (@ASpMachI4a.SMOCC0_I rc);
    pose proof (@ASpMachI4a.SMOCC1_I rc);
    pose proof (@ASpMachI4a.SMOCC2_I rc);
    pose proof (@ASpMachI4a.SMOCC3_I rc);
    pose proof (@ASpMachI4a.SMOCC5_I rc);
    pose proof (@ASpMachI4a.SFOCC5_I rc);
    pose proof (@ASpMachI4a.VSNP_I rc);
    pose proof (@ASpMachI4a.SNP_I rc);
    pose proof (@ASpMachI4a.STDSHO_I rc);
    pose proof (@ASpMachI4a.HBFK_I rc);
    pose proof (@ASpMachI4a.HPNONE_I rc);
    pose proof (@ASpMachI4a.SREPD_IFF_I rc);
    pose proof (@ASpMachI4a.MPSD_I rc);
    pose proof (@ASpMachI4a.KILLX_I rc RESV);
    pose proof (@ASpMachI4a.KEEPC0_I rc RESV);
    pose proof MsgsTopTopA.msgs_topA;
    pose proof (LibRepA.ll_fa_readyA _ _ (LibRepAP.LIB_LAWS_A_ok _ _ _ _ LibRepFullA.rep_lawsA_full));
    pose proof (@igethdr_siteA_r2_proof.igethdr_close_okA_proof rc);
    pose proof (LibRepA.ll_kindsA _ _ (LibRepAP.LIB_LAWS_A_ok _ _ _ _ LibRepFullA.rep_lawsA_full));
    pose proof (LibRepA.ll_bytesA _ _ (LibRepAP.LIB_LAWS_A_ok _ _ _ _ LibRepFullA.rep_lawsA_full));
    pose proof (fun m t LA HA => iff_refl (ZtRepA.trepA m t LA HA));
    pose proof (fun m L HA pv z st => iff_refl (ZiRepA.srep_infA m L HA pv z st));
    pose proof (@A_fkshwI.fkshw_I rc);
    pose proof A14QLawsI.LVM_I;
    pose proof (@A14QLawsI.NSITEQ_I rc);
    pose proof (A_i2wA.inflateInit2_A AI RESV AsanCalleeF6a.asan_memset_run6aF_ok);
    pose proof (A_igdwA.igdw_okA AsanCalleeR6a.asan_memcpy_run6aR_ok);
    pose proof (A_ighA.igh_okA AI);
    pose proof (A_irwA.irw_A AI RESV);
    pose proof (A_ir2wA.ir2w_A AI RESV);
    pose proof ErrMsgsTopA.errmsgs_topA;
    pose proof A_dbA.deflateBound_okA;
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdReset2A5.deflateReset_stmtA_closed;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i1wA.inflateInit_A AI RESV AsanCalleeF6a.asan_memset_run6aF_ok);
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdPendingA2.deflatePending_stmtA_ok.

  (* the     keep facts (the A text's bkI, AU names) *)
  Local Ltac bkI :=
    first [ solve [eapply (BudConcA.bud_keep_ndA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | solve [eapply (BudConcA.bud_keep_dfA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | solve [eapply (BlkConcA.blk_keep_ndA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | solve [eapply (BlkConcA.blk_keep_dfA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | exact (BudConcA.bud_keep_13A RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (BlkConcA.blk_keep_13A RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (BudConcA.bud_keep_pushA RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (BlkConcA.blk_keep_pushA RESV ZArmsModel.ZSD ZArmsModel.ZSI) ].
  (* arm 12's R site (AU_A12_proof ED.3 1bf774bf):          's dcopy_call_site_r2R_proof e70ee6a1 at the anchor values of          's
     AU A_dcInstC ED.2          (deflateCopy_AI_closed / stk_dc_okC / trs_dc_inC;          's tested term          ) *)
  Local Ltac dcR :=
    refine (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dcopy_call_site_r2R_proof.dcopy_call_site_r2R_proof rc RESV
              ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI GSZ _ _ _ _ _ 5
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcTopC.TRS_DC (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcInstC.deflateCopy_AI_closed rc AI RESV)
              ltac:(lia) ltac:(pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcInstC.stk_dc_okC; lia)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcInstC.trs_dc_inC ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcKit2C.dc_frasC; repeat apply Forall_cons; try apply Forall_nil;
                 unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ATRACES_A; cbn [In];
                 repeat (first [left; reflexivity | right])))).
  (* the arms' closers (ASpMachI4a's, plus this text's site proofs), then the AU dispatch *)
  Local Ltac closeI :=
    first [ reflexivity | bkI | solve [intros; apply iff_refl]
          | solve [ eapply A_ksiteL.keep_siteA_of_C; first [ exact (ASpMachKC.KEEPC_I RESV) | discJ ] ]
          | exact HookCiInstA.hook_ciA_drv
          | solve [ eapply GlobRelroHeapA.rtsl_heapA; discJ ]
          | solve [ eapply hset_siteA_r2_munch_proof.hset_siteA_r2_proof_ed1;
                    first [ eassumption | solve [eapply LibRepAP.lr_frameA_ok; discJ] | discJ ] ]
          | solve [ eapply ZdSetHeaderA3.deflateSetHeader_stmtA_ok; try discJ ]
          | solve [ eapply deflateBound_siteO_r2_proof.deflateBound_siteO_r2_proof; discJ ]
          | solve [ eapply deflateReset_siteO_r2_proof.deflateReset_siteO_r2_proof; discJ ]
          | solve [ eapply stage_siteAo_r2_proof.stage_siteAo_r2_proof; discJ ]
          | solve [ eapply inflateGetDictionary_siteA_r2_proof.inflateGetDictionary_siteA_r2_proof; discJ ]
          | solve [ eapply igethdr_siteA_r2_proof.igethdr_siteA_r2_proof; discJ ]
          | solve [ eapply A_kcurDA.keep_cur_defA; discJ ]
          | solve [ eapply note_counters_siteA_r2_proof.note_counters_siteA_r2_proof; discJ ]
          | solve [ eapply hset_siteA_r2_munch_proof.hset_siteA_r2_munch_proof; discJ ]
          | solve [ eapply inflateSetDictionary_siteA_r2_proof.inflateSetDictionary_siteA_r2_proof; discJ ]
          | solve [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2_proof.deflatePending_siteO_r2_proof; discJ ]
          | solve [ dcR; first [ exact LibRepFullA.rep_lawsA_full | exact HookCiInstA.hook_ciA_drv | discJ ] ]
          | discJ ].
  Local Ltac closeA := first [ solve [closeI] | lia ].

  Lemma arm10_I : AU_A10.AU_A10_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV PS_deflateInit2_stmtA PS_deflate_push_siteA_r2.   (* the     's        pin: the closed arity *)
    factsI.
    (* arm 10 only *)
    pose proof GlobShzImg3A.GS_FL10_I.
    pose proof GlobShzImg3A.GS_RC10_I.
    eapply AU_A10_proof.AU_A10_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: { eapply want_def_siteA_r2_proof.want_def_siteA_r2_proof3.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      all: closeA. }
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    all: closeA.
  Qed.
  Lemma arm11_I : AU_A11.AU_A11_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV PS_deflateInit2_stmtA.   (* the     's        pin: the closed arity *)
    factsI.
    eapply AU_A11_proof.AU_A11_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: { eapply want_def_siteA_r2_proof.want_def_siteA_r2_proof3.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      1: closeA.
      all: closeA. }
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    all: closeA.
  Qed.
  Lemma arm12_I : AU_A12.AU_A12_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV PS_deflateInit2_stmtA.   (* the     's        pin: the closed arity *)
    factsI.
    eapply AU_A12_proof.AU_A12_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    all: closeA.
  Qed.
  Lemma arm13_I : AU_A13.AU_A13_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV PS_deflateInit2_stmtA.   (* the     's        pin: the closed arity *)
    factsI.
    eapply AU_A13_proof.AU_A13_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    all: closeA.
  Qed.
  Lemma arm14_I : AU_A14.AU_A14_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.   (* the     's        pin: the closed arity *)
    factsI.
    eapply AU_A14_proof.AU_A14_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    all: closeA.
  Qed.
  Lemma arm15_I : AU_A15.AU_A15_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.   (* the     's        pin: the closed arity *)
    factsI.
    eapply AU_A15_proof.AU_A15_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    all: closeA.
  Qed.
  Lemma arm16_I : AU_A16.AU_A16_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.   (* the     's        pin: the closed arity *)
    factsI.
    eapply AU_A16_proof.AU_A16_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    all: closeA.
  Qed.
  Lemma arm17_I : AU_A17.AU_A17_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.   (* the     's        pin: the closed arity *)
    factsI.
    eapply AU_A17_proof.AU_A17_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    all: closeA.
  Qed.
  Lemma arm18_I : AU_A18.AU_A18_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.   (* the     's        pin: the closed arity *)
    factsI.
    eapply AU_A18_proof.AU_A18_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    all: closeA.
  Qed.
End MachI4.
