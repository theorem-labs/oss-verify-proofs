(* Arm 27 of the AU machine (the mutate arm) at the instance, through a fixed header map.
   The representation's file law holds only at a fixed header map, and the hput site that arm 27 calls needs it. So
   arm 27 runs at one fixed map, by the core of the arm 27 proof at that map, and is lifted to the representation with
   the map hidden: [arm_of_HA_A] opens the arm's invariant at a map at the entry, runs the arm at that map and closes the
   post with the same map. The site facts at a fixed map are one lemma each; [MUT27_I] is the arm the top spine takes;
   [AU_A27_row] is the arm's row in the budget form. *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DslSpec Require BudConcA BlkConcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI ASpMachI3 GlobShzTopA RelroCellsA ASpMachOf LibRepA LibRepAP HookCiInstA A_hputLS A_hputLA A_hputLP A_notemsgS A_notemsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AInstanceF ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobRelroHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepLawsA ZdKillA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_nsiteo A_nsiteSo A_rsiteAo A_killXS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 note_siteA_r2_proof acct_post_r2 acct_post_r2_proof want_def_siteA_r2 want_def_siteA_r2_proof want_inf_siteA_r2 want_inf_siteA_r2_proof a2A_call_stmtA_r2 a2A_call_stmtA_r2_proof deflateTune_siteA_r2 deflateTune_siteA_r2_proof deflateGetDictionary_siteA_r2 deflateGetDictionary_siteA_r2_proof report_siteGP_r2 report_siteGP_r2_proof new_stream_siteA_r2 new_stream_siteA_r2_proof inflateReset_siteA_r2 inflateReset_siteA_r2_proof inflateReset2_siteA_r2 inflateReset2_siteA_r2_proof inflateSetDictionary_siteA_r2 inflateSetDictionary_siteA_r2_proof zalloc_siteA_r2 zalloc_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A19 AU_A20 AU_A21 AU_A22 AU_A23 AU_A24 AU_A25 AU_A26.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_proof AU_A23_proof AU_A24_proof AU_A26_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SmOcc6a SfOcc6a RtMemsetArtA AsanFwrite6a CalleeSnp6aP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameRelA FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepExt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 CkCallA_r2 CkCallA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2_proof dsl_flag_specA_r2_proof memsetA_spec_r2_proof inflateMark_siteA_r2 inflateMark_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AsanLawsAI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require AdlA_closed CrcA_z CrcA_comb CrcA_gen CrcA_cop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_pureA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZKillPendA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobInstA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_flag_specA_r2 new_stream_siteA_r2 new_stream_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiKillA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require CkTabsTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require icopy_call_site_r2 stage_siteAo_r2 zib_libA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtWinA ZtRepA ZtWinPfA ArmStmtA ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A19_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require inflatePrime_siteA_r2 inflatePrime_siteA_r2_proof stage_siteAo_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wA A_iprwA A_iprwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_refileIA A_refileIS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A20_proof AU_A25_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_hclear_segA_r2 dsl_hclear_segA_r2_proof inflate_push_siteA_r2 inflate_push_siteA_r2_proof note_counters_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_rsiteSo A_msgbA MsgsTopA MsgsTopTopA A_kcurS A_kcurA ASpMachKC A_refileIPS A_refileIP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require icopy_call_site_r2R.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require icopy_call_site_r2R_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icL2A A_icwStmt A_icStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hgetS2 A_hgsiteA A_hsiteS A_hsiteAW A_rsiteA A_ksiteL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A27_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A27.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From Stdlib Require Import Lia.
Open Scope Z_scope.
Local Ltac prem1 T := lazymatch T with ?P -> _ => exact P end.
Module I4a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI4a.
Module I4c := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI4c.

Theorem arm_of_HA_A : forall {rc : runConstT} srep_defA srep_infA trepA tfpA (RESV : list (Z * Z))
    (zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z)
    (zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit)
    (zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit)
    (zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm ->
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z)
    (zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm ->
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z)
    (AIx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface)
    (glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop) (k : N),
  (forall HA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepAH srep_defA srep_infA trepA tfpA HA)
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA AIx glob_shzA k) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA AIx glob_shzA k.
Proof.
  intros rc0 srep_defA srep_infA trepA tfpA RESV0 zstepD zkill_def zkill_inf zser_def zser_inf AIx glob_shzA k AH.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.arm_stmtA in *. intros until m.
  intros AOK S1 TOP FP [c MI] PS PSC DI AR RV NOK NLE NSK NB Egp Etp Es6 Es4 FC.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.MemInvAc_openA _ _ _ _ _ _ _ _ _ _ _ _ MI) as [HA MIh].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono;
    [eapply (AH HA); try eassumption; exists c; exact MIh|].
  intros [rcv d'] s' RNG' ms' (LE & P). split; [exact LE|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.arm_postA in P |- *.
  destruct P as (ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & s6' & s9' & t3' & t4' & t5' & t6'
                 & FR' & fc' & m' & E & F0 & [c' MI'] & REST).
  exists ra', t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', s2', s3', s4', s6', s9', t3', t4', t5', t6', FR', fc', m'.
  split; [exact E|]. split; [exact F0|].
  split; [exists c'; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.MemInvAc_closeA _ _ _ _ _ _ _ _ _ _ _ _ _ MI')| exact REST].
Qed.

Section MutI.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation ZSA := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  #[local] Abbreviation ZKDA := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKIA := (zkillD_inf (amallocD RESV) afreeD).
  #[local] Abbreviation AI := (@ASpMachI.AI_I rc).
  #[local] Abbreviation GSZ := GlobShzTopA.glob_shzTopA.
  #[local] Abbreviation IMGF := (@ASpMachI.img_factsI rc).
  #[local] Abbreviation aci_I_eqL := (@ASpMachI.aci_I_eq rc).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBH HA := (LibRepA.librepAH ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA HA).
  #[local] Abbreviation HPA := LibRepA.hpA.
  Local Ltac nrelroAU :=
    unfold GlobShzA.relro_globA; let H1 := fresh in let H2 := fresh in intros [H1 H2];
    vm_compute in H1, H2; first [ exact (H1 eq_refl) | discriminate H2 ].
  Local Ltac leafAU :=
    first [ reflexivity
          | exact LibRepFullA.rep_lawsA_full
          | exact LibRepFullA.lib_lawsA_full
          | exact (GlobShzTopA.gs_frameTopA AI aci_I_eqL)
          | exact (ASpMachOf.if_aci_fileA _ _ IMGF)
          | exact (ASpMachOf.if_aci_bufA _ _ IMGF)
          | exact (ASpMachOf.if_aci_dslcA _ _ IMGF)
          | exact (ASpMachOf.if_aci_errnoA _ _ IMGF)
          | exact (ASpMachOf.if_aci_gotstdA _ _ IMGF)
          | exact (ASpMachOf.if_aci_stdcA _ _ IMGF)
          | exact (ASpMachOf.if_aci_auxvA _ _ IMGF)
          | exact (ASpMachOf.if_gs_frameA _ _ IMGF)
          | exact (ASpMachOf.if_gs_spineA _ _ IMGF)
          | exact RelroCellsA.got_std_lawA_ok
          | exact RelroCellsA.stdc_lawA_ok
          | exact AsanCalleeF6a.asan_memset_run6aF_ok
          | exact AsanCalleeF6a.asan_memcpy_run6aF_ok
          | exact AsanCalleeF6a.strlen_run6aF_ok
          | solve [eapply (BudConcA.bud_keep_ndA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | solve [eapply (BlkConcA.blk_keep_ndA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | solve [eapply (BudConcA.bud_keep_dfA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | solve [eapply (BlkConcA.blk_keep_dfA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | exact (BudConcA.bud_keep_13A RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (BlkConcA.blk_keep_13A RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (BlkConcA.blk_keep_setdictA RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (LibRepAP.LIB_LAWS_A_ok _ _ _ _ LibRepFullA.rep_lawsA_full)
          | exact (LibRepA.ll_frameA _ _ (LibRepAP.LIB_LAWS_A_ok _ _ _ _ LibRepFullA.rep_lawsA_full))
          | exact (LibRepA.ll_vmA _ _ (LibRepAP.LIB_LAWS_A_ok _ _ _ _ LibRepFullA.rep_lawsA_full))
          | exact (LibRepA.ll_arenaA _ _ (LibRepAP.LIB_LAWS_A_ok _ _ _ _ LibRepFullA.rep_lawsA_full))
          | exact (LibRepA.ll_frame_sA _ _ (LibRepAP.LIB_LAWS_A_ok _ _ _ _ LibRepFullA.rep_lawsA_full))
          | exact HookCiInstA.hook_ciA_drv

          | exact (GlobRelroHeapA.stdout_sho_heapA _)
          | exact (GlobRelroHeapA.rtsl_heapA _)
          | exact (GlobRelroHeapA.zerrmsg_shz_heapA _)
          | exact (GlobRelroHeapA.cfg_shz_heapA _)
          | exact (GlobRelroHeapA.relro_desc_shz_heapA _)
          | exact ZdRepLawsA.srep_defA_frame
          | exact ZdRepLawsA.srep_defA_cur_frame
          | exact ZiRepLawsA.srep_infA_cur_frame
          | exact ZtRepLawsA.trepA_frame
          | exact ZtRepLawsA.trepA_fp
          | exact ZtRepLawsA.trepA_arena

          | solve [ eexists; split;
                    [ apply AInstanceF.AI_of_DRV_CI; unfold ADslRanges.drv_img_ranges; cbn [List.In];
                      repeat (first [left; reflexivity | right])
                    | cbn [fst snd]; split; apply Z.leb_le; vm_compute; reflexivity ] ] ].
  Local Ltac aci_nth k :=
    exists (nth k ADslRanges.drv_img_ranges (0, 0)); split;
      [ apply AInstanceF.AI_of_DRV_CI; apply nth_In; apply Nat.ltb_lt; vm_compute; reflexivity
      | split; apply Z.leb_le; vm_compute; reflexivity ].
  Local Ltac aci_any := first [ aci_nth 0%nat | aci_nth 1%nat | aci_nth 2%nat | aci_nth 3%nat | aci_nth 4%nat | aci_nth 5%nat | aci_nth 6%nat | aci_nth 7%nat | aci_nth 8%nat | aci_nth 9%nat | aci_nth 10%nat | aci_nth 11%nat | aci_nth 12%nat | aci_nth 13%nat ].
  Local Ltac leafX :=
    first [ exact SmOcc6a.stack_malloc_occ6a_0 | exact SmOcc6a.stack_malloc_occ6a_1
          | exact SmOcc6a.stack_malloc_occ6a_2 | exact SmOcc6a.stack_malloc_occ6a_3
          | exact SmOcc6a.stack_malloc_occ6a_5 | exact SfOcc6a.stack_free_occ6a_5
          | exact FrameRelA.fake_release_AHI | exact aci_I_eqL
          | exact (RtMemsetArtA.rtms_heapA AI)
          | solve [eapply AsanFwrite6a.fwrite_run6a_ok]
          | exact CalleeSnp6aP.vsnprintf_run6a_proof
          | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof
          | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2_proof.dsl_flag_specA_r2_proof
          | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.memsetA_spec_r2_proof.memsetA_spec_r2_proof
          | exact ZiRepLawsA.srep_infA_frame
          | exact AsanLawsAI.fake_flagI | exact AsanLawsAI.asan_lawsA_r2_I
          | exact A_pureA.mark_okA
          | exact A_msgbA.msgb_A
          | exact MsgsTopTopA.msgs_topA
          | exact (ASpMachKC.KEEPC_I RESV)
          | solve [let m := fresh in let G := fresh in let GT := fresh in intros m G;
                   pose proof (GlobShzTopA.gs_tabTopA m G) as GT;
                   (repeat match goal with |- _ /\ _ => split end);
                   first [ apply (GlobShzA.glob_shz0A m);
                           [ exact GT | apply GlobShzA.row_in_of_existsb; vm_compute; reflexivity | nrelroAU | reflexivity ]
                         | eapply proj1; apply (GlobShzA.glob_okA m);
                           [ exact GT | apply GlobShzA.row_in_of_existsb; vm_compute; reflexivity | nrelroAU ] ]]
          | exact A_iprwA.prime_okA
          | exact (LibRepA.ll_kindsA _ _ LibRepFullA.lib_lawsA_full)
          | exact (LibRepA.ll_bytesA _ _ LibRepFullA.lib_lawsA_full)
          | exact CkTabsTopA.ck_tabs_topA
          | exact ZtWinPfA.trepA_win_get_ok | exact ZtWinPfA.trepA_win_set_ok | exact ZtWinPfA.trepA_win_tfp_ok
          | solve [aci_any]
          | exact AsanLawsAI.heapfkI
          | solve [let m := fresh in let MI := fresh in let G := fresh in intros m MI G;
                   exact (GlobInstA.ibtab_globA m MI (GlobShzTopA.gs_tabTopA m G))]
          | solve [repeat split; first [ exact AdlA_closed.adler32_z_A | exact AdlA_closed.adler32_z_null_A
              | exact AdlA_closed.adler32_A | exact AdlA_closed.adler32_null_A | exact AdlA_closed.adler32_combine_A
              | exact CrcA_z.crc32_z_proofA | exact CrcA_z.crc32_z_null_proofA | exact CrcA_z.crc32_proofA
              | exact CrcA_z.crc32_null_proofA | exact CrcA_comb.crc32_combine_proofA
              | exact CrcA_gen.crc32_combine_gen_proofA | exact CrcA_cop.crc32_combine_op_proofA ] ]
          | solve [intros ? ? ? ? ? ? ? ? ? ? ? _; eapply LibRepAP.lrx_vmA; eauto;
                   first [ exact ZdRepLawsA.srep_defA_frame | exact ZiRepLawsA.srep_infA_frame
                         | exact ZtRepLawsA.trepA_frame | exact ZtRepLawsA.trepA_fp | exact ZtRepLawsA.trepA_arena ] ]
          | solve [intros; eapply ZKillPendA.zkillD_def_addnbA; eassumption]
          | solve [intros; eapply ZKillPendA.zkillD_inf_addnbA; eassumption]
          | solve [eapply A_hputLP.PEND_FRAME_A_ok; exact LibRepFullA.rep_lawsA_full]
          | solve [eapply A_hputLP.PEND_VM_A_ok; exact LibRepFullA.rep_lawsA_full]
          | solve [let m := fresh in let MI := fresh in let G := fresh in intros m MI G;
                   exact (GlobInstA.vers_globA m MI (GlobShzTopA.gs_tabTopA m G))]
          | solve [intros; eapply ARepExt.AHEAP_P_hb_fake; eassumption] ].
  Local Ltac discAU :=
    first [ solve [eassumption] | leafAU | leafX |
    lazymatch goal with
    | |- ArmStmtA.kill_stmtA _ _ _ _ A_hclearA.A_DEFLATE_END _ _ _ _ _ => apply A_killXS.kill_stmtA_of_x; discAU
    | |- ArmStmtA.kill_stmtA _ _ _ _ A_hclearA.A_INFLATE_END _ _ _ _ _ => apply A_killXS.kill_stmtA_of_x; discAU
    | |- dsl_hclear_segA_r2.dsl_hclear_segA_r2_stmt =>
        eapply dsl_hclear_segA_r2_proof.dsl_hclear_segA_r2_proof; try discAU
    | |- A_rsiteSo.report_siteAo_stmt _ _ _ _ => eapply A_rsiteAo.report_siteAo; try discAU
    | |- A_kcurS.keep_cur_infA_stmt _ _ _ _ _ => eapply A_kcurA.keep_cur_infA; try discAU
    | |- A_refileIPS.refile_infPA_stmt _ _ _ _ _ _ _ => eapply A_refileIP.refile_infPA; try discAU
    | |- inflate_push_siteA_r2.inflate_push_siteA_r2_stmt _ _ _ _ _ =>
        eapply inflate_push_siteA_r2_proof.inflate_push_siteA_r2_proof; try discAU
    | |- inflatePrime_siteA_r2.inflatePrime_siteA_r2_stmt _ _ _ _ =>
        eapply inflatePrime_siteA_r2_proof.inflatePrime_siteA_r2_proof; try discAU
    | |- stage_siteAo_r2.stage_siteAo_r2_stmt _ _ _ _ => eapply stage_siteAo_r2_proof.stage_siteAo_r2_proof; try discAU
    | |- A_i2wStmt.inflateInit2_stmtA _ _ => eapply A_i2wA.inflateInit2_A; try discAU
    | |- A_refileIS.refile_infSA_stmt _ _ _ _ _ _ _ => eapply A_refileIA.refile_infSA; try discAU
    | |- AsanLawsA_r2.asan_lawsA_r2 _ _ => exact AsanLawsAI.asan_lawsA_r2_I
    | |- A_killXS.kill_stmtAx _ _ _ _ _ _ _ A_hclearA.A_DEFLATE_END _ _ _ _ _ =>
        eapply ZdKillA6.kill_def_A; [ .. | eassumption ]; try discAU
    | |- A_killXS.kill_stmtAx _ _ _ _ _ _ _ A_hclearA.A_INFLATE_END _ _ _ _ _ =>
        eapply ZiKillA2.kill_inf_A; [ .. | eassumption ]; try discAU
    | |- dsl_flag_specA_r2.dsl_flag_specA_r2_stmt =>
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2_proof.dsl_flag_specA_r2_proof; try discAU
    | |- new_stream_siteA_r2.new_stream_siteA_r2_stmt _ _ _ _ _ =>
        eapply new_stream_siteA_r2_proof.new_stream_siteA_r2_proof; try discAU
    | |- inflateMark_siteA_r2.inflateMark_siteA_r2_stmt _ _ _ _ =>
        eapply inflateMark_siteA_r2_proof.inflateMark_siteA_r2_proof; try discAU
    | |- CkCallA_r2.ck_callA_r2 => eapply CkCallA_r2_proof.CkCallA_r2_proof; try discAU
    | |- note_siteA_r2.note_siteA_r2_stmt _ _ _ _ => eapply note_siteA_r2_proof.note_siteA_r2_proof; try discAU
    | |- acct_post_r2.acct_post_generic_r2A_stmt _ _ _ _ => eapply acct_post_r2_proof.acct_post_generic_r2A; try discAU
    | |- acct_post_r2.acct_post_rc2_r2A_stmt _ _ _ _ => eapply acct_post_r2_proof.acct_post_rc2_r2A; try discAU
    | |- acct_post_r2.acct_post_clamp_r2A_stmt _ _ _ _ => eapply acct_post_r2_proof.acct_post_clamp_r2A; try discAU
    | |- want_def_siteA_r2.want_def_siteA_r2_stmt3 _ _ _ _ _ => eapply want_def_siteA_r2_proof.want_def_siteA_r2_proof3; try discAU
    | |- want_def_siteA_r2.want_def_siteA_r2_stmt _ _ _ _ _ => eapply want_def_siteA_r2_proof.want_def_siteA_r2_proof; try discAU
    | |- want_inf_siteA_r2.want_inf_siteA_r2_stmt3 _ _ _ _ _ => eapply want_inf_siteA_r2_proof.want_inf_siteA_r2_proof3; try discAU
    | |- want_inf_siteA_r2.want_inf_siteA_r2_stmt _ _ _ _ _ => eapply want_inf_siteA_r2_proof.want_inf_siteA_r2_proof; try discAU
    | |- a2A_call_stmtA_r2.a2A_call_stmtA_r2_stmt _ _ _ _ _ => eapply a2A_call_stmtA_r2_proof.a2A_call_stmtA_r2_proof; try discAU
    | |- deflateTune_siteA_r2.deflateTune_siteA_r2_stmt _ _ _ _ => eapply deflateTune_siteA_r2_proof.deflateTune_siteA_r2_proof; try discAU
    | |- deflateGetDictionary_siteA_r2.deflateGetDictionary_siteA_r2_stmt _ _ _ _ =>
        eapply deflateGetDictionary_siteA_r2_proof.deflateGetDictionary_siteA_r2_proof; try discAU
    | |- report_siteGP_r2.report_siteGP_r2_stmt _ _ _ _ => eapply report_siteGP_r2_proof.report_siteGP_r2_proof; try discAU
    | |- new_stream_siteA_r2.new_stream_siteA_r2_stmt _ _ => eapply new_stream_siteA_r2_proof.new_stream_siteA_r2_proof; try discAU
    | |- inflateReset_siteA_r2.inflateReset_siteA_r2_stmt _ _ _ _ => eapply inflateReset_siteA_r2_proof.inflateReset_siteA_r2_proof; try discAU
    | |- inflateReset2_siteA_r2.inflateReset2_siteA_r2_stmt _ _ _ _ => eapply inflateReset2_siteA_r2_proof.inflateReset2_siteA_r2_proof; try discAU
    | |- inflateSetDictionary_siteA_r2.inflateSetDictionary_siteA_r2_stmt _ _ _ _ =>
        eapply inflateSetDictionary_siteA_r2_proof.inflateSetDictionary_siteA_r2_proof; try discAU
    | |- zalloc_siteA_r2.zalloc_siteA_r2_stmt _ _ _ _ _ => eapply zalloc_siteA_r2_proof.zalloc_siteA_r2_proof; try discAU
    | |- A_hputLS.hput_siteLA_stmt _ _ _ _ _ _ _ _ _ => eapply A_hputLA.hput_siteLA; try discAU
    | |- A_hputLS.PEND_INTRO_A _ _ _ _ => eapply A_hputLP.PEND_INTRO_A_ok; try discAU
    | |- A_notemsgS.note_msg_siteAo_stmt _ _ _ _ => eapply A_notemsgA.note_msg_siteAo; try discAU

    | |- A_nsiteSo.note_siteAo_stmt _ _ _ _ => eapply A_nsiteo.note_siteAo; try discAU
    | |- forall _, _ => intros; discAU
    | |- A_killXS.kill_stmtAx _ _ _ _ _ _ _ => eapply ZdKillA6.kill_def_A; try discAU
    end ].
  Local Ltac closeAU := discAU.
  Local Ltac lawH HA :=
    first [ exact (LibRepA.ll_frameA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_frame_sA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_vmA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_arenaA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_clearA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_kindsA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_bytesA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_hp_noneA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_hp_someA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_hp_nzA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_zstrmA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_staticsA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_fa_readyA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepFullA.lib_lawsAH_full HA)
          | exact (LibRepFullA.lr_fileAH_full HA) ].
  Local Ltac discM HA :=
    first [ lawH HA | discAU
          | lazymatch goal with
            | |- A_hgetS2.hget_siteA_stmt2 _ _ _ _ => eapply A_hgsiteA.hget_siteA2; try (discM HA)
            | |- A_hsiteS.hput_siteA_stmt _ _ _ _ _ _ => eapply A_hsiteAW.hput_siteA; try (discM HA)
            | |- ArmStmtA.kill_stmtA _ _ _ _ A_hclearA.A_DEFLATE_END _ _ _ _ _ =>
                eapply A_ksiteL.kill_stmtAH_of_x; eapply ZdKillA6.kill_def_A; [ .. | eassumption ]; try (discM HA)
            | |- ArmStmtA.kill_stmtA _ _ _ _ A_hclearA.A_INFLATE_END _ _ _ _ _ =>
                eapply A_ksiteL.kill_stmtAH_of_x; eapply ZiKillA2.kill_inf_A; [ .. | eassumption ]; try (discM HA)
            | |- forall _, _ => intros; discM HA
            end ].
  Local Ltac closeH HA := try (discM HA); try (lawH HA); try (discM HA).

  (** the site facts of the arm 27 core, each at a fixed header map *)
  Section H.
    Variable HA : Z -> option Z.
    Lemma HGET2_H : A_hgetS2.hget_siteA_stmt2 (LIBH HA) HPA AI GSZ.
    Proof using rc RESV. eapply A_hgsiteA.hget_siteA2. 
      all: try (discM HA).
      all: try (lawH HA).
      all: try (discM HA).
    Qed.
    Lemma ZSITE_H : zalloc_siteA_r2.zalloc_siteA_r2_stmt RESV (LIBH HA) HPA AI GSZ.
    Proof using rc RESV. eapply zalloc_siteA_r2_proof.zalloc_siteA_r2_proof. 
      all: try (discM HA).
      all: try (lawH HA).
      all: try (discM HA).
    Qed.
    Lemma NSITE_H : note_siteA_r2.note_siteA_r2_stmt (LIBH HA) HPA AI GSZ.
    Proof using rc RESV. eapply note_siteA_r2_proof.note_siteA_r2_proof. 
      all: try (discM HA).
      all: try (lawH HA).
      all: try (discM HA).
    Qed.
    Lemma RSITE_H : report_siteGP_r2.report_siteGP_r2_stmt (LIBH HA) HPA AI GSZ.
    Proof using rc RESV. eapply report_siteGP_r2_proof.report_siteGP_r2_proof.
      all: try (exact NSITE_H).
      all: try (discM HA).
      all: try (lawH HA).
      all: try (discM HA).
    Qed.
    Lemma HPUT_H : A_hsiteS.hput_siteA_stmt (LIBH HA) HPA AI GSZ ZKDA ZKIA.
    Proof using rc RESV. eapply A_hsiteAW.hput_siteA.
      (* the two kill facts (goals 14 and 13), opened step by step before the dispatch *)
      14: intros.
      13: intros.
      14: eapply A_ksiteL.kill_stmtAH_of_x.
      14: first [ eapply ZdKillA6.kill_def_A; [ .. | eassumption ] | eapply ZiKillA2.kill_inf_A; [ .. | eassumption ] ].
      13: eapply A_ksiteL.kill_stmtAH_of_x.
      13: first [ eapply ZdKillA6.kill_def_A; [ .. | eassumption ] | eapply ZiKillA2.kill_inf_A; [ .. | eassumption ] ].
      all: try (discM HA).
      all: try (lawH HA).
      all: try (discM HA).
    Qed.
    Lemma CLAMP_H : acct_post_r2.acct_post_clamp_r2A_stmt (LIBH HA) HPA AI GSZ.
    Proof using rc RESV. eapply acct_post_r2_proof.acct_post_clamp_r2A. 
      all: try (discM HA).
      all: try (lawH HA).
      all: try (discM HA).
    Qed.
  End H.

  (** arm 27 at the instance, in the form the top spine takes *)
  Lemma MUT27_I : ltac:(let T := type of (@I4c.arm27_mut_I rc RESV) in prem1 T).
  Proof using rc RESV.
    unfold ArmStmtA.mutate_stmtA.
    apply (arm_of_HA_A ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA RESV _ _ _ _ _ AI GSZ 27%N).
    intros HA.
    eapply (@AU_A27_proof.AU_A27_mutH rc RESV).
    all: first [ exact (HGET2_H HA) | exact (ZSITE_H HA) | exact (NSITE_H HA) | exact (RSITE_H HA)
               | exact (HPUT_H HA) | exact (CLAMP_H HA) | lawH HA | discAU ].
  Qed.

  (** the arm's row in the budget form *)
  Lemma AU_A27_row : AU_A27.AU_A27_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ ASpMachI3.EKA.
  Proof using rc RESV.
    unfold AU_A27.AU_A27_stmt.
    eapply ArmBudA.arm_stmtAxB_of0; [ exact (@I4c.BK27_I rc RESV) | exact (@I4c.BKK27_I rc RESV) | exact MUT27_I ].
  Qed.
End MutI.
