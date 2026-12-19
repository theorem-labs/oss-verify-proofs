(* The AU top's wiring at the instance: one lemma per open premise of the top, each in the premise's own form (the top
   takes the K-th premise of an arm lemma), so the top applies it as it stands.
   [PS_note_counters_I] is closed. [HKG_I], [PS_push_I], [PS_zib_I] and [ST_A22_I] take as explicit premises the facts
   of texts that are not yet in the library: the deflate run at the live-call safety form, the stack-malloc call facts,
   the inflate-back memcpy run, and the inflateSync site; the top applies them once those texts are placed.
   The site facts at the instance are one lemma each below; the closers' other premises come from the instance texts
   and from the small instance facts, by the same goal-head dispatch as the arm instance of arms 19 to 27. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require Combined.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Adler Require Combined.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI5L.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hgetS2 A_hgsiteA A_hsiteS A_hsiteAW A_rsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require deflate_push_siteA_r2_proof note_counters_siteA_r2_proof zib_libA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A22_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4A ZdDeflW4TopGA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbTopA IbTabsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a BtFrameFk6a FrameHeapA AsanCalleeFk6a DeflTopWA DeflSafeDefsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbMcF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Itab6aF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require inflateSync_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ASpMachI5 () := KReplay.lz_vm "#$56C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr25SitesCnote_siteA_r2_proof!s:8!tCi2Sp7LibRepA7librepA!t$kZd6ZdRepA9srep_def!t%mi6Zi!t%,infAC;!t%h6ZtRepA5t!v$$!szp4tf!v{m!w},3h!s|o8ASpMachI4AI_I!s~m;GlobShzTopA<glob_s!s3%!v/u9ll_frame!v5o!t&&P=LIB_LAWS_A_ok!y7j;!t+%FullA>rep_lawsA_full!v=u6ll_vm!{Bk:AsanLawsAI?!sQ$!u1%r2!ySo9!zS&Of>if_aci_gotstd!{^w:img_facts!u7x<!u7&stdc!u5k3D6A>GlobRelroHeapA@stdout_sho_hea!#4yk9FrameRelA@fake_release_AHI!uCn<RtMemsetArtA:rtms!u;&!t1m7SmOcc6aDstack_malloc_occ6a_0!t6~!t6/3!vQoCalleeSnp6aPEvsnprintf_run6a!#>po!t<$AsanFwrite6a?f!s/$!t9&okI9!t6Z3DUA6ModelA7PStateA00C!stf6psa_so!sqg:set_so_psa!vnj!#C}$Gwant_inf!#Cm1!s>;!x;n=Asan!yU%F6aE!sX$m!}5$!xA%F!#;/ylib!#;/,I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX?0!sf<4prod!{9^4Spec8!wu$trl4aptr!tX>Z00I:!t8Z8ZlibSpec6zmodel6ZIface5zstrm!s~n<Inflate!~L$=i!s3%_state0!#7,j2Zi6A_i2wA>!t/&Init2_AI8!t-Z7DslZlib4zobj!x^?list!u>mSp8A_nsiteo;!#Ox+o!t,phputLS;!#Oq$Pen!#BBp!t,%P?PEND_FRAME!#Gm$!t1u<!t1$VM!t-zA;hput!wG$LA!~-\7Dsl!{s$ZArmsD:zkillD_def!#:If8a!#?T$D!#<1gafreeD!uasin!#Wom!#Pr0s!#Ok$!#Prp!#JE'8aci_I_eq!t&m!#JC4fil!#Q{n!t/,;!t/&bufA!#7rlDe!#7r,de!#7r/!#5z+5Lists7ListDef6Forall00C!#6C05Logic3notC46Std!s_+4List2InC!sw:3mapC!#77:3fst!vnm!#Vo'def_blks!wrn:ZKillPendAA!~u,_addnb!#Y&vin!u9~!u9+in!u9'I!#E#h8ArmStmtA5actxA00I!#4OcD!z~$6d!zw'!#>cb2zt!#>a3!{D%2eq00C!}5[6Common3Dsl8Dsl!u+$3h_p!swkBytes4nthNI!tqo6handle!#G+]!wp23d_h!vcp7h_emptyK!#I}B1K!#Doh!#U^j2Zd8ZdKillA6:kill_def_A!#:@~dslc!t/x=!t/&errno!u9~i_auxvAK!}V9x01!}p83and!#INk5AsanW=AM!#[b$iface3aciC5!#;?%6ZArith6BinInt1Z2le!#Ri=Z!#RDH1!t,<3add!#<0<snd!#<i;nth!|C<3nat!th/!sE71!vpp:ADslRanges>drv_img_r!s5$!tT<!#TO$1!v|@1K!y$<!u6sInstanceF<AI_of_DRV_CI!t3{8AHI_free!#BP66nth_InI!x-@!#Rh=bool00!z2+5!z1$8PeanoNat3Nat3ltbK!sfA1!#DS2!sf$2lt!s~?6ltb_lt!{8<6leng!zw4!#=8+!|7>leb!sC<6leb_!}_/!s}/or!#3_92or!#>k95False!#^C-!vA3lis!|p?!sF%!#:Rj4!#:Rki8ZiKillA2!#:R$in!#:Ro!#Vs1INTRO!#Ukn!#f=$Inew_stream!#f#1!s@=!uZm;HookCiInstA<hook_ciA_drv!#UP\Lib3Mem7mem_inv!#B?[!tz,6DAUImg5psegs!#=gmGlob!up$:vers_glo!#M7n!#VR-:gs_tab!#VPp:A_notemsgA?note_msg!#`gp!#xm5:rtsl!#vRo2Sp9A_r!u/%=repor!#^]$Ao".
Open Scope Z_scope.
Local Ltac prem1 T := lazymatch T with ?P -> _ => exact P end.
Local Ltac prem2 T := lazymatch T with _ -> ?P -> _ => exact P end.
Module I4a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI4a.
Module I4b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI4b.
Module I4c := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI4c.
Section I5.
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
              | exact Contracts.Adler.Combined.adler32_A | exact AdlA_closed.adler32_null_A | exact AdlA_closed.adler32_combine_A
              | exact Contracts.Crc.Combined.crc32_z_A | exact CrcA_z.crc32_z_null_proofA | exact Contracts.Crc.Combined.crc32_A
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
  Local Ltac discI5 :=
    first [ discAU
          | exact ASpMachI5L.LRF_I | exact ASpMachI5L.LRV_I | exact ASpMachI5L.LRA_I | exact ASpMachI5L.GSF5_I
          | exact ASpMachI5L.MSGS_I | exact (ASpMachI5L.BK22_I RESV) | exact (ASpMachI5L.BKK22_I RESV)
          | exact (LibRepA.ll_clearA _ _ LibRepFullA.lib_lawsA_full)
          | exact (LibRepA.ll_zstrmA _ _ LibRepFullA.lib_lawsA_full)
          | exact (@I4a.REFILE_I rc RESV)
          | solve [eapply I4a.FGEO_I] | solve [eapply I4a.GS_TT_I] | solve [eapply I4a.CKTABS_I]
          | solve [apply Z.leb_le; vm_compute; reflexivity]
          | solve [split; apply Z.ltb_lt; vm_compute; reflexivity]
          | lazymatch goal with
            | |- A_hgetS2.hget_siteA_stmt2 _ _ _ _ => eapply A_hgsiteA.hget_siteA2; try discI5
            | |- A_hsiteS.hput_siteA_stmt _ _ _ _ _ _ => eapply A_hsiteAW.hput_siteA; try discI5
            | |- ZdDeflW4A.deflate_hkGA _ _ => eapply ZdDeflW4TopGA.deflate_hkGA_of; try discI5
            end ].

  (** the site facts at the instance, one lemma each *)
  Lemma NSITE5_I : note_siteA_r2.note_siteA_r2_stmt LIB HPA AI GSZ.
  Proof using rc RESV. ltac2:(KReplay.run1z (kr_t_ASpMachI5 ()) [] "##&rp%1g0000p,2rcg001eg003?S10g004ZS11g0065S12g007IS13O4S14g008\S15g00:2S16!se$O1g00;JS17g00<mQ14Q!sH$>IQ10Q11Q12Q13g00?jO5S18O3g00AL!sN%Q!s6&Be!sr,DG!s2$Q!t-+Q!t%$EjS19!s8&O4g00GH!sN5Q!sI1Hi!sI2O2g00JT!t;,L6!sH7MY!sH,OA!s2,Pig00RWg00T?g00UMg00VXO3OAo").
Qed.
  Lemma WANT5_I : want_inf_siteA_r2.want_inf_siteA_r2_stmt RESV LIB HPA AI GSZ.
  Proof using rc RESV.
    ltac2:(KReplay.run1z (kr_t_ASpMachI5 ()) [] "##nBp%1p%2p%3p'2g00Wgp,2rcp,4RESVg003?S10g004ZS11g0065S12g007IS13g008\S14g00:2S15!sb$O1g00;JS16g00YdS17g00[SS18g00?jS19g00]5S1:g00]XS1;g00^6S1<Q!s%1g00^[S1=O1O1O1S1>!s/'?O1!t3$_@S1@Q1:Q1;Q!sD'pB1000S1Ag00_bS1BQ1@g00`@S1CQ1Cg00``S1Dg00alS1EO2S1FQ1EO2!sa'Q1EQ1@Q1E!s7-g00bJS1Gg00cbS1HQ11f5f4f3f2f1f0O6f0pB0000i202stpB0120i211z!s1$1i222pv!s2$2i232HA!s2$3i241L!s1$4i251m!s1$5g00BeS1I!vl,DG!s2$Q!w$+Q!v{$EjS1J!s8&O4S1Kg00GH!sQ5Q!sL0Lg00e!sL3!x_&Q17O4g0000!s>$g001eQ10Q11Q12Q13O4S1MQ14!tX3<mQ!s>$g00>I!sW/Q19O5S1NO3g00AL!sL%Q1NO3Q!uW+Q1KQ!td$Hi!td2O2S1Og00JTS1P!v,,L6!sN6Qg00MYS1R!sN,OAS1S!s5,PiS1Tg00RWg00T?S1Ug00UMg00VXO3S1VOAg00fhS1W!xs$Eg00h0Q1CQ1BQ1FO2S1XO1S1Yg00hP!v?'io!uf/!y%+8!vD6kN!v92!sT+9g00m1!so;!vG1Q1OQ!v++Q1QQ!ui+Q!ud+Q1TQ1VOAi262nb!ym$6i271n!s1$7!zH'81o!s1$8g00nQ!vs&!tp/!u93100Q1UQ1Dg011C!s@$!yP&O2S1Zg012PS1[!w]'4g013[!sX%Q1ZQ!s@-Q17Q19Q18g014n!x>2g016Q!sQ'3S1\g017m!sK2!{?4]g019N!sLC^Q1YQ1Gg01:nS1_g01<TS1`!xR$Bg01=5g01=NS1aQ1Bf0g01=eQ1X!sC%>AS1b!x}'f3O4O3O1i291!w&%9S1cg01>^f0O1O3g01@:f3!up0!#38&!#36&:2ds!sb$:!#31$!wr%!tr%Q1HQ!th&cg01Aa!s}+C=!s}@!#4/$!sw/g01DdS1dg01F<!x-%GMS1eQ1WO3S1f!t3$GQ1_!{]$1HSS1gQ1@Q1W!wT$HmQ1Wg01J>g01KP!s=$f3g01Lf!xI$eQ1Wf4!x^$N2!sD$O4O2S1hg01OGS1i!se%Oif2f1O2O2!u<$Q1!ws&!z-+!w|-!#4@'9Q!xn$RO!xHCjg01T0!sLCk!#3u&1UR!sRClQ1]Q1^g01W3S1m!~i$EQ!#9+$nQ1ng01WMS1oQ1aQ1n!yC$Wh!s{2O2S1pO3S1qQ1og01YGS1rQ1b!sp%f0O3S1sg01YcS1t!#;E01ZAS1u!s4$u!s@-u!s57!s82=!#;p$v!s,%w!#;b$!s3%x!s/'y!s:,z!s,%{!sN/|O2Q1rg01ZfS1}Q1|Q1t!#<U$2S1~g01[CS20!u=-2!xH%2i2;2i!#;4$;g01[`S22!vK%\<S23Q!s%=g01\[!tR,!t\-24g01]:S25g01^aS26!#7I&1_AS27Q27O4S28O4S29g01__S2:!w]%Q29Q1pO3Q1oQ!w@-Q29O3S2;Q1|O2S2<!sB$~Q!uH'!sE&=O2S2>O2g01`:S2?!xC$g01a_S2@!yM'!t@$c@S2A!t=$4Q25Q28g01c[S2BQ2B!tI$gg01d:S2Cg01dZS2D!}h$2g01e:S2E!{x$eZS2F!|2%!#@W%2GQ2F!sP%Q1gQ2CQ2D!sG%Q2EO3S2H!#@4%2HQ2Ff3f2!sa'g0!~t'2f1n20010!s#$12!s-%!~~%5!#8`$S2IQ!ty%2GpB1!s>$1!s>$Jf0Q!wD$fU!uT$5O2S2Kg01g5S2L!t_$EO2S2M!tm+!ux$K!to&dO3i2<2H0pB212<O5O4Q2:Q2<Q2>!w0&!v;$Q!v6$gOS2N!ud&2EO3Q1r!v+1OQ1r!v+1N!v+0P!v+'PQ1r!v+2gl!v+MQ!xt'O!v+1Rf0Q!yJ$Q!ug,N!s8%!ug,!ua%Q2QQ!sV$1~Q2=!sV0!s8$!sV3O4O4O4S2SQ1mQ1n!s%$oQ1q!zv'sQ!~~1!s%1!~a/uQ!~C%S2T!|[7!sA%U!~=$!sz:u!sz-uQ!sm1S2V!s51WQ!~X'!~R%Q!~M$!~6-4!sP'X!|$%O4S2YQ!}V,Y!}V9YO3S2ZQ2UO2S2[Q1rQ2W!}V-!sE$\O2S2]O2Q!}Q&Q!}L-YQ!}G&!tE&Q2IQ!{5%XQ2KQ!zp0X!zp0!zj2[Q2]!x<+!t`$!xl1!tr%!xl:2WQ2\!sV1WQ2\!xl;^!xlX!s%%?!w^1_!s3/`!x]&}!snF!s%%!#9N'vO1S2aO1S2b!t//!s$3Q1tQ!tB$2S2c!y%4!#7V%Q2`Q2cO4S2d!xo-d!xo9dO3Q!u/'2c!xi-dO3O2O2S2e!xf7dg01hLQ1g!t&&2dO3g01hfS2f!s<'!t]'!v'0u!uz=!sA-!v%%g!uy7S2h!v03!su2!sG1O4S2i!u^&!tiA<!~=1!#>D62gO1S2j!tV%kO1!s$;!xo7u!s|-!sv+!sj+S2l!so64S2m!u2V!sr7!wM=!uk7!uZ%!s$,S2n!sy44S2o!tkQuQ!sm1S2pO!ti'uQ!s3%O4S2q!s}S1!ws5!s%$!|\3S2r!s3/s!s1'!t#-uQ!s=,O4S2t!tZN!#7s'!t4+S2u!t?,!wI3!sB/O4S2v!t9K!t<11!v&/!v#/!s/+!#Z}&2!#E{,!s$9S2xO!wX-!#FF$4S2y!tiN!tT2!tl/!u+/uQ!t]E!s$'!t5:!u]2u!tM7!t2<S2z!s924S2{!u^H!{4+zO1S2|!sk/!#4>6|!t43}!t4<|!t74{!sa1~!y:Q!uY2!~cCuQ!#Kx,30!sc1O4S31!tMP30O1S32!tP=!sL%2!t433!t4;2U!u84uQ!#Ab0O4S34!#:-&i@!#;h$!s$7Q2L!#:[$O2O3!#;l'g01i]S35!#:v%!s/&i!s/'m!s/'o!s/'q!s/'t!s/'v!s/'y!s/'{!s/'}!s/'~!s/&31!s/'3!s/'4g01j=Q1nO1O3!s$?e!#=q+25O3e!#B$$1rQ2`!#=i/cO2!#A`+`!s%$!#A`-!sS&!#B89c!s%$!sV/!sx'!#B80Q2eeO4O4S36f6!#f7/J!#X~,2!#Y}-i2=1i!s1$=i2>1d!s1$>i2?1F!s1$?Q1dQ!#Y,+H!xr$!#Y$'Q1hQ!#XB&j]!#XB/ke!#Uv%0!#XBBQ1jQ!#WT&Q!#W1&Q2SQ2^Q!u?F!#[E-=!u5%!u0%ODg01mC!#e|3g01nf!tZ$!tU+!#fi3O6g020gQ1Ag022Jg023S!#NK$6f1O1g024cf2f1g026Bf2f0O2O3i2@2H!tW%@!s+$<i2A1H!s1$AOHo").
Qed.
  Lemma NMSG5_I : A_notemsgS.note_msg_siteAo_stmt LIB HPA AI GSZ.
  Proof using rc RESV. ltac2:(KReplay.run1z (kr_t_ASpMachI5 ()) [] "##,Mp%1g027cp,2rcg001eg003?S10g004ZS11g0065S12g007IS13O4S14g008\S15g00:2S16!se$O1g00;JS17g00<mQ14Q!sH$>IQ10Q11Q12Q13g00?jO5S18O3S19g00AL!sQ%Q!s9%:g014n!sx$Q!t$-16Q!s2&O3S1;g017m!sK2Q!tH$EjS1<!sQ'4S1=g019N!sQ5Q!sL0>g029H!sL2O2g00hP!s<&!tr%!sh09Q1:g00Be!uw,DG!t9Ag00GH!sIDHi!tY7JT!t6,L6!sH7MY!sH,OA!s2,Pig00RWg00T?g00UMg00VXO3OAS1?g02:m!u[@;Q1=Q1>Q1?O:O=o").
Qed.
  Lemma ACCG5_I : acct_post_r2.acct_post_generic_r2A_stmt LIB HPA AI GSZ.
  Proof using rc RESV. eapply acct_post_r2_proof.acct_post_generic_r2A. all: discI5. Qed.

  Local Ltac leaf5 :=
    first [ exact NSITE5_I | exact WANT5_I | exact NMSG5_I | exact ACCG5_I
          | exact ASpMachI5L.LRF_I | exact ASpMachI5L.LRV_I | exact ASpMachI5L.GSF5_I | exact ASpMachI5L.MSGS_I
          | exact (ASpMachI5L.BK22_I RESV) | exact (ASpMachI5L.BKK22_I RESV)
          | exact (@I4a.STAGE_I rc RESV) | exact (@I4a.REFILE_I rc RESV) | exact I4a.LAWS_I
          | exact I4a.FGEO_I | exact I4a.GS_TT_I | exact I4a.CKTABS_I | exact I4a.SREPD_IFF_I
          | exact (ASpMachOf.if_aci_fileA _ _ IMGF) | exact (ASpMachOf.if_aci_bufA _ _ IMGF)
          | exact MsgsTopTopA.msgs_topA ].

  (** the note-counters site: closed *)
  Lemma PS_note_counters_I : ltac:(let T := type of (@I4c.arm20_I rc RESV) in prem2 T).
  Proof using rc RESV.
    eapply note_counters_siteA_r2_proof.note_counters_siteA_r2_proof.
    all: first [ leaf5 | discI5 ].
  Qed.

  (** the deflate hook, over the deflate run at the live-call safety form and the stack-malloc call fact *)
  Lemma HKG_I :
    (forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, DeflApiF6a.deflate_run6agF (fx := fx) (AMalloc_iface.AHEAP AI)
       ZdLiftKit2A.ROMA ZcDeflStmtA.DEFL_STACK_A (DeflTopWA.SAFEW DeflSafeDefsA.CSAFEA)) ->
    (forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, BtFrameFk6a.stack_malloc_run6aPFk (fx := fx) (AMalloc_iface.AHEAP AI) 1) ->
    ltac:(let T := type of (@I4a.arm4_I rc RESV) in prem1 T).
  Proof using rc RESV.
    intros DRUN SMFK1.
    eapply ZdDeflW4TopGA.deflate_hkGA_of.
    all: first [ exact DRUN | exact SMFK1 | leaf5 | discI5 ].
  Qed.

  (** the deflate push site, over the same two facts *)
  Lemma PS_push_I :
    (forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, DeflApiF6a.deflate_run6agF (fx := fx) (AMalloc_iface.AHEAP AI)
       ZdLiftKit2A.ROMA ZcDeflStmtA.DEFL_STACK_A (DeflTopWA.SAFEW DeflSafeDefsA.CSAFEA)) ->
    (forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, BtFrameFk6a.stack_malloc_run6aPFk (fx := fx) (AMalloc_iface.AHEAP AI) 1) ->
    ltac:(let T := type of (@I4b.arm10_I rc RESV) in prem2 T).
  Proof using rc RESV.
    intros DRUN SMFK1.
    eapply deflate_push_siteA_r2_proof.deflate_push_siteA_r2_proof.
    all: first [ exact (HKG_I DRUN SMFK1) | leaf5 | discI5 ].
  Qed.

  (** the inflate-back library, over the memcpy run and the stack-malloc call fact at class 2 *)
  Lemma PS_zib_I :
    (forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, IbMcF6a.asan_memcpy_run6aM (fx := fx)) ->
    (forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, BtFrameFk6a.stack_malloc_run6aPFk (fx := fx) (AMalloc_iface.AHEAP AI) 2) ->
    ltac:(let T := type of (@I4c.arm24_I rc RESV) in prem1 T).
  Proof using rc RESV.
    intros MCPYM SMFK2.
    eapply zib_libA_r2_proof.zib_libA_r2_proof.
    eapply IbTopA.inflateBack_okA.
    all: first [ exact MCPYM
               | solve [ eapply IbTabsA.tab_stmt_okA;
                         [ intros fx; eapply Itab6aF.itable_run6aF_ok;
                           [ exact (FrameHeapA.aheap_frame_of_AI AI) | exact (SMFK2 fx) | exact I4a.FREL_I
                           | exact AsanCalleeFk6a.asan_memset_run6aFk_ok ]
                         | exact AsanLawsAI.fake_flagI ] ]
               | leaf5 | discI5 ].
  Qed.

  (** arm 22, over the inflateSync site *)
  Lemma ST_A22_I :
    inflateSync_siteA_r2.inflateSync_siteA_r2_stmt RESV LIB HPA AI GSZ ->
    ltac:(let T := type of (@I4c.arm22_I rc RESV) in prem1 T).
  Proof using rc RESV.
    intros ISYNC.
    eapply AU_A22_proof.AU_A22_proof.
    all: first [ exact ISYNC | reflexivity | leaf5 | discI5 ].
  Qed.
End I5.
