(* Arm 27 of the AU machine (the mutate arm) at the instance, through a fixed header map.
   The representation's file law holds only at a fixed header map, and the hput site that arm 27 calls needs it. So
   arm 27 runs at one fixed map, by the core of the arm 27 proof at that map, and is lifted to the representation with
   the map hidden: [arm_of_HA_A] opens the arm's invariant at a map at the entry, runs the arm at that map and closes the
   post with the same map. The site facts at a fixed map are one lemma each; [MUT27_I] is the arm the top spine takes;
   [AU_A27_row] is the arm's row in the budget form. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hgetS2 A_hgsiteA A_hsiteS A_hsiteAW A_rsiteA A_ksiteL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A27_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A27.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_MutI () := KReplay.lz_vm "#$${C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr25SitesCnote_siteA_r2_proof!s:8!tCi2Sp7LibRepA8librepAH!t%kZd6ZdRepA9srep_defA!t%li6Zi!t%,infAC;!t%h6ZtRepA5trep!szr4tfpA!w~u3h!s|o8ASpMachI4AI_I!s~m;GlobShzTopA<glob_s!s3%!v/u9ll_frame!x-k;!t#%FullA<!|4%!s2$H!t-v?lib_lawsAH_full!v=u6ll_vm!v:k:AsanLawsAI?!sQ$!u2$_r2!ySo9!zS&Of>if_aci_gotstd!{^w:img_facts!u7x<!u7&stdc!u5k3D6A>GlobRelroHeapA@stdout_sho_hea!#4yk9FrameRelA@fake_release_AHI!uCn<RtMemsetArtA:rtms!u;&!t1m7SmOcc6aDstack_malloc_occ6a_0!t6~!t6/3!vQoCalleeSnp6aPEvsnprintf_run6a!#>qo!t<$AsanFwrite6a?f!s/$!t9&okI9!t6Z3DUA6ModelA7PStateA00C!stf6psa_so!sqg:set_so_psa!vnj!#C~$Freport_siteGP!#Cm'!s=:C>!#4Hj4MutI!s'$1H7NSITE_H!#5Nn_hsiteAW:hpu!u=%A!wM\7DslSpec6ZArmsD:zkillD_def!sy\4Spec8AsanCtrl4aptr!y<g8a!~G%D!z|hafreeD!vUsin!~po=!vb$alleeF6aE!sX$memset!~v%F_ok!#D|zs!#Cu$!#D|p!#>O'8aci_I_eq!#>M~fileA!t/w;!t/&buf!#H9yclear!t&zkinds!t&v;ll_hp_none!t+}some!v6zzstrm!#LMv>lr!zJ%!#KD$I!t0i8ArmStmtA5actxA00I!#4zcDState6dstate00I8!sw^Zlib2zt!slf4zobj00I47Corelib7Numbers7BinNums1N00I:!t4Z8Zlib!ut$zmodel6ZIface5!x|$!s~n<Deflate!w%$=d!s3%_!w0'!uR=Z!sD/4Init5Logic2eq!s@49Datatypes6option00C!u6[6Common3Dsl8Dsl!u,$3h_p!swkBytes4nthNI!tqo6handle!#Fa]!{t23d_h!vcp7h_emptyK!x&C1K!|Hi3!#=Vn_ksiteL@kill_stmtAH_of_x!#F]p!#;E$=A_DEFLATE_END!t0kZd8ZdKillA6:!u<$def_!#8Ewrep!#ZX%!#\cp!#@x4dslc!#@xw=!t/&errnoA!u9~_auxvAK!#5@8x01!#5@;4prod!#5z93and00C46Stdlib5Lists4List2In!uCj5AsanW=AM!#W'$iface3aciC5!tD&6ZArith6BinInt1Z2leC!uC;3fstK!#8Z>2!sD=8positive!sKI1!sKG3!u<<3add!u==sn!sC-!w=%7ListDef3nth!#5Q;3nat!u5/!sE71!x#p:ADslRanges>drv_img_r!s5$K!z0A1!wn@1K!zN<!u6sInstanceF<AI_of_DRV_CI!t3{8AHI_free!|d76nth_InI!x-@!#@C<4bool00!z2+5!z1$8PeanoNat3Nat3ltbK!sfA1!zU25!sf$2lt!s~?6ltb_lt!{8<6leng!zw4!#Bh+1!|7=leb!sC<6leb_le!s}9or!#5M3!s@,!#5G85False00!vA=lis!|p?!sF%1!#FtlIn!#Ft,in!#Ft/!#@ni4!#?byIN!#?bti8ZiKillA2!#?b$inf_A".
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
    Proof using rc RESV. ltac2:(KReplay.run1z (kr_t_MutI ()) [] "##&vp%1g0000p,2rcg001eg003@g004[g0066g007Jp,2HAO5g008]S10g00:3S11!s[$O1g00;KS12g00<ng00>JS13!sY%1Q!sT$?jS14!s8&O3g00AMQ!sI/Q!sD1Bf!t$,DH!s2$Q!t<+Q!t7$EkS15!s8&O4g00GI!sN5Q!sI1Hj!sI2O2g00JU!t;,L7!sH7MZ!sH,OB!s2,Pjg00RXg00T@g00UNg00VYO3OAo").
Qed.
    Lemma RSITE_H : report_siteGP_r2.report_siteGP_r2_stmt (LIBH HA) HPA AI GSZ.
    Proof using rc RESV. ltac2:(KReplay.run1z (kr_t_MutI ()) [] "##$op%1g00Whp,2rcg001eg003@g004[g0066g007Jp,2HAO5g008]S10g00:3!sX$O1g00;Kg00<ng00>JS11!sS%1Q!sN$?jS12!s8&O3g00AMQ!sI/Q!sD1Bf!s},YcO9o").
Qed.
    Lemma HPUT_H : A_hsiteS.hput_siteA_stmt (LIBH HA) HPA AI GSZ ZKDA ZKIA.
    Proof using rc RESV. ltac2:(KReplay.run1z (kr_t_MutI ()) [] "##eop%1p%2p'2g00[Ap,2rcg001eg003@S10g004[S11g0066S12g007JS13p,2HAO5g008]S14g00:3S15!sg$O1g00;KS16g00\`S17g00T@S18g00^3S19g00_?!sR$p,4RESVO2S1:g00`LS1;!sk&O4g00aWS1<Q18Q19Q1:Q!sC1bjg00<ng00>JS1=!tb%1Q!t]$?jS1>!s8&O3g00AMQ!sI/Q!sD1dY!t#$Q!u9/f<!t;'3S1?g00gX!sK2Q!uY$EkS1@!tf+S1Ag00i9!sQ5Q!sL0Bg00jY!tb?l5!sD?mQ!sD?no!sD>10!v&?11i!s4&g013KS1Cg014cQ19g0164S1Dg017:S1EO3S1Fg018BS1Gg018`S1Hg01:8g01;^S1Ig01<<S1Jg01<VS1KQ1E!s}$=8Q1Eg01>Ig01?[!s=$f3g01A1!xX$DQ1Ef4O4g01B=!sD$O4O2S1Lg01CRS1M!se%D4f2f1O2O2!u/$E<S1N!w>&0Q11Q12Q13!uW$!wM-!uS$g01F`Q17!yq6f3f2O6f1f6f4f5g01HB!sz&!sw+!st0!{#$g01I`S1OQ1?g01KB!xlCPg01Lc!sLCQg00DH!sLCRg00GI!sLCSg01NE!sLCTQ1AQ1Bg01OfS1Ug01P@Q1IQ1IO2S1VQ1Vg01P`S1Wg01Q;S1XQ1Vf0g01QR!t&2O2S1YO3S1ZQ!sT$S1S1[g01SMS1\!sz%f0O3S1]g01SjS1^g01THS1_Q!s%'g01TmS1`!s4$`!s=+!s2$!s55!s80g01URS1aO1O1S1b!s,%cO1!s$'S1d!s/'e!s:,f!s,%g!sN/hO2Q!u/$V7S1iQ1hQ1^!t8-a!sN'j!ui%kg01VTS1l!uY/m!zb$2i202ivpB0120g01W1S1n!vq%WMS1oQ!s%=g01Wl!td,!tn/pg01XKS1qg01Z2S1r!tG%g01ZRS1sQ1sO4S1tO4S1ug01[0S1vQ!w~$Q1uQ1YO3Q1WQ1[Q!w\'Q1uO3S1wQ1hO2S1x!sB$kQ!uH'!sE&yO2S1zO2g01[KS1{!xd$g01]0S1|!yu+ug01^QS1}!t=$pQ1qQ1tg01^lS1~Q1~!tI$Jg01_KS!v2$_kS21f1f0!t$$`KS2!~:%`kS23!~L%pB1000S24Q23!sP%Q1JQ20Q21!sG%Q22O3S25!sO%Q25Q23!~4$!sa&g01aC!s`%f1n20010!s#$12!s-%0i211m!wm$1i221n!s1$2S26!u$$~Q24pB1121!s+$2S27f0Q!wN$af!u^$qO2S28g01bFS29!ti$2O2S2:!tw+Q1pQ28!ty&dO3i232H0pB2123O5O4Q1vQ1xQ1z!w:'W!sa%g01b`S2;!un&22O3Q1[!v61<Q1[!v61;!v60=!v6'=Q1[!v62c=!v6?!v1%!v+'>!tj&2<!v+1?f0Q!yT$Q!ug,;!s8%!ug,!ua%Q2>Q!sV%kQ1y!sV1kQ1y!sV3O4O4O4S2@Q1U!w0$V!v8$Z!{$']!}R1!s%2!#3&-`Q!~_%S2A!|e7!sA%B!~Y$!sz:`!sz-`Q!sm1S2C!s51DQ!~b'!~\%Q!~W$!~@-p!sP'E!|2%O4S2FQ!}`+2F!}`82FO3S2GQ2BO2S2HQ1[Q2D!}`,!sE%IO2S2JO2Q!}[&Q!}V,2FQ!}Q%!tE'Q26Q!{5$2EQ28!wW-1!s8%!wW4!zj&2HQ2J!x<+!t`$!x<0!tr&!xl:2DQ2I!sV1DQ2I!xl;K!xlX!s%2jO!x_6L!s3/M!xl&i!s}L!#9~'bO1S2NO1S2O!t55!s$,Q1^Q!tB$2S2P!y84!#7o%Q2MQ2PO4S2Q!x~-Q!x~9QO3Q!u/'2P!xx-QO3O2O2S2R!xu7Qg01c]Q1J!t&&2QO3g01d7S2S!s<&!t]+!v'0`!uz=!sA-!v%%T!uy7S2U!v03!su2!sG1O4S2V!u^&!tiA_!~L1!#>t62TO1S2W!tV%XO1!s$;!xo7`!s|-!sv+!sj+S2Y!so64S2Z!u2V!sr7!wM=!uk7!uZ%!s$,S2[!sy44S2\!tkQ`Q!sm1S2]O!ti'`Q!s3%O4S2^!s}S1!ws5!s%$!|\3S2_!s3/`!s1'!t#-`Q!s=,O4S2a!tZN!#8&'!t4+S2b!t?,!wI3!sB/O4S2c!t9K!t<11!v&/!v#/!s/+!#EI&2d!t?-!s$8S2eO!wX-!#Fh$4S2f!tiN!tT2!tl/!u+/`Q!t]E!s$'!t5:!u]2`!tM7c!sz;S2g!s924S2h!u^H!{4+gO1S2i!sk/!#4>6i!t43j!t4<h!t74g!sa1k!y:Qf!tI0!~cD`Q!#LK,2!#J^24S2m!tMP2lO1S2n!tP=!sL%n!t43o!t4;2B!u84`Q!#Aq0O4S2p!#:-'Q!#;h$!s$7Q29!#:[$O2O3!#;l'g01dnS2q!#:v&!s/%V!s/'Z!s/'\!s/'^!s/'a!s/'c!s/'f!s/'h!s/'j!s/'k!s/'m!s/'o!s/'pg01eNQ1VO1O3!s$?e!#=q,qO3e!#I{%[Q2M!#=i-2PO2!#Ao+M!s%$!#Ao-!sS&!#BG9P!s%$!sV/!sx'!#BG0Q2Re!#BK$rf6f5f4f3f2f1f0OJO@pB!#M;$42p!#R'$4i252ds!s2$5i261z!s1$6i271i!s1$7i281d!s1$8i291F!s1$9Q1CQ1FQ1GQ1Hg01en!y/$JQ!#[p%Q1LQ!#[2&gT!#[2+Q!#[,Mh\Q!#ax7!#[,3j>!sz,!#[,:Q1OQ1?Q1PQ1QQ1RQ1SQ!#Y%&Q2@Q2KQ!vN=!vH':2st!s2$:!vC%!v>%!v9%!v4%OEo").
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
