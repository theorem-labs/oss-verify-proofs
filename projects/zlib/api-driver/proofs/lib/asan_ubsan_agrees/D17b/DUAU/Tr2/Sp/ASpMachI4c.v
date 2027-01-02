(* The AU instance of the machine arms 19 to 27: each arm statement from its placed arm proof and the site proofs. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ASpMachI4c () := KReplay.lz_vm "#%h}C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr22Pf<AU_A19_proo!s31C9!t2Z7DslSpec8ZArmsGen;z_stepD_allI!s|[3DUA6ModelA7PStateA00!tr\4!to$AsanCtrl4aptrC!thf8amallocD!ssg6afree!sqipsa_so!sqg:set_so_psa!y8d6!y8$D:zkillD_def!sysinfC:!|:_!s~':!s~$!uy$3ZSD!s{wI!~4kSp8ASpMachI4AI_!s~n;GlobShzTopA<glob_s!s3%!t1m9!u1'33EKAK47Corelib4Init5Logic2eq01!#4MdDslMonad2MDI8!ss^Zlib2zt00!sld4zobj00I!uk+7Numbers7BinNums1Z!#5J]!#7>3<op_inf_primeC;!x0h;LibRepFullA>rep_lawsA_full!t0j:AsanLawsAI?!sQ$!t0%r2!{Ol5SitesGwant!v>$site!t/$proof!s>;!{ikZd6ZdRepA9srep_def!|llZi6Zi!t%,infA!w[j6ZtRepA5trep!szr4tf!#3fn7!z_%A3h!s|l3D6A=AsanCalleeF6aE!sX$memset_run6aF_ok!|qwlib!|q-I45stdpp9bitvector;definitions2bv00K!#3c<N02!sD=8positive!sKI3I!#7`09Datatypes6option!#5=?N!sD/!sf24prod00I!#<pZ8ZlibSpec6zmodel6ZIface5zstrm!s~n<InflateState=i!s3%_state00!#;vtOf>if_aci_gotstdA!#?4u:img_factsI!u7w<!u7&stdc!#5JnA_i2wA>!wI&Init2_A!#8zoCnote!#8^2!s:7!#4us7libre!#5wv9ll_frame!y`o!t&&P=LIB_LAWS_A_ok!u3u6ll_vm!#8/n>GlobRelroHeapA@stdout_sho_hea!#;;k9FrameRelA@fake_release_AHI!uCn<RtMemsetArtA:rtms!u;&!t1m7SmOcc6aDstack_!#Rv$_occ6a_0!t6~!t6/3!vQo!#=s$Snp6aPEvsnprintf!#=t$!~<p!t<$AsanFwrite6a?f!s/$!t9&ok!#;a<list!#9Sn8A_nsiteo;!#4{+o!t,phputLS;!#4t$Pen!#:Vp!t,%P?PEND_FRAME!#3vq!t1+<!t1$VM!t-zA;hput!wG$L!v@n!#T~0s!#8>$!#T~p!#>{'8aci_I_eq!t&m!#>y4file!#W3uOf;!t/&bufA!#DQlDe!#DQ,de!#DQ/!~D,5Lists7ListDef6Forall00C!#Xj63notC46Std!s_+4List2InC!sw:3mapC!#3Y:3fst!#=5t9def_blks!wrn:ZKillPendAA!#b/+_addnb!#AUvin!u9~!u9+in!u9'I!#?Gh8ArmStmtA5actxA00I!#eIcD!z~$6d!zw4!#`B10!#dd[6Common3Dsl8Dsl!t>$3h_p!swkBytes4nthNI!tqo6handle!#`Be!w&&3d_h!vcp7h_emptyK!#T\B1K!#cch!#Bqj2Zd8ZdKillA6:kill!~K$A!#9R~dslc!t/x=!t/&errno!u9~i_auxv!#jr:x01!}p83and!#E&k5AsanW=AM!#Hu$iface3aciC5!#:Q%6ZArith6BinInt1Z2le!#]H=Z!#\{H1!t,<3add!#;B<snd!#;{;nth!|C<3nat!th/!sE71!vpp:ADslRanges>drv_img_r!s5$K!#_-@1!v|@1K!y$<!u6sInstanceF<AI_of_DRV_CI!t3{8AHI_free!#Ab66nth_InI!x-@!#c#=bool00!z2+5!z1$8PeanoNat3Nat3ltbK!sfA1!#Ce2!sf$2lt!s~?6ltb_lt!{8<6length!{u=leb!sC<6leb_!}E/!#3E-or!#3E92or!#>Q95False!#h`-!v#3lis!|V?!sF%!#:8j4!#:8ki8ZiKillA2!#:8$in!#:8o!#R51INTRO!#Q,n!#cY$Inew_stream!#cK1!s@=!uZm;HookCiInstA<hook_ciA_drv!$-A\Lib3Mem7mem_inv!$'H`!tz$6DAUImg5psegs!#=MmGlob!up$:vers_glob!#UJy:gs_tab!#UHm!yS%K!#k2%Prim!#iz2!sB?!#MamA_refileIA<!s/%_infS!#e}j:ZtRepLawsA8trepA_fp!#3Fl7A_iprwA9p!vB$okA!#7x+7Classes?Relation!s6&;reflexivity!#Up8iff!smE=iff_R!sq&e!uIj!$,P'BudConcA<bud_keep_!#a#l!t3,lk!t3&lk!t3s!$A$&20!$A$,!s3'!$A$m!$0h&ush!}OpEstag!#fG&!},+!s<9!tGj!$%T=cpy!$%T,!~Zl!#tp-kindsA!$&Xu!#i%%!s2$!u1ybytes!#7>p!$4&:H!s>:!#pOn8!#9n%A=!$>7&_tabA!#4Z75proj1!w|j7ShadowA3shz!~euwalk1<AU20_FLUSHES!vRo!|B%6a8!sS$win!wWw8!wW$okA!t'wArow_in_of_existsb!#N167!sB+!#Ib:and!#Ka<3eqb!u3w>ASAN_GLOBALS_A!#WL=t!#Ou;:comparison!#LZ=!sL/!}+x;relro!#D{o!#Cr0_push!#Cr9!sB7!#63l!#Cr+P!#Cr,PA!#3Fq4shz!#|JkZi:A_infwStmt<INF_LENFIX!#P7l!t00=INF_DIST!t1};INF_ORDER_!#3Ow:!#9,&0!#q$nCkTabsTopA<ck_tabs_t!#L|rFrepor!#}T$GP!{g+!s=:!{~pnotemsgA?note_msg!$'Jp!$5/5:rtsl!$2lo2Sp9A_r!u/%=!vS-!$,an7A_msgbA6msgb!#ZLn;MsgsTopTopA9msg!yv&!$R&s7heapfk!$B7m!#Eb-arena!#FfnA_kcurA=keep_cur!$P[$!yGn!#oa$KC7KEEPC!$][l!#D$&1!#Og-1!}qp!#3<$J!#<&%Mark!#<%1!sA>!#8%l7A_pureA8mark!#DLm!uT%Bacct_post!u1+A!s9-c2_r2!t@~!t@%E!s9,generic!tD$=!tD_2DP!tB,3Ops7Op21_r2?!#U&%query_r2!uSpIicopy_call!y#$_r2R!uZ%!s@=!#5:mRelroCellsA?got_std_law!$:jp!t4/<stdc!t1u:!$in'a5HC!$iqmZi9A_ic!#A_%COPY_STK!$PTlAsanW5ABase8AFREE_PC!u2m8A_icStmt:A_IC_RA_ZF!#3ooicL2A9!zh%ok!#;dj!$4Y';ARM_STACK!#O&=3lt!#uR>!#vW$!tgr9ATRACES_!#XU86eq_ind!#vp;2!yUv:AMALLOC_PC!#TW64incl!#4ioC!#4O5G!s:5_stmt!#=[r3!#=[-!s3&!#fDtcopy!vQpEz!$/e$!#>90!s<9!#:l`!vQ<2HL!$N3u!#=@;C!s9,clamp!#>\m!uP+4!x{/4!x{{bac!#}?pEdsl_u8_spec!x{-!s<8!tGpGdsl_flag!t32!s>;!ulq!$p'$A!t2$!ul,!s<8!#>^l!#}1+;ibtab!#}2pZd:Zd!#yM&?!$wd'!$S\$!#<^l:Zi!t31in!t3+!#{ds;!#{d%!t+$=!}gx3LRA8!$i=%x!$GPmt!srk8d_blocks!swk7d!#T?$!{?m!$jw'7lrx_vm!#BakZtWinPfA@!xv%win_get!$zkl!t/7s!t/~!t/$tfp!#K=m!{5'5!#9v-5!#9vr6op_end!yInA_killXS?kill_stmtA_of_x!#6mmA_hclearA=A_DEFLATE_END!t0zIN!t0s!#:J$Hdsl!t5&_seg!#|e,!s?;!yqs6!yq/6!#<}u@CkCall!u8,!s74!#8Ki5AU21e3CkA8CkAIface=crc32_z!zA%!t6}B!t6'nu!{V'!t;};!t;%!t4~face@!t4%!uG~!uG+C!t9%combine!t<~!t<$G!t<1gen!t@~!t@$F!t@1op!t?~!t?$?adler!{_~!{_+D!t8,!y@~!y@+=!t='!~-~!~-$!t6'!uK~!uK+E!t;'!{g~CkA6CrcA_z>!#4Y&proof!t5|C!#5h/!t:~A_z<!t:%!t3~A_zA!#5f,!t8z9!t8$combD!#380!t>z8!t>$genH!#5i4!tA~A_copG!#5j3!t@z;AdlA_closed;!#4\+!t7~sed@!#5m1!t<~sed9!t<'!t5~sed>!#5k/!t:~sedA!#5j2A!#_Upchecksum".
Section MachI4.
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

  Hypothesis ST_AU_A22 : AU_A22.AU_A22_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ ASpMachI3.EKA.
  Hypothesis PS_zib_libA_r2 : zib_libA_r2.zib_libA_r2_stmt AI RESV.
  Hypothesis ST_AU_A27_MUT : ArmStmtA.mutate_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIB HPA AI GSZ.
  Hypothesis PS_inflate_stmtA : A_infwStmt.inflate_stmtA AI RESV.
  Hypothesis PS_note_counters_siteA_r2 : note_counters_siteA_r2.note_counters_siteA_r2_stmt LIB HPA AI GSZ.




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
  (* the head constant of a goal (its applications peeled), so a costly eapply runs only on its own goal shape *)
  Local Ltac i4c_head t := lazymatch t with ?f _ => i4c_head f | _ => t end.
  Local Ltac leafX :=
    first [ exact SmOcc6a.stack_malloc_occ6a_0 | exact SmOcc6a.stack_malloc_occ6a_1
          | exact SmOcc6a.stack_malloc_occ6a_2 | exact SmOcc6a.stack_malloc_occ6a_3
          | exact SmOcc6a.stack_malloc_occ6a_5 | exact SfOcc6a.stack_free_occ6a_5
          | exact FrameRelA.fake_release_AHI | exact aci_I_eqL
          | exact (RtMemsetArtA.rtms_heapA AI)
          | solve [lazymatch goal with |- ?g =>
                     let h := i4c_head g in
                     lazymatch h with @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFw6a.fwrite_run6a =>
                       eapply AsanFwrite6a.fwrite_run6a_ok end end]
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
          | lazymatch goal with |- @ex _ _ => solve [aci_any] end
          | exact AsanLawsAI.heapfkI
          | solve [let m := fresh in let MI := fresh in let G := fresh in intros m MI G;
                   exact (GlobInstA.ibtab_globA m MI (GlobShzTopA.gs_tabTopA m G))]
          | (lazymatch goal with |- _ /\ _ => idtac end;
             solve [repeat split; first [ exact AdlA_closed.adler32_z_A | exact AdlA_closed.adler32_z_null_A
              | exact Contracts.Adler.Combined.adler32_A | exact AdlA_closed.adler32_null_A | exact AdlA_closed.adler32_combine_A
              | exact Contracts.Crc.Combined.crc32_z_A | exact CrcA_z.crc32_z_null_proofA | exact Contracts.Crc.Combined.crc32_A
              | exact CrcA_z.crc32_null_proofA | exact CrcA_comb.crc32_combine_proofA
              | exact CrcA_gen.crc32_combine_gen_proofA | exact CrcA_cop.crc32_combine_op_proofA ] ])
          | (lazymatch goal with |- forall _, _ => idtac end;
             solve [intros ? ? ? ? ? ? ? ? ? ? ? _; eapply LibRepAP.lrx_vmA; eauto;
                   first [ exact ZdRepLawsA.srep_defA_frame | exact ZiRepLawsA.srep_infA_frame
                         | exact ZtRepLawsA.trepA_frame | exact ZtRepLawsA.trepA_fp | exact ZtRepLawsA.trepA_arena ] ])
          | (lazymatch goal with |- forall _, _ => idtac end; solve [intros; eapply ZKillPendA.zkillD_def_addnbA; eassumption])
          | (lazymatch goal with |- forall _, _ => idtac end; solve [intros; eapply ZKillPendA.zkillD_inf_addnbA; eassumption])
          | (lazymatch goal with |- forall _, _ => idtac end; solve [eapply A_hputLP.PEND_FRAME_A_ok; exact LibRepFullA.rep_lawsA_full])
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

  Lemma arm19_I : AU_A19.AU_A19_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ ASpMachI3.EKA.
  Proof using rc RESV.
    ltac2:(KReplay.run1z (kr_t_ASpMachI4c ()) [] "##xvp%1p%2p%3p'2g0000p,2rcp,4RESVg001Tg002jS10g0048S11g005D!sL/O2S12g006QS13!s?$O1g007\S14g008gS15O6g00:6Q10Q11Q12Q!sP+O4S16g00;I!sC:7g00<\S18g00>1S19g00?FS1:!t9,@^S1;g00BAg00CYS1<g00D3!sw%g00E@S1=g00FFS1>g00GNS1?O5g00Gl!tD6Q14Q15O6O2g00ICS1@g00JeS1A!tA,LG!vG2NDS1Bg00O_S1Cg00Q:S1Dg00RNS1Eg00SaS1FQ!u++Q!u#$U7S1Gg00VfS1HQ!t6$XHS1Ig00XkS1Jg00YIS1KQ!s%1g00YnS1LO1O1S1MO1S1NO1!s4%OO1!to$ZSS1PQ1IQ1JQ!sD'pB1000S1Qg00[5S1RQ1Pg00[SS1SQ1S!u~$?O2S1T!s-$!sW,UQ1?Q1PQ1?!s:,VQ1?g00\3S1Wg00]KS1XQ1Cf5f4f3f2f1f0O6S1Yf0pB0000i202stpB0120i211z!s1$1i222pv!s2$2i232HA!s2$3i241L!s1$4i251m!s1$5Q!wJ/_1!s2$!vs3`TS1Z!yW-[g00b2!sQ5Q!sL0\g00cS!sL2!xM&Q1GO4g00e!y8%g00fhQ1BQ1CQ1DQ1EO4S1]Q!xM5hBQ!s>$g00i^!sW/Q1@O5S1^O3g00k?!sL%Q1^O3!uW,Q1[Q!td$lX!td2O2S1_g00nCS1`!v,,oe!sN6ag011HS1b!sN+130S1c!s5,4XS1dg016F!{q$!{a$3S1eOAS1fQ1>!xi$?g017n!y:$RQ1TO2S1gO1S1hg018N!v4&19m!u[/!xt+8!v951;L!v-2!sT+9g01<o!so;!v<1Q1_Q!uy+Q1aQ!u^+Q!uY+Q1dQ1eOAi262nb!y]$6i271n!s1$7!z8'81o!s1$8g01>O!vh&!tp/!u91Q16Q17Q1GQ1@Q1Hg01?n!wE2g01AQ!wQ'3S1ig01Bm!sK2!zF4jg01DN!sLCkQ1hQ1Wg01EnS1lg01GTS1m!wd$Rg01H5g01HNS1nQ1Rf0g01HeQ1g!sC%IAS1o!x7'f3O4O3O1i291!v<%9S1pg01I^f0O1O3g01K:f3!#5x/!~='!~8':2ds!sb$:!~3%!w+%!tr%Q1XQ!th&pg01La!s}+N=!s}@!#31$!sw/g01OdS1qg01Q<Q11Q1=Q1>O3S1r!t-$WQ1l!zj%RMS1sQ1PQ1>!wO$RgQ1>g01T8g01UJ!s=$f3g01V`!sn+f4O4g01Wl!sD$O4O2S1tg01YAS1u!se%Ycf2f1O2O2!u7$Zk!wn&!y;+!ww-!#3B'@Q!xi$\I!xCCvg01]j!sLCw!~w'1_L!sRCxQ1jQ1kg01`mS1y!}v$?!#82%zQ1zg01aGS1{Q1nQ1z!y>$ab!s{2O2S1|O3S1}Q1{g01cAS1~Q1o!sp%f0O3S20g01c]S21!#:D01d;S22Q1KQ!s+%!s%%22!s56!s82!#:z%23!s,%4!#:^$!s3%5!s/'6!s:,7!s,%8!sN/9O2Q1~g01d`S2:Q29Q21!#;Q$2S2;g01e=S2<!u=/=!xH$2i2;2i!#:1$;S2>g01eZS2?!vN%f6S2@Q!s%=g01fU!tU,!t_/Ag01g4S2Bg01h[S2C!#6Y'i;S2DQ2DO4S2EO4S2Fg01iYS2G!w`%Q2FQ!wK$2HQ1{Q!wF-Q2FO3S2IQ29O2S2JQ1~Q2;Q!uN'!sE&KO2S2LO2S2Mg01j4S2!#7Z'kYS2O!yV'!tF$m:S2P!tC$AQ2BQ2Eg01mUS2QQ2Q!tL$sg01n4S2Rg01nTS2S!}l$2g01o4S2T!|%$oTS2U!|;%!#>o%2VQ2U!sP%Q1sQ2RQ2S!sG%Q2TO3S2W!sO%Q2WQ2Uf3f2!sa'g01ol!s`%f1n20010!s#$12!s-%!#3&$5!#7v$S2XQ!ty%2VpB1!s>$1!s>$Yf0Q2Ag020O!uT$BO2S2ZQ1<!tZ$TO2S2[!th+!us$Z!tj&dO3S2\i2<2H0pB212<O5O4Q2GQ2JQ2L!w1&!v9$Q2Rg020oS2]!ub&2TO3Q1~!v&1^Q1~!v&1]!v&0_!v&'_Q1~!v&121L!v&M`!xu'^!v&1af0Q!yK$Q!uj,]!s8%!uj/b!ud%Q2`Q!sY%;Q2K!sY1;Q2K!sY/c!v?&4O4O4S2dQ1yQ1z!s%${Q1}!z}&20Q!#330!s%0!~n/22Q!~P%S2e!|e7!sA%f!~J$!sz9!#40'!s%&!sm0S2g!s51hQ!~e'!~_'iQ!~Z$!~C-A!sS'j!|/%O4S2kQ!}c,k!}c&l!}c4kO3S2mQ2fO2S2n!u%$h!}c-!sE$oO2S2pO2S2qQ!}^&Q!}Y-kQ!}T&!tK&Q2XQ!{B%jQ2ZQ!{&0j!{&2r!z|2nQ2p!xK,mQ2f!xK1!tx%!sf,s!x~3hQ2o!sY1hQ2o!sY/t!x~1u!x~W!s%&O!wp1v!s3/w!xo&:!snF!s%$!x~,3O1S2xO1S2y!t//!s$3Q21Q!tB$2S2z!y;4{Q!#7u&Q2wQ2zO4S2|!y%-|!y%&}!y%4|O3Q!u5+z!x{-|O3O2O2S2~!xu7|g021lQ1s!t,&2|O3g022FS30!s<'!t`+1!un0!v$<!#<r-xO1S3!v#8S32!v63!su2!sG1O4S33!u^%!tiA!tl/!}k/!t%0!tO$4!tV%5O1!s$;!xu6!ss+!t3/!sj,S36!so64S37!u2V!sr7!wM<!uk834!sd1S38!sy44S39!tkP22Q!sm1S3:O!{B'2Q!s3%O4S3;!s}S!ws5!sG&!|b2S3<!s3/=!s1'!t#,22Q!s=,O4S3>!tZM!s%+!t4,S3?!t?,!wI3!sB/O4S3@!t9J!t<2!v&/!v#/!sD,L!t['A!t?-!s$8S3BO!wX-!s3$O4S3C!tiM!tT2!tl/!u+/22Q!t]E!s$'Q!#<IC!ux/!s;04!sz;S3D!s924S3E!u^G!{4,DO1S3F!sk/!#4>6F!t43G!t4<9!t73!#Js-O4S3H!y:Q7!tI0!~cC22Q!#LE,3I!sc1O4S3J!tMP3IO1S3K!tP<!sL&K!t43L!t4<f!v>42Q!#Az0O4S3M!#:-'`!#;n$!s$7Q1<!#:[$O2O3!#;o'g023=S3N!#:v%!s/%33!s/'7!s/'9!s/';!s/'>!s/'@!s/'C!s/'E!s/'G!s/'H!s/'J!s/'L!s/'Mg023]Q1zO1O3!s$?e!#=t+2BO3eO4S3OQ2GQ1~Q2wQ2wO2S3P!#=o&zO2S3Q!#Ar+w!s%$!#Ar-!sY%!#Ar'3R!#BM2z!s%$!sY/!s~%!sY,S!#BM&Q2~eO4O4S3Tf6!#ek/J!#YU,2!#ZT-i2=1i!s1$=i2>1d!s1$>i2?1F!s1$?Q1qQ!#Ya+X!y%$!#Y\'Q1tQ!#Xv%24=S3U!#Xy-25E!#VU%B!#XyBQ1vQ!#X3&Q!#Wh&Q2dQ2uQ!uBF!#[w-=!u8%!u3%ODg026c!#e]3g028F!tZ$!tU+!#fJ3O6g02:GQ1Qg02;jg02=3!#N{$;f1O1g02>Cf2f1g02?bf2f0O2O3i2@2H!tW%@!s+$<i2A1H!s1$AOHg02AC!v3,!#bF9g02CH!sL6!#bC+2Dj!vQ$FQ1;!v`$!wa%!wg+F!w\%Q3Uf4f3O2O!tm$!#k\&!vX%i2B3st'!s3$Bi2C2z!s2%C!vq/!wb$!w_4!#IE$2>Q2FQ2GQ2HQ2M!#F-6FQ!#VS0!#K}$Q2\!zo$A!#SW0!{W$Q!#Q5%A!s5'!#Pi$A!#Ji$!tG'iQ!#N9$2lQ!#MFNQ!#Lz%A!#Lz5Q!#LV%!tG+t!tG7{!~U$GQ2}Q2~Q!~V%3PQ!~@'Q!}t&!sk'!}P&A!}P,OFg02FEQ1QQ1UQ1V!wt$WQ1Xg02Gap-0g02HOg02HhQ1YO4!{E4!{W%3!s+$!sD%5O;Q1fg02IX!{818Q19Q1J!#=+&M!#7P$S3VQ2[!{C$K=!sW6!sE&OBo").
Qed.
  Lemma arm20_I : AU_A20.AU_A20_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ ASpMachI3.EKA.
  Proof using rc RESV PS_inflate_stmtA PS_note_counters_siteA_r2.
    ltac2:(KReplay.run1z (kr_t_ASpMachI4c ()) [] "#$LAp%1p%2p%3p%4p'2g02Lbp,2rcp,4RESVg001Tg002jS10g0048S11g005D!sL/O2S12g006QS13!s?$O1g007\S14g008gS15O6g00:6Q10Q11Q12Q!sP+O4S16g00;I!sC:7g00<\S18g00>1S19g00?FS1:!t9,@^S1;g00CYS1<g00D3!sr%g00E@S1=g00FFS1>g00GNS1?O5g02NF!t?6Q14Q15O6O2g00hBg00fhg00NDS1@g00O_S1Ag00Q:S1Bg00RNS1CO4S1Dg00SaS1Eg00i^Q1@Q1AQ1BQ1Cg00ICS1FO5S1GO3S1Hg01?n!t>$Q!u;-1AQ!uk'3S1Ig00k?Q1DQ1EQ!s^%Jg00JeS1K!sY+2O\!sm&!sM%!ss'Q1;g02QUQ1HQ1Jg02SDg02T`S1LQ!tp$VfS1MO3Q1?g02Gap-0g02HOg02Hhg01RMS1NQ1?f0g01i;S1OO3O4i202pvpB0120g02V?Q!su$Q!sp%Ig01Bm!uL2!tW$0`TS1P!x?-Qg01DN!sQ5Q!sL0RO>g02W[!s9$!z$&!vv/!uh50U7S1SQ1MQ1Fg00XHS!z{$XkS1Ug00YIS1VQ!s%1g00YnS1WO1O1S1XO1S1YO1!s4%ZO1!ys$ZSS1[Q1TQ1UQ!sD'pB1000S1\g00[5S1]Q1[g00[SS1^Q1^!yl$?O2S1_!s-$!sW'Q1?Q1[Q1?!s7-g00\3S1`g00]KS1aQ1Af5f4f3f2f1f0O6f0pB0000i212st!wF$1i221z!s1$2!wW%i232HA!s2$3i241L!s1$4i251m!s1$5Q!yO-0_1!wECbg00b2!sLCcg00cS!sL2!ws+SO4g00e!|j%!zc6!z^%!tg,Q1bQ!sy$lX!sy2O2S1dg00nCS1e!u=,oe!sN6fg011HS1g!sN+130S1h!s5,4XS1ig016!~`%!~P$3S1jOAS1kQ1>!wm$?g017n!x;$]Q1_O2S1lO1S1mg018NS1!}x%g019m!zU/!w~+8!z_51;L!{$1F!sT+9g01<o!so;!v?1Q1dQ!u|+Q1fQ!ua+Q!u\+Q1iQ1jOAi262nb!xp$6i271n!s1$7!yK'81o!s1$8g01>O!vk&!|r=Q16Q17Q1SQ1F!|v$IQ1QQ1RQ1mQ1`g01EnS1og01GTS1p!vW$]g01H5S1qg01HNS1rQ1]f0g01HeQ1l!sF%IAS1s!w,'f3O4O3O1i291!u/%9S1tg01I^f0O1O3g01K:f3!#7]/!|:'!|8':2ds!sb$:!|3-6!tu%Q1aQ!tk&tg01La!s}+N=!s}@!}1%!sw/g01OdS1ug01Q<!~S$=Q1>O3S1v!t-$`Q1o!yc$N!~U$>!z<$RgQ1>g01T8g01UJ!s=$f3g01V`!si+f4O4g01Wl!sD$O4O2S1wg01YAS1x!se%Ycf2f1O2O2!u2$Zk!x+&!x%+!w~-!}H+F!#7O$\I!|F2!~74yg01]j!sLCz!}h'1_L!sRC{!yA%g01`mS1|!|g$?!#5|%}Q1}g01aGS1~Q1rQ1}!y9$ab!s{2O2S20O3S21Q1~g01cAS22Q1s!sp%f!sA$3g01c]S24!#8601d;S25Q1VQ!s+%!s%%25!s56!s82!#8l%26O1S27O1S28!#8S$!s=%9!s/':!s:,;!s,%<!sN/=O2Q22g01d`S2>Q2=Q24!#9F$2S2?g01e=S2@!u@/A!xK$2i2;2i!#<f$;S2Bg01eZS2C!vQ%f6S2DQ!s%=g01fU!tU,!t_/Eg01g4S2Fg01h[S2G!tJ%Q1OQ1OO4S2HO4S2Ig01iYS2J!w^%Q2IQ!wI%KQ1~Q!wD-Q2IO3S2LQ2=O2S2MQ22Q2?Q!uI'!sE&NO2S2OO2S2Pg01j4S2!#A+$g01kYS2R!yT'!tF$m:S2S!tC$EQ2FQ2Hg01mUS2TQ2TQ1~Q1Ng01n4S2Ug01nTS2V!}e$2g01o4S2W!|#$oTS2X!|9%!#=L%2YQ2X!sP%Q1NQ2UQ2V!sG%Q2WO3S2Z!#=3%2ZQ2Xf3f2!sa'g01ol!s`%f1n20010!s#$12!s-%!#3%$5!#6b$S2[Q!ty%2YpB1!s>$1!s>$\f0Q2Eg020O!uT$FO2S2]Q1<!tZ$WO2S2^!th+!us$]!tj&dO3S2_i2<2H0pB212<O5O4Q2JQ2MQ2O!x0'~!sd%g020oS2`!ub&2WO3Q22!v&1aQ22!v&1`!v&0b!v&'bQ22!v&121L!v&Mc!xu'a!v&1df0Q!yK$Q!uj,`!s8%!uj/e!ud%Q2cQ!sY%?Q2N!sY1?Q2N!sY/f!v?&4O4O4S2gQ1|Q1}!s%$~Q21!z}&23Q!#310!s%0!~l/25Q!~K%S2h!|`7!sA%i!~E$!sz9!#4-'!s%&!sm0S2j!s51kQ!~`'!~Z'lQ!~U$!~>-E!sS'm!|/%O4S2nQ!}c,n!}c&o!}c4nO3S2pQ2iO2S2q!u%$k!}c-!sE$rO2S2sO2S2tQ!}^&Q!}Y-nQ!}T&!tK&Q2[Q!{B%mQ2]Q!{&0m!{&2u!z|2qQ2s!xK,pQ2i!xK1!tx%!sf,v!x~3kQ2r!sY1kQ2r!sY/w!x~1x!x~W!s%&ZO1S2y!wq,zO1S2{!x'/|O2S2}!sw$>!swF!s%$!y/,6O1S2~O1S30!y&/!s$3Q24Q!tE$2S31!yD332Q!#7y'2|Q31O4S33!y2,33!y2%34!y2333O3Q!u8$35Q22Q31!y/,33O3S36O2O2S37!y+633g021lQ1N!t3&33O3g022FS38!s<&!tf,4!ut0!v-<!#=#-!v5$9!v,7S3:!v<3!su2!sG1O4S3;!ud%!tiA!tl/!}z/!t%09O1S3<!tV%=O1!s$;!x{6!ss+!t3/!sj,S3>!so64S3?!u2V!sr7!wM<!uk83<!sd1S3@!sy44S3A!tkP25Q!sm1S3BO!{H'5Q!s3%O4S3C!s}S!ws5!s%%!|h3S3D!s3/!#6W%!v;/25Q!s=,O4S3F!tZM!s%+!t4,S3G!t?,!wI3!sB/O4S3H!t9J!t<2!v&/!v#/!sD,!#FZ$3IO1S3J!tB-!s$8S3KO!w[-!s3$O4S3L!tlM!tW2!to/!u//25Q!t]E!s$'Q!#<[C!u{/!s;08!sz;S3M!s924S3N!u^G!{7,MO1S3O!sk/!#4A6O!t43P!t4<=!t73!#K$-O4S3Q!y=Q;!tI0!~fC25Q!#LR,3R!sc1O4S3S!tMP3RO1S3T!tP<!sL&T!t43U!t4<i!v>45Q!#B40O4S3V!#:1'`S3W!#;z$!s$7Q1<!#:a$O2O3!#;{'g023=S3X!#:|&!s/%;!s/'?!s/'A!s/'C!s/'F!s/'H!s/'L!s/'N!s/'P!s/'Q!s/'S!s/'U!s/'Vg023]Q1}O1O3!s$?e!#>$,FO3eO4S3YQ2JQ22Q2|!#=x%Z!#=x%31O2S3[!#B/+|!s%$!#B/-!sY%!#B/'3\!#Bb1!sl$!sY0!s~&!sY,]!#Bb&Q37eO4O4S3^f6!#cv/J!#Yc,0!#Zb-i2=1i!s1$=i2>1d!s1$>i2?1F!s1$?Q1uQ!#Yo+a!y+$!#Yo'Q1wQ!#Y1%24=S3_!#Y4-25E!#Vh%@!#Y4BQ1yQ!#XF&Q!#W{&Q2gQ2xQ!uBF!#\,-=!u8%!u3%ODg026!#_d1FO5g028F!tZ$!tU+!#dv3O6g02:GS3`Q1\g02;jg02=3S3a!#O>$;f1O1g02>Cf2f1g02?bS3bf2f0O2O3i2@2H!tf%@!s+$<i2A1H!s1$AOHQ1\Q1;f0O1Q3b!#OV$S3cg02YYS3d!t$&[;S3eg02[VS3fQ3af2g02\iS3g!}I,3IO1O1S3hO1S3iO4g02^MS3jf2Q3gQ3i!wO$_jS3k!s8'f0g02aGS3l!~C,!sQ%4S3m!z$+g02bmS3nQ!#\6%2cIS3og02cgS3pQ23!#FY,mO3O2Q3pQ2A!#FS,!s<$O2i2B1q!un$Bg02dDS3qO3!z{&2!#J>&!#:qB!#:e125Q27!#41-S3r!#4@/!s?-sQ3gO2S3tg02egS3uQ3g!#J^A!#;r%!sy:Q24Q2yO1S3vO2S3wO2S3xO2S3yQ1~Q3tQ3xQ3Wf0!s1%f1Q1<g02fCg02fiO2O1S3zi2C2H3!v4$Ci2D2H!z{%D!xy%!#UO/!s/&i2E2H4!sL$EQ1qQ3yO1eQ1qg02gOS3{Q3gO1O1eO6O3!~n$!z5&!z0%g02ho!{W1!#b2-3`p,@PS_inflate_stmtAg02k4!}x,A!sY/EQ1;!}q$!~r%!~x+E!~m%Q3_f4f!xm$f0O2!#p{&!}i%i2F3st'!s3$Fi2G2z!s2%G!s+$!~&&!~s<!#Pn$2BQ2IQ2JQ2KQ2P!#SN6IQ!#]|0!#SN$Q2_!v;$A!#[$02cQ2dQ!#X^%A!s5'!#X:$A!#R:%3|!tJ'lQ!#Ue$2oQ!#TrNQ!#TN%A!#TN5Q!#T&%!tJ+w!tJ1}!tJ&32Q!#P}$34Q37Q!#9p$3ZQ!#9Z&Q!#96%AS3~!s8']!sq'!#8m&OC!#4,-cQ!#3w$Q2Jg02lVS40!#3r&mjS4!{U%zO1S42O4Q1~Q!sF,oLS43Q3vO4S44Q!#4R'30oS45!|o&!}y&XO1S46!}J&47O4S48O2g032PS49f2Q41Q42f0Q!#4E-!s:$O4S4:!#;G+!#4@&Q3oQ!#4614:!#466!s<%!#Tp%BQ!#4+53sQ41O2S4;Q3uQ41Q!~2$4<O2S4=!uh$;Q4<!~2%!s1&!#xu$C!}kC!}e,4=!}e%Q3{Q4!u|$eQ1<!tq$OO2S4>O7Q2JQ44Q48Q!v/%3Q3v!v/3!w4'?!v/I?!v/8?!v/G3O2S4@!v/$3!v/&AO2S4B!v/$@Q4A!v/&!s1%!v/UB!v/-3!v/%!u|$3eQ48Q3jf2Q45Q47O3Q3k!s3'!v-3!sG$4S4C!v-IC!v-8C!v-G5O2S4D!v-$5!v-&EO2S4F!v-$DQ4E!v-&!s1%!v-UF!v--5!#7q'O4O4!#7u633o!}{:!}>'!#O#A!s82!}R'O1S4G!s,%HO!#;A3S4I!~50!~;&!#RN$4!#Pj'S4KO4S4LQ1~!t\>!tY+!t89MQ!sl%N!#3z,!#=K>!sr&!#U:%S4O!sy5P!sf$ZO1S4QO4S4R!s~>!uQ%!sl7SQ!sd%TO2S4UO2!zp$L!zp&IQ4K!zp+IQ4K!zp3I!uM&V!zpIV!zp8V!zpGIO2S4W!zp$I!zp&XO2S4Y!vo$WQ4X!zp&!s1%!zp811!zp>Y!zp-IO!zp'Q2JQ4NQ4U!v6$N!v6&M!v6/M!v66!x]'Z!v6IZ!v68Z!v6GMO2S4[!v6$M!v6&\O2S4]!v6$[Q4\!v6&!s1%!v6U]!v6-M!v61RQ4T!#8,%PQ4Q!u{3P!yq&^!u{I^!u{8^!u{GPO2S4_!u{$P!u{&`O2S4a!u{$_Q4`!u{&!s1%!u{Ua!u{-PO!#8,+!us%S!us6!|f'b!usIb!us8b!usGSO2S4c!us$S!us&dO2S4e!us$cQ4d!us&!s1%!usUe!us-S!us,!#CT$!#7u4O:Q1kg035!#Dy%!$7;FkO9p,IPS_note_counters_siteA_r2g037L!stC!$3/%g039!$9q2O2Q!$6K%!$8qK!$5XNS4fg03:V!t0@!$4v&4fO:S4gO=g03<8g03=Qg03?1!sU'4fQ4gg03@K!$By,g03Ag!uK2!#Vu-!#J}93|Q!#H;'!#ts/}!#Q^>!s%;4!#f|D4h!#sj1!#IW+1~Q!#s2$4hQ!#r|%4i!#Ij+!s?&1O2Q!#Ic&f0!s9%!#[v/!sK'!#[v%!#J+'4ieO4O4g03CG!v?$!$JX'O@g00BAg02IX!s@/Q18Q19Q1UQ3hO1S4jQ2^O6g02K=!sM6!sE&OPo").
Qed.
  Lemma arm21_I : AU_A21.AU_A21_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ ASpMachI3.EKA.
  Proof using rc RESV.
    ltac2:(KReplay.run1z (kr_t_ASpMachI4c ()) [] "##r[p%1p%2p%3p'2g03Dcp,2rcp,4RESVg001Tg002jS10g0048S11g005D!sL/O2S12g006QS13!s?$O1g007\S14g008gS15O6g00:6Q10Q11Q12Q!sP+O4S16g00;I!sC:7g00<\S18g00>1S19g00?FS1:!t9,@^S1;g00BAg00LG!u92NDS1<g00O_S1=g00Q:S1>g00RNS1?g00SaS1@Q!sv+Q!sq$U7S1Ag00VfS1Bg00ICS1Cg00XHS1Dg00XkS1Eg00YIS1FQ!s%1g00YnS1GO1O1O1S1H!s/'IO1!t~$ZSS1JQ1DQ1EQ!sD'pB1000S1Kg00[5S1LQ1Jg00[SS1MQ1MQ!w?$GNS1NO2S1OQ1NO2!s\'Q1NQ1JQ1N!s7-g00\3S1Pg00]KS1QQ1=f5f4f3f2f1f0O6f0pB0000i202stpB0120i211z!s1$1i222pv!s2$2i232HA!s2$3i241L!s1$4i251m!s1$5g00JeS1R!wZ,_1!s2$!vv3`TS1S!xL-Tg00b2!sQ5Q!sL0Ug00cS!sL2!xP&Q1AO4g00e!yK%g00fhQ1<Q1=Q1>Q1?O4S1VQ!xP5hBQ!s>$g00i^!sW/Q1CO5S1WO3S1Xg00k?!sO%Q!s9%YQ!u]+Q1TQ!tj$lX!tj2O2S1Zg00nCS1[!v3,oe!sN6\g011HS1]!sN+130S1^!s5,4XS1_g016F!|2$4Q15O3S1`OAS1ag00FFS1b!xs$Ng017n!yF$LQ1OO2S1cO1S1dg018N!v?&19m!uf/!y%+8!vD51;L!v92!sT+9g01<o!so;!vA1Q1ZQ!u~+Q1\Q!uc+Q!u^+Q1_Q1`OAi262nb!ym$6i271n!s1$7!zH'81o!s1$8g01>O!vm&!tp/!u91Q16Q17Q1AQ1CQ1Bg01?n!wJ2g01AQ!wV'3S1eg01Bm!sK2!zQ4fg01DN!sLCgQ1dQ1Pg01EnS1hg01GTS1i!wd$Lg01H5g01HNS1jQ1Lf0g01HeQ1c!sC%IAS1k!x7'f3O4O3O1i291!v<%9S1lg01I^f0O1O3g01K:f3!#6>/!~J'!~H':2ds!sb$:!~C%!w+%!tr%Q1QQ!th&lg01La!s}+N=!s}@!#3A$!sw/g01OdS1mg01Q<!#4h$E@S1nQ1bO3S1o!t3$PQ1h!zo%RMS1pQ1JQ1b!wT$RgQ1bg01T8g01U!s=%f3g01V`Q11Q!sn$f4O4g01Wl!sD$O4O2S1qg01YAS1r!se%Ycf2f1O2O2!u<$Zk!ws&!y@+!w|-!#3R'CQ!xn$\I!xHCsg01]j!sLCt!#3%&1_L!sRCuQ1fQ1gg01`mS1v!}{$NQ!#8>$wQ1wg01aGS1xQ1jQ1w!yC$ab!s{2O2S1yO3S1zQ1xg01cAS1{Q1k!sp%f0O3S1|g01c]S1}!#:R01d;S1~!s4$~!s@-~!s57!s82GO1O1S20!s,%1O!s$+S22!s/'3!s:,4!s,%5!sN/6O2Q1{g01d`S27Q26Q1}!#;b$2S!~J$e=S29!u=-2:!xH$2i2;2i!#:F$;g01eZS2;!vK%f6S2<Q!s%=g01fU!tR,!t\/=g01g4S2>g01h[S2?!#6['i;S2@Q2@O4S2AO4S2Bg01iYS2C!w]%Q2BQ1yO3Q1xQ!w@-Q2BO3S2DQ26O2S2EQ1{Q28Q!uH'!sE&FO2S2GO2g01j4S2H!xC$g01kYS2I!yM'!t@$m:S2J!t=$=Q2>Q2Ag01mUS2KQ2K!tI$pg01n4S2Lg01nTS2M!}h$2g01o4S2N!{x$oTS2O!|2%!#?d%2PQ2O!sP%Q1pQ2LQ2M!sG%Q2NO3S2Q!#?F%2QQ2Of3f2!sa'g01ol!s`%f1n20010!s#$12!s-%!~~%5!#7r$S2RQ!ty%2PpB1!s>$1!s>$Sf0Q2=g020O!uT$>O2S2Tg00CYS2U!t_$NO2S2V!tm+!ux$T!to&dO3i2<2H0pB212<O5O4Q2CQ2EQ2G!w0&!v;$Q2Lg020oS2W!ud&2NO3Q1{!v+1XQ1{!v+1W!v+0Y!v+'YQ1{!v+121L!v+MZ!xt'X!v+1[f0Q!yJ$Q!ug,W!s8%!ug,!ua%Q2ZQ!sV%8Q2F!sV18Q2F!sV3O4O4O4S2\Q1vQ1w!s%$xQ1z!zv'|Q!~~1!s%1!~a/~Q!~C%S2]!|[7!sA%^!~=$!sz:~!sz-~Q!sm1S2_!s51`Q!~X'!~R%Q!~M$!~6-=!sP'a!|$%O4S2bQ!}V,b!}V9bO3S2cQ2^O2S2d!}V$`!}V-!sE$eO2S2fO2Q!}Q&Q!}L-bQ!}G&!tE&Q2RQ!{5%aQ2TQ!zp0a!zp0!zj2dQ2f!x<,cQ2^!x<1!tr%!xl;`Q2e!sV1`Q2e!xl;g!xlX!s%%I!w^1h!s3/i!x]%27!snF!s%%!xl+0O1S2jO1S2k!t//!s$3Q1}Q!tB$2S2l!y%4!#7V%Q2iQ2lO4S2m!xo-m!xo9mO3Q!u/+l!xi-mO3O2O2S2n!xf7mg021lQ1p!t&&2mO3g022FS2o!s<'!t]'!v'0~!uz<!sA/!v%%p!uy7S2q!v03!su2!sG1O4S2r!u^&!tiA!tl/!}S/!t%/pO1S2s!tV%tO1!s$;!xo7~!s|-!sv+!sj+S2u!so64S2v!u2V!sr7!wM=!uk7!uZ%!s$,S2w!sy44S2x!tkQ~Q!sm1S2yO!ti'~Q!s3%O4S2z!s}S1!ws5!s%$!|\3S2{!s3/|!s1'!t#-~Q!s=,O4S2}!tZN!~,+!t4+S2~!t?,!wI3!sB/O4S30!t9K!t<11!v&/!v#/!s/+!#F$$3!s'$2!tB-!s$8S33O!w[,!s3%O4S34!tlN!tW2!to/!u//~Q!t]E!s$'!t5:!u`2~!tM62!sz<S35!s924S36!u^H!t='35O1S37!sk/!y06!sG1O4S38!t4;!#Iz%!sc-!#JQ-O4S39!y=P!#K>$!tl;!wf7!#K{,3:!sc1O4S3;!tMP3:O1S3<!tP=!sL%<!t43=!v><^!u84~Q!#Ae0O4S3>!#:1'`!#;k$!s$7Q2U!#:^$O2O3!#;o'g023=S3?!#:y%!s/&r!s/'v!s/'x!s/'z!s/'}!s/&30!s/'4!s/'6!s/'8!s/'9!s/';!s/'=!s/'>g023]Q1wO1O3!s$?e!#=t+2>O3e!#B'$1{Q2i!#=l/lO2!#Ac+i!s%$!#Ac-!sS&!#B;9l!s%$!sV/!sx'!#B;0Q2neO4O4S3@f6!#eL/J!#Y%,2!#Z$-i2=1i!s1$=i2>1d!s1$>i2?1F!s1$?Q1mQ!#Y0+Q!xr$!#Y''Q1qQ!#XE%24=!#XE-25E!#Uy%<!#XEBQ1sQ!#WW&Q!#W4&Q2\Q2gQ!u?F!#[H-=!u5%!u0%ODg026c!#e93g028F!tZ$!tU+!#e~3O6g02:GQ1Kg02;jg02=3!#NN$;f1O1g02>Cf2f1g02?bf2f0O2O3i2@2H!tW%@!s+$<i2A1H!s1$AOHg03FG!#Z'6C!#c=+g03HJO6Q1ag03I!#f4&!tm55g03KW!sE=Q1XQ1Y!v{$!vl%Ug00D3!#oQ&nQ1bQ1N!sm$MM!#og5!#fk%6O2g02IX!vL18Q19Q1E!#4^%3!~R&S3AQ2V!vW$K=!sW6!sE&OGo").
Qed.
  Lemma arm22_I : AU_A22.AU_A22_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ ASpMachI3.EKA.
  Proof using ST_AU_A22. exact ST_AU_A22. Qed.
  Lemma arm23_I : AU_A23.AU_A23_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ ASpMachI3.EKA.
  Proof using rc RESV.
    ltac2:(KReplay.run1z (kr_t_ASpMachI4c ()) [] "#$QIp%1p%2p%3p%4p'2g03O4p,2rcp,4RESVg00NDS10g00O_S11g00Q:S12g00RNS13g00SaS14g00?FS15!sb$O1g00@^S16g00ICS17g00JeS18!sE+3Q5g03R[g03T>!s<+1c]S19g00YIS1:g00YnS1;O1O1S1<g03UYS1=g023=S1>g017nS1?g00GNS1@O1Q1>Q1@g03W9S1A!s4+XUg023]S1BQ1@O1O3O3S1CQ1BQ1?!s8%1S1DO3S1Eg03Z3!t]$Q!uB+!v$&O3g01iYS1Fg01cAS1Gg01i;S1HQ1<O2Q1GQ1<!s1&@!tG$1aGS1Ig01RMS1Jg01n4S1Kg020oS1Lf1f0O2g01o4S1MO3Q1Gf2f1O2pB1000S1NQ1G!sK%Q1JQ1KQ1L!sG%Q1MO3S1O!sO%Q1OQ1Gf3f2!sa'g02!t,'f1n20010!s#$12!s-%0i201mpB0120i211n!s1$1S1P!u0%Q1NpB1120!s+$1S1Qf0Q!u]$g00CYS1R!t\$MO2S1SO3i221HpB2122Q1PQ!sT%<!s%$SO3!s?%O4Q1Fg02egS1T!sr$=!vQ&=g03[OS1U!vV'Q1I!uf%g03\kS1V!uz'!vB$T!vB1WQ1T!vB1V!vB0X!vB'XQ1T!vB13]H!vB?!v=%!v8%!tg'W!v5/!v2&=Q1S!tJ+!uP,MO3d!us'!v4,=Q1U!sV-L!s8%!sV3O4!zW'g01HNS1Y!s6'f0Q1EO3g022FS1Z!sn$!s@%Q1Cf1O3Q!sR-1Q1D!s812g03]hS1[O3f0!sc22O3g03_B!s:-!s1,!tO0[O3i231x!v:$!s[$^S1\!su0!}/&`8S1]!s4'1d`S1^Q19Q1:Q1:g01d;S1_Q1_!s7%!s%$_!s+-!s8+!sJ2!~n&`O1S1aO1!s$C!t@+!sr1!sl&bO1S1cO1S1d!s7%eO!yT$!#31+!u6%Q!#3V&Q!u:-!ti1_!s81!sA5!t:$fO1S1g!t:%hO1S1i!u1H!u4/!s%%!u7&jO1S1k!s2%l!sa+!u80S1m!xv0Q1m!uB$!wt/!uV=!uP2!uM5!s%%!uN$n!tV%o!s,%pO1S1q!uO7O1S1r!uT7:Q!uG%sO1S1tO1S1u!sV'v!uM5w!u=Z:!s>7!s8+!yo$x!tE'y!u69!sE'z!u<1!s%%!yf${!sO-!u-2|!u-Bz!xg:!s2%!xg&}O1S1~O1S20O1S2!t`'22!t>423!t>Q!v1+aO1S24!t#'5!uC826!uCT!s+%xO1S27!t%%8!vH:29!vHWn!w@-!sx4:!yJQ!s~/!u:2hO1S2;!t:0!s$0S2<!tl327O1S2=!sH,>!tm3?!tmA!sy51{O1S2@O!ue:A!ueK!{t2!ue+!}v:!{]7!zK$B!uO%C!t]9D!t]0!#456]!tk:!{n5!tw/!}\&S2E!t}9S2F!xI4t!sA'G!s,%H!#8F5!tj<!sv0!sy'!}@%I!tG-!sxXv!sa]!t[+l!tSb!vg&!saN!#7w/_Q!{L,!skP!wj/!#9a1!s5-!},?!xV4k!sD-!tYC!#={C!|//!|>2g!tb=!s$%Q19Q25!tT^!{m;!s%$!#6C,!s$6S2J!zo7IO1S2K!sO-!tiN!sx0!tT+!tF1!su[:!v|1s!uE3!tv^!~M%!ucc!s+%u!tb[!#512!ul/_!t51o!ur4!s$-!vQ4!sZ%}O1S2L!sQ0!};[:!t_4!t4%p!ta;S2MQ!#:v2!vzBMQ!#6{E!}Q>_!t~:!#H%Ne!sD-!tY2DO3!s$CS2NO3S2OO3S2PO3S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO!t#$!#MK0wQ!#Hv52W!sO5|!sO8V!sO423!sO8U!sO56!sO8T!sO59!sO8S!sO5:!sO8R!sO5?!sO8Q!sO5A!sO8P!sO5D!sO8OO3g021lS2X!vk0m!sT8NO3Q1R!s9-O2!xg9!s_0CQ1[O3ef3f0O6pB0122f0O!#SF/2!ye$g022`S2Y!s@/4!sc$f0n!#W1&0!sh,!#WG,2110!s3&i242H!#T5$4!#T;'aV!t^,E!t^%OEg03ao!#`e-Q10Q11Q12Q13Q14!#^'+Q16O9g03ch!#a<11Tg002jS2Zg0048S2[g005D!sL/O2S2\g006QS2]!#a?+7\S2^g008gS2_O6g00:6Q2ZQ2[Q2\Q!sP+O4S2`g00;I!sC:ag00<\S2bg00>1S2c!u+0Q1Rg00D3!sc%g00E@S2dg00FFS2eQ1@O5g03eL!t'6Q2^Q2_O6O2g00hBg00fh!v?/O4S2fQ14g00i^!vX17O5S2gO3S2hg00k?Q!sO$Q!s9%ig01?n!#b+1g01AQ!uL'3S2jg01Bm!sK2Q16g00`TS2k!uw-lg01DN!sQ5Q!sL0mQ!#e=,0U7S2ng03@K!ti-g00_1!snCog00b2!sLCpg02W[!s7$!yqFQ2ng00VfS2qQ17g00XHS2rg00XkS2s!#74%!#Q$$S2tO1!u9$ZSS2uQ2rQ2sQ!#[7&!#a6%2vg00[5S2wQ2ug00[SS2xQ2xQ2[Q1@O2S2y!s-$!sW'Q1@Q2u!|+$!s7+g00\3S2zg00]KS2{Q11f5f4f3f2f1f0O6f0pB!|}%52st!|w$5i261z!s1$6i272pv!s2$7i282HA!s2$8i291L!s1$9!#b&$!w^,Q2oQ2pg00cS!v~2!vb'2nO4g00e3S2|!sI%!x+%!vk1hQ2i!s|6lX!s|2O2S2}g00nCS2~!s:&g00oe!sN530g011HS31!sN+130S32!s5,4XS33g016F!|Z$!|J$3S34OAS35Q!|z$!s%$?!wO$wQ2yO2S36O1S37g018!{$%g019m!yB/!w7+8!u_3g01;L!}-2!sT+9S38g01<o!sr9S39!v@3Q2}Q!u}+Q30Q!ub+Q!u]+Q33Q34OAi2:2nb!x-$:!#g2$!xW';1o!s1$;g01>O!vg&!{`?`Q2aQ2nQ17Q2qQ2jQ2lQ2mQ37Q2zg01EnS3:g01GTS3;!vU$wg01H5Q1YQ2wf0g01HeQ36!s>%IAS3<!v{'f3O4O3O1i2<1!tz%<S3=g01I^f0O1O3g01K:f3!#5K/!{D'!{B'=2ds!sb$=!{=%!uj%!tm%Q2{Q!tc%!s}$La!s}+N=!s}@!|;%!sw/g01OdS3>g01Q<Q2[Q2dQ2eO3S3?!uE$zQ3:!yT$JQ2uQ2e!z0$RgQ2eg01T8g01UJ!s=$f3g01V`!si+f4O4g01Wl!sD$O4O2S3@g01YAS3A!se%Yc!#m2$O2!u2$Z!#4v$!wy-!wv-!#4{'7Q2jg01\I!|:2!#5`23Bg01]j!sLCC!}\'1_L!sRCD!y9%g01`mS3EQ2x!|i%O2S3FQ3FQ1IQ1YQ3F!y4$ab!sv2O2S3GO3S3H!sO$GQ3<!sf%f0O3S3I!#KK3!#Gd1!#KT1!#H<02LO1S3J!#G[+S3!#PU%S3!#K?'S3M!s,%N!sN/OO!#rX$^Q3O!tR$a!tz%Pg01e=S3Q!tt/R!wu$2i2>2i!#6c$>g01eZS3SQ3Fg01f6S3TQ!s%=g01fU!tM,!tW/Ug01g4S3Vg01h[S3W!#4h&HQ1HO4S3XO4S3YQ1F!w,%Q3YQ3GO3!vm2Q3YO3S3ZQ3OO2S3[!sB$PQ!u>'!sE&\O2S3]O2g01j4S3^!wk$g01kYS3_!xp'3Yg01m:S3`!t=$UQ3VQ3Xg01mUS3aQ3a!#us,1nTS3b!#us,g01oTS3c!#ux/3dQ3c!#ux/3b!#ux-3e!#;O%3eQ3c!#ux01ol!#uxJS3fQ!to%3d!#y2/3gf0Q3Ug020O!uJ$VO2S3h!#u[+3b!u^$hO!#u['i2?2H0pB212?O5O4Q1FQ3[Q3]!#vF'!w2$!#vF/!wD&!#vF/?!sV,PQ3\!sV1PQ3\!sV3O4O4O4S3iQ3EQ!|p+!|M,I!#Te<!#Th3!{t%S3j!z97!sA%k!{n&9!st:!}#-!sm1S3l!s51mQ!|6'!|0%Q!|'$!{l-!{g&S3n!yh%O4S3o!{>-o!{>9oO3S3pQ3kO2S3q!sB$m!{>-!sE$rO2S3sO2Q!{9&Q!{4-oQ!{/&!tE&Q3fQ!y#%nQ!xr3n!xr0!xl2qQ3s!x<,pQ3k!x<1!tr%!xl;mQ3r!sV1mQ3r!xl;t!xlX!s%$!#F1$!w^,!#[e,S3v!#5M'!snA22!sk/!s$'Q19Q!sv$2S3w!x]4!#4h&3vQ3wO4S3x!xK-x!xK9xO3Q!tc'3w!xE-xO3O2O2S3y!xB7xQ!#SG$!t$&xO3Q!$#o$3F!tV,!#`W5:!s81!#af'C!u`3S3z!uo3!sc2!sG1O4S3{!tWH!tZ/!|n/!sD-2BO1S3|!tV%}O1!s$;!x27_!s|-!ty+!sj+S3~!so64S40!u2V!sr7!w;=!uk7!uZ%!s$,S4!sw4O4S42!tkQ_Q!sm1S43O!ti'_Q!s3%O4S44!s}S1!ws4!#i+-S45!s3/6!s1'!su-_Q!s=,O4S47!tPN!s%'!t4,S4!#k3,!w?3!sB/O4S49!t9K!t<11!ux/!s/$!#x4,!s$6S4:O!w2-:!tM';!tMN!tS/:!tP1!th/d!tV?!s$,!t0:!x<2_!tH6!#E/-!s$1S4<!s924S4=!#46M_Q4<O1S4>!sk/!xd6!sG1O4S4?!t4;!#FE%!sc-!#Fo-O4S4@!xqP!#G\$!tl;!wa7!#HA,4A!sc1O4S4B!tMP4AO1S4C!tP=!sL%C!t43D!v><k!u84_Q!#@R0O4S4E!sf%2Y!#:z$!s$7Q1R!#9o$O2O3!#:~+1>!s/1{!s/&40!s/'2!s/'4!s/'7!s/'9!s/';!s/'=!s/'?!s/'@!s/'B!s/'D!s/'EQ1BQ3F!#mB$!s$=e!#<|,VO3e!#@g$1GQ3v!#<t/wO!$>,+!sA$!#@G0!sS'!#@w8wQ3w!sV1!sx'!#@w0Q3yeO4O4S4Ff6!#^'/J!#Tf,7!#Ue-i2@1i!s1$@i2A1d!s1$Ai2B1F!s1$BQ3>Q!#Tr'2{!xi$!#Tr'Q3@Q!#T4%24=!#T4-25E!#Qm%0!#T4BQ3BQ!#SF&Q!#R{&Q3iQ3tQ!u?F!#W,-@!u5%!u0%ODS4Gg026c!#fZ3g028F!t]$!#`#'!#_m3O6g02:GQ2vg02;jg02=3!#N,$6f1O1g02>Cf2f1g02?bf2f0O2O3i2C2H!#\:$C!s+$?!s+$2OHg03fb!tADf0Q!#_R-37Q!#a^%g03h[!#_=HQ38Q!#^\`!u&$!#^V/!s+$;Q4Gg03jA!xH%!u665g00BAg02IX!ua1bQ2cQ2sQ1dO1S4HQ1S!v}$K=!sM6!sE&ONi2D3PSR!{D$Do").
Qed.
  Lemma arm24_I : AU_A24.AU_A24_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ ASpMachI3.EKA.
  Proof using rc RESV PS_zib_libA_r2.
    ltac2:(KReplay.run1z (kr_t_ASpMachI4c ()) [] "##<Fp%1p'2g03l5p,2rcp,4RESVg001Tg002jS10g0048S11g005D!sL/O2S12g006QS13!s?$O1g007\S14g008gS15O6g00:6Q10Q11Q12Q!sP+O4g00;I!s@;<\S16g00>1S17g00?FS18!t3,@^S19g00BAg00CYS1:g00D3!st%g00E@S1;g00FFS1<g00GNS1=O5g03mY!tA6Q14Q15O6O2g00hBg00fhg00NDS1>g00O_S1?g00Q:S1@g00RNS1AO4S1Bg00SaS1Cg00i^Q1>Q1?Q1@Q1Ag00ICO5S1DO3S1Eg00k?Q1BQ1CQ!s9%Fg00JeS1G!uK+1?n!s2$Q!u_-1AQ!v4'3S1Hg01Bm!sK2Q!v#$`TS1I!v_+S1Jg01DN!sQ5Q!sL0Kg02O\!sL&!tk%!s}02QUQ1EQ1Fg02SDg02T`S1LQ!uf$VfS1MO3Q1=g02Gap-0g02HOg02Hhg01RMS1NQ1=f0g01i;O3O4i202pvpB0120g02V?Q!sr$Q!sm%HQ1JQ1KO>g00e3!tb;!t]%Q!vU-0_1!u]COg00b2!sLCPg00lX!sL2!y$$nC!t<,oe!sH611H!sH+130!s2,4Xg016F!z1$!yy$3OAp,>PS_zib_libA_r2g03noS1!xX'g040h!t3&Q!t3-42e!sH+3jA!sH&!v@4!{L$?1!sQ+2:Gg00XHS1Rg00XkS1Sg00YIS1TQ!s%1g00YnS1UO1O1O1S1V!s/%O1!uo$ZSS1WQ1RQ1SQ!sA'pB1000S1Xg02;jg02=3f0O2S1YQ19f!s^$2>Cf2f1g02?bf2!sD%ZO3i212H1!xz$1i222H0!s2$2i231H!s1$3Q1XQ!so-44^f2f1Q1ZO3!s^%!sX%!sS%g02Djg046>g047cg049HQ1=Q1WQ1=!tw'Q1Xg01Q<!~]$;Q1<O3S1[Q1[g017nS1\!sR$Q1\g00[SS1]Q1]!sR$=O2S1^!s-$O1S1_Q1_g04:f!~P/f5f4f2f1f0f6O:Q1N!sn$1UJQ1<!va%1V`S1`!tK+f4O4Q!s6/5O4O3!s_$;g04<JS1a!sC0Q!s6/6!sS+\Q1]g00[5Q1^O2!vI$=VS1b!sR0Q!s6/7!sb/^!sX$>gS1c!sH0Q!s6/8O4O3g04@7!ui0:f9f8f7f6f5f;f4f3f2f1O?i242_!x4%4i252H!wk%5!w}5i263LBL!s3$6i272LA!s2$7i282ps!s2$8i292d'!s2$9i2:1d!s1$:i2;1m!s1$;i2<2H!s`%<g04ARg04C3g04DTQ1OQ1Pg02I!~9%!#:[%Q16Q17!{2$!{d+1d;Q!{d'!{h%dQ1:g01n4g01o4O2S1eO6g02K=!sr7dQ1eO6OXo").
Qed.
  Lemma arm25_I : AU_A25.AU_A25_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ ASpMachI3.EKA.
  Proof using rc RESV.
    ltac2:(KReplay.run1z (kr_t_ASpMachI4c ()) [] "##gup%1p%2p'2g04F5p,2rcp,4RESVg001Tg002jS10g0048S11g005D!sL/O2S12g006QS13!s?$O1g007\S14g008gS15O6g00:6S16Q10Q11Q12Q!sS+O4g00;IS17!sC;<\S18g00>1S19g00?FS1:!t9,@^S1;g00BAg00CYS1<g00D3!st%g00E@S1=g00FFS1>g00GNS1?O5g04GY!tA6Q14Q15O6O2g00ICS1@g00JeS1A!tA+1OdS1Bg01Q<!sd$=Q1>O3S1Cg00[5S1Dg00\3S1Eg01EnQ1?g01RMS1Fg00ZSS1GQ1>!sn$RgQ1>g01T8g01UJ!s=$f3g01V`!t#+f4O4g01Wl!sD$O4O2S1Hg01YAS1I!se%Ycf2f1O2O2O3g04HjS1J!t{$g00NDS1Kg00O_S1Lg00Q:S1Mg00RNS1Ng00SaS1OQ!vn+Q1;g04JMQ!wr8f3f2O6f1f6f4f5g01Zk!s@$Q1LQ1MQ1N!so0!y8&Q1@g01?n!sP&!x$,1AQ!xU'3S1Pg01\I!sK2!t]$0`TS1!sQ+4S1Rg01]j!sQ5Q!sL0Sg00_1!sLCTg00b2!sLCUg01_L!sLCVg01Bm!sLCWg01DN!sLCXg01`mS1Yg00[SQ1?Q1?O2S1ZQ1Zg01aGS1[g01HNS1\Q1Zf0g01ab!s|2O2S1]O3S1^Q!sT$cAS1_g01IAS1`!sz%f0O3S1ag01c]S1bg00YIS1cQ!s%'g01d;S1d!s4$d!s=+!s2$!s55!s80g00YnS1eO1O1S1fO1S1gO1S1hO1!s$'S1i!s/'j!s:,k!s,%l!sN/mO2Q!u2$d`S1nQ1mQ1b!t;-e!sN'o!ul%pg01e=S1q!u\/r!|1$2i202ivpB0120g01eZS1s!vt%f6S1tQ!s%=g01fU!td,!tn/ug01g4S1vg01h[S1w!tG%g01i;S1xQ1xO4S1yO4S1zg01iYS1{Q!x%$Q1zQ1]O3Q1[Q1_Q!w_'Q1zO3S1|Q1mO2S1}!sB$pQ!uH'!sE&~O2S20O2g01j4S2!{U%g01kYS22!yr+zg01m:S23!t=$uQ1vQ1yg01mUS24Q24!tI$Fg01n4S25g01nTS26f1f!t$%o4S27O3g01oTS28!#3s$pB1000S29Q28!sP%Q1FQ25Q26!sG%Q27O3S2:!sO%Q2:Q28f3f2!sa'g01ol!s`%f1n20010!s#$12!s-%0i211m!wm$1i221n!s1$2S2;Q!u'%29pB1121!s+$2S2<f0Q1ug020O!u^$vO2S2=Q1<!td$7O2S2>!tr+Q1uQ2=!tt&dO3i232H0pB2123O5O4Q1{Q1}Q20!w5'[!sa%g020oS2?!ui&27O3Q1_!v11@Q1_!v11?!v10A!v1'AQ1_!v1121L!v1?!v+%!v#'B!tj&2@!v#1Cf0Q!yO$Q!ug,?!s8%!ug,!ua%Q2BQ!sV%pQ1~!sV1pQ1~!sV3O4O4O4S2DQ1Y!w'$Z!v8$^!z{'a!}M1!s%2!#3$-dQ!~Z%S2E!|`7!sA%F!~T$!sz:d!sz-dQ!sm1S2G!s51HQ!~]'!~W%Q!~R$!~;-u!sP'I!|,%O4S2JQ!}[+2J!}[82JO3S2KQ2FO2S2LQ1_Q2H!}[,!sE%MO2S2NO2Q!}V&Q!}Q,2JQ!}L%!tE'Q2;Q!{0$2IQ2=!wW-6!s8%!wW4!zj&2LQ2N!x<+!t`$!x<0!tr&!xl:2HQ2M!sV1HQ2M!xl;O!xlX!s%2oO!x_6P!s3/Q!xl&n!s}L!#9|'fO1S2RO1S2S!t55!s$,Q1bQ!tB$2S2T!y84!#7j%Q2QQ2TO4S2U!x~-U!x~9UO3Q!u/'2T!xx-UO3O2O2S2V!xu7Ug021lQ1F!t&&2UO3g022FS2W!s<&!t]+!v'0d!uz=!sA-!v%%X!uy7S2Y!v03!su2!sG1O4S2Z!u^&!tiAc!~L1!#>r62XO1S2[!tV%\O1!s$;!xo7d!s|-!sv+!sj+S2]!so64S2^!u2V!sr7!wM=!uk7!uZ%!s$,S2_!sy44S2`!tkQdQ!sm1S2aO!ti'dQ!s3%O4S2b!s}S1!ws5!s%$!|\3S2c!s3/d!s1'!t#-dQ!s=,O4S2e!tZN!#8&'!t4+S2f!t?,!wI3!sB/O4S2g!t9K!t<11!v&/!v#/!s/+!#ED&2!#FI,!s$9S2iO!wX-!#Fl$4S2j!tiN!tT2!tl/!u+/dQ!t]E!s$'!t5:!u]2d!tM7!t2<S2k!s924S2l!u^H!{4+kO1S2m!sk/!#4>6m!t43n!t4<m!t74l!sa1o!y:Q!uY2!~cCdQ!#LF,2p!sc1O4S2q!tMP2pO1S2r!tP=!sL%r!t43s!t4;2F!u84dQ!#Aq0O4S2t!#:-'`!#;h$!s$7Q1<!#:[$O2O3!#;l'g023=S2u!#:v&!s/%Z!s/'^!s/'`!s/'b!s/'e!s/'g!s/'j!s/'l!s/'n!s/'o!s/'q!s/'s!s/'tg023]Q1ZO1O3!s$?e!#=q,vO3e!#I{%_Q2Q!#=i-2TO2!#Ao+Q!s%$!#Ao-!sS&!#BG9T!s%$!sV/!sx'!#BG0Q2Ve!#BK$vf6f5f4f3f2f1f0OJO?pB!#M6$42p!#Q~$4i252ds!s2$5i261z!s1$6i271i!s1$7i281d!s1$8i291F!s1$9Q1BQ1CQ1DQ1Eg00]K!y/$FQ!#]:%Q1HQ!#\T%24=!#\T+Q!#\O%Q1K!#[B,!#\63KoQ!#`e7!#\6225E!su,!#\6=Q1PQ1RQ1SQ1TQ1UQ1VQ1WQ1XQ2DQ2OQ!vI=!vC':2st!s2$:!v>%!v9%!v4%!v/%g00e!tu%g00fh!uW/O4S2w!u\50hBQ!s>$g00i^!v01@O5S2xO3g00k?!sL%Q2xO3Q!#b+'!u@%g00lX!#Z[3g00nC!s4&g00oe!sH611H!sH+130!s2,4Xg016F!wD$4Q15O3OAg04MQ!uS'U7O2g02I!tF%!w'+8Q19g00Xk!~l$gO1O1S2yQ2>O6g02K=!sT5Q!sE&OCo").
Qed.
  Lemma arm26_I : AU_A26.AU_A26_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ ASpMachI3.EKA.
  Proof using rc RESV.
    ltac2:(KReplay.run1z (kr_t_ASpMachI4c ()) [] "##6cp%1p'2g04OPp,2rcp,4RESVg001Tg002jS10g0048S11g005D!sL/O2S12g006QS13!s?$O1g007\S14g008gS15O6g00:6Q10Q11Q12Q!sP+O4g00;I!s@;<\S16g00>1S17g00?FS18!t3,@^S19g00BAg02O\!s?$g00fhg00NDS1:g00O_S1;g00Q:S1<g00RNS1=O4S1>g00SaS1?Q!sy+Q19g02QUg00hBQ1>Q1?g00i^Q1:Q1;Q1<Q1=g00ICO5S1@O3S1Ag00k?!sQ%Q!s9%Bg02SDg02T`S1C!si%VfS1DO3g00GNS1Eg02Gap-0g02HOg02Hhg01RMQ1Ef0g01i;O3O4i202pvpB0120g02V?Q!st$Q!so%1?n!u'$!u3,g01AQ!v['3S1Fg01Bm!sK2!uX$0`TS1G!w-+S1Hg01DN!sQ5Q!sL0IO>g04Q4g01iYS1Jg04Rcg01aGS1Kg04TKS1LQ!s1$V8S1M!s1%W^S1N!s1%YIS1O!s1%[7S1P!s1%\iS1Q!s1%^ZS1R!s1%`DS1S!s1%b3S1T!s1%c[S1Ug04eHS1!z8$WO2S1XO2S1YO2S1ZO2S1[O2S1\O2S1]O2S1^O2S1_O2g04g8Q1JQ1LQ1_g04h_!s4$MQ1^g04jK!s4$NQ1]g04l0!s4$OQ1\g04mZ!s4$PQ1[g04oJ!s4$QQ1Zg051=!s4$RQ1Yg052o!s4$SQ1Xg054X!s4$TQ1Wg056F!s4$UQ1Vg057mg059YO4!s$81g00e!{q%!ys'!w^0AQ1Bg00Je!{s,_1!x/Ag00b2!sIDlX!sI2O2g00nC!t6,oe!sH611H!sH+130!s2,4Xg016F!~?$4Q15O3OAg03KW!uR;O5!uT'3@K!|g-Q1FQ1HQ1Ig033og00CYS1`g00D3!#3D$g00E@g00FFQ1EO5g05;H!#3^&!tH$4O2g02I!uW%!#4l%Q16Q17g00Xkg00YIS1ag01d;S1bQ1aQ1bg00YnO1!s$'S1cQ1`g01n4g01o4O2S1dO6g02K=!s~5Q1cQ1dO6OHo").
Qed.
  Lemma arm27_mut_I : ArmStmtA.mutate_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIB HPA AI GSZ.
  Proof using ST_AU_A27_MUT. exact ST_AU_A27_MUT. Qed.
  Lemma BK27_I : ArmBudA.bud_keepA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI (fun _ => True) 27%N.
  Proof using rc RESV. exact (BudConcA.bud_keep_mutA RESV ZArmsModel.ZSD ZArmsModel.ZSI). Qed.
  Lemma BKK27_I : ArmBudA.blk_keepA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI (fun _ => True) 27%N.
  Proof using rc RESV. exact (BlkConcA.blk_keep_mutA RESV ZArmsModel.ZSD ZArmsModel.ZSI). Qed.
End MachI4.
