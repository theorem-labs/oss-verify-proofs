                                                                                                                           
                                                                                                                     
                                                                                                 
                                                                                                                  
                                                                                                                             
                                                                                                                        
                                                                                                               
                                                                                           
                                                                                                               
                                                                                                                      
                                                                                                                   
                                                                                                                      
                                                                                     
                                                
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA SmFk6a AsanCalleeFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShA FrameShAI FrameRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Itab6aF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbMcF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6AF Require IfSpecF IffspecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_G4Sa InflA_LenWa Callee6iaF InflLoop6a InflLoopT6a
  InflLoopTH6a InflGzHdA15 InflGzExtA5 InflGzExtA4 InflGzNamA5 InflGzComA5 InflGzHcrcA4 InflG1DiA4 InflG1TdA6 InflG1ChA7
  InflG1LnA2 InflG1BdA1 InflA_StA2a InflA_CpA2a InflA_LenA6a InflA_LxA1a InflA_DiA4a InflA_DeA1a InflA_MtA2a InflA_LitA1a
  InflA_MemA InflA_TabR3a InflA_LlR6a InflA_ClR11a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHpA ZcHpmfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI.
                                                         
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog InflateInvC InflateInvW InflateInvCall HarnessFacts InfcLoop InfcCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SmOcc6a AsanCalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinF A_updwinFW A_uwFromWinF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aProofF Ck6aNcF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AsanLawsAI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ADslRanges.
                            
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA AsanCalleeF6a DeflInstWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA ZcHkStmtA ZcHkStmtIA ZcC2MainA ZcU2MainA ZcDEndA ZcIInitA
  ZcInfTopA ZcIEndA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitTopZcA2 ZdDeflW4TopA ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzTopA GlobShzItabA GlobShzImgA ASpMachFkI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2StuckOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2FactsU ZcU2TotU ZcU2DtOkU ZcU2CarInitU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zi Require A_infwMsgA.                                                    
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHookA ZcUwGDBA ZcInfRStmtA ZcInfSStmtA ZcInfWStmtA ZcInfRtopFA
  ZcInfStopFA ZcInfWJFA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZcCloseI () := KReplay.lz_vm "##~:C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr23D6A7SmOcc6aDstack_malloc_occ6a_2!t6n9FrameOccAB!t85!t6j5AsanW=AM!t%%iface5AHEAP!t/j2Sp8ASpMachI4AI_IK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI3!u6m:!u6&FkI8hfake2_II!wEo5ABase7alayout00C9!t'[LibA5ExecF9footprintI!st\Spec8AsanCtrl6astate00I!wD+4Init9Datatypes4list00!v9v6ablock00I45stdpp9bitvector;definitions2bv00!yv>N02!u3<6option!uU45Logic3and00C;!uPh7L!xV$A8amem_rngC!ycx_fake!t%p;AFake!#3'$6FAKESZ!vL82eq!vf/!~F60C56Stdlib6ZArith6BinInt1Z6modulo!#3+?1!~:~3_I!wUv4ablk!uj<3add!uIm<GlobShzItabA;gs_itabTopA!t1m;!t1&TopA<glob_s!s3%!|0kShadowA3shzC:!syd6DAUImg5psegs!#93F1!u>r4shz0!wEuImgA=gs_infimg!xQn5AUB218Ck6aStmt<ck_tabs_!u=y!y\%s_frame!zgq!#?a'8aci_I_eq!~;v9in_ranges!#Bs}3aci!#>V[3Lib3Mem2wa!{@r9s!s-$_ofC!#;~7notC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewK!#=FB2C=!yCiZc8ZcCloseI5Cases;inflate_R!#8ak2Zc;ZcInfRStmtA@!t0,stmtZA!uB~!uB&S!uBuS!uB1S!uB~!uB1W!uBuW!uB1W!uB'!t5l9!t5$TopA>!t3'zc_ok!t1n:ZcHkStmtIA!vI+zcAK!t/l7Zc!vE$8zc_libDA!#Bol!v?$C2MainA@compress2_proof!vAk3D6A=AsanCalleeR6aE!sX$memset_run6aR_ok!#6$i:AsanLawsAI?fake_flag_AI_of!#8}o:AInstanceF8AHI_free!u9j!#W/$RelA@!u8$release_AH!}7md=ZdInitTopZcA2Cde!zx$Init2_zcA_ok!#3X{7errci_I!t/|:aci_rseg_I!#Q7;:comparison!#Q{-!sL>1!sLH3!#=/76eq_ind!#N}74True!#Rg95False!to4!s_/1!t?89!s_$_ind!#Lu;2le!wH|6hfkb!#8~n7ZcDEndA>!zg&End_zc!#7mld<ZdDeflW4TopA?!t4&_hkA1_ofI=!t5x2OP7FPS!#[-$!#6mm:DeflInstWA!~7'!#6f$gF_AIw!#6hvrame_geo!#6ho!#>f$DeflStmtA<DEFL_STACK_!#:<n6SmFk6aG!#ft/!vN$PFk_!#<[p!#>i$A6HKA_ZCK!#^;;1!}m>t!x/j5ZRepA6hka_za!#X|<powK!#\e:!#5jH2!u#vf!szp7hka_hdr!|%u>!|%%hb!|$s9ZcU!#C@$Bun!#CBy!#8#$IInitAC!#F[%Init_!#>a&!#DQwF!#DQ6F!t=m!#9E$IEnd!#J4'!#9E&!#^;Z2DU!#4[$U2StuckOk9inf_stuc!#FWa!t$%:ZcU2FactsU>car_!#K/&u2!t+r=ui!t'r8ZcU2TotU>tot!t&r!{j$DtOkU8u2_dt!#Jec!s}%<ZcU2CarInitU;!w6%it2_u!w3r;!w3$!t$$2!#O9v?!~u'!~tt!#4'+A!#4'+!t4&".
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

#[local] Abbreviation AIz := (@ASpMachI.AI_I rc).
#[local] Abbreviation HPz := (ZcHpA.HPZ AIz).

                                                                                                             
                                                   
#[local] Abbreviation IFF := IffspecF.inflate_fast_spec6aF_ok.

                                                                    
Lemma ITF_Z : Callee6iaF.itable_run6aF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AIz).
Proof.
  exact (Itab6aF.itable_run6aF_ok _ _ (FrameHeapA.aheap_frame_of_AI AIz) SmFk6a.stack_malloc_run6aPFk_2
           FrameRelA.fake_release_AHI AsanCalleeFk6a.asan_memset_run6aFk_ok).
Qed.

Lemma HP_mf_Z : forall (v : icvA) (RNG : footprint) (put0 put1 : Z) (M M' : word -> option byte),
  ictxA v -> HPz v RNG M -> InflA_G4Sa.MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v -> HPz v RNG M'.
Proof.
  exact (ZcHpmfA.HP_mfIZ AIz (FrameShAI.frame_sh_AI_of _) (FrameShAI.frame_blk_AI_of _)).
Qed.

Lemma ITC_Z : forall (v : icvA) (RNG : footprint), ictxA v -> IAFP v RNG -> InflA_G4Sa.itcall_ia v (HPz v RNG) RNG.
Proof.
  refine (ZcHpmfA.ITCZ AIz ITF_Z _).
  intros L0 RNG0 RNG1 st0 st1 LB0 m m' H H'.
  exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AHI_fixed L0 RNG0 RNG1 st0 st1 LB0 m m' H H').
Qed.

Lemma LENH_Z : InflA_LenWa.arm_stmtA_L7 LEN_.
Proof. exact (InflA_LenA6a.len__armA_L7 InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok IFF). Qed.

Lemma AMEMCPY_Z : IbMcF6a.asan_memcpy_run6aM.
Proof. exact AsanCalleeFk6a.asan_memcpy_run6aFk_ok. Qed.

                               
Lemma arm_TABLE_Z : InflA_G4Sa.arm_stmtA_H TABLE HPz.
Proof. exact (InflA_TabR3a.arm_TABLE_H HPz HP_mf_Z ITC_Z LENH_Z). Qed.

Lemma arm_LENLENS_Z : InflA_G4Sa.arm_stmtA_H LENLENS HPz.
Proof. exact (InflA_LlR6a.arm_LENLENS_H HPz HP_mf_Z ITC_Z LENH_Z). Qed.

Lemma arm_CODELENS_Z : InflA_G4Sa.arm_stmtA_H CODELENS HPz.
Proof. exact (InflA_G4Sa.arm_stmtA_H_of_W _ _ (InflA_ClR11a.arm_CODELENS_W HPz HP_mf_Z ITC_Z LENH_Z)). Qed.

                                                                     
Lemma armsTH_Z : forall m, HEAD <= m <= SYNC -> InflLoopTH6a.arm_stmtA0TH HPz m.
Proof.
  intros m Hm.
  destruct (Z.eq_dec m HEAD) as [->|N0]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzHdA15.arm_HEAD_simAT)|].
  destruct (Z.eq_dec m FLAGS) as [->|N1]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzExtA5.arm_FLAGS_simAT)|].
  destruct (Z.eq_dec m TIME) as [->|N2]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzExtA5.arm_TIME_simAT)|].
  destruct (Z.eq_dec m OS) as [->|N3]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzExtA5.arm_OS_simAT)|].
  destruct (Z.eq_dec m EXLEN) as [->|N4]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzExtA5.arm_EXLEN_simAT)|].
  destruct (Z.eq_dec m EXTRA) as [->|N5]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzExtA4.arm_EXTRA_simAT)|].
  destruct (Z.eq_dec m NAME) as [->|N6]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzNamA5.arm_NAME_simAT)|].
  destruct (Z.eq_dec m COMMENT) as [->|N7];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzComA5.arm_COMMENT_simAT)|].
  destruct (Z.eq_dec m HCRC) as [->|N8];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of _ InflGzHcrcA4.arm_HCRC_simA))|].
  destruct (Z.eq_dec m DICTID) as [->|N9];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1DiA4.arm_DICTID_simAT))|].
  destruct (Z.eq_dec m DICT) as [->|N10];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1DiA4.arm_DICT_simAT))|].
  destruct (Z.eq_dec m TYPE) as [->|N11];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1TdA6.arm_TYPE_simAT))|].
  destruct (Z.eq_dec m TYPEDO) as [->|N12];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1TdA6.arm_TYPEDO_simAT))|].
  destruct (Z.eq_dec m STORED) as [->|N13];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _
              (arm_stmtA0T_of_T _ (arm_stmtAT_of _ (InflA_StA2a.stored_armA AMEMCPY_Z))))|].
  destruct (Z.eq_dec m COPY_) as [->|N14];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _
              (arm_stmtA0T_of_T _ (arm_stmtAT_of _ (InflA_CpA2a.copyu_armA AMEMCPY_Z))))|].
  destruct (Z.eq_dec m COPY) as [->|N15];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _
              (arm_stmtA0T_of_T _ (arm_stmtAT_of _ (InflA_CpA2a.copy_armA AMEMCPY_Z))))|].
  destruct (Z.eq_dec m TABLE) as [->|N16]; [exact (InflLoopTH6a.arm_stmtA0TH_of_H HPz _ arm_TABLE_Z)|].
  destruct (Z.eq_dec m LENLENS) as [->|N17]; [exact (InflLoopTH6a.arm_stmtA0TH_of_H HPz _ arm_LENLENS_Z)|].
  destruct (Z.eq_dec m CODELENS) as [->|N18]; [exact (InflLoopTH6a.arm_stmtA0TH_of_H HPz _ arm_CODELENS_Z)|].
  destruct (Z.eq_dec m LEN_) as [->|N19];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _
              (InflA_LenA6a.len__armA InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok IFF))))|].
  destruct (Z.eq_dec m LEN) as [->|N20];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _
              (InflA_LenA6a.len_armA InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok IFF))))|].
  destruct (Z.eq_dec m LENEXT) as [->|N21];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_LxA1a.lenext_armA)))|].
  destruct (Z.eq_dec m DIST) as [->|N22];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_DiA4a.dist_armA)))|].
  destruct (Z.eq_dec m DISTEXT) as [->|N23];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_DeA1a.distext_armA)))|].
  destruct (Z.eq_dec m MATCH) as [->|N24];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_MtA2a.match_armA)))|].
  destruct (Z.eq_dec m LIT) as [->|N25];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_LitA1a.lit_armA)))|].
  destruct (Z.eq_dec m CHECK) as [->|N26];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1ChA7.arm_CHECK_simAT))|].
  destruct (Z.eq_dec m LENGTH) as [->|N27];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1LnA2.arm_LENGTH_simAT))|].
  destruct (Z.eq_dec m DONE) as [->|N28];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1BdA1.arm_DONE_simAT))|].
  destruct (Z.eq_dec m BAD) as [->|N29];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1BdA1.arm_BAD_simAT))|].
  destruct (Z.eq_dec m MEM) as [->|N30];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_MemA.mem_armA)))|].
  destruct (Z.eq_dec m SYNC) as [->|N31]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflLoopT6a.arm_syncAT)|].
  exfalso. unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_,
    COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC
    in *.
  lia.
Qed.

                                      
Theorem loopTH_Z : InflLoopTH6a.loop_stmtATH HPz.
Proof. exact (InflLoopTH6a.inf_loop_simATH HPz armsTH_Z). Qed.
End FXG.

                                                                         
Section Cases.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation AIz := (@ASpMachI.AI_I rc).
                                                                                                                         
                                                                                                                       
  Lemma hfkb_I : forall L RNG st LB (m : word -> option byte) c F n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AIz L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F n) LB ->
    F mod 64 = 0 /\ n mod 64 = 0.
  Proof.
    intros L RNG st LB m c F n H HIN. unfold ASpMachI.AI_I in H.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AI_of_E in H.
    destruct H as (_ & _ & _ & HFK).
    assert (FK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.AFAKE L LB m) by exact HFK.
    destruct FK as ((G0 & _) & _ & _ & _ & _ & _ & _ & _ & FB).
    destruct (FB c F n HIN) as ((C0 & _) & EN & pos & _ & EF & _).
    split.
    - rewrite EF. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_frame_al64 L c pos G0 C0).
    - rewrite EN. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize.
      rewrite Z.pow_add_r by lia. change (2 ^ 6) with 64. rewrite Z.mul_comm. apply Z.mod_mul. lia.
  Qed.

                                                                                            
  Lemma errci_I : ZcHookA.zc_ci_errnoA AIz.
  Proof. pose proof ASpMachI.img_factsI as IFI. destruct IFI. unfold ZcHookA.zc_ci_errnoA. eassumption. Qed.

                                                                                                                 
                                                                                                                       
  Lemma aci_inf_I : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AIz)
                               /\ fst iv <= InflCtx6a.IA_ORDER /\ InflCtx6a.IA_DISTFIX + 128 <= snd iv.
  Proof.
    exists (AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000). split.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AI_of_DRV_CI.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In].
      repeat (first [left; reflexivity | right]).
    - cbn [fst snd]. split; vm_compute; congruence.
  Qed.

                                                                                                      
  Local Ltac zcJ :=
    first [ assumption
          | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zi.A_infwMsgA.msgv_okA
          | exact DUAU.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_0
          | exact DUAU.Tr2.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok
          | exact DUAU.Tr2.FrameRelA.fake_release_AHI
          | exact (DUAU.Tr2.AsanLawsAI.fake_flag_AI_of _)
          | exact (DUAU.Tr2.AsanLawsAI.frame_hb_AI_of _)
          | exact (DUAU.Tr2.AsanLawsAI.frame_geo_AI_of _)
          | exact (DUAU.Tr2.FrameShAI.frame_sh_AI_of DUAU.Tr2.AsanW.AInstanceF.AHI_free)
          | exact (DUAU.Tr2.FrameShAI.frame_blk_AI_of DUAU.Tr2.AsanW.AInstanceF.AHI_free)
          | exact DUAU.Tr2.Zi.A_updwinFW.auwA_enterW_ok
          | exact DUAU.Tr2.Zi.A_uwFromWinF.auwA_from_win_ok
          | exact InflCallC.padc_proof
          | exact InfcLoop.dispatch_okc
          | exact InfcCall.entryc
          | exact errci_I
          | (intros ?; exact DUAU.Tr2.AUB21.Ck6aProofF.crc32_run6aF_ok)
          | (intros fx'; exact (@DUAU.Tr2.AUB21.Ck6aNcF.adler32_run6aF_nc_ok fx'))
          | (intros fx'; exact (@loopTH_Z fx' rc))
          | solve [ eapply ZcUwGDBA.uwc_okZA; first [ exact aci_inf_I | exact hfkb_I | assumption ] ] ].

  Theorem inflate_R_I : ZcInfRStmtA.inflate_R_stmtZA AIz RESV.
  Proof. apply ZcInfRtopFA.inflate_R_okZF; zcJ. Qed.

  Theorem inflate_S_I : ZcInfSStmtA.inflate_S_stmtZA AIz RESV.
  Proof. apply ZcInfStopFA.inflate_S_okZF; zcJ. Qed.

  Theorem inflate_W_I : ZcInfWStmtA.inflate_W_stmtZA AIz RESV.
  Proof. apply ZcInfWJFA.inflate_W_ZA; zcJ. Qed.

                                                                                                                 
                                                                               
  Lemma aci_rseg_I : forall lo hi, AddrAU.seg0_lo <= lo -> hi <= AddrAU.seg0_hi + 0x1000 ->
    exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AIz)
               /\ fst iv <= lo /\ hi <= snd iv.
  Proof.
    intros lo hi Hlo Hhi. exists (AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000). split.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AI_of_DRV_CI.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In].
      repeat (first [left; reflexivity | right]).
    - cbn [fst snd]. split; assumption.
  Qed.

                                                                                                              
                                                     
  Local Ltac zclLeaf :=
    lazymatch goal with
    | |- 0 < _ < _ => split; vm_compute; reflexivity
    | |- 0 <= _ => vm_compute; congruence
    | |- exists iv, In iv _ /\ fst iv <= DUAU.Tr2.RTlsA.RERRNO_A /\ _ <= snd iv => exact errci_I
    | |- exists iv, In iv _ /\ fst iv <= _ /\ _ <= snd iv => apply aci_rseg_I; vm_compute; congruence
    | |- forall fx, DUAU.Tr2.D6A.DeflApiF6a.deflate_run6agF _ _ _ _ =>
        let fx' := fresh "fx" in intros fx';
        apply (@DeflInstWA.deflate_run6agF_AIw fx' rc AIz (DUAU.Tr2.AsanLawsAI.frame_geo_AI_of _)); vm_compute; congruence
    | |- _ => zclLeafX
    end
  with zclLeafX :=
    first [ assumption
          | exact DUAU.Tr2.D6A.AsanCalleeR6a.asan_memset_run6aR_ok
          | exact DUAU.Tr2.D6A.AsanCalleeF6a.asan_memset_run6aF_ok
          | exact (DUAU.Tr2.AsanLawsAI.fake_flag_AI_of _)
          | exact (DUAU.Tr2.AsanLawsAI.frame_hb_AI_of _)
          | exact (DUAU.Tr2.AsanLawsAI.frame_geo_AI_of _)
          | exact DUAU.Tr2.FrameRelA.fake_release_AHI
          | exact DUAU.Tr2.AsanLawsAI.heapfkI
          | exact DUAU.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_0
          | exact DUAU.Tr2.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok
          | (intros ?; exact SmFk6a.stack_malloc_run6aPFk_1)
          | exact SmFk6a.stack_malloc_run6aPFk_1
          | exact ZcU2StuckOk.inf_stuck | exact ZcU2FactsU.car_inflate_u2 | exact ZcU2FactsU.ui_inflate_u2
          | exact ZcU2TotU.tot_inflate_u2 | exact ZcU2DtOkU.u2_dt_ok | exact ZcU2CarInitU.car_init2_u
          | exact ZcU2FactsU.ui_init2_u2
          | exact errci_I
          | exact hfkb_I ].

  Theorem ZCL_I : ZcStmtA.zc_libDA AIz RESV GlobShzTopA.glob_shzTopA.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZcCloseI ()) [] "##KBp%1p%2p'2g0000p,2rcO1g001X!s2$g003@S10!s3'4aS11!sL&O2g0069S1!s-$WS13g007<S14O1O1S15O3S16eQ16g007a!t&,9?S17g00:\S18g00;jS19g00=:S1:g00=ZS1;!sP$?6S1<g00?YS1=Q13!s%4!t9&>O1S1?O1!s4%@O1!sd$@7Q1<Q1=Q!sA%S1AO1S1BpB1000S1CQ!uN&Q!uI+f4f3f2f1f0O7S1Dg00@YS1Eg00A4g00BLS1Ff5!t'$CgS1GO2S1Hg00EGS1Ig00EaS1Jg00F?Q!sO%Q12!tL%2g00F_S1KO3S1LO2!tS%i201mpB1120i212LB!s2$1i222st!s2$2i233RNG!s3$3i241L!s1$4g00G=!u,&Q17Q18Q19Q1:Q1;O1Q1CQ1DQ1EQ1H!s+$Lg00H[!ud&!u9'J3S1M!tw+GO2O3O2!ti'!td%!t^%!tX%!tQ%!tL+JPQ1Cg00L3S1Nf0O1Q!vG$MVS1Og00NiS1Pf!uw%!w~3g00P9S1Q!s4$Q!s@-!s8+!x?$RO1S1SO1S1T!x-%U!s,%V!xW%!s$/!t5'Q!s%-4!sG/S1WO4!v%$OQ!tf;!tL+!t/8!sf%g00P^S1X!sk<!sw2!u%&YO1S1Z!s{52Q1@O1S1[O4Q!s{>!uG%!sf6[O4O2!w{3g00R2!xq$!w^'Q!u#A!t,%Y!t,3O!sV8!t~$\!sH'S1]O1!vx&!t2F!s2/T!t>5!tF0\!t#+O!w4H!t&+3Q1S!t&=!yC0R!s:&4g00SVf1O1!vm8U9!#3/1g00V\!#5^&3!w2$!w5$!t+$Jg00X8g00YU!s]2O2f0O2!uJ$IQ1Bf3g00[4S1^g00\8S1_!tP$1S1`O1f4Q1`O1O3g00]QS1a!sZ%g00]jS1bQ1P!sH%3g00^gQ!#53$cO3O1Q!sR'Q!sM+^Q1_f2!ua$3Q!sL%!uY%!#48+51a!uf$5Q1Nf2!sF'!sD'62m'!sE$6!v3+_Ig00`n!uY2p,4RESV!te$bUg00d:!sH>eag00gF!sH>hm!sC9!#7M%6g00jP!sf>l1!sC9Q1Ng00mN!t+:9g00o3S1dg010b!sC$g012DS1e!x:+S1fg013eS1g!s:&g015G!sx9g0173S1hg018T!{17]O1S1i!zN%S1j!s,%kQ1M!{^I!#5S-!s2%4O1!s$E!t'$i!uD%lQ1Ig01:8S1mg01:^S1ng01;DS1oO3S1pf0Q1pg01;jQ1mQ1n!s+$mp-0f0g01<Fg01<bS1qQ1qi271cn0112700030!s#$i281epB0128g01=?Q1of0O6Q1qg01=[Q1qf0O2i291HpB2129i2:3Heq!s3$:i2;1x!sd$;S1rg01>:S1sQ1kQ1kO2dQ1rQ1sQ1lQ1lO2dO4g01>VS1tO6S1ug01@6!xx;hO4S1vg01AW!sI2g01C>S1wg01Dbf0!sD5FL!s:&!y,,g01GnS1x!t_'2Q1jO1Q1xO2dO6i2<3fx0!u>$<Q!t$$IQ!t$&O2i2=2f!u[%=Q!ym/K;S1yg01LVS1zg01M1S1{Q1Kg01MMS1|Q1y!x3%}Q1{Q!s6&g01NaQ15Q1[O2S1~O2S20g01O>Q!xP$OXO2S21Q1}dQ21Q20dO4Q1zQ!t$'P>S22!t$'23Q1{Q!s6&Q!ss%4!s]$3!sd%4!sd$!uj%Kg01QR!sa&dO9S25g01Rg!vK4S26f7O<g01TH!we9f9Q1dQ1f!v,0Uo!sS9g01W!x?$5S27!zT$YE!sP9!xd%!zG$ZfS29g01\;S2:g01]YS2;g01_6S2<g01`RS2=g01aiS2>g01cFS2?Q1Nf5f6f4f7Q1tOGg01da!u8KQ1uQ1vQ25Q!uu+fE!scL27f0Q28Q29Q2:Q2;Q2<Q2=Q2>Q!te5O8i2>3INF!|R$>i2?2CW!s2$?i2@2CS!s2$@i2A2CR!s2$Ai2B9IMG_FRAME!s9$Bi2C!s9%ACT!sX%Ci2D!s9$TREE!s9%Di2E6HFAKE3!s6$Ei2F!s6%2!s6$Fi2G4HSM!s4%Go").
Qed.
End Cases.
