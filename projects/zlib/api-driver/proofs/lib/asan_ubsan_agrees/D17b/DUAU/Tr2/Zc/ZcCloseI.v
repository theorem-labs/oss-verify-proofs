                                                                                                                           
                                                                                                                     
                                                                                                 
                                                                                                                  
                                                                                                                             
                                                                                                                        
                                                                                                               
                                                                                           
                                                                                                               
                                                                                                                      
                                                                                                                   
                                                                                                                      
                                                                                     
                                                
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
    pose proof (SmOcc6a.stack_malloc_occ6a_2 : FrameOccA.stack_malloc_occ6a
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AIz) 2) as HSM2.
    pose proof ASpMachFkI.hfake2_I as HFAKE2. pose proof ASpMachFkI.hfake3_I as HFAKE3.
    pose proof GlobShzItabA.gs_itabTopA as IMG_TREES.
    pose proof GlobShzImgA.gs_infimgTopA as IMG_FACTS.
    pose proof (GlobShzTopA.gs_frameTopA AIz ASpMachI.aci_I_eq) as IMG_FRAME.
    assert (CR : ZcInfRStmtA.inflate_R_stmtZA AIz RESV) by exact inflate_R_I.
    assert (CS : ZcInfSStmtA.inflate_S_stmtZA AIz RESV) by exact inflate_S_I.
    assert (CW : ZcInfWStmtA.inflate_W_stmtZA AIz RESV) by exact inflate_W_I.
    assert (INF : ZcHkStmtIA.inflate_zcA AIz RESV) by (eapply ZcInfTopA.inflate_zc_okA; eassumption).
    constructor; [ eapply ZcC2MainA.compress2_proofA | eapply ZcU2MainA.uncompress2_proofA
                 | eapply ZcC2MainA.compress_proofA | eapply ZcU2MainA.uncompress_proofA ].
    all: try zclLeaf.
                                                                                                 
                                                                                        
    all: try lazymatch goal with |- DUAU.Tr2.Zc.ZcHkStmtA.deflateInit2_zcA _ _ => eapply ZdInitTopZcA2.deflateInit2_zcA_ok end.
    all: try lazymatch goal with |- DUAU.Tr2.Zc.ZcHkStmtA.deflateEnd_hkA _ _ _ _ => eapply ZcDEndA.deflateEnd_zcA end.
    all: try lazymatch goal with |- DUAU.Tr2.Zd.ZdDeflW4A.deflate_hkA1 _ _ => eapply ZdDeflW4TopA.deflate_hkA1_of end.
    all: try lazymatch goal with |- DUAU.Tr2.Zc.ZcHkStmtIA.inflateInit__zcA _ _ => eapply ZcIInitA.inflateInit__zcA_ok end.
    all: try lazymatch goal with |- DUAU.Tr2.Zc.ZcHkStmtIA.inflateEnd_hkA _ _ _ _ => eapply ZcIEndA.inflateEnd_zcA end.
    all: zclLeaf.
  Qed.
End Cases.
