                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                
                                                                                                                   
                                                                                                                 
                                                                                                                 
                                                                               
                                                                                                            
                                                                                                                      
                                                                                                                  
                                                                                                                   
                                                                                                       
                                                                                                                
                   
                                                                                                          
                                                                        
                                                                                                        
                                                                                                           
                                                                                                                       
                                                                             
                                                                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateHmBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SmFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_En6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShAI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Itab6aF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbMcF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Callee6iaF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflLoop6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflLoopT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflLoopTH6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdLoopATH. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzHdA15. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzHdA17. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzExtA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdExtA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzExtA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzNamA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdNamA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzComA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzHcrcA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflG1DiA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflG1TdA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflG1ChA7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflG1LnA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflG1BdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_StA2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CpA2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_LenA7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_LxA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_DiA4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_DeA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_MtA2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_LitA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_MemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_TabR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_LlR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_ClR11a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHPA.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

#[local] Abbreviation AIf := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AI_of
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AHI_free).
#[local] Abbreviation HPf := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwHPA.HPI AIf).

                            
                                                                                                          
Lemma ITF_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6iaF.itable_run6aF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AIf).
Proof.
  exact (Itab6aF.itable_run6aF_ok _ _ (FrameHeapA.aheap_frame_of_AI AIf) SmFk6a.stack_malloc_run6aPFk_2
           FrameRelA.fake_release_AHI AsanCalleeFk6a.asan_memset_run6aFk_ok).
Qed.

Lemma HP_mf_I : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (put0 put1 : Z) (M M' : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> HPf v RNG M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> HPf v RNG M'.
Proof. exact (A_infwHPA.HP_mfI AIf (FrameShAI.frame_sh_AI_of _) (FrameShAI.frame_blk_AI_of _)). Qed.

Lemma ITC_I : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.itcall_ia v (HPf v RNG) RNG.
Proof.
  refine (A_infwHPA.ITCI AIf ITF_I _).
  intros L0 RNG0 RNG1 st0 st1 LB0 m m' H H'.
  exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AHI_fixed L0 RNG0 RNG1 st0 st1 LB0 m m' H H').
Qed.

                                                                                                                  
                                                                                                           
                                                                                                        
                   
Lemma LENH_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenWa.arm_stmtA_L7 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN_.
Proof. exact (InflA_LenA7a.len__armA_L7K InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok). Qed.

Lemma AMEMCPY_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMcF6a.asan_memcpy_run6aM.
Proof. exact AsanCalleeFk6a.asan_memcpy_run6aFk_ok. Qed.

                          
Lemma arm_TABLE_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.arm_stmtA_H OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE HPf.
Proof. exact (InflA_TabR3a.arm_TABLE_H HPf HP_mf_I ITC_I LENH_I). Qed.

Lemma arm_LENLENS_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.arm_stmtA_H OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENLENS HPf.
Proof. exact (InflA_LlR6a.arm_LENLENS_H HPf HP_mf_I ITC_I LENH_I). Qed.

Lemma arm_CODELENS_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.arm_stmtA_H OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODELENS HPf.
Proof. exact (InflA_G4Sa.arm_stmtA_H_of_W _ _ (InflA_ClR11a.arm_CODELENS_W HPf HP_mf_I ITC_I LENH_I)). Qed.

                         
  Lemma ARMSTH_I : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= m <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.SYNC -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflLoopTH6a.arm_stmtA0TH HPf m.
  Proof.
    intros m Hm.
    destruct (Z.eq_dec m HEAD) as [->|N0]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzHdA15.arm_HEAD_simAT)|].
    destruct (Z.eq_dec m FLAGS) as [->|N1]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzExtA5.arm_FLAGS_simAT)|].
    destruct (Z.eq_dec m TIME) as [->|N2]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzExtA5.arm_TIME_simAT)|].
    destruct (Z.eq_dec m OS) as [->|N3]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzExtA5.arm_OS_simAT)|].
    destruct (Z.eq_dec m EXLEN) as [->|N4]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzExtA5.arm_EXLEN_simAT)|].
    destruct (Z.eq_dec m EXTRA) as [->|N5]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzExtA4.arm_EXTRA_simAT)|].
    destruct (Z.eq_dec m NAME) as [->|N6]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzNamA5.arm_NAME_simAT)|].
    destruct (Z.eq_dec m COMMENT) as [->|N7];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzComA5.arm_COMMENT_simAT)|].
    destruct (Z.eq_dec m HCRC) as [->|N8];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of _ InflGzHcrcA4.arm_HCRC_simA))|].
    destruct (Z.eq_dec m DICTID) as [->|N9];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1DiA4.arm_DICTID_simAT))|].
    destruct (Z.eq_dec m DICT) as [->|N10];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1DiA4.arm_DICT_simAT))|].
    destruct (Z.eq_dec m TYPE) as [->|N11];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1TdA6.arm_TYPE_simAT))|].
    destruct (Z.eq_dec m TYPEDO) as [->|N12];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1TdA6.arm_TYPEDO_simAT))|].
    destruct (Z.eq_dec m STORED) as [->|N13];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _
                (arm_stmtA0T_of_T _ (arm_stmtAT_of _ (InflA_StA2a.stored_armA AMEMCPY_I))))|].
    destruct (Z.eq_dec m COPY_) as [->|N14];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _
                (arm_stmtA0T_of_T _ (arm_stmtAT_of _ (InflA_CpA2a.copyu_armA AMEMCPY_I))))|].
    destruct (Z.eq_dec m COPY) as [->|N15];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _
                (arm_stmtA0T_of_T _ (arm_stmtAT_of _ (InflA_CpA2a.copy_armA AMEMCPY_I))))|].
    destruct (Z.eq_dec m TABLE) as [->|N16]; [exact (InflLoopTH6a.arm_stmtA0TH_of_H HPf _ arm_TABLE_I)|].
    destruct (Z.eq_dec m LENLENS) as [->|N17]; [exact (InflLoopTH6a.arm_stmtA0TH_of_H HPf _ arm_LENLENS_I)|].
    destruct (Z.eq_dec m CODELENS) as [->|N18]; [exact (InflLoopTH6a.arm_stmtA0TH_of_H HPf _ arm_CODELENS_I)|].
    destruct (Z.eq_dec m LEN_) as [->|N19];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _
                (InflA_LenA7a.len__armAK InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok))))|].
    destruct (Z.eq_dec m LEN) as [->|N20];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _
                (InflA_LenA7a.len_armAK InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok))))|].
    destruct (Z.eq_dec m LENEXT) as [->|N21];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_LxA1a.lenext_armA)))|].
    destruct (Z.eq_dec m DIST) as [->|N22];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_DiA4a.dist_armA)))|].
    destruct (Z.eq_dec m DISTEXT) as [->|N23];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_DeA1a.distext_armA)))|].
    destruct (Z.eq_dec m MATCH) as [->|N24];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_MtA2a.match_armA)))|].
    destruct (Z.eq_dec m LIT) as [->|N25];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_LitA1a.lit_armA)))|].
    destruct (Z.eq_dec m CHECK) as [->|N26];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1ChA7.arm_CHECK_simAT))|].
    destruct (Z.eq_dec m LENGTH) as [->|N27];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1LnA2.arm_LENGTH_simAT))|].
    destruct (Z.eq_dec m DONE) as [->|N28];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1BdA1.arm_DONE_simAT))|].
    destruct (Z.eq_dec m BAD) as [->|N29];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1BdA1.arm_BAD_simAT))|].
    destruct (Z.eq_dec m MEM) as [->|N30];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_MemA.mem_armA)))|].
    destruct (Z.eq_dec m SYNC) as [->|N31]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflLoopT6a.arm_syncAT)|].
    exfalso. unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_,
      COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC
      in *.
    lia.
  Qed.

  Lemma ARMSN_I : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= m <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.SYNC -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHmBridge.is_hdr m = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdLoopATH.arm_stmtATH HPf m.
  Proof.
    intros m Hm Hh.
    destruct (Z.eq_dec m HEAD) as [->|N0]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m FLAGS) as [->|N1]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m TIME) as [->|N2]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m OS) as [->|N3]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m EXLEN) as [->|N4]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m EXTRA) as [->|N5]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m NAME) as [->|N6]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m COMMENT) as [->|N7]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m HCRC) as [->|N8]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m DICTID) as [->|N9]; [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1DiA4.arm_DICTID_simAT)|].
    destruct (Z.eq_dec m DICT) as [->|N10]; [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1DiA4.arm_DICT_simAT)|].
    destruct (Z.eq_dec m TYPE) as [->|N11]; [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1TdA6.arm_TYPE_simAT)|].
    destruct (Z.eq_dec m TYPEDO) as [->|N12];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1TdA6.arm_TYPEDO_simAT)|].
    destruct (Z.eq_dec m STORED) as [->|N13];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ (InflA_StA2a.stored_armA AMEMCPY_I)))|].
    destruct (Z.eq_dec m COPY_) as [->|N14];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ (InflA_CpA2a.copyu_armA AMEMCPY_I)))|].
    destruct (Z.eq_dec m COPY) as [->|N15];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ (InflA_CpA2a.copy_armA AMEMCPY_I)))|].
    destruct (Z.eq_dec m TABLE) as [->|N16]; [exact (InflHdLoopATH.arm_stmtATH_of_H HPf _ arm_TABLE_I)|].
    destruct (Z.eq_dec m LENLENS) as [->|N17]; [exact (InflHdLoopATH.arm_stmtATH_of_H HPf _ arm_LENLENS_I)|].
    destruct (Z.eq_dec m CODELENS) as [->|N18]; [exact (InflHdLoopATH.arm_stmtATH_of_H HPf _ arm_CODELENS_I)|].
    destruct (Z.eq_dec m LEN_) as [->|N19];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _
                (InflA_LenA7a.len__armAK InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok)))|].
    destruct (Z.eq_dec m LEN) as [->|N20];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _
                (InflA_LenA7a.len_armAK InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok)))|].
    destruct (Z.eq_dec m LENEXT) as [->|N21];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ InflA_LxA1a.lenext_armA))|].
    destruct (Z.eq_dec m DIST) as [->|N22];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ InflA_DiA4a.dist_armA))|].
    destruct (Z.eq_dec m DISTEXT) as [->|N23];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ InflA_DeA1a.distext_armA))|].
    destruct (Z.eq_dec m MATCH) as [->|N24];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ InflA_MtA2a.match_armA))|].
    destruct (Z.eq_dec m LIT) as [->|N25];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ InflA_LitA1a.lit_armA))|].
    destruct (Z.eq_dec m CHECK) as [->|N26];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1ChA7.arm_CHECK_simAT)|].
    destruct (Z.eq_dec m LENGTH) as [->|N27];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1LnA2.arm_LENGTH_simAT)|].
    destruct (Z.eq_dec m DONE) as [->|N28]; [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1BdA1.arm_DONE_simAT)|].
    destruct (Z.eq_dec m BAD) as [->|N29]; [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1BdA1.arm_BAD_simAT)|].
    destruct (Z.eq_dec m MEM) as [->|N30];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ InflA_MemA.mem_armA))|].
    destruct (Z.eq_dec m SYNC) as [->|N31];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ InflLoop6a.arm_syncA))|].
    exfalso. unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_,
      COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC
      in *.
    lia.
  Qed.

  Lemma HARMS_I : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHmBridge.is_hdr m = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.harm_stmtAT m.
  Proof.
    intros m Hh. unfold InflateHmBridge.is_hdr in Hh. rewrite !Bool.orb_true_iff, !Z.eqb_eq in Hh.
    destruct Hh as [[[[[[[[Hh|Hh]|Hh]|Hh]|Hh]|Hh]|Hh]|Hh]|Hh]; subst m.
    - exact InflGzHdA17.harm_HEAD_simAT.
    - exact InflHdExtA5.harm_FLAGS_simAT.
    - exact InflHdExtA5.harm_TIME_simAT.
    - exact InflHdExtA5.harm_OS_simAT.
    - exact InflHdExtA5.harm_EXLEN_simAT.
    - exact InflHdExtA5.harm_EXTRA_simAT.
    - exact InflHdNamA3.harm_NAME_simAT.
    - exact InflHdComA3.harm_COMMENT_simAT.
    - exact (harm_stmtAT_of _ InflHdHcrcA1.harm_HCRC_simA).
  Qed.

                            
  Theorem inf_loop_simATH_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflLoopTH6a.loop_stmtATH HPf.
  Proof. exact (InflLoopTH6a.inf_loop_simATH HPf ARMSTH_I). Qed.

  Theorem hloop_simATH_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdLoopATH.hloop_stmtATH HPf.
  Proof. exact (InflHdLoopATH.hloop_simATH HPf ARMSN_I HARMS_I). Qed.

                                                               
Lemma KH_I : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (put0 : Z) (M : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> HPf v RNG M -> 0 <= put0 ->
  forall (p : Z) (M2 : word -> option byte), p <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v put0 p M M2 -> HPf v RNG M2.
Proof.
  intros v RNG put0 M C HM H0 p M2 Hp MF.
  exact (A_infwHPA.HP_mfSI AIf (FrameShAI.frame_sh_AI_of _) (FrameShAI.frame_blk_AI_of _) v RNG put0 p M M2 C HM MF H0 Hp).
Qed.

Lemma KHH_I : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hbufsA) (g : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header) (put0 : Z) (M : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> Forall (fun iv => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwHPA.inblkI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_LB v) (fst iv) (snd iv - fst iv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwHPA.hfp_ivlsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g) ->
  HPf v RNG M -> 0 <= put0 ->
  forall (p : Z) (M2 : word -> option byte), p <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g put0 p M M2 -> HPf v RNG M2.
Proof.
  intros v RNG hb g put0 M C HB HM H0 p M2 Hp MF.
  exact (A_infwHPA.HP_mfSHI AIf (FrameShAI.frame_sh_AI_of _) (FrameShAI.frame_blk_AI_of _) v RNG hb g put0 p M M2 C HB HM
           MF H0 Hp).
Qed.

                                                                                                                  
                                                                                
Lemma HPK_I : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (put0 : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> HPf v RNG M -> 0 <= put0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwHPA.inblkI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_LB v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) 24 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v))
                             + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ / 8 ->
  forall (M1 M2 : word -> option byte) (p : Z), p <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En6a.en_F v ++ [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v + 8, 4)]) M M1 -> (forall x, M x <> None -> M1 x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v put0 p M1 M2 -> HPf v RNG M2.
Proof.
  intros v RNG M put0 C HM H0 HB HS1 HS2 M1 M2 p Hp AG G MF.
  pose proof (A_infwHPA.HP_enI AIf (FrameShAI.frame_sh_AI_of _) (FrameShAI.frame_blk_AI_of _) v RNG M M1 C HM HB HS1 HS2
                AG G) as HM1.
  exact (A_infwHPA.HP_mfSI AIf (FrameShAI.frame_sh_AI_of _) (FrameShAI.frame_blk_AI_of _) v RNG put0 p M1 M2 C HM1 MF H0
           Hp).
Qed.
End FXG.
