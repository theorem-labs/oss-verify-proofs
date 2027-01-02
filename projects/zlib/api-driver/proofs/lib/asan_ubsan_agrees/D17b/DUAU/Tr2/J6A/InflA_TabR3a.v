                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                           
                                                                                                                  
                                                                                                              
                                                                           
                                                                                                                
                                                                                                               
                                                     
                                                                                                                   
                                                                                                                 
                                                                                                                   
                                                                       
                                                                                                              
                                                           
                                                                                                                                                                                                                                                                             
                                                                                                                 
                                                                                                                              
                                                                                                                                                                                                     
                                                                                         
                                                                                                                     
                                                                                                            
                                                                                       
                                                                         
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InfcLoop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Ll1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_TabR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_TabR2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require Import IvA.
                                                                                                                         
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_ClR11a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac mfw := apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEAN_w; [lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hy;
                  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].

Lemma disp_TABLE : forall flush w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.dispatch OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_TABLE OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

                                                         
Lemma itab_LL_J : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab2a.itab_LL = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.ill_J.
Proof. vm_compute. reflexivity. Qed.

Section Arm.
  Variable HP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (put0 put1 : Z) (M M' : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> HP v RNG M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> HP v RNG M'.
  Hypothesis ITC : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.itcall_ia v (HP v RNG) RNG.
                                                                                                                
                                                                                                       
  Hypothesis CLH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.arm_stmtA_W OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODELENS HP.

  Theorem arm_TABLE_HC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.arm_stmtA_H OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE HP.
  Proof using HP_mf ITC CLH.
    intros v RNG w R M C FP Hm HE PI HPM.
    destruct w as [s c r]. cbn [w_s] in Hm.
                                                                                                                     
    assert (N4 : 0 <= ir_next r).
    { pose proof PI as (_ & LRq & _). unfold LRNGq in LRq. cbv zeta in LRq.
      destruct LRq as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rnq & _). exact Rnq. }
    pose proof (fun p0 p1 M1 M2 H MF H0 H1 => HP_mf v RNG p0 p1 M1 M2 C H MF H0 H1) as HPmf.
    destruct HE as (HM & HX & (HF & HV & _) & C512 & _).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    rewrite (disp_TABLE (ca_flush v) (mkW s c r) Hm).
    pose proof (RGA_of_pinvc v _ PI N4) as RG.
    pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _). cbn [w_r] in Rput.
    destruct (tab_nb v C RNG FP s c r R M HM HF HV RG)
      as (R1 & r1 & [(HN & MS1 & HE1) | (HN & MS1 & LR1)] & Ep & Eo & Er & Ei & El).
    - iv16; rewrite (arm_TABLE_run (ca_flush v) s c r r1 HN). cbv zeta.
      destruct ((286 <? is_nlen (tb_s s (ir_hold r1))) || (30 <? is_ndist (tb_s s (ir_hold r1)))) eqn:Hc.
      + destruct (tab_badR v C RNG FP (HP v RNG) HPmf s c r r1 R1 M HM HX PI Hm HPM HE1 Ep Eo Er Ei El Hc)
          as (R2 & M2 & MS2 & POST & HP2).
        exists R2, M2, (pca_arm BAD).
        split; [rewrite <- itab_A_eq; exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        split; [exact POST | exact HP2].
      + destruct (tab_okR v C RNG FP (HP v RNG) HPmf s c r r1 R1 M HM HX C512 PI Hm HPM HN HE1 Ep Eo Er Ei El Hc)
          as (R2 & M2 & MS2 & HMn2 & HX2 & HF2 & H23 & H5 & H20 & H26 & H10 & H11 & H15 & PI2 & HP2 & MF2).
        rewrite itab_LL_J in MS2.
        destruct (arm_LENLENS_J HP HP_mf ITC CLH v RNG (iset_mode (iset_have (tb_s s (ir_hold r1)) 0) LENLENS) c
                    (cdrop (cdrop (cdrop r1 5) 5) 4) R2 M2 C FP eq_refl HMn2 HX2 HF2 H23 H5 H20 H26 H10 H11 H15
                    PI2 HP2)
          as (R3 & M3 & pc3 & MS3 & POST3 & HP3).
        exists R3, M3, pc3.
        split; [rewrite <- itab_A_eq;
                exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
        split; [| exact HP3].
        refine (arm_postA_chain v (mkW s c r)
                  (mkW (iset_mode (iset_have (tb_s s (ir_hold r1)) 0) LENLENS) c (cdrop (cdrop (cdrop r1 5) 5) 4))
                  M M2 _ R3 M3 pc3 _ _ POST3).
        * cbn [w_s]. split; [reflexivity | split; reflexivity].
        * cbn [w_r]. replace (ir_put (cdrop (cdrop (cdrop r1 5) 5) 4)) with (ir_put r) by (cbn; congruence).
          exact (MFRAMEA_of0 v _ _ _ _ MF2).
    -                                                           
      iv16; rewrite (arm_TABLE_leave (ca_flush v) s c r _ HN).
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF
                                  & AmZ & HI0 & I47 & HNI & AmI).
      pose proof (lmemA_next v (mkW s c r) r1 M C HM Ep Eo Er El Rput) as HM1.
      cbn [wset_r w_s w_c w_r] in HM1.
      set (M1 := wbytes M (zw (fa_ofA (ca_sp v) + 536)) (Z_to_le_bytes 8 (ca_I0 v + ir_next r1))) in *.
      assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M M1) by (subst M1; mfw).
      assert (MF0 : MFRAMEA0 v (ir_put r) (ir_put r) M M1).
      { subst M1. apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia]. }
      exists R1, M1, pca_leave.
      split; [rewrite <- itab_A_eq; exact MS1|].
      split; [| exact (HPmf _ _ _ _ HPM MF0 ltac:(lia) ltac:(lia))].
      cbn [arm_postA]. split; [reflexivity|].
      split; [| cbn [w_r]; rewrite Ep; exact (MFRAMEAN_of v _ _ _ _ MFN)].
      unfold loop_postA.
      split; [exists (ir_ret r1); destruct r1; exact HM1|].
      split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
      split; [apply sbA_refl | exact LR1].
  Qed.
End Arm.

                                                                                                                  
                                                                                                                   
                                                                                     
Theorem arm_TABLE_H (HP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> (word -> option byte) -> Prop)
  (HP_mf : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (put0 put1 : Z) (M M' : word -> option byte),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> HP v RNG M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> HP v RNG M')
  (ITC : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.itcall_ia v (HP v RNG) RNG)
  (LENH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenWa.arm_stmtA_L7 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN_) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.arm_stmtA_H OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE HP.
Proof. exact (arm_TABLE_HC HP HP_mf ITC (InflA_ClR11a.arm_CODELENS_W HP HP_mf ITC LENH)). Qed.
End FXG.
