                                                               
                                                                                                             
                                                                                                           
                                                                                                               
                                                                                                                        
                                                                                                
                                                                                                           
                                     
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio AsanCtrl AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Driver RSimProg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 ModelX NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pHeap AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.J3 Require PhiPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HwFaA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokCapsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokPrimA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokRulesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokIoA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInstA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokReqA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokRoomA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokOwnXA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokHpreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokDrvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokFinalA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStartA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvStartA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokMallocFitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokFreeFitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStartFitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokArmsAllA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStartFactsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad DslPrimD DslRunD ZHooksD ZArmsD ZArmsGen DslZlibD DslZlibDA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

                                                                                                       
Lemma H_A_cls : forall c, 1 <= c <= 31 -> 0 <= D17b.ASU.MokA.MokRoomA.H_A c.
Proof.
  assert (SP : forallb (fun c => 0 <? size_of_class c) (map Z.of_nat (seq 1 31)) = true) by (vm_compute; reflexivity).
  intros c Hc. unfold D17b.ASU.MokA.MokRoomA.H_A. apply Z.div_pos; [unfold D17b.ASU.MokA.MokRoomA.ALLOC_CAP_A, UWIN, K_USER_MAP; lia|].
  rewrite forallb_forall in SP. apply Z.ltb_lt. apply SP. apply in_map_iff. exists (Z.to_nat c).
  split; [lia|]. apply in_seq. lia.
Qed.

Definition H0_A (c : Z) : Z := Z.max 0 (D17b.ASU.MokA.MokRoomA.H_A c).

Lemma hw_ok_H0 : forall st, HighWaterA.hw_ok H0_A st -> HighWaterA.hw_ok D17b.ASU.MokA.MokRoomA.H_A st.
Proof. intros st Hw c Hc. pose proof (Hw c Hc) as E. unfold H0_A in E. rewrite Z.max_r in E by exact (H_A_cls c Hc). exact E. Qed.

Definition KS : Z := 4194304.

                                                    
                                                                                                                
                                                                                        
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicFdsA MokFreeFdsA MokMallocFdsA MokOpenStartA.
Section SpliceA.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option BvBase.byte) (mo : Model).
  Local Notation LL := (D17b.ASU.AsanTopDefs.L_start en V).
  Local Notation s0 := (D17b.ASU.AsanTopDefs.s0A LL).
  Local Notation mo0 := (D17b.ASU.AsanTopDefs.demat mo).
  Local Notation RESV := (D17b.ASU.A_j2pHeap.RESV_of LL).
  Local Notation PREM := (D17b.ASU.MokA.MokFinalA.PREM en inp w V m mo).
                    
  Local Notation NMAX := D17b.ASU.MokA.MokRoomA.NMAX_A.
  Local Notation B6 := (D17b.ASU.MokA.MokInvStartA.B6s V).
  Local Notation L6 := D17b.ASU.MokA.MokInvStartA.L6s.
  Local Notation B8 := (D17b.ASU.MokA.MokInvStartA.B8s V).
  Local Notation NL0 := D17b.ASU.MokA.MokInvStartA.NL0s.
  Local Notation NA0 := D17b.ASU.MokA.MokStartA.A0_PAGES.
  Local Notation N0 := (D17b.ASU.MokA.MokInvStartA.N0s mo).
  Local Notation Y0 := (D17b.ASU.MokA.MokInvStartA.Y0s mo).
  Local Notation H := D17b.ASU.MokA.MokRoomA.H_A.
  Local Notation LIM := D17b.ASU.MokA.MokRoomA.LIM_A.
  Local Notation OWNA := (D17b.ASU.MokA.MokRulesA.OWNA_A LIM).
  Local Notation REQOK := D17b.ASU.MokA.MokReqA.REQOK_A.
  Local Notation LOGOK := (D17b.ASU.MokA.MokCapsA.LOGOK REQOK).
  Local Notation INV := (D17b.ASU.MokA.MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA).
  #[local] Notation CAPS := D17b.ASU.MokA.MokCapsA.CAPS.
  #[local] Notation flaws := (D17b.ASU.MokA.MokPrimA.flaws REQOK LOGOK).
  #[local] Notation ZSTEP := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).

                                                                                                                    
                                                                                                
                              
                                                                                                              
                

                                           
                                     
  Lemma MI2 : forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> RSimProg.io_node n ->
    minv (strip mo) -> m_halted mo = None -> minv (strip mo') /\ m_halted mo' = None.
  Proof. exact PhiPA.MI2_pres. Qed.
                                                   
                                                               
                                 
  Lemma START_F : PREM ->
    (forall a, B6 <= a < B6 + L6 ->
       (D17b.ASU.MokA.MokInvA.in_rng a (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg LL + K_SPACE_SIZE) 0x1000 <-> ~ in_ivs a (vm_noaccess (m_vmmaps mo))))
    /\ (forall a, D17b.ASU.MokA.MokInvA.in_rng a (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg LL + K_SPACE_SIZE) 0x1000 ->
          page_in_ranges (page_base (Z_to_bv 64 a)) (m_vm_lazy mo) = false)
    /\ (forall p, page_in_ranges p (m_vm_lazy mo) = true ->
          exists b s, In (b, s) (vm_maps (m_vmmaps mo)) /\ bv_unsigned b < bv_unsigned p + page_size
                      /\ bv_unsigned p < bv_unsigned b + bv_unsigned s)
    /\ (forall a n, In (a, n) (vm_noaccess (m_vmmaps mo)) -> 0 < bv_unsigned n)
    /\ (forall q, In q (m_vm_lazy mo) -> bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0).
  Proof.
    intros (J & _). destruct (D17b.ASU.MokA.MokStartFactsA.start_factsA _ _ _ _ _ _ J) as (S1 & S2 & S3 & S4 & S5).
    split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4| exact S5].
  Qed.

                                      
  Lemma HLIM : LIM = target_alloc_limit.
  Proof. vm_compute. reflexivity. Qed.
  Lemma HNA : NA0 <= Z.of_nat NMAX.
  Proof. unfold D17b.ASU.MokA.MokRoomA.NMAX_A. rewrite (Z2Nat.id 16777216) by lia. vm_compute. discriminate. Qed.
  Lemma HNL : asan_eager + Z.of_nat NMAX * 4096 <= target_alloc_limit.
  Proof. unfold D17b.ASU.MokA.MokRoomA.NMAX_A. rewrite (Z2Nat.id 16777216) by lia. vm_compute. discriminate. Qed.
  Lemma HK : D17b.ASU.MokA.MokDrvA.COSTM <= KS.
  Proof. unfold D17b.ASU.MokA.MokDrvA.COSTM, KS. lia. Qed.
  Lemma HKS : 0 <= KS.
  Proof. unfold KS. lia. Qed.
  Lemma HH0 : forall c, 0 <= H0_A c.
  Proof. intros c. unfold H0_A. lia. Qed.
                                                                                                                  
                                                        
  Local Opaque D17b.ASU.MokA.MokRoomA.NMAX_A.

                                                             
  Lemma HB_of : PREM -> 0 <= NL0 <= 2 ^ 30 /\ 0 <= NA0 <= 5 * 2 ^ 20 /\ 0 <= N0 <= 2 ^ 12 /\ 0 <= Y0 <= 2 ^ 45
                        /\ 0 <= KS <= 2 ^ 22.
  Proof.
    intros HP. pose proof HP as (J & _).
    assert (NY : 0 <= N0 <= 2 ^ 12 /\ 0 <= Y0 <= 2 ^ 45) by (eapply D17b.ASU.MokA.MokInvStartA.start_n0y0; eassumption).
                                                              
                                
    let x := eval vm_compute in NL0 in change NL0 with x.
    let x := eval vm_compute in NA0 in change NA0 with x.
    unfold KS. lia.
  Qed.

                                       
  Lemma amr_i : PREM -> D17b.ASU.MokA.MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA REQOK.
  Proof. intros HP. exact (D17b.ASU.MokA.MokMallocFitA.amr_fit RESV B6 L6 B8 NL0 NA0 N0 Y0 KS (HB_of HP)). Qed.
  Lemma hfr_i : PREM -> D17b.ASU.MokA.MokLogicA.AFREE_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA.
  Proof. intros HP. exact (D17b.ASU.MokA.MokFreeFitA.hfr_fit B6 L6 B8 NL0 NA0 N0 Y0 KS (HB_of HP)). Qed.
                                                                                              
  Lemma amrF_i : PREM -> D17b.ASU.MokA.MokLogicFdsA.AMALLOC_FDS NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA REQOK.
  Proof. intros HP. exact (D17b.ASU.MokA.MokMallocFdsA.amr_fds_fit RESV B6 L6 B8 NL0 NA0 N0 Y0 KS (HB_of HP)). Qed.
  Lemma hfrF_i : PREM -> D17b.ASU.MokA.MokLogicFdsA.AFREE_FDS NMAX B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA.
  Proof. intros HP. exact (D17b.ASU.MokA.MokFreeFdsA.hfr_fds_fit B6 L6 B8 NL0 NA0 N0 Y0 KS (HB_of HP)). Qed.
  Lemma ior_i : D17b.ASU.MokA.MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA.
  Proof. exact (D17b.ASU.MokA.MokIoA.io_rule_ok NMAX B6 L6 B8 NL0 NA0 N0 Y0 KS H LIM MI2). Qed.
  Lemma rpr_i : PREM -> @D17b.ASU.MokA.MokLogicA.REPLAY_RULE NMAX _ RESV B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA DslZlib.zt DslZlib.zobj LOGOK.
  Proof.
    intros HP. eapply D17b.ASU.MokA.MokLogicA.replay_rule.
    - exact (amr_i HP).
    - exact (hfr_i HP).
    - exact (D17b.ASU.MokA.MokRulesA.OWNA_A_perm LIM).
    - exact (D17b.ASU.MokA.MokCapsA.LZA_ok REQOK).
    - exact (D17b.ASU.MokA.MokCapsA.LZD_ok REQOK).
    - exact (D17b.ASU.MokA.MokCapsA.LZF_ok REQOK).
  Qed.

                        
  Lemma drv_i : PREM -> forall (Q : Empty_set -> D17b.ASU.MokA.MokLogicA.tassn),
    D17b.ASU.MokA.MokLogicA.mspecT NMAX (fun s mo RNG A k => (s = s0 /\ INV [] s mo RNG A k /\ k = 0) /\ D17b.ASU.MokA.MokLogicFdsA.OPENG (nth 1 (map (map bv_unsigned) (in_argv inp)) []) mo)
      (D17b.ASU.AsanTopDefs.progA RESV (map (map bv_unsigned) (in_argv inp))) Q.
  Proof.
    intros HP Q. eapply (D17b.ASU.MokA.MokDrvA.DRV_T NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA REQOK LOGOK).
    - exact ior_i.
    - exact (amrF_i HP).
    - exact (rpr_i HP).
    - exact (hfrF_i HP).
    - exact (D17b.ASU.MokA.MokRulesA.OWNA_A_so LIM).
    - exact (D17b.ASU.MokA.MokRulesA.OWNA_A_perm LIM).
    - exact (D17b.ASU.MokA.MokArmsAllA.FL_A REQOK D17b.ASU.MokA.MokReqA.req_arena_A).
    - exact (D17b.ASU.MokA.MokArmsAllA.ARMS_A NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA REQOK ior_i (amr_i HP) (rpr_i HP)
               (D17b.ASU.MokA.MokRulesA.OWNA_A_so LIM) D17b.ASU.MokA.MokReqA.req_room_A D17b.ASU.MokA.MokReqA.req_arena_A).
    - exact (D17b.ASU.MokA.MokArmsAllA.TICKS_A RESV).
    - exact D17b.ASU.MokA.MokReqA.req_drv_A.
    - exact HK.
  Qed.

                                                                       
  Lemma open0_i : valid_input_either inp -> PREM ->
    D17b.ASU.MokA.MokLogicFdsA.OPENG (nth 1 (map (map bv_unsigned) (in_argv inp)) []) mo0.
  Proof. intros HVI (J & _). exact (D17b.ASU.MokA.MokOpenStartA.openg_start _ _ _ _ HVI (D17b.ASU.A_j2pBase.j_mod _ _ _ _ _ _ J)). Qed.

                                                                                                      
  Lemma inv_core_i : valid_input_either inp -> PREM ->
    OWNA [] s0 mo0 /\ D17b.ASU.MokA.MokInvA.kall B6 L6 B8 NL0 N0 Y0 (psa_m s0) mo0
    /\ HighWaterA.ahw (psa_m s0) /\ HighWaterA.hw_ok H (psa_m s0)
    /\ D17b.ASU.MokA.MokInvA.secs (psa_m s0) [] = [] /\ 0 <= D17b.ASU.MokA.MokInvA.carved_total (psa_m s0) /\ 0 <= a_nres (psa_m s0)
    /\ 0 <= NA0 /\ 0 <= KS /\ nonlazy_bytes mo0 + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps mo0).
  Proof.
    intros HVI HP.
    assert (IC : OWNA [] s0 mo0 /\ D17b.ASU.MokA.MokInvA.kall B6 L6 B8 NL0 N0 Y0 (psa_m s0) mo0
      /\ HighWaterA.ahw (psa_m s0) /\ HighWaterA.hw_ok H0_A (psa_m s0)
      /\ D17b.ASU.MokA.MokInvA.secs (psa_m s0) [] = [] /\ 0 <= D17b.ASU.MokA.MokInvA.carved_total (psa_m s0) /\ 0 <= a_nres (psa_m s0)
      /\ 0 <= NA0 /\ 0 <= KS /\ nonlazy_bytes mo0 + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps mo0)).
    {                                                                       
      destruct (START_F HP) as (S1 & S2 & S3 & S4 & S5).
        exact (D17b.ASU.MokA.MokStartFitA.inv_core_fit en inp w V m mo NMAX KS H0_A LIM S1 S2 S3 S4 S5 HLIM HH0 HKS HNL
                 HVI HP). }
    destruct IC as (I1 & I2 & I3 & I4 & I5).
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact (hw_ok_H0 _ I4)| exact I5].
  Qed.

  Theorem mok_splice : D17b.ASU.MokA.MokA.MOK_A en inp w V m mo.
  Proof.
    intros J HAT HSEC HVA HVI.                                     
    exact (D17b.ASU.MokA.MokFinalA.mok_top en inp w V m mo NMAX B6 L6 B8 NL0 NA0 N0 Y0 KS H LIM drv_i (open0_i HVI) (inv_core_i HVI)
             (D17b.ASU.MokA.MokStartA.RNG0s en V mo) (D17b.ASU.MokA.MokStartA.A0s en V)
             (fun HP HF => D17b.ASU.MokA.MokStartFitA.inv_fp_fit en inp w V m mo NMAX HNA HNL HP HF)
             (D17b.ASU.MokA.MokStartFitA.mok_of_fit en inp w V m mo NMAX) J HAT HSEC HVA HVI).
  Qed.

  Theorem room_splice : D17b.ASU.MokA.MokA.ROOM_A en inp w V m mo.
  Proof.
    intros J HAT HSEC HVA HVI.                                      
    exact (D17b.ASU.MokA.MokFinalA.room_top en inp w V m mo NMAX B6 L6 B8 NL0 NA0 N0 Y0 KS H LIM drv_i (open0_i HVI) (inv_core_i HVI)
             J HAT HSEC HVA HVI).
  Qed.
End SpliceA.
