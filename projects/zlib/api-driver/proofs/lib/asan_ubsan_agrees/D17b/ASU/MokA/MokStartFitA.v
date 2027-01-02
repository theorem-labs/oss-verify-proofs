                                                                    
                                                                                                   
                                                                                                             
                                                                                                                         
                                                                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.J3 Require J3StartA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HwFaA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokOwnXA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokRoomA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokRulesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokFinalA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStartA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvStartA.
Import ListNotations.
Open Scope Z_scope.

Section StartFitA.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Variable NMAX : nat.
  Variables (K_SEC : Z) (H : Z -> Z) (LIM : Z).
  Local Notation LL := (D17b.ASU.AsanTopDefs.L_start en V).
  Local Notation s0 := (D17b.ASU.AsanTopDefs.s0A LL).
  Local Notation mo0 := (D17b.ASU.AsanTopDefs.demat mo).
  Local Notation OWNA := (D17b.ASU.MokA.MokRulesA.OWNA_A LIM).
  Local Notation PREM := (D17b.ASU.MokA.MokFinalA.PREM en inp w V m mo).
  Local Notation HFIT := (D17b.ASU.MokA.MokFinalA.HFIT en inp).
                     
  Local Notation B6 := (D17b.ASU.MokA.MokInvStartA.B6s V).
  Local Notation L6 := D17b.ASU.MokA.MokInvStartA.L6s.
  Local Notation B8 := (D17b.ASU.MokA.MokInvStartA.B8s V).
  Local Notation NL0 := D17b.ASU.MokA.MokInvStartA.NL0s.
  Local Notation NA0 := D17b.ASU.MokA.MokStartA.A0_PAGES.
  Local Notation N0 := (D17b.ASU.MokA.MokInvStartA.N0s mo).
  Local Notation Y0 := (D17b.ASU.MokA.MokInvStartA.Y0s mo).
  Local Notation RNG0 := (D17b.ASU.MokA.MokStartA.RNG0s en V mo).
  Local Notation A0 := (D17b.ASU.MokA.MokStartA.A0s en V).

                                                                                 
  Hypothesis SP_NOACC : forall a, B6 <= a < B6 + L6 ->
    (D17b.ASU.MokA.MokInvA.in_rng a (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg LL + K_SPACE_SIZE) 0x1000 <-> ~ in_ivs a (vm_noaccess (m_vmmaps mo))).
  Hypothesis SP_NOLAZY : forall a, D17b.ASU.MokA.MokInvA.in_rng a (D17b.DUAU.Tr2.AsanW.ABase.al_space_beg LL + K_SPACE_SIZE) 0x1000 ->
    page_in_ranges (page_base (Z_to_bv 64 a)) (m_vm_lazy mo) = false.
  Hypothesis LAZY_OWNED : forall p, page_in_ranges p (m_vm_lazy mo) = true ->
    exists b s, In (b, s) (vm_maps (m_vmmaps mo)) /\ bv_unsigned b < bv_unsigned p + page_size /\ bv_unsigned p < bv_unsigned b + bv_unsigned s.
  Hypothesis NOACC_POS : forall a n, In (a, n) (vm_noaccess (m_vmmaps mo)) -> 0 < bv_unsigned n.
  Hypothesis LAZY_AL : forall q, In q (m_vm_lazy mo) -> bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0.

                           
  Hypothesis HLIM : LIM = target_alloc_limit.
  Hypothesis HH : forall c, 0 <= H c.
  Hypothesis HKS : 0 <= K_SEC.
  Hypothesis HNA : NA0 <= Z.of_nat NMAX.
  Hypothesis HNL : asan_eager + Z.of_nat NMAX * 4096 <= target_alloc_limit.
                                                                                                                     
                                           
                                                        
  Hypothesis HVI : valid_input_either inp.
                                                                  

                                                                                                                   
                                                            
  Lemma owna_start : PREM -> OWNA [] s0 mo0.
  Proof.
    intros HP. pose proof HP as (J & HAT & _ & _ & HL).
    pose proof (@D17b.ASU.J3.J3StartA.j3_startA rc en inp w V m mo en J HAT HVI)
      as ((Hk & _ & _ & _ & _ & _ & _ & _ & _ & Hha & _) & _).
    apply D17b.ASU.MokA.MokRulesA.owna_init; [exact Hk| reflexivity| rewrite HLIM; exact HL| | exact Hha| apply HwFaA.fa_init|
                                apply D17b.ASU.MokA.MokOwnXA.ownx_init].
    eapply D17b.ASU.MokA.MokStartA.minvA_start; eassumption.
  Qed.

                                                               
  Theorem inv_core_fit : PREM ->
    OWNA [] s0 mo0 /\ D17b.ASU.MokA.MokInvA.kall B6 L6 B8 NL0 N0 Y0 (psa_m s0) mo0
    /\ HighWaterA.ahw (psa_m s0) /\ HighWaterA.hw_ok H (psa_m s0)
    /\ D17b.ASU.MokA.MokInvA.secs (psa_m s0) [] = [] /\ 0 <= D17b.ASU.MokA.MokInvA.carved_total (psa_m s0) /\ 0 <= a_nres (psa_m s0)
    /\ 0 <= NA0 /\ 0 <= K_SEC /\ nonlazy_bytes mo0 + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps mo0).
  Proof.
    intros HP. pose proof (owna_start HP) as HO. pose proof HP as (J & HAT & _ & _ & HL).
    eapply D17b.ASU.MokA.MokInvStartA.inv_core_full; try eassumption. lia.
  Qed.

                                                          
  Theorem inv_fp_fit : PREM -> HFIT ->
    D17b.ASU.MokA.MokInvA.mok_finvy NA0 0 (psa_m s0) [] mo0 RNG0 A0 /\ ITreeAU2.acct_ok NMAX RNG0 A0 mo0.
  Proof.
    intros HP _. pose proof HP as (J & HAT & _ & _ & HL).
    eapply D17b.ASU.MokA.MokInvStartA.inv_fp_start; try eassumption. lia.
  Qed.

                                                                                                                 
                                                                   
  Theorem room_max_start : PREM -> 0 <= K_SEC <= 2 ^ 22 ->
    D17b.ASU.MokA.MokInvA.ROOM_MAX D17b.ASU.MokA.MokRoomA.NMAX_A NL0 NA0 N0 Y0 D17b.ASU.MokA.MokRoomA.CARVE_MAX_A D17b.ASU.MokA.MokRoomA.PTR_MAX_A D17b.ASU.MokA.MokRoomA.SEC_MAX_A K_SEC
      D17b.ASU.MokA.MokRoomA.RMAP_MAX_A D17b.ASU.MokA.MokRoomA.LIM_A.
  Proof.
    intros HP HK. pose proof HP as (J & _).
    assert (NY : 0 <= N0 <= 2 ^ 12 /\ 0 <= Y0 <= 2 ^ 45) by (eapply D17b.ASU.MokA.MokInvStartA.start_n0y0; eassumption).
                                      
                                
    apply D17b.ASU.MokA.MokRoomA.room_max_A;
      [ let x := eval vm_compute in NL0 in change NL0 with x; lia
      | let x := eval vm_compute in NA0 in change NA0 with x; lia | lia | lia | lia].
  Qed.

                                                          
  Theorem mok_of_fit : (PREM -> HFIT -> D17b.ASU.MokA.MokA.tsafeA2 NMAX RNG0 A0 (D17b.ASU.AsanTopDefs.t_start en inp V) mo0) ->
    D17b.ASU.MokA.MokA.MOK_A en inp w V m mo.
  Proof.
                                                                                                   
    intros T. apply (D17b.ASU.MokA.MokStartA.MOK_A_of_tsafe en inp w V m mo).
    intros J HAT HSEC HVA HL HSP HVE LOK. exists NMAX.
    exact (T (conj J (conj HAT (conj HSEC (conj HVA HL)))) (conj HSP (conj HVE LOK))).
  Qed.
End StartFitA.
