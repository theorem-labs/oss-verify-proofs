                                  
                                                                                                                    
                                                                                                    
                                                                                                                      
                                                                                                                 
                                                                                                         
                                                                                    
                                                                                              
From Stdlib Require Import ZArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanQTot AsanQTotM AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Gap StepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 ModelX NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlanSound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HwFaA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AProto. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pMain. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanTopDefs. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require RSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokInvA MokKernA MokInvXA MokStepB MokStepC MokStepD AMallocKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require Import AMallocStA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA HwFaA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokRulesA MokLogicA MokRoomA MokHpreA MokReqA MokMallocFitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import AMallocSafeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicFdsA MokRulesFdsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Decode NodesMm04.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlanCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

                                                                                                                   
                         
Theorem amalloc_safe_w2f : forall {rc : runConstT} NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX
    K_SEC RMAP_MAX,
  CAPC H CARVE_MAX -> NodesMm04.LMm.task_unmapped_base + Decode.mmap_len RMAP_MAX <= AsanPlanCore.APC.MBASE_MIN -> forall (GH : Model -> Prop), D17b.ASU.MokA.MokLogicFdsA.vm_stable GH ->
  forall st mo RNG A k n,
    PRE_W NMAX B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX st mo RNG A k n -> GH mo ->
    tsafeQ node nstepA (D17b.ASU.MokA.MokA.PhiA NMAX) D17b.ASU.MokA.MokA.fstepS2 D17b.ASU.MokA.MokA.alw_stepA (acct_ok NMAX) RNG A
      (aembed ATOP (amalloc ATOP RESV st n)) mo
      (eQ (fun r RNG' A' mo' => (exists k', apost_w B6 L6 B8 NL0 NA0 N0 Y0 H st mo k n k' r RNG' A' mo')
                                /\ AsanQTotM.amalloc_post (RESV ++ asec_ranges st) ATOP st n r /\ GH mo')).
Proof.
  intros rc NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX CAP HMB GH GHS.
  intros st mo RNG A k n
    (RM & LIM0 & K0 & KS & AK & AH & HW & FA & Hn & MI & HH0 & HP & HL & PWL & SWL & KA & FI) HG0.
  pose proof (phiA_of NMAX) as PH0.
                                                                                            
  assert (PH : forall n0 mo0, ((minvA mo0 /\ m_halted mo0 = None) /\ GH mo0) -> D17b.ASU.MokA.MokA.noNR n0 -> nsafeA NMAX n0 mo0 ->
                 StepB.NF n0 mo0 -> D17b.ASU.MokA.MokA.roomA NMAX n0 mo0 -> D17b.ASU.MokA.MokA.PhiA NMAX n0 mo0)
    by (intros n0 mo0 [HM0 _]; exact (PH0 n0 mo0 HM0)).
  assert (MVG : forall mo1 mo2, vm_only mo1 mo2 -> m_vm_materialized mo2 = [] ->
                  (minvA mo1 /\ m_halted mo1 = None) /\ GH mo1 -> (minvA mo2 /\ m_halted mo2 = None) /\ GH mo2)
    by (intros mo1 mo2 Hv Hm [HM1 HG1]; split; [exact (minvA_move mo1 mo2 Hv Hm HM1)| exact (GHS mo1 mo2 Hv HG1)]).
  assert (HI : INVX B6 L6 B8 NL0 NA0 N0 Y0 k st [] mo RNG A) by exact (conj (proj1 KA) (conj (proj2 KA) FI)).
  assert (KN : 0 <= kinc n) by (unfold kinc; destruct (AsanCtrl.is_primary n); lia).
  assert (KI : 0 <= k <= K_SEC) by lia.
  pose proof AK as (_ & AW & _ & _ & NF).
  assert (PW : 8 * a_nres st <= PTR_MAX) by (unfold K_CHUNKS_BLOCK in PWL; lia).
  assert (SW : sec_totalx st [] <= SEC_MAX).
  { unfold sec_total in SWL. destruct (is_primary n) eqn:E; cbv iota in SWL; [lia|].
    pose proof (sec_map_size_nonneg n E). lia. }
  assert (SWP : is_primary n = false -> sec_totalx st [] + sec_map_size n <= SEC_MAX).
  { intros E. unfold sec_total in SWL. rewrite E in SWL. cbv iota in SWL. exact SWL. }
  pose proof (needed_size_le n Hn) as NS.
  unfold amalloc. cbv zeta.
  assert (SZE : ((2 ^ 40 <? n) || (2 ^ 40 <? needed_size n)) = false).
  { apply Bool.orb_false_iff. split; apply Z.ltb_ge; lia. }
  rewrite SZE.
  destruct (is_primary n) eqn:HPm.
  -                      
    destruct (HP eq_refl) as (CR & HH).
    pose proof (primary_class_facts n ltac:(lia) HPm) as F. cbv zeta in F. destruct F as (F1 & _).
    set (c := class_id (needed_size n)) in *.
    set (AV := RESV ++ asec_ranges st).
    pose proof AW as (_ & _ & _ & _ & _ & W6). destruct (W6 c ltac:(lia)) as (_ & _ & _ & V4 & _).
                                                                                                           
                      
    assert (G : HighWaterA.gpart AV ATOP
                  (fun p => ((akeep (fst p) /\ (HighWaterA.ahw (fst p) /\ HighWaterA.hw_ok H (fst p))) /\ alive_ok st n p)
                            /\ (HwFaA.fa_ok (fst p) /\ AsanQTotM.amalloc_post AV ATOP st n p))
                  (cache_alloc st c (fun st1 ok => if ok then aret (fin_st st1 (CPrim c n), Some (a_next st1))
                                                   else aret (st1, None)))).
    { apply gpart_conj; [apply gpart_conj; [apply gpart_conj|]| apply gpart_conj].
      - pose proof (gpart_of_gtotal AV ATOP _ _ _ _
                      (amalloc_keeps AV ATOP RESV st n AK ltac:(lia) (fun _ => CR)
                         (fun E => ltac:(rewrite HPm in E; discriminate))))
          as G1.
        unfold amalloc in G1. cbv zeta in G1. rewrite SZE, HPm in G1. exact G1.
      - assert (CC : 0 <= c_count (get_cls st c)) by lia.
        pose proof (HighWaterA.amalloc_part AV ATOP RESV st n H AH HW NF ltac:(lia) (fun _ => conj CC HH)) as G2.
        unfold amalloc in G2. cbv zeta in G2. rewrite SZE, HPm in G2. exact G2.
      - exact (alive_prim AV ATOP st c n ltac:(lia) NF).
      - pose proof (HwFaA.amalloc_cf_part AV ATOP RESV st n AW AH FA ltac:(lia)) as G4.
        unfold amalloc in G4. cbv zeta in G4. rewrite SZE, HPm in G4. exact G4.
      - pose proof (gpart_of_gtotal AV ATOP _ _ _ _
                      (amalloc_keeps_x AV ATOP RESV st n AK Hn (fun _ => CR)
                         (fun E => ltac:(rewrite HPm in E; discriminate))))
          as G5.
        unfold amalloc in G5. cbv zeta in G5. rewrite SZE, HPm in G5. exact G5. }
    eapply tsafeQ_epost_mono.
    { exact (prim_safe NMAX ATOP B6 L6 B8 NL0 NA0 N0 Y0 H CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX (D17b.ASU.MokA.MokA.PhiA NMAX)
               (fun mo => (minvA mo /\ m_halted mo = None) /\ GH mo) PH MVG CAP LIM k st c n mo RNG A RM LIM0 KI AK AH HW
               FA PW SW ltac:(lia) HH HI (conj (conj MI HH0) HG0) AV _ G). }
    intros [st' o] RNG' A' mo' _
      ((K' & X' & F') & LM' & ((MI' & HH') & HG') & (((AK' & AH' & HW') & (AL1 & AL2)) & (FA' & AP'))).
    split; [| split; [exact AP'| exact HG']].
    exists k. unfold apost_w. cbn [fst snd].
    split; [lia|]. split; [exact (conj K' X')|]. split; [exact F'|]. split; [exact AK'|]. split; [exact AH'|].
    split; [exact HW'|]. split; [exact LM'|]. split; [exact MI'|]. split; [exact HH'|]. split; [exact FA'|].
    split; [exact AL1| exact AL2].
  -                    
    pose proof (kinc_large n HPm) as K1.
    assert (N64 : 64512 < n).
    { destruct (Z_lt_le_dec n 70000) as [L7|L7]; [| lia].
      rewrite (is_primary_iff n ltac:(lia)) in HPm. apply Z.leb_gt in HPm. exact HPm. }
    destruct (HL eq_refl) as (SR & RL).
    eapply tsafeQ_epost_mono.
    { apply (large_safe NMAX ATOP RESV B6 L6 B8 NL0 NA0 N0 Y0 H CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX (D17b.ASU.MokA.MokA.PhiA NMAX)
               (fun mo => (minvA mo /\ m_halted mo = None) /\ GH mo) PH MVG CAP HMB
               (fun p RNG' A' mo' => INVX B6 L6 B8 NL0 NA0 N0 Y0 (k + 1) (fst p) [] mo' RNG' A'
                                     /\ (akeep (fst p) /\ HighWaterA.ahw (fst p) /\ HighWaterA.hw_ok H (fst p))
                                     /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo)
                                     /\ ((minvA mo' /\ m_halted mo' = None) /\ GH mo')
                                     /\ HwFaA.fa_ok (fst p)
                                     /\ alive_ok st n p
                                     /\ AsanQTotM.amalloc_post (RESV ++ asec_ranges st) ATOP st n p) LIM k st n _ mo RNG A
               RM LIM0 K0 ltac:(rewrite K1 in KS; lia) AK AH HW FA ltac:(lia) SR PWL (SWP eq_refl) RL HI (conj (conj MI HH0) HG0)).
      intros st1 mb mo' RNG' A' HI1 NF1 ACC1 E1 L1 M1 MA NE AA. cbv beta iota. unfold poison0, aret. rewrite aembed_ret.
      apply tsafeQ_ret_ok; [exact ACC1|]. cbn [fst].
      split; [exact (invx_finish_sec B6 L6 B8 NL0 NA0 N0 Y0 (k + 1) st1 mb (sec_map_size n) n mo' RNG' A' NF1 HI1)|].
      subst st1. split; [exact (large_inv H st (CSec mb (sec_map_size n) n) AK AH HW eq_refl)|].
      split; [exact L1|]. split; [exact M1|]. split; [exact (fa_large st _ FA)|].
      split; [apply alive_fin; [exact NF1| unfold large_post; destruct (_ =? _); reflexivity| reflexivity]|].
                                                                                              
      unfold AsanQTotM.amalloc_post. cbn [fst snd].
      assert (EQS : forall c, get_cls (fin_st (large_post st) (CSec mb (sec_map_size n) n)) c = get_cls st c)
        by (intros c; unfold large_post; destruct (_ =? _); reflexivity).
      split; [exact (proj1 (large_inv H st (CSec mb (sec_map_size n) n) AK AH HW eq_refl))|].
      split; [intros c Hc; rewrite EQS; apply carve_ok_same; reflexivity|].
      split.
      { unfold large_post. destruct (a_nsec st =? a_nres st) eqn:EQ;
          cbn [fin_st a_nres set_next set_live set_nres set_nsec].
        - apply Z.eqb_eq in EQ. lia.
        - lia. }
      split; [unfold large_post; destruct (_ =? _); reflexivity|].
      split; [unfold large_post; destruct (_ =? _); reflexivity|].
      split; [unfold large_post; destruct (_ =? _); reflexivity|].
      split; [unfold large_post; destruct (_ =? _); reflexivity|].
      split; [unfold large_post; destruct (_ =? _); reflexivity|].
      split; [unfold large_post; destruct (_ =? _); reflexivity|].
      exists (CSec mb (sec_map_size n) n).
      split; [unfold large_post; destruct (_ =? _); reflexivity|].
      split; [reflexivity|].
      split; [intros E; rewrite HPm in E; discriminate|].
      intros _. exists mb. split; [reflexivity|]. split; [exact MA|]. split; [exact NE| exact AA]. }
    intros [st' o] RNG' A' mo' _ ((K' & X' & F') & (AK' & AH' & HW') & LM' & ((MI' & HH') & HG') & FA' & (AL1 & AL2) & AP').
    split; [| split; [exact AP'| exact HG']].
    exists (k + 1). unfold apost_w. cbn [fst snd].
    split; [lia|]. split; [exact (conj K' X')|]. split; [exact F'|]. split; [exact AK'|]. split; [exact AH'|].
    split; [exact HW'|]. split; [exact LM'|]. split; [exact MI'|]. split; [exact HH'|]. split; [exact FA'|].
    split; [exact AL1| exact AL2].
Qed.

                                                                      
Theorem amalloc_safe_wf : forall {rc : runConstT} NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX
    K_SEC RMAP_MAX,
  CAPC H CARVE_MAX ->
  NodesMm04.LMm.task_unmapped_base + Decode.mmap_len RMAP_MAX <= AsanPlanCore.APC.MBASE_MIN ->                                                    
  D17b.ASU.MokA.MokRulesFdsA.AMALLOC_SAFE_XF NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H
    (PRE_W NMAX B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX).
Proof.
  intros rc NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX CAP HMB.
  unfold D17b.ASU.MokA.MokRulesFdsA.AMALLOC_SAFE_XF. intros GH GHS st mo RNG A k n HPRE HG.
  eapply tsafeQ_epost_mono; [exact (amalloc_safe_w2f NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX
                                      K_SEC RMAP_MAX CAP HMB GH GHS st mo RNG A k n HPRE HG)|].
  intros r RNG' A' mo' _ [(k' & Hk) [AP HG']]. split; [| exact HG']. exists k'. unfold D17b.ASU.MokA.MokRulesA.apost.
  unfold apost_w in Hk.
  destruct Hk as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12).
  exact (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 (conj E6 (conj E7 (conj E8 (conj E9 (conj E10 (conj E11
           (conj E12 AP)))))))))))).
Qed.

Section MallocFdsFitA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z).
  Hypothesis HB : 0 <= NL0 <= 2 ^ 30 /\ 0 <= NA0 <= 5 * 2 ^ 20 /\ 0 <= N0 <= 2 ^ 12 /\ 0 <= Y0 <= 2 ^ 45
                  /\ 0 <= K_SEC <= 2 ^ 22.
  Local Notation NMAX := D17b.ASU.MokA.MokRoomA.NMAX_A.
  Local Notation H := D17b.ASU.MokA.MokRoomA.H_A.
  Local Notation LIM := D17b.ASU.MokA.MokRoomA.LIM_A.
  Local Notation PRE := (PRE_W NMAX B6 L6 B8 NL0 NA0 N0 Y0 H LIM D17b.ASU.MokA.MokRoomA.CARVE_MAX_A D17b.ASU.MokA.MokRoomA.PTR_MAX_A
                           D17b.ASU.MokA.MokRoomA.SEC_MAX_A K_SEC D17b.ASU.MokA.MokRoomA.RMAP_MAX_A).

  Lemma hsafe_m_fds_fit : D17b.ASU.MokA.MokRulesFdsA.AMALLOC_SAFE_XF NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H PRE.
  Proof. apply amalloc_safe_wf; [exact D17b.ASU.MokA.MokRoomA.capc_A| apply Z.leb_le; vm_compute; reflexivity]. Qed.

                                                                                         
  Theorem amr_fds_fit : D17b.ASU.MokA.MokLogicFdsA.AMALLOC_FDS NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H (D17b.ASU.MokA.MokRulesA.OWNA_A LIM)
                          D17b.ASU.MokA.MokReqA.REQOK_A.
  Proof.
    exact (D17b.ASU.MokA.MokRulesFdsA.amalloc_fds_ok NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H LIM PRE hsafe_m_fds_fit D17b.ASU.MokA.MokReqA.REQOK_A
             (fun X s mo RNG A k n kb HI HR Hk Hkb =>
                D17b.ASU.MokA.MokHpreA.hpre_A B6 L6 B8 NL0 NA0 N0 Y0 K_SEC HB X s mo RNG A k n kb HI HR Hk Hkb)
             (D17b.ASU.MokA.MokHpreA.hoxpush_A RESV LIM)).
  Qed.
End MallocFdsFitA.
