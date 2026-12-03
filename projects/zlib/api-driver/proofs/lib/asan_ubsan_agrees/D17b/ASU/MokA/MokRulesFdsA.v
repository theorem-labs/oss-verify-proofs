                                  
                                                                                                                        
                                                                                                                       
                                                                                                                      
                                                                                                                   
                                            
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio AsanCtrl AsanCtrlProps AsanQTot AsanQTotM AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA MokInvA MokLogicA MokOwnXA MokRulesA MokLogicFdsA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section MokRulesFdsA.
  Context {rc : runConstT}.
  Variable NMAX : nat.
  Local Notation TSQ := (tsafeQ node nstepA (D17b.ASU.MokA.MokA.PhiA NMAX) D17b.ASU.MokA.MokA.fstepS2 D17b.ASU.MokA.MokA.alw_stepA (acct_ok NMAX)).
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable LIM : Z.
  Local Notation OWNA_A := (D17b.ASU.MokA.MokRulesA.OWNA_A LIM).
  Local Notation apost := (D17b.ASU.MokA.MokRulesA.apost RESV B6 L6 B8 NL0 NA0 N0 Y0 H).
  Local Notation fpost := (D17b.ASU.MokA.MokRulesA.fpost B6 L6 B8 NL0 NA0 N0 Y0 H).
  Local Notation INV := (D17b.ASU.MokA.MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA_A).

                                      
  Definition AMALLOC_SAFE_XF (PRE : astate -> Model -> footprint -> alw -> Z -> Z -> Prop) : Prop :=
    forall (G : Model -> Prop), D17b.ASU.MokA.MokLogicFdsA.vm_stable G ->
    forall st mo RNG A k n, PRE st mo RNG A k n -> G mo ->
      TSQ RNG A (aembed ATOP (amalloc ATOP RESV st n)) mo
        (eQ (fun r RNG' A' mo' => (exists k', apost st mo k n k' r RNG' A' mo') /\ G mo')).

  Section Alloc.
    Variable PRE : astate -> Model -> footprint -> alw -> Z -> Z -> Prop.
    Hypothesis HSAFE : AMALLOC_SAFE_XF PRE.
    Variable REQOK_A : list (aptr * Z) -> Z -> Prop.
    Hypothesis HPRE : forall X s mo RNG A k n kb, INV X s mo RNG A k -> REQOK_A X n -> k + D17b.ASU.MokA.MokInvA.kinc n <= kb ->
      kb <= K_SEC -> PRE (psa_m s) mo RNG A k n /\ n <= Q_MAX.
    Hypothesis HOXPUSH : forall X s mo st' p n, OWNA_A X s mo -> REQOK_A X n ->
      AsanQTotM.amalloc_post (RESV ++ asec_ranges (psa_m s)) ATOP (psa_m s) n (st', Some p) ->
      D17b.ASU.MokA.MokOwnXA.OWNX ((p, n) :: X) st'.

    Theorem amalloc_fds_ok : D17b.ASU.MokA.MokLogicFdsA.AMALLOC_FDS NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA_A REQOK_A.
    Proof.
      intros G GS X n kb so HR. unfold amallocD.
      eapply D17b.ASU.MokA.MokLogicA.mspecT_bind with
        (Q1 := fun s0 s mo RNG A k => s0 = s /\ INV X s mo RNG A k /\ psa_so s = so /\ k + D17b.ASU.MokA.MokInvA.kinc n <= kb
                                      /\ kb <= K_SEC /\ G mo).
      { apply D17b.ASU.MokA.MokLogicA.mspecT_get. intros s mo RNG A k ((HI & Hso & Hk & Hkb) & HG).
        split; [eapply D17b.ASU.MokA.MokLogicA.INV_acct; exact HI|]. auto 7. }
      intros s0.
      eapply D17b.ASU.MokA.MokLogicA.mspecT_bind with
        (Q1 := fun x s mo' RNG' A' k' => s = s0
                 /\ (D17b.ASU.MokA.MokRulesA.acarry NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H LIM X n kb so s0 x mo' RNG' A' k'
                     /\ G mo')).
      { intros s mo RNG A k (Es & HI & Hso & Hk & Hkb & HG). subst s0. apply D17b.ASU.MokA.MokRulesA.tsafeQ_amembed.
        destruct (HPRE X s mo RNG A k n kb HI HR Hk Hkb) as [HP _].
        eapply tsafeQ_epost_mono; [exact (HSAFE G GS _ _ _ _ _ _ HP HG)|].
        intros r RNG' A' mo' Ha ((k' & Hap) & HG'). pose proof Hap as (Hkk & _).
        exists k'. split; [lia|]. cbn [fst snd]. split; [reflexivity|]. split; [| exact HG']. split; [lia|].
        exists mo, RNG, A, k. auto 10. }
      intros [st' r].
      eapply D17b.ASU.MokA.MokLogicA.mspecT_bind with
        (Q1 := fun _ s mo' RNG' A' k' => s = set_ma st' s0
                 /\ (D17b.ASU.MokA.MokRulesA.acarry NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H LIM X n kb so s0 (st', r) mo' RNG' A' k'
                     /\ G mo')).
      { apply D17b.ASU.MokA.MokLogicA.mspecT_upd. intros s mo' RNG' A' k' (-> & Hc & HG).
        pose proof Hc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ha & _).
        split; [exact Ha|]. split; [reflexivity| exact (conj Hc HG)]. }
      intros _. destruct r as [p|].
      - apply D17b.ASU.MokA.MokLogicA.mspecT_ret.
        intros s mo' RNG' A' k' (-> & (Hkb' & (mo & RNG & A & k & HI & Hso & Hk & Hkb & Ha & Hap)) & HG).
        split; [exact Ha|]. split; [| exact HG]. exists p. split; [reflexivity|].
        destruct Hap as (Hkk & HK & HF & Hak & Hhw & Hhk & El & Hmi & Hha & Hfa & Hnew & Hold & Hpost). cbn [fst snd] in *.
        destruct (HPRE X s0 mo RNG A k n kb HI HR Hk Hkb) as [_ Hn].
        pose proof (D17b.ASU.MokA.MokLogicA.INV_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HI) as HkR.
        destruct HI as (HO & _).
        destruct (Hnew p eq_refl) as (Hnone & Hch).
        split; [| split; [exact Hkb'| exact Hso]].
        unfold D17b.ASU.MokA.MokLogicA.INV. cbn [psa_m set_ma].
        split.
        { eapply D17b.ASU.MokA.MokRulesA.owna_push; [exact HO| exact Hak| exact El| exact Hmi| exact Hha| exact Hfa|
            exact (HOXPUSH X s0 mo st' p n HO HR Hpost)| exact Hn| exact Hnone| exact Hch|].
          intros q Hq. apply Hold. intros p' Ep'. injection Ep' as <-. exact Hq. }
        split; [exact HK|]. split; [exact HF|]. split; [exact Ha|]. split; [exact Hhw|]. split; [exact Hhk| lia].
      - apply D17b.ASU.MokA.MokLogicA.mspecT_munr.
        intros s mo' RNG' A' k' (_ & (_ & (_ & _ & _ & _ & _ & _ & _ & _ & Ha & _)) & _).
        exact Ha.
    Qed.
  End Alloc.

                                    
  Definition AFREE_SAFE_XF (FPRE : astate -> Model -> footprint -> alw -> Z -> aptr -> Prop) : Prop :=
    forall (G : Model -> Prop), D17b.ASU.MokA.MokLogicFdsA.vm_stable G ->
    forall st mo RNG A k p, FPRE st mo RNG A k p -> G mo ->
      TSQ RNG A (aembed ATOP (afree st (Some p))) mo
        (eQ (fun st' RNG' A' mo' => fpost st mo k p st' RNG' A' mo' /\ G mo')).

  Section Free.
    Variable FPRE : astate -> Model -> footprint -> alw -> Z -> aptr -> Prop.
    Hypothesis HSAFE : AFREE_SAFE_XF FPRE.
    Hypothesis HFPRE : forall X p n s mo RNG A k, INV ((p, n) :: X) s mo RNG A k -> FPRE (psa_m s) mo RNG A k p.
    Hypothesis HOXPOP : forall X p n s mo st', OWNA_A ((p, n) :: X) s mo -> D17b.ASU.MokA.MokRulesA.afree_xpost (psa_m s) p st' ->
      D17b.ASU.MokA.MokOwnXA.OWNX X st'.

    Theorem afree_fds_ok : D17b.ASU.MokA.MokLogicFdsA.AFREE_FDS NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA_A.
    Proof.
      intros G GS X p n so k0. unfold afreeD.
      eapply D17b.ASU.MokA.MokLogicA.mspecT_bind with
        (Q1 := fun s0 s mo RNG A k => s0 = s /\ INV ((p, n) :: X) s mo RNG A k /\ psa_so s = so /\ k = k0 /\ G mo).
      { apply D17b.ASU.MokA.MokLogicA.mspecT_get. intros s mo RNG A k ((HI & Hso & Hk) & HG).
        split; [eapply D17b.ASU.MokA.MokLogicA.INV_acct; exact HI|]. auto. }
      intros s0.
      eapply D17b.ASU.MokA.MokLogicA.mspecT_bind with
        (Q1 := fun st' s mo' RNG' A' k' => s = s0 /\ k' = k0 /\ acct_ok NMAX RNG' A' mo'
                 /\ (exists mo RNG A, INV ((p, n) :: X) s0 mo RNG A k0 /\ psa_so s0 = so
                     /\ fpost (psa_m s0) mo k0 p st' RNG' A' mo') /\ G mo').
      { intros s mo RNG A k (Es & HI & Hso & Hk & HG). subst s0 k. apply D17b.ASU.MokA.MokRulesA.tsafeQ_amembed.
        eapply tsafeQ_epost_mono; [exact (HSAFE G GS _ _ _ _ _ _ (HFPRE _ _ _ _ _ _ _ _ HI) HG)|].
        intros st' RNG' A' mo' Ha [Hf HG']. exists k0. split; [lia|]. cbn [fst snd].
        split; [reflexivity|]. split; [reflexivity|]. split; [exact Ha|].
        split; [exists mo, RNG, A; auto| exact HG']. }
      intros st'. apply D17b.ASU.MokA.MokLogicA.mspecT_upd.
      intros s mo' RNG' A' k' (-> & -> & Ha & (mo & RNG & A & HI & Hso & Hf) & HG). split; [exact Ha|].
      split; [| exact HG].
      destruct Hf as (HK & HF & Hak & Hhw & Hhk & El & Hmi & Hha & Hfa & Hnone & Hold & Hxp).
      pose proof (D17b.ASU.MokA.MokLogicA.INV_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HI) as HkR.
      destruct HI as (HO & _).
      split; [| split; [exact Hso| reflexivity]].
      unfold D17b.ASU.MokA.MokLogicA.INV. cbn [psa_m set_ma].
      split; [eapply D17b.ASU.MokA.MokRulesA.owna_pop; [exact HO| exact Hak| exact El| exact Hmi| exact Hha| exact Hfa|
                                exact (HOXPOP X p n s0 mo st' HO Hxp)| exact Hnone| exact Hold]|].
      split; [exact HK|]. split; [exact HF|]. split; [exact Ha|]. split; [exact Hhw|]. split; [exact Hhk| lia].
    Qed.
  End Free.
End MokRulesFdsA.
