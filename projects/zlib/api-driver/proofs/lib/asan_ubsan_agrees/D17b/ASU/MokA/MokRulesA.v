                                                                                                             
                                                                                                             
                                                                                                                      
                                                                                                                   
                                                                                                              
                                                                                                                   
                                                                                                                         
                                                                                                     
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio AsanCtrl AsanCtrlProps AsanQTot AsanQTotM AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HwFaA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokReqA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokOwnXA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section MokRulesA.
  Context {rc : runConstT}.
  Variable NMAX : nat.
  Local Notation TSQ := (tsafeQ node nstepA (D17b.ASU.MokA.MokA.PhiA NMAX) D17b.ASU.MokA.MokA.fstepS2 D17b.ASU.MokA.MokA.alw_stepA (acct_ok NMAX)).

                                                                                                                         
                                                     
  Lemma tsafeQ_ebind_inv : forall {X Y} (t : itree node (exc X)) (f : X -> itree node (exc Y)) RNG A mo Q,
    TSQ RNG A (ebind t f) mo (eQ Q) ->
    TSQ RNG A t mo (eQ (fun x RNG' A' mo' => TSQ RNG' A' (f x) mo' (eQ Q))).
  Proof.
    intros X Y t f. induction t as [[|x]|n k IH]; intros RNG A mo Q Ht.
    - rewrite ebind_ret_unr in Ht. split; [eapply tsafeQ_acct; exact Ht| exact I].
    - rewrite ebind_ret_ok in Ht. split; [eapply tsafeQ_acct; exact Ht| exact Ht].
    - rewrite ebind_vis in Ht. cbn in Ht |- *. destruct Ht as (Ha & Hs & Hk). split; [exact Ha|]. split; [exact Hs|].
      intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as (RNG' & A' & HF & HA & HT).
      exists RNG', A'. split; [exact HF|]. split; [exact HA|]. exact (IH rsp RNG' A' mo' Q HT).
  Qed.

  Lemma tsafeQ_amembed : forall {R} (t : AM R) (s : PStateA) RNG A mo (Q : R * PStateA -> footprint -> alw -> Model -> Prop),
    TSQ RNG A (aembed ATOP t) mo (eQ (fun r => Q (r, s))) -> TSQ RNG A (amembed t s) mo (eQ Q).
  Proof.
    intros R t; induction t as [r|e k IH]; intros s RNG A mo Q Ht; cbn [aembed amembed] in *.
    - exact Ht.
    - eapply tsafeQ_ebind; [exact (tsafeQ_ebind_inv _ _ _ _ _ _ Ht)|].
      intros z RNG' A' mo' _ Hz. exact (IH z s RNG' A' mo' Q Hz).
  Qed.

                                                                                                                         
                  
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
                                                                             
  Variable LIM : Z.

                                                                                                   
  Definition OWNA_A (X : list (aptr * Z)) (s : PStateA) (mo : Model) : Prop :=
    akeep (psa_m s) /\ List.NoDup (map fst X)
    /\ (forall p n, In (p, n) X -> exists ch, (a_live (psa_m s)) !! p = Some ch /\ chunk_size ch = n)
    /\ (forall p ch, (a_live (psa_m s)) !! p = Some ch -> In (p, chunk_size ch) X)
    /\ Forall (fun b => snd b <= Q_MAX) X
    /\ LIM <= vm_limit (m_vmmaps mo) /\ minvA mo /\ m_halted mo = None /\ HwFaA.fa_ok (psa_m s)
                                                                                                                 
    /\ D17b.ASU.MokA.MokOwnXA.OWNX X (psa_m s).

                                                                           
  Lemma ownx_perm : forall X Y st, Permutation.Permutation X Y -> D17b.ASU.MokA.MokOwnXA.OWNX X st -> D17b.ASU.MokA.MokOwnXA.OWNX Y st.
  Proof.
    intros X Y st HP (H1 & H2 & H3 & H4 & H5 & H6 & H7).
    assert (EP : OwnA.prim_sizesA X = OwnA.prim_sizesA Y) by exact (D17b.ASU.MokA.MokReqA.zsumf_perm OwnA.prim_bytes X Y HP).
    assert (ES : D17b.ASU.MokA.MokReqA.lsecA X = D17b.ASU.MokA.MokReqA.lsecA Y) by exact (D17b.ASU.MokA.MokReqA.zsumf_perm D17b.ASU.MokA.MokReqA.lsec1 X Y HP).
    unfold D17b.ASU.MokA.MokOwnXA.OWNX. rewrite <- EP, <- ES. auto 10.
  Qed.

                                                                                        
  Lemma OWNA_A_so : forall X s v mo, OWNA_A X s mo -> OWNA_A X (set_so_psa v s) mo.
  Proof. intros X s v mo HO. exact HO. Qed.

  Lemma OWNA_A_perm : forall X Y s mo, Permutation.Permutation X Y -> OWNA_A X s mo -> OWNA_A Y s mo.
  Proof.
    intros X Y s mo HP (Hk & ND & Hin & Hout & Hq & Hl & Hmi & Hha & Hfa & Hox).
    split; [exact Hk|]. split; [exact (Permutation.Permutation_NoDup (Permutation.Permutation_map fst HP) ND)|].
    split; [intros p n Hpn; apply Hin; exact (Permutation.Permutation_in _ (Permutation.Permutation_sym HP) Hpn)|].
    split; [intros p ch E; exact (Permutation.Permutation_in _ HP (Hout p ch E))|].
    split; [exact (Permutation.Permutation_Forall HP Hq)|]. split; [exact Hl|]. split; [exact Hmi|].
    split; [exact Hha|]. split; [exact Hfa| exact (ownx_perm X Y _ HP Hox)].
  Qed.

                                                                                       
  Lemma owna_init : forall s mo, akeep (psa_m s) -> a_live (psa_m s) = ∅ -> LIM <= vm_limit (m_vmmaps mo) ->
    minvA mo -> m_halted mo = None -> HwFaA.fa_ok (psa_m s) -> D17b.ASU.MokA.MokOwnXA.OWNX [] (psa_m s) -> OWNA_A [] s mo.
  Proof.
    intros s mo Hk E Hl Hmi Hha Hfa Hox. split; [exact Hk|]. split; [constructor|].
    split; [intros p n []|]. split; [intros p ch Ep; rewrite E, lookup_empty in Ep; discriminate|].
    split; [constructor|]. auto.
  Qed.

                                                                                                               
                
  Definition apost (st : astate) (mo : Model) (k n k' : Z) (r : astate * option aptr) (RNG' : footprint) (A' : alw)
      (mo' : Model) : Prop :=
    k <= k' <= k + D17b.ASU.MokA.MokInvA.kinc n
    /\ D17b.ASU.MokA.MokInvA.kall B6 L6 B8 NL0 N0 Y0 (fst r) mo' /\ D17b.ASU.MokA.MokInvA.mok_finvy NA0 k' (fst r) [] mo' RNG' A'
    /\ akeep (fst r) /\ HighWaterA.ahw (fst r) /\ HighWaterA.hw_ok H (fst r)
    /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) /\ minvA mo' /\ m_halted mo' = None
    /\ HwFaA.fa_ok (fst r)
    /\ (forall p, snd r = Some p ->
          (a_live st) !! p = None /\ exists ch, (a_live (fst r)) !! p = Some ch /\ chunk_size ch = n)
    /\ (forall q, (forall p, snd r = Some p -> q <> p) -> (a_live (fst r)) !! q = (a_live st) !! q)
                                                                                                                   
                                       
    /\ AsanQTotM.amalloc_post (RESV ++ asec_ranges st) ATOP st n r.

                                                                                                                    
  Definition AMALLOC_SAFE_X (PRE : astate -> Model -> footprint -> alw -> Z -> Z -> Prop) : Prop :=
    forall st mo RNG A k n, PRE st mo RNG A k n ->
      TSQ RNG A (aembed ATOP (amalloc ATOP RESV st n)) mo
        (eQ (fun r RNG' A' mo' => exists k', apost st mo k n k' r RNG' A' mo')).

  Local Notation INV := (D17b.ASU.MokA.MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA_A).

  Section Alloc.
    Variable PRE : astate -> Model -> footprint -> alw -> Z -> Z -> Prop.
    Hypothesis HSAFE : AMALLOC_SAFE_X PRE.
    Variable REQOK_A : list (aptr * Z) -> Z -> Prop.
                                                                                                   
    Hypothesis HPRE : forall X s mo RNG A k n kb, INV X s mo RNG A k -> REQOK_A X n -> k + D17b.ASU.MokA.MokInvA.kinc n <= kb ->
      kb <= K_SEC -> PRE (psa_m s) mo RNG A k n /\ n <= Q_MAX.
                                                                                     
    Hypothesis HOXPUSH : forall X s mo st' p n, OWNA_A X s mo -> REQOK_A X n ->
      AsanQTotM.amalloc_post (RESV ++ asec_ranges (psa_m s)) ATOP (psa_m s) n (st', Some p) ->
      D17b.ASU.MokA.MokOwnXA.OWNX ((p, n) :: X) st'.

    Lemma owna_push : forall X s mo st' mo' p n,
      OWNA_A X s mo -> akeep st' -> vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) -> minvA mo' ->
      m_halted mo' = None -> HwFaA.fa_ok st' -> D17b.ASU.MokA.MokOwnXA.OWNX ((p, n) :: X) st' -> n <= Q_MAX ->
      (a_live (psa_m s)) !! p = None -> (exists ch, (a_live st') !! p = Some ch /\ chunk_size ch = n) ->
      (forall q, q <> p -> (a_live st') !! q = (a_live (psa_m s)) !! q) ->
      OWNA_A ((p, n) :: X) (set_ma st' s) mo'.
    Proof.
      intros X s mo st' mo' p n (Hk & ND & Hin & Hout & Hq & Hl & _ & _ & _) Hk' El Hmi Hha Hfa Hox Hn Hnone (ch & Ech & Esz)
        Hother.
      unfold OWNA_A. cbn [psa_m set_ma]. split; [exact Hk'|]. split.
      { cbn [map fst]. constructor; [| exact ND]. intros Hp. apply in_map_iff in Hp as ([q m] & Eq & Hqm).
        cbn in Eq. subst q. destruct (Hin p m Hqm) as (ch' & E' & _). congruence. }
      split.
      { intros q m [Eq|Hqm].
        - injection Eq as <- <-. exists ch. split; [exact Ech| exact Esz].
        - destruct (Hin q m Hqm) as (ch' & E' & Es'). exists ch'. split; [| exact Es'].
          rewrite Hother; [exact E'|]. intros ->. congruence. }
      split.
      { intros q ch' E'. destruct (decide (q = p)) as [->|Hne].
        - left. rewrite Ech in E'. injection E' as <-. rewrite Esz. reflexivity.
        - right. apply Hout. rewrite <- (Hother q Hne). exact E'. }
      split; [constructor; [exact Hn| exact Hq]|]. split; [rewrite El; exact Hl|]. split; [exact Hmi|].
      split; [exact Hha|]. split; [exact Hfa| exact Hox].
    Qed.

                                                             
    Definition acarry (X : list (aptr * Z)) (n kb : Z) (so : stdout_st) (s0 : PStateA) (x : astate * option aptr)
        (mo' : Model) (RNG' : footprint) (A' : alw) (k' : Z) : Prop :=
      k' <= kb /\ exists mo RNG A k, INV X s0 mo RNG A k /\ psa_so s0 = so /\ k + D17b.ASU.MokA.MokInvA.kinc n <= kb
        /\ kb <= K_SEC /\ acct_ok NMAX RNG' A' mo' /\ apost (psa_m s0) mo k n k' x RNG' A' mo'.

    Theorem amalloc_rule_ok : D17b.ASU.MokA.MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA_A REQOK_A.
    Proof.
      intros X n kb so HR. unfold amallocD.
      eapply D17b.ASU.MokA.MokLogicA.mspecT_bind with
        (Q1 := fun s0 s mo RNG A k => s0 = s /\ INV X s mo RNG A k /\ psa_so s = so /\ k + D17b.ASU.MokA.MokInvA.kinc n <= kb
                                      /\ kb <= K_SEC).
      { apply D17b.ASU.MokA.MokLogicA.mspecT_get. intros s mo RNG A k (HI & Hso & Hk & Hkb).
        split; [eapply D17b.ASU.MokA.MokLogicA.INV_acct; exact HI|]. auto. }
      intros s0.
      eapply D17b.ASU.MokA.MokLogicA.mspecT_bind with (Q1 := fun x s mo' RNG' A' k' => s = s0 /\ acarry X n kb so s0 x mo' RNG' A' k').
      { intros s mo RNG A k (Es & HI & Hso & Hk & Hkb). subst s0. apply tsafeQ_amembed.
        destruct (HPRE X s mo RNG A k n kb HI HR Hk Hkb) as [HP _].
        eapply tsafeQ_epost_mono; [exact (HSAFE _ _ _ _ _ _ HP)|].
        intros r RNG' A' mo' Ha (k' & Hap). pose proof Hap as (Hkk & _).
        exists k'. split; [lia|]. cbn [fst snd]. split; [reflexivity|]. split; [lia|].
        exists mo, RNG, A, k. auto 10. }
      intros [st' r].
      eapply D17b.ASU.MokA.MokLogicA.mspecT_bind with
        (Q1 := fun _ s mo' RNG' A' k' => s = set_ma st' s0 /\ acarry X n kb so s0 (st', r) mo' RNG' A' k').
      { apply D17b.ASU.MokA.MokLogicA.mspecT_upd. intros s mo' RNG' A' k' (-> & Hc). pose proof Hc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ha & _).
        split; [exact Ha|]. split; [reflexivity| exact Hc]. }
      intros _. destruct r as [p|].
      - apply D17b.ASU.MokA.MokLogicA.mspecT_ret.
        intros s mo' RNG' A' k' (-> & Hkb' & (mo & RNG & A & k & HI & Hso & Hk & Hkb & Ha & Hap)).
        split; [exact Ha|]. exists p. split; [reflexivity|].
        destruct Hap as (Hkk & HK & HF & Hak & Hhw & Hhk & El & Hmi & Hha & Hfa & Hnew & Hold & Hpost). cbn [fst snd] in *.
        destruct (HPRE X s0 mo RNG A k n kb HI HR Hk Hkb) as [_ Hn].
        pose proof (D17b.ASU.MokA.MokLogicA.INV_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HI) as HkR.
        destruct HI as (HO & _).
        destruct (Hnew p eq_refl) as (Hnone & Hch).
        split; [| split; [exact Hkb'| exact Hso]].
        unfold D17b.ASU.MokA.MokLogicA.INV. cbn [psa_m set_ma].
        split.
        { eapply owna_push; [exact HO| exact Hak| exact El| exact Hmi| exact Hha| exact Hfa|
            exact (HOXPUSH X s0 mo st' p n HO HR Hpost)| exact Hn| exact Hnone| exact Hch|].
          intros q Hq. apply Hold. intros p' Ep'. injection Ep' as <-. exact Hq. }
        split; [exact HK|]. split; [exact HF|]. split; [exact Ha|]. split; [exact Hhw|]. split; [exact Hhk| lia].
      - apply D17b.ASU.MokA.MokLogicA.mspecT_munr. intros s mo' RNG' A' k' (_ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Ha & _)).
        exact Ha.
    Qed.
  End Alloc.

                                                                                                                         
                
                                                                                                                   
                                                                                      
  Definition afree_xpost (st : astate) (id : aptr) (st' : astate) : Prop :=
    (addr_ok st' /\ awf st' /\ qinv st' /\ acap st' /\ incl (achunks st') (achunks st)
     /\ a_next st' = a_next st /\ a_live st' = delete id (a_live st)
     /\ a_qloc st' = a_qloc (afree_qs st id) /\ a_qglob st' = a_qglob (afree_qs st id))
    /\ (forall c, 1 <= c <= 31 -> carve_ok (size_of_class c) (get_cls st c) (get_cls st' c))
    /\ a_nres st' = a_nres st.

  Definition fpost (st : astate) (mo : Model) (k : Z) (p : aptr) (st' : astate) (RNG' : footprint) (A' : alw)
      (mo' : Model) : Prop :=
    D17b.ASU.MokA.MokInvA.kall B6 L6 B8 NL0 N0 Y0 st' mo' /\ D17b.ASU.MokA.MokInvA.mok_finvy NA0 k st' [] mo' RNG' A'
    /\ akeep st' /\ HighWaterA.ahw st' /\ HighWaterA.hw_ok H st'
    /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) /\ minvA mo' /\ m_halted mo' = None
    /\ HwFaA.fa_ok st'
    /\ (a_live st') !! p = None /\ (forall q, q <> p -> (a_live st') !! q = (a_live st) !! q)
    /\ afree_xpost st p st'.

  Definition AFREE_SAFE_X (FPRE : astate -> Model -> footprint -> alw -> Z -> aptr -> Prop) : Prop :=
    forall st mo RNG A k p, FPRE st mo RNG A k p ->
      TSQ RNG A (aembed ATOP (afree st (Some p))) mo (eQ (fun st' RNG' A' mo' => fpost st mo k p st' RNG' A' mo')).

  Section Free.
    Variable FPRE : astate -> Model -> footprint -> alw -> Z -> aptr -> Prop.
    Hypothesis HSAFE : AFREE_SAFE_X FPRE.
    Hypothesis HFPRE : forall X p n s mo RNG A k, INV ((p, n) :: X) s mo RNG A k -> FPRE (psa_m s) mo RNG A k p.
                                                                                 
    Hypothesis HOXPOP : forall X p n s mo st', OWNA_A ((p, n) :: X) s mo -> afree_xpost (psa_m s) p st' ->
      D17b.ASU.MokA.MokOwnXA.OWNX X st'.

    Lemma owna_pop : forall X s mo st' mo' p n,
      OWNA_A ((p, n) :: X) s mo -> akeep st' -> vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) -> minvA mo' ->
      m_halted mo' = None -> HwFaA.fa_ok st' -> D17b.ASU.MokA.MokOwnXA.OWNX X st' ->
      (a_live st') !! p = None -> (forall q, q <> p -> (a_live st') !! q = (a_live (psa_m s)) !! q) ->
      OWNA_A X (set_ma st' s) mo'.
    Proof.
      intros X s mo st' mo' p n (Hk & ND & Hin & Hout & Hq & Hl & _ & _ & _) Hk' El Hmi Hha Hfa Hox Hnone Hother.
      cbn [map fst] in ND. inversion ND as [|x l Hp ND' Ex]; subst.
      unfold OWNA_A. cbn [psa_m set_ma]. split; [exact Hk'|]. split; [exact ND'|].
      split.
      { intros q m Hqm. assert (Hne : q <> p).
        { intros ->. apply Hp. apply in_map_iff. exists (p, m). split; [reflexivity| exact Hqm]. }
        destruct (Hin q m (or_intror Hqm)) as (ch & E & Es). exists ch. split; [| exact Es].
        rewrite (Hother q Hne). exact E. }
      split.
      { intros q ch E. assert (Hne : q <> p) by (intros ->; congruence).
        rewrite (Hother q Hne) in E. destruct (Hout q ch E) as [Eq|Hin']; [| exact Hin'].
        injection Eq as Eq _. congruence. }
      split; [inversion Hq; assumption|]. split; [rewrite El; exact Hl|]. split; [exact Hmi|].
      split; [exact Hha|]. split; [exact Hfa| exact Hox].
    Qed.

    Theorem afree_rule_ok : D17b.ASU.MokA.MokLogicA.AFREE_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA_A.
    Proof.
      intros X p n so k0. unfold afreeD.
      eapply D17b.ASU.MokA.MokLogicA.mspecT_bind with
        (Q1 := fun s0 s mo RNG A k => s0 = s /\ INV ((p, n) :: X) s mo RNG A k /\ psa_so s = so /\ k = k0).
      { apply D17b.ASU.MokA.MokLogicA.mspecT_get. intros s mo RNG A k (HI & Hso & Hk).
        split; [eapply D17b.ASU.MokA.MokLogicA.INV_acct; exact HI|]. auto. }
      intros s0.
      eapply D17b.ASU.MokA.MokLogicA.mspecT_bind with
        (Q1 := fun st' s mo' RNG' A' k' => s = s0 /\ k' = k0 /\ acct_ok NMAX RNG' A' mo'
                 /\ exists mo RNG A, INV ((p, n) :: X) s0 mo RNG A k0 /\ psa_so s0 = so
                 /\ fpost (psa_m s0) mo k0 p st' RNG' A' mo').
      { intros s mo RNG A k (Es & HI & Hso & Hk). subst s0 k. apply tsafeQ_amembed.
        eapply tsafeQ_epost_mono; [exact (HSAFE _ _ _ _ _ _ (HFPRE _ _ _ _ _ _ _ _ HI))|].
        intros st' RNG' A' mo' Ha Hf. exists k0. split; [lia|]. cbn [fst snd].
        split; [reflexivity|]. split; [reflexivity|]. split; [exact Ha|]. exists mo, RNG, A. auto. }
      intros st'. apply D17b.ASU.MokA.MokLogicA.mspecT_upd.
      intros s mo' RNG' A' k' (-> & -> & Ha & (mo & RNG & A & HI & Hso & Hf)). split; [exact Ha|].
      destruct Hf as (HK & HF & Hak & Hhw & Hhk & El & Hmi & Hha & Hfa & Hnone & Hold & Hxp).
      pose proof (D17b.ASU.MokA.MokLogicA.INV_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HI) as HkR.
      destruct HI as (HO & _).
      split; [| split; [exact Hso| reflexivity]].
      unfold D17b.ASU.MokA.MokLogicA.INV. cbn [psa_m set_ma].
      split; [eapply owna_pop; [exact HO| exact Hak| exact El| exact Hmi| exact Hha| exact Hfa|
                                exact (HOXPOP X p n s0 mo st' HO Hxp)| exact Hnone| exact Hold]|].
      split; [exact HK|]. split; [exact HF|]. split; [exact Ha|]. split; [exact Hhw|]. split; [exact Hhk| lia].
    Qed.
  End Free.
End MokRulesA.
