(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzErrorRun GzReadM GzReadFuel
  GzRunFacts GzReadRun GzReadRunL GzReadRunPf GzReadRunPd GzReadUiPf GzReadRunLen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW GzReadReadW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation INVW := GzReadSkipW.INVW.

 
#[local] Definition rr {A : Type} (m : GH -> SMG A) (R : A -> Prop) : Prop :=
  forall gh, SysState.sys_wf (ZHooksS.gs_sys gh) ->
    exists a gh', m (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (a, gh')
      /\ SysState.sys_wf (ZHooksS.gs_sys gh') /\ R a.

#[local] Lemma rr_of_runL : forall {A} n j (m : GH -> SMG A) own R,
  GzRunFacts.gz_runL n j ZHooksD.G0 m own R -> rr m (fun a => exists kept, R a kept).
Proof.
  intros A n j m own R H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & _ & _ & _ & _ & _ & _ & _ & _ & SW' & HR).
  exists a, gh'. split; [exact E|]. split; [exact SW' | eexists; exact HR].
Qed.

#[local] Lemma rr_of_runLd : forall {A} (n : A -> Z) j (m : GH -> SMG A) own R,
  GzRunFacts.gz_runLd n j ZHooksD.G0 m own R -> rr m (fun a => exists kept, R a kept).
Proof.
  intros A n j m own R H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & _ & _ & _ & _ & _ & _ & _ & _ & SW' & HR).
  exists a, gh'. split; [exact E|]. split; [exact SW' | eexists; exact HR].
Qed.

#[local] Lemma rr_ret : forall {A} (a : A) (R : A -> Prop), R a -> rr (fun _ => ZIface.sret a) R.
Proof. intros A a R HR gh SW. exists a, gh. split; [reflexivity|]. split; [exact SW | exact HR]. Qed.

#[local] Lemma rr_weaken : forall {A} (m : GH -> SMG A) (R R' : A -> Prop), (forall a, R a -> R' a) -> rr m R -> rr m R'.
Proof.
  intros A m R R' HW H gh SW. destruct (H gh SW) as (a & gh' & E & SW' & HR).
  exists a, gh'. split; [exact E|]. split; [exact SW' | exact (HW a HR)].
Qed.

#[local] Lemma rr_bind : forall {A B} (m : GH -> SMG A) (k : A -> GH -> SMG B) (R1 : A -> Prop) (R : B -> Prop),
  rr m R1 -> (forall a, R1 a -> rr (k a) R) -> rr (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) R.
Proof.
  intros A B m k R1 R H1 H2 gh SW.
  destruct (H1 gh SW) as (a & gh1 & E1 & SW1 & HR1).
  destruct (H2 a HR1 gh1 SW1) as (b & gh2 & E2 & SW2 & HR2).
  exists b, gh2. split; [unfold ZIface.sbind; rewrite E1; cbn [Prog.mbind fst snd]; exact E2|].
  split; [exact SW2 | exact HR2].
Qed.

 
#[local] Lemma rr_conj : forall {A} (m : GH -> SMG A) (R1 R2 : A -> Prop), rr m R1 -> rr m R2 -> rr m (fun a => R1 a /\ R2 a).
Proof.
  intros A m R1 R2 H1 H2 gh SW.
  destruct (H1 gh SW) as (a & gh1 & E1 & SW1 & HR1).
  destruct (H2 gh SW) as (b & gh2 & E2 & _ & HR2).
  rewrite E1 in E2. injection E2 as Ea Eg. subst b gh2.
  exists a, gh1. split; [exact E1|]. split; [exact SW1 | exact (conj HR1 HR2)].
Qed.

 
#[local] Lemma rl_error : forall g err msg, INVW g ->
  In err [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR] ->
  (forall s, msg = Some s -> forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s))) ->
  rr (fun hk => GzErrorS.gz_error_h hk g err msg) INVW.
Proof.
  intros g err msg HI HE RQ.
  eapply rr_weaken; [| exact (rr_of_runL _ _ _ _ _ (GzErrorRun.gz_error_runL ZHooksD.G0 g err msg (gz_blks g)
                                 (GzReadSkipW.INVW_msgok g HI) (Permutation_refl _) RQ))].
  intros g1 (kept & _ & alloc & ->). exact (GzReadReadW.rdl_INVW_error g err msg alloc HI HE).
Qed.

#[local] Lemma rl_fetch : forall f g, INVW g -> gz_have g = 0 ->
  rr (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
     (fun r => INVW (snd r)).
Proof.
  intros f g [[RH M] W] H0.
  eapply rr_weaken; [| exact (rr_of_runL _ _ _ _ _ (GzReadRunPd.gz_fetch_runW g f (conj (conj RH H0) M) W))].
  intros r (kept & ((RH1 & M1) & _ & _) & W1). exact (conj (conj RH1 M1) W1).
Qed.

#[local] Lemma rl_skip : forall f sf g, INVW g ->
  rr (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f g)
     (fun r => INVW (snd r)).
Proof.
  intros f sf g HI. unfold GzReadM.gz_skip_m.
  pose proof (GzReadLoopDS.gz_skip_loop_runL (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) f
                GzReadRunL.gz_psiL INVW (GzReadSkipW.fetch_inst GzReadRunPd.gz_fetch_runPdL f) GzReadSkipW.INVW_msgok
                GzReadSkipW.INVW_path GzReadSkipW.INVW_skip_have GzReadSkipW.psiL_skip_have GzReadSkipW.psiL_nonneg
                GzReadSkipW.psiL_eofmsg GzReadSkipW.INVW_have_nonneg GzReadSkipW.INVW_eof GzReadSkipW.INVW_eof_err
                sf g HI) as H.
  eapply rr_weaken; [| exact (rr_of_runL _ _ _ _ _ H)].
  intros r (kept & HI1 & _). exact HI1.
Qed.

#[local] Lemma rl_load : forall g len, 0 <= len -> INVW g ->
  rr (fun hk => GzReadM.gz_load_m strerr gzerr hk g len)
     (fun r => Z.of_nat (length (snd (fst r))) <= len /\ INVW (snd r)).
Proof.
  intros g len L0 HI.
  eapply rr_weaken; [| exact (rr_of_runLd _ _ _ _ _ (GzReadReadW.rdl_load_runLd ZHooksD.G0 g len (gz_blks g) L0
                                 (GzReadSkipW.INVW_msgok g HI) (GzReadSkipW.INVW_path g HI) (Permutation_refl _)))].
  intros [[rc bytes] g1] (kept & _ & LB & LD). cbn [fst snd] in *.
  split; [exact LB|].
  destruct LD as [[_ G1] | [_ (g' & s & alloc & G' & ->)]].
  - exact (proj1 (GzReadReadW.rdl_ldres0 g g1 HI G1)).
  - exact (proj1 (GzReadReadW.rdl_ldres1 g g' s alloc HI G')).
Qed.

 
#[local] Lemma rl_decomp_inv : forall f g n, 0 < n < 2 ^ 32 -> INVW g -> gz_how g = GZIP -> gz_have g = 0 ->
  rr (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n) (fun r => INVW (gz_set_have 0 (snd r))).
Proof.
  intros f g n [N0 N1] [[RH M] W] HG H0.
  eapply rr_weaken; [| exact (rr_of_runL _ _ _ _ _
                                 (GzReadRunPd.gz_decomp_user_runW g f n N0 N1 (conj (conj RH H0) M) W HG))].
  intros r (kept & ((RH1 & M1) & _ & _) & W1). exact (conj (conj RH1 M1) W1).
Qed.

 
#[local] Lemma rl_decomp_len : forall f g n, 0 <= n < 2 ^ 32 -> INVW g -> gz_how g = GZIP ->
  rr (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n)
     (fun r => gz_have (snd r) = Z.of_nat (length (snd (fst r))) /\ Z.of_nat (length (snd (fst r))) <= n).
Proof.
  intros f g n [N0 N1] [[RH M] W] HG.
  pose proof (GzReadRunPf.size_pos_gzip g RH HG) as SZ.
  assert (D : GzReadRunPf.dinv g) by exact (conj (conj RH M) (conj SZ W)).
  unfold GzReadFuel.rd_decomp, GzReadM.gz_decomp_m.
  eapply rr_bind; [exact (rr_of_runL _ _ _ _ _
                             (GzReadRunPf.decomp_loop_runL GzReadUiPf.gz_inflate_hm_ui ZHooksD.G0 f n g D N1 N0)) |].
  intros [[ret bytes] g1] (kept & _ & _ & _ & L1 & _). cbn [fst snd] in L1. cbv beta iota zeta.
  destruct (ret =? ZIface.Z_STREAM_END); apply rr_ret; cbn [fst snd]; split; [reflexivity | exact L1 | reflexivity | exact L1].
Qed.

 
#[local] Lemma rl_loop : forall fuel f len acc g, 0 < len -> INVW g ->
  rr (fun hk => GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fuel f
                  len acc g)
     (fun r => INVW (snd r) /\ Z.of_nat (length (fst r)) <= Z.of_nat (length acc) + len).
Proof.
  induction fuel as [|fu IH]; intros f len acc g LP HI.
  - cbn [GzReadM.gz_read_loop]. apply rr_ret. cbn [fst snd]. split; [exact HI | lia].
  - cbn [GzReadM.gz_read_loop]. cbv zeta.
    destruct (negb (gz_have g =? 0)) eqn:EH; cbv beta iota.
    +  
      assert (H0 : 0 < gz_have g) by (pose proof (GzReadSkipW.INVW_have_nonneg g HI); apply negb_true_iff, Z.eqb_neq in EH; lia).
      assert (HI1 : INVW (GzReadM.gz_set_xfer (gz_have g - Z.min (Z.min len 4294967295) (gz_have g))
                            (gz_next g + Z.min (Z.min len 4294967295) (gz_have g)) (gz_pos g) (gz_skip g) g))
        by (apply GzReadReadW.rdl_INVW_copy; [exact HI | exact H0 | lia]).
      match goal with |- context [ZIface.sret (acc ++ ?B, _)] =>
        assert (LB : Z.of_nat (length B) <= Z.min (Z.min len 4294967295) (gz_have g))
          by (destruct (gz_out g) as [[bo oo]|]; cbn [length]; [rewrite length_firstn; lia | lia]) end.
      destruct ((len - Z.min (Z.min len 4294967295) (gz_have g) =? 0) || negb (gz_err g =? Z_OK)) eqn:ED; cbv beta iota.
      * apply rr_ret. cbn [fst snd]. split; [apply GzReadReadW.rdl_INVW_pos; exact HI1 | rewrite length_app; lia].
      * apply orb_false_iff in ED as [ED1 _]. apply Z.eqb_neq in ED1.
        match goal with |- rr (fun hk => GzReadM.gz_read_loop _ _ _ _ hk _ _ ?L ?A ?G) _ =>
          pose proof (IH f L A G ltac:(lia) ltac:(apply GzReadReadW.rdl_INVW_pos; exact HI1)) as H1 end.
        eapply rr_weaken; [| exact H1]. intros r [HIr Lr]. rewrite length_app in Lr. split; [exact HIr | lia].
    + assert (H0 : gz_have g = 0) by (apply negb_false_iff, Z.eqb_eq in EH; exact EH).
      pose proof HI as [[RH M] W].
      destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) eqn:EE; cbv beta iota.
      *  
        destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)) eqn:EG; cbv beta iota.
        -- eapply rr_bind.
           ++ apply rl_error; [exact HI | cbn; repeat first [left; reflexivity | right] |].
              intros s Es b. injection Es as <-. apply GzReadRunPf.req_ok_msg; [exact (GzReadSkipW.INVW_path g HI)|].
              apply Nat.leb_le. reflexivity.
           ++ intros g1 HI1. apply rr_ret. cbn [fst snd]. split; [exact HI1 | lia].
        -- eapply rr_bind with (R1 := INVW); [apply rr_ret; exact HI |].
           intros g1 HI1. apply rr_ret. cbn [fst snd]. split; [exact HI1 | lia].
      * destruct ((gz_how g =? LOOK) || (Z.min len 4294967295 <? 2 * gz_size g)) eqn:EF; cbv beta iota.
        --  
           eapply rr_bind; [exact (rl_fetch f g HI H0) |].
           intros [rc g1] HI1. cbn [snd] in HI1. cbv beta iota.
           destruct ((len =? 0) || ((rc =? -1) && (gz_have g1 =? 0))) eqn:EX; cbv beta iota.
           ++ apply rr_ret. cbn [fst snd]. split; [exact HI1 | lia].
           ++ exact (IH f len acc g1 LP HI1).
        -- apply orb_false_iff in EF as [EFL EFS].
           assert (NB : 0 < Z.min len 4294967295 < 2 ^ 32) by lia.
           destruct (gz_how g =? COPY) eqn:EC; cbv beta iota.
           ++  
              eapply rr_bind; [exact (rl_load g (Z.min len 4294967295) ltac:(lia) HI) |].
              intros [[rc bytes] g1] [LB HI1]. cbn [fst snd] in LB, HI1. cbv beta iota.
              destruct ((len - Z.of_nat (length bytes) =? 0) || (rc =? -1)) eqn:ED; cbv beta iota.
              ** apply rr_ret. cbn [fst snd].
                 split; [apply GzReadReadW.rdl_INVW_pos; exact HI1 | rewrite length_app; lia].
              ** apply orb_false_iff in ED as [ED1 _]. apply Z.eqb_neq in ED1.
                 match goal with |- rr (fun hk => GzReadM.gz_read_loop _ _ _ _ hk _ _ ?L ?A ?G) _ =>
                   pose proof (IH f L A G ltac:(lia) ltac:(apply GzReadReadW.rdl_INVW_pos; exact HI1)) as H1 end.
                 eapply rr_weaken; [| exact H1]. intros r [HIr Lr]. rewrite length_app in Lr. split; [exact HIr | lia].
           ++  
              assert (HG : gz_how g = GZIP).
              { pose proof RH as (_ & HH & _). destruct HH as [E|[E|E]]; [| |exact E].
                - rewrite E, Z.eqb_refl in EFL. discriminate EFL.
                - rewrite E, Z.eqb_refl in EC. discriminate EC. }
              pose proof (rr_conj _ _ _ (rl_decomp_inv f g (Z.min len 4294967295) NB HI HG H0)
                            (rl_decomp_len f g (Z.min len 4294967295) ltac:(lia) HI HG)) as HD.
              eapply rr_bind; [exact HD |].
              intros [[rc bytes] g1] (HI1 & HE & LB). cbn [fst snd] in HI1, HE, LB. cbv beta iota.
              destruct ((len - gz_have g1 =? 0) || (rc =? -1)) eqn:ED; cbv beta iota.
              ** apply rr_ret. cbn [fst snd].
                 split; [apply GzReadReadW.rdl_INVW_pos; exact HI1 | rewrite length_app; lia].
              ** apply orb_false_iff in ED as [ED1 _]. apply Z.eqb_neq in ED1.
                 match goal with |- rr (fun hk => GzReadM.gz_read_loop _ _ _ _ hk _ _ ?L ?A ?G) _ =>
                   pose proof (IH f L A G ltac:(lia) ltac:(apply GzReadReadW.rdl_INVW_pos; exact HI1)) as H1 end.
                 eapply rr_weaken; [| exact H1]. intros r [HIr Lr]. rewrite length_app in Lr. split; [exact HIr | lia].
Qed.

 
#[local] Lemma rl_read : forall f sf len g, 0 <= len -> INVW g ->
  rr (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f sf f
                  len g)
     (fun r => INVW (snd r) /\ Z.of_nat (length (fst r)) <= len).
Proof.
  intros f sf len g L0 HI. unfold GzReadM.gz_read_m.
  destruct (len =? 0) eqn:EL; cbv beta iota.
  - apply rr_ret. cbn [fst snd length]. split; [exact HI | lia].
  - apply Z.eqb_neq in EL.
    eapply rr_bind with (R1 := fun r => INVW (snd r)).
    + destruct (gz_skip g =? 0); cbv beta iota; [apply rr_ret; exact HI | exact (rl_skip f sf g HI)].
    + intros [rc0 g0] HI0. cbn [snd] in HI0. cbv beta iota.
      destruct (rc0 =? -1); cbv beta iota.
      * apply rr_ret. cbn [fst snd length]. split; [exact HI0 | lia].
      * eapply rr_bind; [exact (rl_loop f f len [] g0 ltac:(lia) HI0) |].
        intros [bytes g1] [HI1 LB]. cbn [fst snd length] in HI1, LB. cbv beta iota zeta.
        destruct ((negb (len - Z.of_nat (length bytes) =? 0)) && (negb (gz_eof g1 =? 0))); apply rr_ret; cbn [fst snd].
        -- split; [apply GzReadReadW.rdl_INVW_past1; exact HI1 | lia].
        -- split; [exact HI1 | lia].
Qed.

 
#[local] Lemma rl_gzread : forall f sf len g, 0 <= len -> INVW g ->
  rr (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f sf f
                  len g)
     (fun r => -1 <= fst (fst r) /\ (0 < fst (fst r) -> fst (fst r) = Z.of_nat (length (snd (fst r))))
               /\ Z.of_nat (length (snd (fst r))) <= len).
Proof.
  intros f sf len g L0 HI. unfold GzReadM.gzread_m.
  destruct (negb (gz_mode g =? GZ_READ)); cbv beta iota.
  { apply rr_ret. cbn [fst snd length]. lia. }
  destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)); cbv beta iota.
  { apply rr_ret. cbn [fst snd length]. lia. }
  eapply rr_bind with (R1 := INVW).
  { destruct (negb (gz_again g =? 0)); cbv beta iota; [| apply rr_ret; exact HI].
    apply rl_error; [exact HI | cbn; repeat first [left; reflexivity | right] | intros s Es; discriminate Es]. }
  intros g0 HI0. cbv beta iota.
  destruct (2147483648 <=? len); cbv beta iota.
  { eapply rr_bind with (R1 := fun _ => True).
    - destruct (negb (GzReadM.gz_serious g0)); cbv beta iota; [| apply rr_ret; exact I].
      eapply rr_weaken; [intros a _; exact I |].
      apply rl_error; [exact HI0 | cbn; repeat first [left; reflexivity | right] |].
      intros s Es b. injection Es as <-. apply GzReadRunPf.req_ok_msg; [exact (GzReadSkipW.INVW_path g0 HI0)|].
      apply Nat.leb_le. reflexivity.
    - intros g1 _. apply rr_ret. cbn [fst snd length]. lia. }
  eapply rr_bind; [exact (rl_read f sf len g0 L0 HI0) |].
  intros [bytes g1] [HI1 LB]. cbn [fst snd] in HI1, LB. cbv beta iota.
  destruct ((length bytes =? 0)%nat) eqn:E0; cbv beta iota.
  - apply Nat.eqb_eq in E0.
    destruct (GzReadM.gz_serious g1); cbv beta iota.
    + apply rr_ret. cbn [fst snd]. rewrite E0. lia.
    + destruct (negb (gz_again g1 =? 0)); cbv beta iota.
      * eapply rr_bind with (R1 := fun _ => True).
        -- eapply rr_weaken; [intros a _; exact I |].
           exact (rr_of_runL _ _ _ _ _ (GzRunFacts.gz_runL_errno ZHooksD.G0 [] (fun _ _ => True) (fun _ => I))).
        -- intros e _. eapply rr_bind with (R1 := fun _ => True).
           ++ eapply rr_weaken; [intros a _; exact I |].
              apply rl_error; [exact HI1 | cbn; repeat first [left; reflexivity | right] |].
              intros s Es b. injection Es as <-.
              apply GzReadRunPf.req_ok_msg; [exact (GzReadSkipW.INVW_path g1 HI1) | apply GzReadRunPf.strerror_short].
           ++ intros g2 _. apply rr_ret. cbn [fst snd]. rewrite E0. lia.
      * apply rr_ret. cbn [fst snd]. rewrite E0. lia.
  - apply rr_ret. cbn [fst snd]. split; [lia|]. split; [intros _; reflexivity | exact LB].
Qed.

 
Theorem gz_read_runWL : GzReadRunLen.gz_read_runWL_stmt.
Proof.
  intros f sf len g gh bytes g' gh' HR HW SW L0 E.
  destruct (rl_read f sf len g L0 (conj HR HW) gh SW) as (a & gh1 & E1 & _ & _ & LB).
  cbv beta in E1. rewrite E1 in E. injection E as Ea _. subst a. exact LB.
Qed.

Theorem gzread_resL : GzReadRunLen.gzread_resL_stmt.
Proof.
  intros f sf len g gh r bytes g' gh' HR HW SW L0 E.
  destruct (rl_gzread f sf len g ltac:(unfold GzReadM.GZ_RD_LEN_MAX in L0; lia) (conj HR HW) gh SW)
    as (a & gh1 & E1 & _ & HA).
  cbv beta in E1. rewrite E1 in E. injection E as Ea _. subst a. exact HA.
Qed.
