(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzErrorRun GzReadM GzReadFuel GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun GzReadRunL GzReadDecompL GzReadDecompB GzPathS GzReadRunPf
  SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Notation INVW := GzReadSkipW.INVW.

 
Lemma rdl_runL_of_runLd : forall {A} n j garb (m : GH -> SMG A) own R,
  GzRunFacts.gz_runLd (fun _ => n) j garb m own R -> GzRunFacts.gz_runL n j garb m own R.
Proof. intros A n j garb m own R H gh SW. exact (H gh SW). Qed.

 
Lemma rdl_blks_xfer : forall h x p s g, gz_blks (GzReadM.gz_set_xfer h x p s g) = gz_blks g.
Proof. reflexivity. Qed.
Lemma rdl_blks_have : forall h g, gz_blks (gz_set_have h g) = gz_blks g.
Proof. reflexivity. Qed.

 
Lemma rdl_rhinv_xfer : forall g h x p s, GzReadM.gz_rhinv g -> 0 <= h ->
  (0 < h -> 0 <= x /\ x + h <= 2 * gz_size g) -> 0 <= s -> GzReadM.gz_rhinv (GzReadM.gz_set_xfer h x p s g).
Proof.
  intros g h x p s H A4 A5 A8.
  destruct H as (H1 & H2 & H3 & _ & _ & H6 & H7 & _ & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  exact (conj H1 (conj H2 (conj H3 (conj A4 (conj A5 (conj H6 (conj H7 (conj A8 (conj H9 (conj H10 (conj H11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
Qed.

Lemma rdl_rhinv_errmsg : forall g e m, GzReadM.gz_rhinv g ->
  In e [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR] ->
  GzReadM.gz_rhinv (gz_set_errmsg e m g).
Proof.
  intros g e m R HE.
  destruct R as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & _ & H19).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj HE H19)))))))))))))))))).
Qed.

Lemma rdl_rhinv_again : forall g a, GzReadM.gz_rhinv g -> a = 0 \/ a = 1 -> GzReadM.gz_rhinv (gz_set_again a g).
Proof.
  intros g a R A.
  destruct R as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _ & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj A (conj H10 (conj H11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
Qed.

Lemma rdl_rhinv_eof1 : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_set_eof 1 g).
Proof.
  intros g R.
  destruct R as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & _ & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  assert (A10 : 1 = 0 \/ 1 = 1) by (right; reflexivity).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj A10 (conj H11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
Qed.

Lemma rdl_rhinv_past1 : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_set_past 1 g).
Proof.
  intros g R.
  destruct R as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & _ & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  assert (A11 : 1 = 0 \/ 1 = 1) by (right; reflexivity).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj A11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
Qed.

 
Lemma rdl_INVW_xfer : forall g h x p s, INVW g -> 0 <= h -> (0 < h -> 0 <= x /\ x + h <= 2 * gz_size g) -> 0 <= s ->
  INVW (GzReadM.gz_set_xfer h x p s g).
Proof.
  intros g h x p s [[R M] W] A4 A5 A8. split; [split|]; [exact (rdl_rhinv_xfer g h x p s R A4 A5 A8) | exact M | exact W].
Qed.

Lemma rdl_INVW_pos : forall g p, INVW g -> INVW (GzReadM.gz_set_xfer (gz_have g) (gz_next g) p (gz_skip g) g).
Proof.
  intros g p HI. pose proof HI as [[R _] _]. destruct R as (_ & _ & _ & H4 & H5 & _ & _ & H8 & _).
  apply rdl_INVW_xfer; assumption.
Qed.

Lemma rdl_INVW_copy : forall g n p, INVW g -> 0 < gz_have g -> 0 <= n <= gz_have g ->
  INVW (GzReadM.gz_set_xfer (gz_have g - n) (gz_next g + n) p (gz_skip g) g).
Proof.
  intros g n p HI Hh Hn. pose proof HI as [[R _] _]. destruct R as (_ & _ & _ & H4 & H5 & _ & _ & H8 & _).
  destruct (H5 Hh) as [N0 N1].
  apply rdl_INVW_xfer; [exact HI | lia | intros _; lia | exact H8].
Qed.

Lemma rdl_INVW_error : forall g err msg alloc, INVW g ->
  In err [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR] ->
  INVW (gz_error_m g err msg alloc).
Proof.
  intros g err msg alloc [[R M] W] HE.
  split; [split|].
  - destruct msg as [s|]; cbn [gz_error_m].
    + destruct (err =? Z_MEM_ERROR); [|destruct alloc as [b|]].
      * exact (rdl_rhinv_errmsg g err _ R HE).
      * exact (rdl_rhinv_errmsg g err _ R HE).
      * apply rdl_rhinv_errmsg; [exact R | cbn; repeat first [left; reflexivity | right]].
    + exact (rdl_rhinv_errmsg g err _ R HE).
  - exact (GzReadRunPf.msgok_error_m g err msg alloc).
  - destruct (GzErrorRun.gz_error_m_errmsg g err msg alloc) as (e & m & E & _). rewrite E. exact W.
Qed.

Lemma rdl_INVW_again : forall g a, INVW g -> a = 0 \/ a = 1 -> INVW (gz_set_again a g).
Proof. intros g a [[R M] W] A. split; [split|]; [exact (rdl_rhinv_again g a R A) | exact M | exact W]. Qed.

Lemma rdl_INVW_eof1 : forall g, INVW g -> INVW (gz_set_eof 1 g).
Proof. intros g [[R M] W]. split; [split|]; [exact (rdl_rhinv_eof1 g R) | exact M | exact W]. Qed.

Lemma rdl_INVW_past1 : forall g, INVW g -> INVW (gz_set_past 1 g).
Proof. intros g [[R M] W]. split; [split|]; [exact (rdl_rhinv_past1 g R) | exact M | exact W]. Qed.

 
Definition Lr (g : gzst) : Z :=
  if GzReadM.gz_serious g then (if gz_have g =? 0 then GzReadRun.gz_phi g + 1 else 0)
  else GzReadRunL.gz_psiL g + 1.

Lemma rdl_Lr_ge0 : forall g, 0 <= Lr g.
Proof.
  intros g. unfold Lr. pose proof (GzReadSkipW.phi_range g). pose proof (GzReadSkipW.psiL_range g).
  destruct (GzReadM.gz_serious g); [destruct (gz_have g =? 0)|]; lia.
Qed.

Lemma rdl_Lr_le : forall g, Lr g <= GzReadRunL.gz_psiL g + 1.
Proof.
  intros g. unfold Lr. pose proof (GzReadSkipW.phi_range g). pose proof (GzReadSkipW.mpL_range g).
  unfold GzReadRunL.gz_psiL in *. destruct (GzReadM.gz_serious g); [destruct (gz_have g =? 0)|]; lia.
Qed.

Lemma rdl_Lr_s0 : forall g, GzReadM.gz_serious g = true -> gz_have g = 0 -> Lr g = GzReadRun.gz_phi g + 1.
Proof. intros g ES H0. unfold Lr. rewrite ES, H0. reflexivity. Qed.

Lemma rdl_Lr_sh : forall g, GzReadM.gz_serious g = true -> gz_have g <> 0 -> Lr g = 0.
Proof. intros g ES H0. unfold Lr. rewrite ES. apply Z.eqb_neq in H0. rewrite H0. reflexivity. Qed.

Lemma rdl_Lr_s_le : forall g, GzReadM.gz_serious g = true -> Lr g <= GzReadRun.gz_phi g + 1.
Proof.
  intros g ES. unfold Lr. rewrite ES. pose proof (GzReadSkipW.phi_range g). destruct (gz_have g =? 0); lia.
Qed.

Lemma rdl_Lr_ns : forall g, GzReadM.gz_serious g = false -> Lr g = GzReadRunL.gz_psiL g + 1.
Proof. intros g ES. unfold Lr. rewrite ES. reflexivity. Qed.

Lemma rdl_Lr_h0_ge1 : forall g, gz_have g = 0 -> 1 <= Lr g.
Proof.
  intros g H0. unfold Lr. rewrite H0. pose proof (GzReadSkipW.phi_range g). pose proof (GzReadSkipW.psiL_range g).
  destruct (GzReadM.gz_serious g); cbn [Z.eqb]; lia.
Qed.

Lemma rdl_Lr_le7 : forall g, Lr g <= 7.
Proof. intros g. pose proof (rdl_Lr_le g). pose proof (GzReadSkipW.psiL_range g). lia. Qed.

 
Lemma rdl_chg_offE : forall g, GzReadRun.gz_atE g = false -> GzReadRun.gz_chg g = 0.
Proof. intros g AE. unfold GzReadRun.gz_chg. rewrite AE, Bool.andb_false_r. reflexivity. Qed.

 
Lemma rdl_Lr_mono : forall g g1, GzReadRun.gz_atE g = false -> GzReadM.gz_serious g1 = GzReadM.gz_serious g ->
  gz_have g1 = gz_have g -> GzReadRun.gz_phi g1 = GzReadRun.gz_phi g -> Lr g1 <= Lr g.
Proof.
  intros g g1 AE ES EH EP. unfold Lr. rewrite ES, EH, EP.
  destruct (GzReadM.gz_serious g) eqn:S; [apply Z.le_refl|].
  unfold GzReadRunL.gz_psiL. rewrite EP. pose proof (GzReadSkipW.mpL_range g1).
  assert (M : GzReadRunL.gz_mpL g = 2) by (unfold GzReadRunL.gz_mpL; rewrite S, AE; reflexivity). lia.
Qed.



Definition ldres (g : gzst) (rc : Z) (g1 : gzst) : Prop :=
  (rc = 0 /\ (g1 = gz_set_again 0 g \/ g1 = gz_set_again 1 (gz_set_again 0 g) \/ g1 = gz_set_eof 1 (gz_set_again 0 g)))
  \/ (rc = -1 /\ exists g' s alloc, (g' = gz_set_again 0 g \/ g' = gz_set_again 1 (gz_set_again 0 g))
        /\ g1 = gz_error_m g' ZIface.Z_ERRNO (Some s) alloc).

Definition rloadW (g : gzst) (len : Z) (r : Z * list Z * gzst) (kept : list N) : Prop :=
  Permutation (gz_blks (snd r)) kept /\ Z.of_nat (length (snd (fst r))) <= len /\ ldres g (fst (fst r)) (snd r).

Lemma rdl_load_runLd : forall garb g len own,
  0 <= len -> GzReadRun.gz_msgok g -> GzPathS.gz_path_ok g -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd GzReadRunPf.n_rc1 1 garb (fun hk => GzReadM.gz_load_m strerr gzerr hk g len) own (rloadW g len).
Proof.
  intros garb g len own L0 MO PO HP. unfold GzReadM.gz_load_m. cbv zeta.
  eapply GzReadRunPf.gz_runLd_bind0 with (j1 := 0) (j2 := 1) (R1 := fun _ kept => kept = own);
    [lia | lia | apply GzRunFacts.gz_runL_set_errno; reflexivity |].
  intros u kept E. cbv beta in E. subst kept.
  eapply GzReadRunPf.gz_runLd_bind0 with (j1 := 0) (j2 := 1)
    (R1 := fun r kept => kept = own /\ Z.of_nat (length (snd r)) <= len);
    [lia | lia | apply GzReadRunPf.gz_load_loop_runL2; cbn; lia |].
  intros [ret bytes] kept E. cbv beta in E. destruct E as [-> HL]. cbn [snd] in HL. cbv beta iota.
  destruct (ret <? 0).
  - eapply GzReadRunPf.gz_runLd_bind0 with (j1 := 0) (j2 := 1) (R1 := fun _ kept => kept = own);
      [lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
    intros e kept E. cbv beta in E. subst kept.
    destruct (e =? SysState.EAGAIN); [destruct (negb (length bytes =? 0)%nat)|].
    + apply GzReadRunPf.gz_runLd_ret; [unfold GzReadRunPf.n_rc1; cbn; lia | lia |].
      split; [exact HP|]. split; [exact HL|]. left. split; [reflexivity|]. right; left; reflexivity.
    + eapply GzReadRunPf.gz_runLd_bindL with (n1 := 1) (j1 := 1) (j2 := 0); [lia | lia | |].
      * apply GzErrorRun.gz_error_runL; [exact MO | exact HP |].
        intros s Es b. injection Es as <-. apply GzReadRunPf.req_ok_msg; [exact PO | apply GzReadRunPf.strerror_short].
      * intros g2 kept E. cbv beta in E. destruct E as (P & alloc & ->).
        apply GzReadRunPf.gz_runLd_ret; [unfold GzReadRunPf.n_rc1; cbn; lia | lia |]. cbn [snd fst].
        split; [exact P|]. split; [exact HL|]. right. split; [reflexivity|].
        eexists _, _, alloc. split; [right; reflexivity | reflexivity].
    + eapply GzReadRunPf.gz_runLd_bindL with (n1 := 1) (j1 := 1) (j2 := 0); [lia | lia | |].
      * apply GzErrorRun.gz_error_runL; [exact MO | exact HP |].
        intros s Es b. injection Es as <-. apply GzReadRunPf.req_ok_msg; [exact PO | apply GzReadRunPf.strerror_short].
      * intros g2 kept E. cbv beta in E. destruct E as (P & alloc & ->).
        apply GzReadRunPf.gz_runLd_ret; [unfold GzReadRunPf.n_rc1; cbn; lia | lia |]. cbn [snd fst].
        split; [exact P|]. split; [exact HL|]. right. split; [reflexivity|].
        eexists _, _, alloc. split; [left; reflexivity | reflexivity].
  - destruct (ret =? 0); apply GzReadRunPf.gz_runLd_ret; try (unfold GzReadRunPf.n_rc1; cbn; lia); try lia.
    + split; [exact HP|]. split; [exact HL|]. left. split; [reflexivity|]. right; right; reflexivity.
    + split; [exact HP|]. split; [exact HL|]. left. split; [reflexivity|]. left; reflexivity.
Qed.

 
Lemma rdl_ldres0 : forall g g1, INVW g ->
  (g1 = gz_set_again 0 g \/ g1 = gz_set_again 1 (gz_set_again 0 g) \/ g1 = gz_set_eof 1 (gz_set_again 0 g)) ->
  INVW g1 /\ GzReadM.gz_serious g1 = GzReadM.gz_serious g /\ gz_have g1 = gz_have g
  /\ GzReadRun.gz_phi g1 = GzReadRun.gz_phi g /\ gz_self g1 = gz_self g /\ gz_blks g1 = gz_blks g.
Proof.
  intros g g1 HI [->|[->| ->]].
  - split; [exact (rdl_INVW_again g 0 HI (or_introl eq_refl))|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
  - split; [exact (rdl_INVW_again _ 1 (rdl_INVW_again g 0 HI (or_introl eq_refl)) (or_intror eq_refl))|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
  - split; [exact (rdl_INVW_eof1 _ (rdl_INVW_again g 0 HI (or_introl eq_refl)))|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.

 
Lemma rdl_ldres1 : forall g g' s alloc, INVW g ->
  (g' = gz_set_again 0 g \/ g' = gz_set_again 1 (gz_set_again 0 g)) ->
  INVW (gz_error_m g' ZIface.Z_ERRNO (Some s) alloc) /\ gz_self (gz_error_m g' ZIface.Z_ERRNO (Some s) alloc) = gz_self g.
Proof.
  intros g g' s alloc HI G.
  assert (HI' : INVW g' /\ gz_self g' = gz_self g).
  { destruct G as [->| ->]; split; try reflexivity.
    - exact (rdl_INVW_again g 0 HI (or_introl eq_refl)).
    - exact (rdl_INVW_again _ 1 (rdl_INVW_again g 0 HI (or_introl eq_refl)) (or_intror eq_refl)). }
  destruct HI' as [HI' S'].
  destruct (GzReadRunPf.error_m_fields g' ZIface.Z_ERRNO (Some s) alloc) as (S1 & _).
  split; [apply rdl_INVW_error; [exact HI' | cbn; repeat first [left; reflexivity | right]] | rewrite S1; exact S'].
Qed.

Section ReadLoopW.
   
  Hypothesis PDL : GzReadRunL.gz_fetch_runPdL_stmt.
  Hypothesis PDS : GzReadRun.gz_fetch_runPdS_stmt.
   
  Hypothesis DUL : GzReadDecompB.gz_decomp_user_runPdL_stmtB.
  Hypothesis DUS : GzReadDecompB.gz_decomp_user_runPdS_stmtB.

  Lemma gz_read_loop_runW : forall fuel f len acc g, 0 < len -> INVW g ->
    GzRunFacts.gz_runL (Lr g) (Lr g) ZHooksD.G0
      (fun hk => GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fuel f
                   len acc g)
      (gz_blks g) (GzReadRun.rrelI INVW g).
  Proof using PDL PDS DUL DUS.
    induction fuel as [|fu IH]; intros f len acc g LP HI; pose proof (rdl_Lr_ge0 g) as L0.
    - cbn [GzReadM.gz_read_loop]. apply GzRunFacts.gz_runL_ret; [lia | lia |].
      split; [exact HI|]. split; [apply Permutation_refl | reflexivity].
    - cbn [GzReadM.gz_read_loop]. cbv zeta.
      destruct (negb (gz_have g =? 0)) eqn:EH.
      +  
        assert (H0 : 0 < gz_have g) by (pose proof (GzReadSkipW.INVW_have_nonneg g HI); apply negb_true_iff, Z.eqb_neq in EH; lia).
        assert (HI1 : INVW (GzReadM.gz_set_xfer (gz_have g - Z.min (Z.min len 4294967295) (gz_have g))
                              (gz_next g + Z.min (Z.min len 4294967295) (gz_have g)) (gz_pos g) (gz_skip g) g))
          by (apply rdl_INVW_copy; [exact HI | exact H0 | lia]).
        destruct ((len - Z.min (Z.min len 4294967295) (gz_have g) =? 0) || negb (gz_err g =? Z_OK)) eqn:ED.
        * apply GzRunFacts.gz_runL_ret; [lia | lia |].
          split; [apply rdl_INVW_pos; exact HI1|]. split; [rewrite !rdl_blks_xfer; apply Permutation_refl | reflexivity].
        * apply orb_false_iff in ED as [ED1 ED2]. apply negb_false_iff, Z.eqb_eq in ED2.
          assert (ES : GzReadM.gz_serious g = false) by (unfold GzReadM.gz_serious; rewrite ED2; reflexivity).
          apply Z.eqb_neq in ED1.
          match goal with |- GzRunFacts.gz_runL _ _ _ (fun hk => GzReadM.gz_read_loop _ _ _ _ hk _ _ ?L ?A ?G) _ _ =>
            pose proof (IH f L A G ltac:(lia) ltac:(apply rdl_INVW_pos; exact HI1)) as H1;
            assert (LG : Lr G = Lr g) by (rewrite !rdl_Lr_ns; [reflexivity | exact ES | exact ES]) end.
          rewrite LG, !rdl_blks_xfer in H1.
          eapply GzRunFacts.gz_runL_weaken; [| | | exact H1]; [lia | lia |].
          intros a kept HR. exact (GzReadLoopDS.rrelI_trans INVW g _ a kept eq_refl HR).
      + assert (H0 : gz_have g = 0) by (apply negb_false_iff, Z.eqb_eq in EH; exact EH).
        pose proof HI as [[RH M] W].
        assert (RI : GzReadRun.gz_rinvE g) by exact (conj (conj RH H0) M).
        destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) eqn:EE.
        *  
          destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)) eqn:EG.
          -- assert (L1 : 1 <= Lr g).
             { apply andb_true_iff in EG as [_ EO]. apply Z.eqb_eq in EO.
               rewrite rdl_Lr_ns; [pose proof (GzReadSkipW.psiL_range g); lia|].
               unfold GzReadM.gz_serious. rewrite EO. reflexivity. }
             eapply GzRunFacts.gz_runL_weaken with (n := 1) (j := 1); [lia | lia | intros a k H; exact H |].
             eapply GzReadRunPf.gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
             ++ apply GzErrorRun.gz_error_runL; [exact M | apply Permutation_refl |].
                intros s Es b. injection Es as <-. apply GzReadRunPf.req_ok_msg; [exact (GzReadSkipW.INVW_path g HI)|].
                apply Nat.leb_le. reflexivity.
             ++ intros g2 kept E. cbv beta in E. destruct E as (P & alloc & ->).
                apply GzRunFacts.gz_runL_ret; [lia | lia |].
                destruct (GzReadRunPf.error_m_fields g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)
                  as (S1 & _).
                split; [apply rdl_INVW_error; [exact HI | cbn; repeat first [left; reflexivity | right]]|].
                split; [exact P | exact S1].
          -- eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
               (R1 := fun g1 kept => g1 = g /\ kept = gz_blks g); [lia | lia | lia | |].
             ++ apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity].
             ++ intros g2 kept [-> ->]. apply GzRunFacts.gz_runL_ret; [lia | lia |].
                split; [exact HI|]. split; [apply Permutation_refl | reflexivity].
        * assert (AE : GzReadRun.gz_atE g = false) by exact EE.
          destruct ((gz_how g =? LOOK) || (Z.min len 4294967295 <? 2 * gz_size g)) eqn:EF.
          --  
             destruct (GzReadM.gz_serious g) eqn:ES.
             ++ pose proof (rdl_Lr_s0 g ES H0) as PL.
                apply (GzReadLoopDS.lpd_runL_repeak (Lr g) (5 + Lr g)). apply rdl_runL_of_runLd.
                eapply (GzReadLoopDS.lpd_runLd_bindD (GzReadRun.gz_fetch_nS g) (fun _ => Lr g) 5 (Lr g));
                  [lia | exact (PDS g f RI W ES) |].
                intros [rc g1] kept ((((RH1 & M1) & P & S) & W1) & PH & SE). cbn [fst snd] in *. cbv beta iota.
                pose proof (GzReadSkipW.phi_range g1) as PR1.
                destruct ((len =? 0) || ((rc =? -1) && (gz_have g1 =? 0))) eqn:EX.
                ** apply GzReadLoopDS.lpd_runLd_ret; [| lia |].
                   --- unfold GzReadRun.gz_fetch_nS. cbn [fst snd]. destruct (rc =? -1); lia.
                   --- split; [exact (conj (conj RH1 M1) W1)|]. exact (conj P S).
                ** apply orb_false_iff in EX as [_ EX].
                   pose proof (IH f len acc g1 LP (conj (conj RH1 M1) W1)) as H1.
                   eapply GzRunFacts.gz_runLd_perm;
                     [exact P | intros a k k' Pk HR; exact (GzReadLoopDS.rrelI_perm INVW g a k k' Pk HR) |].
                   eapply GzReadLoopDS.lpd_runLd_weakenR; [| | apply GzRunFacts.gz_runLd_of_runL; exact H1].
                   --- intros a k HR. split; [| exact (GzReadLoopDS.rrelI_trans INVW g g1 a k S HR)].
                       unfold GzReadRun.gz_fetch_nS. cbn [fst snd].
                       destruct (rc =? -1) eqn:ER.
                       +++ cbn [andb] in EX. apply Z.eqb_neq in EX. rewrite (rdl_Lr_sh g1 SE EX). lia.
                       +++ pose proof (PH eq_refl) as PH'. pose proof (rdl_Lr_s_le g1 SE). lia.
                   --- destruct (rc =? -1) eqn:ER.
                       +++ cbn [andb] in EX. apply Z.eqb_neq in EX. rewrite (rdl_Lr_sh g1 SE EX). lia.
                       +++ pose proof (PH eq_refl) as PH'. pose proof (rdl_Lr_s_le g1 SE). lia.
             ++ pose proof (rdl_Lr_ns g ES) as PL.
                apply (GzReadLoopDS.lpd_runL_repeak (Lr g) (5 + Lr g)). apply rdl_runL_of_runLd.
                eapply (GzReadLoopDS.lpd_runLd_bindD (GzReadRunL.gz_fetch_nL g) (fun _ => Lr g) 5 (Lr g));
                  [lia | exact (PDL g f RI W) |].
                intros [rc g1] kept ((((RH1 & M1) & P & S) & W1) & PL1 & _ & _). cbn [fst snd] in *. cbv beta iota.
                pose proof (GzReadSkipW.psiL_range g1) as PR1. pose proof (GzReadSkipW.psiL_range g) as PR.
                pose proof (rdl_chg_offE g AE) as CH.
                destruct ((len =? 0) || ((rc =? -1) && (gz_have g1 =? 0))) eqn:EX.
                ** apply GzReadLoopDS.lpd_runLd_ret; [| lia |].
                   --- unfold GzReadRunL.gz_fetch_nL, GzReadRun.gz_exitR. cbn [fst snd]. rewrite CH.
                       destruct ((rc =? -1) && (gz_have g1 =? 0)); lia.
                   --- split; [exact (conj (conj RH1 M1) W1)|]. exact (conj P S).
                ** apply orb_false_iff in EX as [_ EX].
                   assert (EXR : GzReadRun.gz_exitR (rc, g1) = false) by exact EX.
                   pose proof (PL1 EXR) as PL2. pose proof (rdl_Lr_le g1) as LL1.
                   pose proof (IH f len acc g1 LP (conj (conj RH1 M1) W1)) as H1.
                   eapply GzRunFacts.gz_runLd_perm;
                     [exact P | intros a k k' Pk HR; exact (GzReadLoopDS.rrelI_perm INVW g a k k' Pk HR) |].
                   eapply GzReadLoopDS.lpd_runLd_weakenR; [| | apply GzRunFacts.gz_runLd_of_runL; exact H1].
                   --- intros a k HR. split; [| exact (GzReadLoopDS.rrelI_trans INVW g g1 a k S HR)].
                       unfold GzReadRunL.gz_fetch_nL. rewrite EXR, CH. cbn [fst snd]. cbv beta. lia.
                   --- lia.
          -- apply orb_false_iff in EF as [EFL EFS].
             assert (NB : 0 < Z.min len 4294967295 < 2 ^ 32) by lia.
             destruct (gz_how g =? COPY) eqn:EC.
             ++  
                pose proof (rdl_Lr_h0_ge1 g H0) as L1.
                apply (GzReadLoopDS.lpd_runL_repeak (Lr g) (1 + Lr g)). apply rdl_runL_of_runLd.
                eapply (GzReadLoopDS.lpd_runLd_bindD GzReadRunPf.n_rc1 (fun _ => Lr g) 1 (Lr g));
                  [lia | apply rdl_load_runLd; [lia | exact M | exact (GzReadSkipW.INVW_path g HI) | apply Permutation_refl] |].
                intros [[rc bytes] g1] kept (P & LB & LD). cbn [fst snd] in *. cbv beta iota.
                destruct LD as [[-> G1] | [-> (g' & s & alloc & G' & ->)]].
                ** destruct (rdl_ldres0 g g1 HI G1) as (HI1 & ES1 & EH1 & EP1 & SS1 & EB1).
                   destruct ((len - Z.of_nat (length bytes) =? 0) || (0 =? -1)) eqn:ED.
                   --- apply GzReadLoopDS.lpd_runLd_ret; [unfold GzReadRunPf.n_rc1; cbn; lia | lia |].
                       split; [apply rdl_INVW_pos; exact HI1|]. split; [rewrite rdl_blks_xfer; exact P|].
                       transitivity (gz_self g1); [reflexivity | exact SS1].
                   --- apply orb_false_iff in ED as [ED1 _]. apply Z.eqb_neq in ED1.
                       match goal with |- GzRunFacts.gz_runLd _ _ _ (fun hk => GzReadM.gz_read_loop _ _ _ _ hk _ _ ?L ?A ?G) _ _ =>
                         pose proof (IH f L A G ltac:(lia) ltac:(apply rdl_INVW_pos; exact HI1)) as H1 end.
                       rewrite rdl_blks_xfer in H1.
                       pose proof (rdl_Lr_mono g g1 AE ES1 EH1 EP1) as LM.
                       eapply GzRunFacts.gz_runLd_perm;
                         [exact P | intros a k k' Pk HR; exact (GzReadLoopDS.rrelI_perm INVW g a k k' Pk HR) |].
                       eapply GzReadLoopDS.lpd_runLd_weakenR; [| | apply GzRunFacts.gz_runLd_of_runL; exact H1].
                       +++ intros a k HR. split.
                           *** unfold GzReadRunPf.n_rc1. cbn [fst]. change (Lr (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1)
                                 (SysState.s64 (gz_pos g1 + Z.of_nat (length bytes))) (gz_skip g1) g1)) with (Lr g1). cbn. lia.
                           *** exact (GzReadLoopDS.rrelI_trans INVW g _ a k (eq_trans eq_refl SS1) HR).
                       +++ change (Lr (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1)
                                 (SysState.s64 (gz_pos g1 + Z.of_nat (length bytes))) (gz_skip g1) g1)) with (Lr g1). lia.
                ** destruct (rdl_ldres1 g g' s alloc HI G') as (HI1 & SS1).
                   replace ((len - Z.of_nat (length bytes) =? 0) || (-1 =? -1)) with true by (rewrite orb_true_r; reflexivity).
                   apply GzReadLoopDS.lpd_runLd_ret; [unfold GzReadRunPf.n_rc1; cbn; lia | lia |].
                   split; [apply rdl_INVW_pos; exact HI1|]. split; [rewrite rdl_blks_xfer; exact P|].
                   transitivity (gz_self (gz_error_m g' ZIface.Z_ERRNO (Some s) alloc)); [reflexivity | exact SS1].
             ++  
                assert (HG : gz_how g = GZIP).
                { pose proof RH as (_ & HH & _). destruct HH as [E|[E|E]]; [| |exact E].
                  - rewrite E, Z.eqb_refl in EFL. discriminate EFL.
                  - rewrite E, Z.eqb_refl in EC. discriminate EC. }
                destruct (GzReadM.gz_serious g) eqn:ES.
                ** pose proof (rdl_Lr_s0 g ES H0) as PL.
                   apply (GzReadLoopDS.lpd_runL_repeak (Lr g) (2 + Lr g)). apply rdl_runL_of_runLd.
                   eapply (GzReadLoopDS.lpd_runLd_bindD (GzReadRun.gz_decomp_user_nS g) (fun _ => Lr g) 2 (Lr g));
                     [lia | exact (DUS g f (Z.min len 4294967295) ltac:(lia) ltac:(lia) RI W HG ES) |].
                   intros [[rc bytes] g1] kept ((((RH1 & M1) & P & S) & W1) & PH & SE & HL). cbn [fst snd] in *.
                   cbv beta iota.
                   assert (HI1 : INVW (gz_set_have 0 g1)) by exact (conj (conj RH1 M1) W1).
                   pose proof (GzReadSkipW.phi_range g1) as PR1.
                   destruct (rc =? -1) eqn:ER.
                   --- rewrite orb_true_r.
                       apply GzReadLoopDS.lpd_runLd_ret; [unfold GzReadRun.gz_decomp_user_nS; cbn [fst]; rewrite ER; lia | lia |].
                       split; [apply rdl_INVW_pos; exact HI1|]. split; [rewrite rdl_blks_xfer, rdl_blks_have; exact P|].
                       transitivity (gz_self g1); [reflexivity | exact S].
                   --- pose proof (PH eq_refl) as PH'.
                       destruct (len - gz_have g1 =? 0) eqn:ED; cbn [orb].
                       +++ apply GzReadLoopDS.lpd_runLd_ret; [unfold GzReadRun.gz_decomp_user_nS; cbn [fst snd]; rewrite ER; lia | lia |].
                           split; [apply rdl_INVW_pos; exact HI1|]. split; [rewrite rdl_blks_xfer, rdl_blks_have; exact P|].
                           transitivity (gz_self g1); [reflexivity | exact S].
                       +++ apply Z.eqb_neq in ED.
                           match goal with |- GzRunFacts.gz_runLd _ _ _ (fun hk => GzReadM.gz_read_loop _ _ _ _ hk _ _ ?L ?A ?G) _ _ =>
                             pose proof (IH f L A G ltac:(lia) ltac:(apply rdl_INVW_pos; exact HI1)) as H1 end.
                           rewrite rdl_blks_xfer, rdl_blks_have in H1.
                           assert (LG : Lr (gz_set_have 0 g1) = GzReadRun.gz_phi g1 + 1)
                             by (rewrite (rdl_Lr_s0 (gz_set_have 0 g1) SE eq_refl); reflexivity).
                           eapply GzRunFacts.gz_runLd_perm;
                             [exact P | intros a k k' Pk HR; exact (GzReadLoopDS.rrelI_perm INVW g a k k' Pk HR) |].
                           eapply GzReadLoopDS.lpd_runLd_weakenR; [| | apply GzRunFacts.gz_runLd_of_runL; exact H1].
                           *** intros a k HR. split.
                               ---- unfold GzReadRun.gz_decomp_user_nS. cbn [fst snd]. rewrite ER.
                                    change (Lr (GzReadM.gz_set_xfer (gz_have (gz_set_have 0 g1)) (gz_next (gz_set_have 0 g1))
                                      (SysState.s64 (gz_pos (gz_set_have 0 g1) + gz_have g1)) (gz_skip (gz_set_have 0 g1))
                                      (gz_set_have 0 g1))) with (Lr (gz_set_have 0 g1)). lia.
                               ---- exact (GzReadLoopDS.rrelI_trans INVW g _ a k (eq_trans eq_refl S) HR).
                           *** change (Lr (GzReadM.gz_set_xfer (gz_have (gz_set_have 0 g1)) (gz_next (gz_set_have 0 g1))
                                 (SysState.s64 (gz_pos (gz_set_have 0 g1) + gz_have g1)) (gz_skip (gz_set_have 0 g1))
                                 (gz_set_have 0 g1))) with (Lr (gz_set_have 0 g1)). lia.
                ** pose proof (rdl_Lr_ns g ES) as PL.
                   apply (GzReadLoopDS.lpd_runL_repeak (Lr g) (2 + Lr g)). apply rdl_runL_of_runLd.
                   eapply (GzReadLoopDS.lpd_runLd_bindD (GzReadDecompL.gz_decomp_user_nL g) (fun _ => Lr g) 2 (Lr g));
                     [lia | exact (DUL g f (Z.min len 4294967295) ltac:(lia) ltac:(lia) RI W HG AE ES) |].
                   intros [[rc bytes] g1] kept ((((RH1 & M1) & P & S) & W1) & PL1 & _ & HL). cbn [fst snd] in *.
                   cbv beta iota.
                   assert (HI1 : INVW (gz_set_have 0 g1)) by exact (conj (conj RH1 M1) W1).
                   pose proof (GzReadSkipW.psiL_range g1) as PR1. pose proof (GzReadSkipW.psiL_range g) as PR.
                   destruct (rc =? -1) eqn:ER.
                   --- rewrite orb_true_r.
                       apply GzReadLoopDS.lpd_runLd_ret; [unfold GzReadDecompL.gz_decomp_user_nL; cbn [fst]; rewrite ER; lia | lia |].
                       split; [apply rdl_INVW_pos; exact HI1|]. split; [rewrite rdl_blks_xfer, rdl_blks_have; exact P|].
                       transitivity (gz_self g1); [reflexivity | exact S].
                   --- pose proof (PL1 eq_refl) as PL2.
                       destruct (len - gz_have g1 =? 0) eqn:ED; cbn [orb].
                       +++ apply GzReadLoopDS.lpd_runLd_ret; [unfold GzReadDecompL.gz_decomp_user_nL; cbn [fst snd]; rewrite ER; lia | lia |].
                           split; [apply rdl_INVW_pos; exact HI1|]. split; [rewrite rdl_blks_xfer, rdl_blks_have; exact P|].
                           transitivity (gz_self g1); [reflexivity | exact S].
                       +++ apply Z.eqb_neq in ED.
                           match goal with |- GzRunFacts.gz_runLd _ _ _ (fun hk => GzReadM.gz_read_loop _ _ _ _ hk _ _ ?L ?A ?G) _ _ =>
                             pose proof (IH f L A G ltac:(lia) ltac:(apply rdl_INVW_pos; exact HI1)) as H1 end.
                           rewrite rdl_blks_xfer, rdl_blks_have in H1.
                           pose proof (rdl_Lr_le (gz_set_have 0 g1)) as LG.
                           change (GzReadRunL.gz_psiL (gz_set_have 0 g1)) with (GzReadRunL.gz_psiL g1) in LG.
                           eapply GzRunFacts.gz_runLd_perm;
                             [exact P | intros a k k' Pk HR; exact (GzReadLoopDS.rrelI_perm INVW g a k k' Pk HR) |].
                           eapply GzReadLoopDS.lpd_runLd_weakenR; [| | apply GzRunFacts.gz_runLd_of_runL; exact H1].
                           *** intros a k HR. split.
                               ---- unfold GzReadDecompL.gz_decomp_user_nL. cbn [fst snd]. rewrite ER.
                                    change (Lr (GzReadM.gz_set_xfer (gz_have (gz_set_have 0 g1)) (gz_next (gz_set_have 0 g1))
                                      (SysState.s64 (gz_pos (gz_set_have 0 g1) + gz_have g1)) (gz_skip (gz_set_have 0 g1))
                                      (gz_set_have 0 g1))) with (Lr (gz_set_have 0 g1)). lia.
                               ---- exact (GzReadLoopDS.rrelI_trans INVW g _ a k (eq_trans eq_refl S) HR).
                           *** change (Lr (GzReadM.gz_set_xfer (gz_have (gz_set_have 0 g1)) (gz_next (gz_set_have 0 g1))
                                 (SysState.s64 (gz_pos (gz_set_have 0 g1) + gz_have g1)) (gz_skip (gz_set_have 0 g1))
                                 (gz_set_have 0 g1))) with (Lr (gz_set_have 0 g1)). lia.
  Qed.

   
  Theorem gz_read_runW_of : GzReadRun.gz_read_runW_stmt.
  Proof using PDL PDS DUL DUS.
    intros g f len LR HR HW. unfold GzReadM.gz_read_m.
    destruct (len =? 0) eqn:EL.
    - apply GzRunFacts.gz_runL_ret; [lia | lia |].
      split; [split; [exact HR | split; [apply Permutation_refl | reflexivity]] | exact HW].
    - apply Z.eqb_neq in EL. assert (LP : 0 < len) by lia.
      destruct (gz_skip g =? 0) eqn:EK.
      +  
        pose proof (rdl_Lr_le7 g) as L7.
        eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 8) (j2 := 8)
          (R1 := fun r kept => r = (0, g) /\ kept = gz_blks g);
          [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
        intros r0 kept [-> ->]. cbv beta iota.
        replace (0 =? -1) with false by reflexivity.
        eapply GzReadRunPf.gz_runL_bindN with (n1 := Lr g) (j1 := Lr g) (n2 := 0) (j2 := 0);
          [lia | lia | lia | apply gz_read_loop_runW; [exact LP | exact (conj HR HW)] |].
        intros [bytes g1] kept (HI1 & P1 & S1). cbv beta iota zeta.
        destruct ((negb (len - Z.of_nat (length bytes) =? 0)) && (negb (gz_eof g1 =? 0))).
        * apply GzRunFacts.gz_runL_ret; [lia | lia |].
          destruct (rdl_INVW_past1 g1 HI1) as [RH2 W2].
          split; [split; [exact RH2 | split; [exact P1 | exact S1]] | exact W2].
        * apply GzRunFacts.gz_runL_ret; [lia | lia |].
          destruct HI1 as [RH1 W1]. split; [split; [exact RH1 | split; [exact P1 | exact S1]] | exact W1].
      +  
        pose proof (GzReadSkipW.psiL_range g) as PR.
        apply (GzReadLoopDS.lpd_runL_repeak 8 (GzReadRunL.gz_psiL g + 1 + 8)). apply rdl_runL_of_runLd.
        eapply (GzReadLoopDS.lpd_runLd_bindD (GzReadLoopDS.nsk GzReadRunL.gz_psiL g) (fun _ => 8)
                  (GzReadRunL.gz_psiL g + 1) 8); [lia | exact (GzReadSkipW.gz_skip_runWd_of_PdL PDL g f HR HW) |].
        intros [rc0 g0] kept (HI0 & P0 & S0). cbn [fst snd] in *. cbv beta iota.
        pose proof (GzReadSkipW.psiL_range g0) as PR0.
        destruct (rc0 =? -1) eqn:ER.
        * apply GzReadLoopDS.lpd_runLd_ret; [unfold GzReadLoopDS.nsk; cbn [fst]; rewrite ER; lia | lia |].
          destruct HI0 as [RH0 W0]. split; [split; [exact RH0 | split; [exact P0 | exact S0]] | exact W0].
        * pose proof (rdl_Lr_le g0) as L0. pose proof (GzReadLoopDS.eofc_range g0) as EC0.
          assert (NS : GzReadLoopDS.nsk GzReadRunL.gz_psiL g (rc0, g0)
                       = GzReadRunL.gz_psiL g - GzReadRunL.gz_psiL g0 + GzReadLoopDS.eofc g0)
            by (unfold GzReadLoopDS.nsk; cbn [fst snd]; rewrite ER; reflexivity).
          apply GzRunFacts.gz_runLd_of_runL.
          eapply GzReadRunPf.gz_runL_bindN with (n1 := Lr g0) (j1 := Lr g0) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
          -- eapply GzRunFacts.gz_runL_perm;
               [exact P0 | intros a k k' Pk HR'; exact (GzReadLoopDS.rrelI_perm INVW g0 a k k' Pk HR') |].
             apply gz_read_loop_runW; [exact LP | exact HI0].
          -- intros [bytes g1] kept' (HI1 & P1 & S1). cbv beta iota zeta.
             assert (S2 : gz_self g1 = gz_self g) by (rewrite S1; exact S0).
             destruct ((negb (len - Z.of_nat (length bytes) =? 0)) && (negb (gz_eof g1 =? 0))).
             ++ apply GzRunFacts.gz_runL_ret; [lia | lia |].
                destruct (rdl_INVW_past1 g1 HI1) as [RH2 W2].
                split; [split; [exact RH2 | split; [exact P1 | exact S2]] | exact W2].
             ++ apply GzRunFacts.gz_runL_ret; [lia | lia |].
                destruct HI1 as [RH1 W1]. split; [split; [exact RH1 | split; [exact P1 | exact S2]] | exact W1].
  Qed.
End ReadLoopW.
