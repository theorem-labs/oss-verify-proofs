(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzErrorRun GzReadM GzReadFuel GzRunFacts
  GzRdOpsM GzReadRun GzReadRunPf GzRdWBridge GzWriteRun GzReadCP0 GzReadSzPf GzReadRunW2 GzRdSFuel GzReadDecompBPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS GzRdRunOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadSkipWS GzReadReadWS GzRdRunWPS GzReadRunW2PfS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation LK := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
#[local] Abbreviation DCF F := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m F G).

 
#[local] Abbreviation SZ0 := GzReadSzPf.SZ0.
Definition OIG6 (g : gzst) : Prop :=
  List.NoDup (gz_blks g)
  /\ ((gz_mode g = GZ_READ /\ GzReadSkipWS.INVW g /\ SZ0 g) \/ (gz_mode g = GZ_WRITE /\ GzWriteRun.gz_wokw g /\ gz_have g = 0))
  /\ GzReadRun.gz_msgok g.

 
Definition ROI6 {A : Type} (r : A * gzst) (kept : list N) : Prop :=
  NoDup kept -> Permutation (gz_blks (snd r)) kept /\ OIG6 (snd r).

 
#[local] Abbreviation OIG g := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g)).

Lemma oi_of_rdW : forall g, GzReadRun.gz_rdW g ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g.
Proof. intros g [HB [HQ HU]]. exact (conj HQ (conj HU HB)). Qed.

Lemma oi6_of_OI : forall g, OIG g -> OIG6 g /\ (gz_mode g = GZ_READ -> GzReadCP0.gz_cp0 g).
Proof.
  intros g OI.
  apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz g)) in OI
    as (ND & [(EM & RH & HQ & HU & HB & HC & SZ) | (EW & WK & WH)] & MO).
  - split; [| intros _; exact HC].
    split; [exact ND|].
    split; [left; exact (conj EM (conj (conj (conj RH MO) (GzRdWBridge.gz_rdW_of_oi g HQ HU HB)) SZ)) | exact MO].
  - split; [| intros EM; rewrite EM in EW; discriminate EW].
    exact (conj ND (conj (or_intror (conj EW (conj WK WH))) MO)).
Qed.

Lemma oi_of_OIG6 : forall g, OIG6 g -> (gz_mode g = GZ_READ -> GzReadCP0.gz_cp0 g) -> OIG g.
Proof.
  intros g (ND & [(EM & HI & SZ) | (EW & WK & WH)] & MO) C;
    apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz g)).
  - pose proof HI as [[RH _] W]. destruct (oi_of_rdW g W) as (HQ & HU & HB).
    exact (conj ND (conj (or_introl (conj EM (conj RH (conj HQ (conj HU (conj HB (conj (C EM) SZ))))))) MO)).
  - exact (conj ND (conj (or_intror (conj EW (conj WK WH))) MO)).
Qed.

Lemma oi6_of_INVW : forall g kept, GzReadSkipWS.INVW g -> SZ0 g -> Permutation (gz_blks g) kept -> NoDup kept -> OIG6 g.
Proof.
  intros g kept HI SZ P ND. pose proof HI as [[RH MO] _].
  split; [exact (Permutation_NoDup (Permutation_sym P) ND)|].
  split; [left; exact (conj (proj1 RH) (conj HI SZ)) | exact MO].
Qed.

Lemma oi6_read : forall g, OIG6 g -> gz_mode g = GZ_READ -> GzReadSkipWS.INVW g /\ SZ0 g.
Proof.
  intros g (_ & [(_ & HI & SZ) | (EW & _)] & _) EM; [exact (conj HI SZ)|]. rewrite EM in EW. discriminate EW.
Qed.

 
Lemma rhinv_setx : forall g h x p, GzReadM.gz_rhinv g -> 0 <= h ->
  (0 < h -> 0 <= x /\ x + h <= 2 * gz_size g) -> GzReadM.gz_rhinv (gz_set_x h x p g).
Proof.
  intros g h x p H A4 A5.
  destruct H as (H1 & H2 & H3 & _ & _ & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  exact (conj H1 (conj H2 (conj H3 (conj A4 (conj A5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
Qed.

Lemma INVW_take1 : forall g, GzReadSkipWS.INVW g -> 0 < gz_have g -> GzReadSkipWS.INVW (GzRdOpsM.gz_take1 g).
Proof.
  intros g [[R M] W] Hh. pose proof R as (_ & _ & _ & _ & H5 & _).
  destruct (H5 Hh) as [N0 N1].
  split; [split|].
  - unfold GzRdOpsM.gz_take1. apply rhinv_setx; [exact R | lia | intros _; lia].
  - exact M.
  - exact W.
Qed.

 
Lemma runL_keep : forall {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) own R (Q : A -> Prop),
  GzRunFacts.gz_runL n j garb m own R ->
  (forall gh a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> Q a) ->
  GzRunFacts.gz_runL n j garb m own (fun a k => R a k /\ Q a).
Proof.
  intros A n j garb m own R Q H HQ gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & N & Q' & P & SW' & HR).
  exists a, gh', es.
  exact (conj E (conj L (conj S (conj C (conj EV (conj T (conj N (conj Q' (conj P (conj SW' (conj HR (HQ gh a gh' E)))))))))))).
Qed.

Lemma SZ0_error : forall g err msg alloc, SZ0 g -> SZ0 (gz_error_m g err msg alloc).
Proof.
  intros g err msg alloc SZ. destruct (GzErrorRun.gz_error_m_errmsg g err msg alloc) as (e & m & E & _). rewrite E. exact SZ.
Qed.

 
Lemma rhinv_map_out : forall f g, GzReadM.gz_rhinv g ->
  (forall o, Z.of_nat (length o) = 2 * gz_size g -> Z.of_nat (length (f o)) = 2 * gz_size g) ->
  GzReadM.gz_rhinv (GzRdOpsM.gz_map_out f g).
Proof.
  intros f g H HF.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  assert (A3 : (gz_size g = 0 /\ gz_in g = None /\ gz_out (GzRdOpsM.gz_map_out f g) = None)
               \/ (0 < gz_size g /\ exists bi ii bo oo, gz_in g = Some (bi, ii) /\ Z.of_nat (length ii) = gz_size g
                     /\ gz_out (GzRdOpsM.gz_map_out f g) = Some (bo, oo) /\ Z.of_nat (length oo) = 2 * gz_size g)).
  { unfold GzRdOpsM.gz_map_out. cbn [gz_out gz_set_out].
    destruct H3 as [(S0 & I0 & O0) | (SP & bi & ii & bo & oo & I1 & L1 & O1 & L2)].
    - left. rewrite O0. exact (conj S0 (conj I0 eq_refl)).
    - right. split; [exact SP|]. exists bi, ii, bo, (f oo). rewrite O1.
      exact (conj I1 (conj L1 (conj eq_refl (HF oo L2)))). }
  exact (conj H1 (conj H2 (conj A3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
Qed.

Lemma rhinv_past0 : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_set_past 0 g).
Proof.
  intros g R.
  destruct R as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & _ & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  assert (A11 : 0 = 0 \/ 0 = 1) by (left; reflexivity).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj A11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
Qed.

Lemma put_len : forall (o : list Z) i c, (i < length o)%nat -> length (firstn i o ++ [c] ++ skipn (S i) o) = length o.
Proof.
  intros o i c Hi. rewrite !length_app, length_firstn, length_skipn. cbn [length]. lia.
Qed.

Lemma INVW_of_parts : forall g g', GzReadSkipWS.INVW g -> GzReadM.gz_rhinv g' -> GzReadRun.gz_msgok g' -> GzReadRun.gz_rdW g' ->
  GzReadSkipWS.INVW g'.
Proof. intros g g' _ R M W. exact (conj (conj R M) W). Qed.

Lemma INVW_push_empty : forall g c, GzReadSkipWS.INVW g -> 0 < gz_size g -> GzReadSkipWS.INVW (GzRdOpsM.gz_push_empty c g).
Proof.
  intros g c [[R M] W] SP. unfold GzRdOpsM.gz_push_empty, GzRdOpsM.gz_put_out.
  split; [split|].
  - apply rhinv_past0. apply rhinv_setx; [| lia | cbn; intros _; lia].
    apply rhinv_map_out; [exact R|]. intros o Lo. rewrite put_len; [exact Lo | lia].
  - exact M.
  - exact W.
Qed.

Lemma INVW_push : forall g c, GzReadSkipWS.INVW g -> 0 < gz_have g -> 0 < gz_next g ->
  GzReadSkipWS.INVW (GzRdOpsM.gz_push c g).
Proof.
  intros g c [[R M] W] H0 N0. pose proof R as (_ & _ & _ & _ & H5 & _). destruct (H5 H0) as [N1 N2].
  unfold GzRdOpsM.gz_push, GzRdOpsM.gz_put_out.
  split; [split|].
  - apply rhinv_past0. apply rhinv_setx; [| cbn; lia | cbn; intros _; lia].
    apply rhinv_map_out; [exact R|]. intros o Lo. rewrite put_len; [exact Lo | lia].
  - exact M.
  - exact W.
Qed.

Lemma INVW_slide : forall g, GzReadSkipWS.INVW g -> 0 < gz_have g < 2 * gz_size g ->
  GzReadSkipWS.INVW (GzRdOpsM.gz_slide g) /\ 0 < gz_next (GzRdOpsM.gz_slide g) /\ 0 < gz_have (GzRdOpsM.gz_slide g).
Proof.
  intros g [[R M] W] Hh. unfold GzRdOpsM.gz_slide. cbv zeta.
  split; [| unfold GzRdOpsM.gz_map_out; cbn; split; lia].
  split; [split|].
  - apply rhinv_setx; [| lia | unfold GzRdOpsM.gz_map_out; cbn; intros _; lia].
    apply rhinv_map_out; [exact R|]. intros o Lo.
    rewrite length_app, !length_firstn. lia.
  - exact M.
  - exact W.
Qed.

Section RunOI6.
   
  Lemma RDSZ : forall g f sf len, 0 <= len < 2 ^ 64 -> GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SZ0 g ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0
      (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f sf f len g)
      (gz_blks g) (fun r k => GzReadRun.rrelW g r k /\ SZ0 (snd r)).
  Proof using.
    intros g f sf len L I Wd Z0. pose proof (GzReadSzPf.rhinv_want g (proj1 I)) as W.
    apply (GzReadSzPf.runL_and _ _ _ _ _ (GzReadRun.rrelW g) (fun r => SZ0 (snd r))).
    - exact (GzReadRunW2PfS.gz_read_runW2 GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B
               g f sf len L I Wd).
    - eapply GzReadSzPf.pk_mono; [exact (GzReadSzPf.read_sz ZHooksD.G0 f f sf f len g Z0 W) |].
      intros r (S & _). exact S.
  Qed.

  Lemma read_tail6 : forall F SF g1 kept n, Permutation (gz_blks g1) kept -> GzReadSkipWS.INVW g1 -> SZ0 g1 -> 0 <= n < 2 ^ 64 ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0
      (fun hk => GzReadM.gz_read_m strerr gzerr LK (DCF F) hk F SF F n g1)
      kept (fun r kept' => Permutation (gz_blks (snd r)) kept' /\ GzReadSkipWS.INVW (snd r) /\ SZ0 (snd r)).
  Proof using.
    intros F SF g1 kept n P [RH1 W1] SZ1 LEN.
    eapply GzRunFacts.gz_runL_weaken; [| | |
      eapply GzRunFacts.gz_runL_perm; [exact P | | exact (RDSZ g1 F SF n LEN RH1 W1 SZ1)]]; [lia | lia | |].
    - intros r kept' [[[HA [Pr _]] Wr] Sr]. exact (conj Pr (conj (conj HA Wr) Sr)).
    - intros a k k' Pk [[[HA [Pa Sa]] Wa] Za].
      split; [split; [split; [exact HA | split; [eapply perm_trans; [exact Pa | exact Pk] | exact Sa]] | exact Wa] | exact Za].
  Qed.

  Lemma again_clear_W6 : forall g, GzReadSkipWS.INVW g -> SZ0 g ->
    GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => GzRdOpsM.gz_again_clear gzerr hk g) (gz_blks g)
      (fun g1 kept => Permutation (gz_blks g1) kept /\ GzReadSkipWS.INVW g1 /\ SZ0 g1).
  Proof.
    intros g HI SZ. unfold GzRdOpsM.gz_again_clear. destruct (negb (gz_again g =? 0)).
    - eapply GzRunFacts.gz_runL_weaken;
        [| | | apply GzErrorRun.gz_error_none_runL; [exact (GzReadSkipWS.INVW_msgok g HI) | apply Permutation_refl]];
        [lia | lia |].
      intros g1 kept [P ->].
      split; [exact P|].
      split; [apply GzReadReadWS.rdl_INVW_error; [exact HI | cbn; left; reflexivity] | apply SZ0_error; exact SZ].
    - apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | split; [exact HI | exact SZ]]].
  Qed.


   
  Theorem gzgetc_runOI6 : forall F SF g, OIG6 g ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzgetc_m strerr gzerr LK (DCF F) hk F SF F g) (gz_blks g) ROI6.
  Proof using.
    intros F SF g OI. exists 9. unfold GzRdDinvS.GZGETC_RUN_TICKS, GzRdOpsM.gzgetc_m.
    destruct (negb (gz_mode g =? GZ_READ)) eqn:EM.
    - apply GzRunFacts.gz_runL_ret; [lia | lia | intros _; split; [apply Permutation_refl | exact OI]].
    - apply negb_false_iff, Z.eqb_eq in EM.
      destruct (oi6_read g OI EM) as [HI SZ].
      destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)).
      + apply GzRunFacts.gz_runL_ret; [lia | lia | intros _; split; [apply Permutation_refl | exact OI]].
      + eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 8) (j2 := 8)
          (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ GzReadSkipWS.INVW g1 /\ SZ0 g1);
          [lia | lia | lia | exact (again_clear_W6 g HI SZ) |].
        intros g1 kept [P [HI1 SZ1]]. cbv beta.
        destruct (negb (gz_have g1 =? 0)) eqn:EH.
        * apply negb_true_iff, Z.eqb_neq in EH. pose proof (GzReadSkipWS.INVW_have_nonneg g1 HI1) as H0.
          apply GzRunFacts.gz_runL_ret; [lia | lia |].
          intros ND. split; [exact P|].
          exact (oi6_of_INVW _ kept (INVW_take1 g1 HI1 ltac:(lia)) SZ1 P ND).
        * eapply GzReadRunPf.gz_runL_bindN with (n1 := 8) (j1 := 8) (n2 := 0) (j2 := 0);
            [lia | lia | lia | exact (read_tail6 F SF g1 kept 1 P HI1 SZ1 ltac:(lia)) |].
          intros r kept' [Pr [HIr SZr]]. cbv beta.
          destruct (fst r) as [|b rest];
            (apply GzRunFacts.gz_runL_ret; [lia | lia | intros ND; exact (conj Pr (oi6_of_INVW _ _ HIr SZr Pr ND))]).
  Qed.

   
  Theorem gzgetc_macro_runOI6 : forall F SF g, OIG6 g ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzgetc_macro_m strerr gzerr LK (DCF F) hk F SF F g) (gz_blks g) ROI6.
  Proof using.
    intros F SF g OI. unfold GzRdOpsM.gzgetc_macro_m.
    destruct (gz_have g =? 0) eqn:EH; cbn [negb]; [exact (gzgetc_runOI6 F SF g OI)|].
    apply Z.eqb_neq in EH. exists 0.
    pose proof OI as (ND0 & [(EM & HI & SZ) | (EW & _ & WH)] & _).
    - pose proof (GzReadSkipWS.INVW_have_nonneg g HI) as H0.
      apply GzRunFacts.gz_runL_ret; [unfold GzRdDinvS.GZGETC_RUN_TICKS; lia | lia |].
      intros ND. split; [apply Permutation_refl|].
      exact (oi6_of_INVW _ (gz_blks g) (INVW_take1 g HI ltac:(lia)) SZ (Permutation_refl _) ND).
    - exfalso. exact (EH WH).
  Qed.

   
  Theorem gzfread_runOI6 : forall F SF g size nitems, OIG6 g -> 0 <= size -> 0 <= nitems ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZFREAD_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzfread_m strerr gzerr LK (DCF F) hk F SF F size nitems g) (gz_blks g) ROI6.
  Proof using.
    intros F SF g size nitems OI SZN NI. exists 9. unfold GzRdDinvS.GZFREAD_RUN_TICKS, GzRdOpsM.gzfread_m.
    destruct (negb (gz_mode g =? GZ_READ)) eqn:EM.
    - apply GzRunFacts.gz_runL_ret; [lia | lia | intros _; split; [apply Permutation_refl | exact OI]].
    - apply negb_false_iff, Z.eqb_eq in EM.
      destruct (oi6_read g OI EM) as [HI SZ].
      destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)).
      + apply GzRunFacts.gz_runL_ret; [lia | lia | intros _; split; [apply Permutation_refl | exact OI]].
      + eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 8) (j2 := 8)
          (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ GzReadSkipWS.INVW g1 /\ SZ0 g1);
          [lia | lia | lia | exact (again_clear_W6 g HI SZ) |].
        intros g1 kept [P [HI1 SZ1]]. cbv beta.
        destruct (negb (size =? 0) && (2 ^ 64 <=? size * nitems)) eqn:EO.
        * destruct (GzReadM.gz_serious g1).
          -- apply GzRunFacts.gz_runL_ret; [lia | lia | intros ND; exact (conj P (oi6_of_INVW _ _ HI1 SZ1 P ND))].
          -- eapply GzReadRunPf.gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
             ++ apply GzErrorRun.gz_error_runL; [exact (GzReadSkipWS.INVW_msgok g1 HI1) | exact P |].
                intros s Es b. injection Es as <-. apply GzReadRunPf.req_ok_msg; [exact (GzReadSkipWS.INVW_path g1 HI1)|].
                apply Nat.leb_le. reflexivity.
             ++ intros g2 kept' [P2 [alloc E2]]. subst g2.
                assert (HI2 : GzReadSkipWS.INVW (gz_error_m g1 ZIface.Z_STREAM_ERROR (Some GzRdOpsM.msg_fread_ovf) alloc)).
                { apply GzReadReadWS.rdl_INVW_error; [exact HI1 | cbn; right; right; right; left; reflexivity]. }
                apply GzRunFacts.gz_runL_ret; [lia | lia |].
                intros ND. exact (conj P2 (oi6_of_INVW _ _ HI2 (SZ0_error _ _ _ _ SZ1) P2 ND)).
        * destruct (size * nitems =? 0) eqn:EZ.
          -- apply GzRunFacts.gz_runL_ret; [lia | lia | intros ND; exact (conj P (oi6_of_INVW _ _ HI1 SZ1 P ND))].
          -- apply Z.eqb_neq in EZ.
             assert (LEN : 0 <= size * nitems < 2 ^ 64).
             { apply andb_false_iff in EO as [EO|EO].
               - apply negb_false_iff, Z.eqb_eq in EO. subst size. lia.
               - apply Z.leb_gt in EO. lia. }
             eapply GzReadRunPf.gz_runL_bindN with (n1 := 8) (j1 := 8) (n2 := 0) (j2 := 0);
               [lia | lia | lia | exact (read_tail6 F SF g1 kept (size * nitems) P HI1 SZ1 LEN) |].
             intros r kept' [Pr [HIr SZr]]. cbv beta.
             apply GzRunFacts.gz_runL_ret; [lia | lia | intros ND; exact (conj Pr (oi6_of_INVW _ _ HIr SZr Pr ND))].
  Qed.

   
   
  Lemma LKSZ : forall g, GzReadRun.gz_rinvE g -> GzReadRun.gz_rdW g -> SZ0 g ->
    GzRunFacts.gz_runL 4 4 ZHooksD.G0 (fun hk => GzReadFuel.rd_look strerr hk g) (gz_blks g)
      (fun r k => GzReadRun.rrelW g r k /\ SZ0 (snd r) /\ (0 < gz_size g -> 0 < gz_size (snd r))
                  /\ (gz_size (snd r) = 0 -> GzReadM.gz_serious (snd r) = true)).
  Proof using. exact GzReadSzPf.gz_look_runSZ. Qed.
  Lemma SKSZ : forall g f sf, GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SZ0 g ->
    GzRunFacts.gz_runL 6 6 ZHooksD.G0
      (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f g)
      (gz_blks g) (fun r k => GzReadRun.rrelW g r k /\ SZ0 (snd r) /\ (0 < gz_size g -> 0 < gz_size (snd r))).
  Proof using.
    intros g f sf I Wd Z0. pose proof (GzReadSzPf.rhinv_want g (proj1 I)) as W.
    apply (GzReadSzPf.runL_and _ _ _ _ _ (GzReadRun.rrelW g) (fun r => SZ0 (snd r) /\ (0 < gz_size g -> 0 < gz_size (snd r)))).
    - exact (GzReadRunW2PfS.gz_skip_runW2 g f sf I Wd).
    - eapply GzReadSzPf.pk_mono; [exact (GzReadSzPf.skip_sz ZHooksD.G0 f sf f g Z0 W) |].
      intros r (S & _ & P). split; [exact S | exact P].
  Qed.

  Lemma SZ0_pos : forall g, 0 < gz_size g -> SZ0 g.
  Proof. intros g SP E. lia. Qed.

  Lemma again_clear_W6s : forall g, GzReadSkipWS.INVW g -> SZ0 g ->
    GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => GzRdOpsM.gz_again_clear gzerr hk g) (gz_blks g)
      (fun g1 kept => Permutation (gz_blks g1) kept /\ GzReadSkipWS.INVW g1 /\ SZ0 g1 /\ gz_size g1 = gz_size g).
  Proof.
    intros g HI SZ. unfold GzRdOpsM.gz_again_clear. destruct (negb (gz_again g =? 0)).
    - eapply GzRunFacts.gz_runL_weaken;
        [| | | apply GzErrorRun.gz_error_none_runL; [exact (GzReadSkipWS.INVW_msgok g HI) | apply Permutation_refl]];
        [lia | lia |].
      intros g1 kept [P ->].
      split; [exact P|].
      split; [apply GzReadReadWS.rdl_INVW_error; [exact HI | cbn; left; reflexivity]|].
      split; [apply SZ0_error; exact SZ | reflexivity].
    - apply GzRunFacts.gz_runL_ret; [lia | lia |].
      exact (conj (Permutation_refl _) (conj HI (conj SZ eq_refl))).
  Qed.

  Theorem gzungetc_runOI6 : forall F SF g c, OIG6 g ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZUNGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzungetc_m strerr gzerr LK (DCF F) hk SF F c g) (gz_blks g) ROI6.
  Proof using.
    intros F SF g c OI. exists 12. unfold GzRdDinvS.GZUNGETC_RUN_TICKS, GzRdOpsM.gzungetc_m.
    destruct (negb (gz_mode g =? GZ_READ)) eqn:EM.
    - apply GzRunFacts.gz_runL_ret; [lia | lia | intros _; split; [apply Permutation_refl | exact OI]].
    - apply negb_false_iff, Z.eqb_eq in EM.
      destruct (oi6_read g OI EM) as [HI SZ]. pose proof HI as [[RH MO] W].
      eapply GzReadRunPf.gz_runL_bindN with (n1 := 4) (j1 := 4) (n2 := 8) (j2 := 8)
        (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ GzReadSkipWS.INVW g1 /\ SZ0 g1
                              /\ (gz_size g1 = 0 -> GzReadM.gz_serious g1 = true)); [lia | lia | lia | |].
      + destruct ((gz_how g =? LOOK) && (gz_have g =? 0)) eqn:EL.
        * apply andb_true_iff in EL as [_ H0]. apply Z.eqb_eq in H0.
          eapply GzReadRunPf.gz_runL_bindN with (n1 := 4) (j1 := 4) (n2 := 0) (j2 := 0);
            [lia | lia | lia | exact (LKSZ g (conj (conj RH H0) MO) W SZ) |].
          intros r kept [[[[RH1 MO1] [P1 _]] W1] [SZ1 [_ SE1]]]. apply GzRunFacts.gz_runL_ret; [lia | lia |].
          exact (conj P1 (conj (conj (conj RH1 MO1) W1) (conj SZ1 SE1))).
        * apply GzRunFacts.gz_runL_ret; [lia | lia |].
          split; [apply Permutation_refl|]. split; [exact HI|]. split; [exact SZ|].
          intros S0. exfalso. destruct (SZ S0) as [HL _].
          apply andb_false_iff in EL as [EL|EL].
          -- rewrite HL, Z.eqb_refl in EL. discriminate EL.
          -- apply Z.eqb_neq in EL. pose proof RH as (_ & _ & _ & H4 & H5 & _).
             destruct (H5 ltac:(lia)) as [N0 N1]. lia.
      + intros g1 kept [P1 [HI1 [SZ1 SE1]]]. cbv beta.
        destruct (GzReadM.gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0)) eqn:EC.
        * apply GzRunFacts.gz_runL_ret; [lia | lia | intros ND; exact (conj P1 (oi6_of_INVW _ _ HI1 SZ1 P1 ND))].
        * assert (SP1 : 0 < gz_size g1).
          { pose proof HI1 as [[RH1 _] _]. pose proof RH1 as (_ & _ & H3 & _).
            destruct H3 as [(S0 & _) | (SP & _)]; [| exact SP].
            exfalso. destruct (SZ1 S0) as [_ A0]. rewrite (SE1 S0), A0, S0 in EC. cbn in EC. discriminate EC. }
          eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 8) (j2 := 8)
            (R1 := fun g2 kept => Permutation (gz_blks g2) kept /\ GzReadSkipWS.INVW g2 /\ SZ0 g2 /\ 0 < gz_size g2);
            [lia | lia | lia | |].
          -- eapply GzRunFacts.gz_runL_weaken; [| | |
               eapply GzRunFacts.gz_runL_perm; [exact P1 | | exact (again_clear_W6s g1 HI1 SZ1)]]; [lia | lia | |].
             ++ intros g2 k [P2 [HI2 [SZ2 E2]]]. rewrite <- E2 in SP1. exact (conj P2 (conj HI2 (conj SZ2 SP1))).
             ++ intros a k k' Pk [Pa rest]. exact (conj (perm_trans Pa Pk) rest).
          -- intros g2 kept2 [P2 [HI2 [SZ2 SP2]]]. cbv beta.
             eapply GzReadRunPf.gz_runL_bindN with (n1 := 6) (j1 := 6) (n2 := 1) (j2 := 1)
               (R1 := fun r kept => Permutation (gz_blks (snd r)) kept /\ GzReadSkipWS.INVW (snd r) /\ SZ0 (snd r)
                                    /\ 0 < gz_size (snd r)); [lia | lia | lia | |].
             ++ destruct (negb (gz_skip g2 =? 0)).
                ** eapply GzRunFacts.gz_runL_weaken; [| | |
                     eapply GzRunFacts.gz_runL_perm;
                       [exact P2 | | exact (SKSZ g2 F SF (proj1 HI2) (proj2 HI2) SZ2)]]; [lia | lia | |].
                   --- intros r k [[[HA [Pr _]] Wr] [Sr Mr]]. exact (conj Pr (conj (conj HA Wr) (conj Sr (Mr SP2)))).
                   --- intros a k k' Pk [[[HA [Pa Sa]] Wa] Za].
                       split; [split; [split; [exact HA | split; [eapply perm_trans; [exact Pa | exact Pk] | exact Sa]]
                                       | exact Wa] | exact Za].
                ** apply GzRunFacts.gz_runL_ret; [lia | lia |]. exact (conj P2 (conj HI2 (conj SZ2 SP2))).
             ++ intros r kept3 [P3 [HI3 [SZ3 SP3]]]. cbv beta zeta.
                destruct (fst r =? -1);
                  [apply GzRunFacts.gz_runL_ret; [lia | lia | intros ND; exact (conj P3 (oi6_of_INVW _ _ HI3 SZ3 P3 ND))]|].
                destruct (c <? 0);
                  [apply GzRunFacts.gz_runL_ret; [lia | lia | intros ND; exact (conj P3 (oi6_of_INVW _ _ HI3 SZ3 P3 ND))]|].
                pose proof (GzReadSkipWS.INVW_have_nonneg _ HI3) as HN3.
                pose proof HI3 as [[RH3 _] _]. pose proof RH3 as (_ & _ & _ & _ & H53 & _).
                destruct (gz_have (snd r) =? 0) eqn:EH.
                ** apply GzRunFacts.gz_runL_ret; [lia | lia |].
                   intros ND. cbn [snd]. rewrite GzRdRunWPS.rdw_blks_push_empty. split; [exact P3|].
                   apply (oi6_of_INVW _ kept3); [exact (INVW_push_empty _ c HI3 SP3) | apply SZ0_pos; exact SP3 |
                     rewrite GzRdRunWPS.rdw_blks_push_empty; exact P3 | exact ND].
                ** apply Z.eqb_neq in EH.
                   destruct (gz_have (snd r) =? 2 * gz_size (snd r)) eqn:EF.
                   --- destruct (GzReadM.gz_serious (snd r));
                         [apply GzRunFacts.gz_runL_ret; [lia | lia | intros ND; exact (conj P3 (oi6_of_INVW _ _ HI3 SZ3 P3 ND))]|].
                       eapply GzReadRunPf.gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
                       +++ apply GzErrorRun.gz_error_runL; [exact (GzReadSkipWS.INVW_msgok _ HI3) | exact P3 |].
                           intros s Es b. injection Es as <-.
                           apply GzReadRunPf.req_ok_msg; [exact (GzReadSkipWS.INVW_path _ HI3)|].
                           apply Nat.leb_le. reflexivity.
                       +++ intros g4 kept4 [P4 [alloc E4]]. subst g4.
                           assert (HI4 : GzReadSkipWS.INVW
                                     (gz_error_m (snd r) ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) alloc)).
                           { apply GzReadReadWS.rdl_INVW_error; [exact HI3 | cbn; right; right; right; right; left; reflexivity]. }
                           apply GzRunFacts.gz_runL_ret; [lia | lia |].
                           intros ND. exact (conj P4 (oi6_of_INVW _ _ HI4 (SZ0_error _ _ _ _ SZ3) P4 ND)).
                   --- apply Z.eqb_neq in EF. destruct (H53 ltac:(lia)) as [N0 N1].
                       destruct (gz_next (snd r) =? 0) eqn:EN.
                       +++ apply Z.eqb_eq in EN.
                           destruct (INVW_slide (snd r) HI3 ltac:(lia)) as (HIs & Ns & Hs).
                           apply GzRunFacts.gz_runL_ret; [lia | lia |].
                           intros ND. cbn [snd]. rewrite GzRdRunWPS.rdw_blks_push, GzRdRunWPS.rdw_blks_slide.
                           split; [exact P3|].
                           apply (oi6_of_INVW _ kept3); [exact (INVW_push _ c HIs Hs Ns) | apply SZ0_pos; exact SP3 |
                             rewrite GzRdRunWPS.rdw_blks_push, GzRdRunWPS.rdw_blks_slide; exact P3 | exact ND].
                       +++ apply Z.eqb_neq in EN.
                           apply GzRunFacts.gz_runL_ret; [lia | lia |].
                           intros ND. cbn [snd]. rewrite GzRdRunWPS.rdw_blks_push. split; [exact P3|].
                           apply (oi6_of_INVW _ kept3); [exact (INVW_push _ c HI3 ltac:(lia) ltac:(lia)) |
                             apply SZ0_pos; exact SP3 | rewrite GzRdRunWPS.rdw_blks_push; exact P3 | exact ND].
  Qed.

   
  Theorem gzgetc_runOI : GzRdRunOI.gzgetc_runOI_stmt.
  Proof using.
    intros F SF g OB. destruct (oi6_of_OI g OB) as [O6 C6].
    destruct (gz_mode g =? GZ_READ) eqn:EM.
    - apply Z.eqb_eq in EM. destruct (gzgetc_runOI6 F SF g O6) as [j HJ]. exists j.
      eapply GzRunFacts.gz_runL_weaken;
        [| | | eapply (runL_keep _ _ _ _ _ _ (fun a => GzReadCP0.gz_cp0 (snd a))); [exact HJ|]]; [lia | lia | |].
      + intros r k [H6 C] ND. destruct (H6 ND) as [P O6r]. exact (conj P (oi_of_OIG6 _ O6r (fun _ => C))).
      + intros gh a gh' E.
        exact (GzReadCP0.gzgetc_m_cp0 strerr LK (DCF F) (@GzReadCP0.rd_look_keep strerr) (@GzReadCP0.rd_decomp_keep strerr F)
                 (ZHooksS.hooksS ZHooksD.G0) F SF F g gh a gh' (C6 EM) E).
    - exists 0. unfold GzRdOpsM.gzgetc_m. rewrite EM. cbn [negb].
      apply GzRunFacts.gz_runL_ret;
        [unfold GzRdDinvS.GZGETC_RUN_TICKS; lia | lia | intros _; split; [apply Permutation_refl | exact OB]].
  Qed.

  Theorem gzgetc_macro_runOI : GzRdRunOI.gzgetc_macro_runOI_stmt.
  Proof using.
    intros F SF g OB. destruct (oi6_of_OI g OB) as [O6 C6].
    destruct (gz_mode g =? GZ_READ) eqn:EM.
    - apply Z.eqb_eq in EM. destruct (gzgetc_macro_runOI6 F SF g O6) as [j HJ]. exists j.
      eapply GzRunFacts.gz_runL_weaken;
        [| | | eapply (runL_keep _ _ _ _ _ _ (fun a => GzReadCP0.gz_cp0 (snd a))); [exact HJ|]]; [lia | lia | |].
      + intros r k [H6 C] ND. destruct (H6 ND) as [P O6r]. exact (conj P (oi_of_OIG6 _ O6r (fun _ => C))).
      + intros gh a gh' E.
        exact (GzReadCP0.gzgetc_macro_m_cp0 strerr LK (DCF F) (@GzReadCP0.rd_look_keep strerr)
                 (@GzReadCP0.rd_decomp_keep strerr F) (ZHooksS.hooksS ZHooksD.G0) F SF F g gh a gh' (C6 EM) E).
    -  
      exists 0. pose proof O6 as (_ & [(ER & _) | (_ & _ & WH)] & _); [rewrite ER, Z.eqb_refl in EM; discriminate EM|].
      unfold GzRdOpsM.gzgetc_macro_m, GzRdOpsM.gzgetc_m. rewrite WH, EM. cbn [negb Z.eqb].
      apply GzRunFacts.gz_runL_ret;
        [unfold GzRdDinvS.GZGETC_RUN_TICKS; lia | lia | intros _; split; [apply Permutation_refl | exact OB]].
  Qed.

  Theorem gzfread_runOI : GzRdRunOI.gzfread_runOI_stmt.
  Proof using.
    intros F SF g size nitems OB SZN NI. destruct (oi6_of_OI g OB) as [O6 C6].
    destruct (gz_mode g =? GZ_READ) eqn:EM.
    - apply Z.eqb_eq in EM. destruct (gzfread_runOI6 F SF g size nitems O6 SZN NI) as [j HJ]. exists j.
      eapply GzRunFacts.gz_runL_weaken;
        [| | | eapply (runL_keep _ _ _ _ _ _ (fun a => GzReadCP0.gz_cp0 (snd a))); [exact HJ|]]; [lia | lia | |].
      + intros r k [H6 C] ND. destruct (H6 ND) as [P O6r]. exact (conj P (oi_of_OIG6 _ O6r (fun _ => C))).
      + intros gh a gh' E.
        exact (GzReadCP0.gzfread_m_cp0 strerr LK (DCF F) (@GzReadCP0.rd_look_keep strerr) (@GzReadCP0.rd_decomp_keep strerr F)
                 (ZHooksS.hooksS ZHooksD.G0) F SF F size nitems g gh a gh' (C6 EM) E).
    - exists 0. unfold GzRdOpsM.gzfread_m. rewrite EM. cbn [negb].
      apply GzRunFacts.gz_runL_ret;
        [unfold GzRdDinvS.GZFREAD_RUN_TICKS; lia | lia | intros _; split; [apply Permutation_refl | exact OB]].
  Qed.

  Theorem gzungetc_runOI : GzRdRunOI.gzungetc_runOI_stmt.
  Proof using.
    intros F SF g c OB. destruct (oi6_of_OI g OB) as [O6 C6].
    destruct (gz_mode g =? GZ_READ) eqn:EM.
    - apply Z.eqb_eq in EM. destruct (gzungetc_runOI6 F SF g c O6) as [j HJ]. exists j.
      eapply GzRunFacts.gz_runL_weaken;
        [| | | eapply (runL_keep _ _ _ _ _ _ (fun a => GzReadCP0.gz_cp0 (snd a))); [exact HJ|]]; [lia | lia | |].
      + intros r k [H6 C] ND. destruct (H6 ND) as [P O6r]. exact (conj P (oi_of_OIG6 _ O6r (fun _ => C))).
      + intros gh a gh' E.
        exact (GzReadCP0.gzungetc_m_cp0 strerr LK (DCF F) (@GzReadCP0.rd_look_keep strerr) (@GzReadCP0.rd_decomp_keep strerr F)
                 (ZHooksS.hooksS ZHooksD.G0) SF F c g gh a gh' (C6 EM) E).
    - exists 0. unfold GzRdOpsM.gzungetc_m. rewrite EM. cbn [negb].
      apply GzRunFacts.gz_runL_ret;
        [unfold GzRdDinvS.GZUNGETC_RUN_TICKS; lia | lia | intros _; split; [apply Permutation_refl | exact OB]].
  Qed.

   
  Corollary gzgetc_runOI_arm : GzRdRunOI.gzgetc_runOI_arm_stmt.
  Proof using. intros g. exact (gzgetc_runOI GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g). Qed.
  Corollary gzgetc_macro_runOI_arm : GzRdRunOI.gzgetc_macro_runOI_arm_stmt.
  Proof using. intros g. exact (gzgetc_macro_runOI GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g). Qed.
  Corollary gzfread_runOI_arm : GzRdRunOI.gzfread_runOI_arm_stmt.
  Proof using. intros g. exact (gzfread_runOI GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g). Qed.
  Corollary gzungetc_runOI_arm : GzRdRunOI.gzungetc_runOI_arm_stmt.
  Proof using. intros g. exact (gzungetc_runOI GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g). Qed.
End RunOI6.
