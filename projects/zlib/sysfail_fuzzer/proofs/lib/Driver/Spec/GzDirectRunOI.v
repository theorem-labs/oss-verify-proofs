(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRunFacts GzReadRun
  GzqS GzqM GzReadCP0 GzReadSzPf GzRdWBridge GzRunBig GzReadBigPf DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation OIG g := (OIdef.OI_D (DslZlibS.ZO_gz g)).

 
Definition GZDIRECT_TICKS : Z := 4.
Lemma GZDIRECT_TICKS_ok : GZDIRECT_TICKS <= 15.
Proof. unfold GZDIRECT_TICKS. lia. Qed.

 
Definition gzdirect_run_oi_stmt : Prop :=
  forall g, OIG g ->
    GzRunFacts.gz_runL GZDIRECT_TICKS GZDIRECT_TICKS ZHooksD.G0 (fun hk => GzqM.gzdirect_hm hk g) (gz_blks g)
      (fun r kept => Permutation (gz_blks (snd r)) kept /\ (NoDup kept -> OIG (snd r)) /\ gz_self (snd r) = gz_self g).

Definition gzdirect_big_stmt : Prop :=
  forall g, OIG g -> GzRunBig.gz_big_run g (fun hk => GzqM.gzdirect_hm hk g).

 
Definition frD_INVW (g : gzst) : Prop := GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g.

 
Lemma frD_oi_read : forall g, OIG g -> gz_mode g = GZ_READ ->
  GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g /\ GzReadSzPf.SZ0 g /\ GzReadCP0.gz_cp0 g.
Proof.
  intros g OI EM.
  apply (proj1 (OIdef.OI_D_gz g)) in OI as (ND & [(EM' & RH & HQ & HU & HB & HC & SZ) | (EW & _ & _)] & MO).
  - exact (conj (conj RH MO) (conj (GzRdWBridge.gz_rdW_of_oi g HQ HU HB) (conj SZ HC))).
  - rewrite EM in EW. discriminate EW.
Qed.

Lemma frD_oi_of : forall g, NoDup (gz_blks g) -> gz_mode g = GZ_READ -> GzReadRun.gz_rhinvE g ->
  GzReadRun.gz_rdW g -> GzReadSzPf.SZ0 g -> GzReadCP0.gz_cp0 g -> OIG g.
Proof.
  intros g ND EM [RH MO] W SZ C. apply (proj2 (OIdef.OI_D_gz g)).
  destruct W as (HB & HQ & HU).
  exact (conj ND (conj (or_introl (conj EM (conj RH (conj HQ (conj HU (conj HB (conj C SZ))))))) MO)).
Qed.



Lemma frD_skip_have_blks : forall g, gz_blks (GzReadM.gz_skip_have_m g) = gz_blks g.
Proof. intros g. reflexivity. Qed.

Lemma frD_skip_have_self : forall g, gz_self (GzReadM.gz_skip_have_m g) = gz_self g.
Proof. intros g. reflexivity. Qed.

Lemma frD_skip_have_rhinv : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (GzReadM.gz_skip_have_m g).
Proof.
  intros g H.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  assert (A4 : 0 <= gz_have g - Z.min (gz_have g) (gz_skip g)) by lia.
  assert (A5 : 0 < gz_have g - Z.min (gz_have g) (gz_skip g) ->
               0 <= gz_next g + Z.min (gz_have g) (gz_skip g)
               /\ gz_next g + Z.min (gz_have g) (gz_skip g) + (gz_have g - Z.min (gz_have g) (gz_skip g))
                  <= 2 * gz_size g).
  { intros HP. assert (Hh : 0 < gz_have g) by lia. destruct (H5 Hh) as [Hn0 Hn1]. lia. }
  assert (A8 : 0 <= gz_skip g - Z.min (gz_have g) (gz_skip g)) by lia.
  exact (conj H1 (conj H2 (conj H3 (conj A4 (conj A5 (conj H6 (conj H7 (conj A8 (conj H9 (conj H10 (conj H11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
Qed.

Lemma frD_INVW_skip_have : forall g, frD_INVW g -> frD_INVW (GzReadM.gz_skip_have_m g).
Proof.
  intros g [[R M] W]. split; [split|].
  - exact (frD_skip_have_rhinv g R).
  - exact M.
  - exact W.
Qed.

Lemma frD_SZ0_skip_have : forall g, GzReadSzPf.SZ0 g -> GzReadSzPf.SZ0 (GzReadM.gz_skip_have_m g).
Proof. intros g S. exact S. Qed.

 
Lemma frD_runL_keep : forall {A} n j garb (m : GH -> SMG A) own R (Q : A -> Prop),
  GzRunFacts.gz_runL n j garb m own R ->
  (forall gh a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> Q a) ->
  GzRunFacts.gz_runL n j garb m own (fun a k => R a k /\ Q a).
Proof.
  intros A n j garb m own R Q H HQ gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & N & Q' & P & SW' & HR).
  exists a, gh', es.
  exact (conj E (conj L (conj S (conj C (conj EV (conj T (conj N (conj Q' (conj P (conj SW' (conj HR (HQ gh a gh' E)))))))))))).
Qed.

 
Lemma frD_look_run : forall g, GzReadRun.gz_rinvE g -> GzReadRun.gz_rdW g -> GzReadSzPf.SZ0 g ->
  GzqS.gzdirect_looks g = true ->
  GzRunFacts.gz_runL 4 4 ZHooksD.G0 (fun hk => GzqM.gzdirect_hm hk g) (gz_blks g)
    (fun r kept => Permutation (gz_blks (snd r)) kept /\ frD_INVW (snd r) /\ GzReadSzPf.SZ0 (snd r)
                   /\ gz_self (snd r) = gz_self g).
Proof.
  intros g RI W SZ LK. unfold GzqM.gzdirect_hm. rewrite LK.
  eapply (GzRunFacts.gz_runL_weaken ((4 + 0) + 0) ((4 + 0) + 0) 4 4 ZHooksD.G0 _ _
            (fun r kept => Permutation (gz_blks (snd r)) kept /\ frD_INVW (snd r) /\ GzReadSzPf.SZ0 (snd r)
                           /\ gz_self (snd r) = gz_self g)); [lia | lia | intros a k H; exact H |].
  apply (GzRunFacts.gz_runL_bind (4 + 0) (4 + 0) 0 0 ZHooksD.G0
           (fun hk => ZIface.sbind (@GzReadFuel.rd_look StrError.strerror_m _ hk g)
                        (fun rg => ZIface.sret (GzReadM.gz_skip_have_m (snd rg))))
           (fun g1 _ => ZIface.sret (GzqS.gzdirect_m g1, g1)) (gz_blks g)
           (fun g1 kept => Permutation (gz_blks g1) kept /\ frD_INVW g1 /\ GzReadSzPf.SZ0 g1 /\ gz_self g1 = gz_self g));
    [lia | |].
  - apply (GzRunFacts.gz_runL_bind 4 4 0 0 ZHooksD.G0 (fun hk => @GzReadFuel.rd_look StrError.strerror_m _ hk g)
             (fun rg _ => ZIface.sret (GzReadM.gz_skip_have_m (snd rg))) (gz_blks g)
             (fun r k => GzReadRun.rrelW g r k /\ GzReadSzPf.SZ0 (snd r) /\ (0 < gz_size g -> 0 < gz_size (snd r))
                         /\ (gz_size (snd r) = 0 -> GzReadM.gz_serious (snd r) = true)));
      [lia | exact (GzReadSzPf.gz_look_runSZ g RI W SZ) |].
    intros r kept (((RH & P & S) & Wr) & SZr & _).
    apply GzRunFacts.gz_runL_ret; [lia | lia |]. cbv beta.
    split; [rewrite frD_skip_have_blks; exact P|].
    split; [apply frD_INVW_skip_have; exact (conj RH Wr)|].
    split; [exact (frD_SZ0_skip_have _ SZr) | rewrite frD_skip_have_self; exact S].
  - intros g1 kept HR. apply GzRunFacts.gz_runL_ret; [lia | lia | exact HR].
Qed.

 
Theorem gzdirect_run_oi : gzdirect_run_oi_stmt.
Proof.
  intros g OB.
  destruct (GzqS.gzdirect_looks g) eqn:LK.
  - pose proof LK as LK0. unfold GzqS.gzdirect_looks in LK0.
    apply andb_prop in LK0 as (LK0 & H0). apply andb_prop in LK0 as (EM & _).
    apply Z.eqb_eq in EM. apply Z.eqb_eq in H0.
    destruct (frD_oi_read g OB EM) as (RHE & W & SZ & C).
    assert (RI : GzReadRun.gz_rinvE g) by (destruct RHE as [RH MO]; exact (conj (conj RH H0) MO)).
    pose proof (frD_runL_keep _ _ _ _ _ _ (fun r => GzReadCP0.gz_cp0 (snd r)) (frD_look_run g RI W SZ LK)
                  (fun gh a gh' E => GzReadCP0.gzdirect_hm_cp0 (ZHooksS.hooksS ZHooksD.G0) g gh a gh' C E)) as K.
    eapply GzRunFacts.gz_runL_weaken; [| | | exact K]; [unfold GZDIRECT_TICKS; lia | unfold GZDIRECT_TICKS; lia |].
    intros r kept ((P & HI & SZr & S) & Cr).
    split; [exact P|]. split; [| exact S].
    intros ND. destruct HI as [RHr Wr].
    exact (frD_oi_of (snd r) (Permutation_NoDup (Permutation_sym P) ND) (proj1 (proj1 RHr)) RHr Wr SZr Cr).
  - unfold GzqM.gzdirect_hm. rewrite LK.
    eapply (GzRunFacts.gz_runL_weaken (0 + 0) (0 + 0) GZDIRECT_TICKS GZDIRECT_TICKS ZHooksD.G0 _ _
              (fun r kept => snd r = g /\ kept = gz_blks g)); [unfold GZDIRECT_TICKS; lia | unfold GZDIRECT_TICKS; lia | |].
    + intros r kept (E & ->). rewrite E. split; [apply Permutation_refl | split; [intros _; exact OB | reflexivity]].
    + apply (GzRunFacts.gz_runL_bind 0 0 0 0 ZHooksD.G0 (fun _ => ZIface.sret g)
               (fun g1 _ => ZIface.sret (GzqS.gzdirect_m g1, g1)) (gz_blks g) (fun g1 kept => g1 = g /\ kept = gz_blks g)
               (fun r kept => snd r = g /\ kept = gz_blks g));
        [lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
      intros g1 kept (-> & ->). apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity].
Qed.

 
Theorem gzdirect_big : gzdirect_big_stmt.
Proof.
  intros g OB. unfold GzqM.gzdirect_hm.
  apply (GzReadBigPf.big_run_of_step g snd (fun _ => True) _ (fun _ => True)).
  apply (GzReadBigPf.big_step_bind g (fun g1 => g1) (fun _ => True) snd (fun _ => True)
           (fun hk => if GzqS.gzdirect_looks g
                      then ZIface.sbind (@GzReadFuel.rd_look StrError.strerror_m _ hk g)
                             (fun rg => ZIface.sret (GzReadM.gz_skip_have_m (snd rg)))
                      else ZIface.sret g)
           (fun g1 _ => ZIface.sret (GzqS.gzdirect_m g1, g1)) (fun _ => True) (fun _ => True)).
  - apply (GzReadBigPf.big_step_if g (fun g1 => g1) (fun _ => True) (GzqS.gzdirect_looks g)
             (fun hk => ZIface.sbind (@GzReadFuel.rd_look StrError.strerror_m _ hk g)
                          (fun rg => ZIface.sret (GzReadM.gz_skip_have_m (snd rg))))
             (fun _ => ZIface.sret g) (fun _ => True)); intros LK.
    + pose proof LK as LK0. unfold GzqS.gzdirect_looks in LK0.
      apply andb_prop in LK0 as (LK0 & _). apply andb_prop in LK0 as (EM & _). apply Z.eqb_eq in EM.
      destruct (frD_oi_read g OB EM) as (RHE & W & _ & _).
      pose proof (GzReadBigPf.RBI_of_rhinvE_rdW g RHE W) as RB.
      apply (GzReadBigPf.big_step_bind g snd (fun r => fst r = -1 /\ gz_have (snd r) = gz_have g) (fun g1 => g1)
               (fun _ => True) (fun hk => @GzReadFuel.rd_look StrError.strerror_m _ hk g)
               (fun rg _ => ZIface.sret (GzReadM.gz_skip_have_m (snd rg)))
               (fun r => GzReadBigPf.RBI (snd r) /\ GzReadBigPf.pw g (snd r)) (fun _ => True)).
      * exact (GzReadBigPf.big_look g RB).
      * intros r _. apply GzReadBigPf.big_step_ret; [exact I | apply Nat.le_refl].
      * intros r _ _. apply GzRunBigPf.bigL_ret. exact (conj I I).
    + apply GzReadBigPf.big_step_ret; [exact I | apply Nat.le_refl].
  - intros g1 _. apply GzReadBigPf.big_step_ret; [exact I | apply Nat.le_refl].
  - intros g1 _ _. apply GzRunBigPf.bigL_ret. exact (conj I I).
Qed.
