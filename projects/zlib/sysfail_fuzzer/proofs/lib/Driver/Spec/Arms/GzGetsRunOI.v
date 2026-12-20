(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzErrorRun GzReadM GzReadFuel GzRunFacts
     GzCloseRunS GzReadRun GzReadRunL GzReadRunPf GzReadRunPd GzRdWBridge GzGetsM DslZlibS SysState GzReadCP0 GzReadSzPf
     GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsDinv43S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW GzReadReadW GzReadRunW2Pf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation fuelS := GzReadM.GZ_RD_FUEL.
#[local] Abbreviation INVW := GzReadSkipW.INVW.
#[local] Abbreviation psiL := GzReadRunL.gz_psiL.
#[local] Abbreviation CP0 := GzReadCP0.gz_cp0.
#[local] Abbreviation SZ0 := GzReadSzPf.SZ0.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
#[local] Abbreviation OIG g := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g)).



#[local] Abbreviation GGM g len :=
  (fun hk => GzGetsM.gzgets_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
               (@GzReadFuel.rd_decomp strerr fuelS) hk (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g).

 
Definition gzgets_runOI_stmt : Prop :=
  forall (g : GzStateS.gzst) (len : Z), OIG g -> 0 <= len ->
    exists j, GzRunFacts.gz_runL GzGetsDinv43S.GZGETS_TICKS_S j ZHooksD.G0 (GGM g len)
      (GzStateS.gz_blks g) (fun r kept => NoDup kept -> Permutation (GzStateS.gz_blks (snd r)) kept /\ OIG (snd r)).

 
Definition gg_keeps {A : Type} (m : GH -> SMG A) (Q : A -> Prop) : Prop :=
  forall gh a gh', SysState.sys_wf (ZHooksS.gs_sys gh) ->
    m (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (a, gh') -> Q a.

Lemma gg_runL_keep : forall {A : Type} {n j : Z} {m : GH -> SMG A} {own : list N} {R : A -> list N -> Prop}
  {Q : A -> Prop}, GzRunFacts.gz_runL n j ZHooksD.G0 m own R -> gg_keeps m Q ->
  GzRunFacts.gz_runL n j ZHooksD.G0 m own (fun a k => R a k /\ Q a).
Proof.
  intros A n j m own R Q H K gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & Nt & Fq & Pk & SW' & HR).
  exists a, gh', es. repeat (split; [eassumption|]). exact (K gh a gh' SW E).
Qed.

Lemma gg_runLd_keep : forall {A : Type} {n : A -> Z} {j : Z} {m : GH -> SMG A} {own : list N}
  {R : A -> list N -> Prop} {Q : A -> Prop}, GzRunFacts.gz_runLd n j ZHooksD.G0 m own R -> gg_keeps m Q ->
  GzRunFacts.gz_runLd n j ZHooksD.G0 m own (fun a k => R a k /\ Q a).
Proof.
  intros A n j m own R Q H K gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & Nt & Fq & Pk & SW' & HR).
  exists a, gh', es. repeat (split; [eassumption|]). exact (K gh a gh' SW E).
Qed.

 
Lemma gg_keeps_cp0 : forall g len, CP0 g -> gg_keeps (GGM g len) (fun r => CP0 (snd r)).
Proof.
  intros g len C gh a gh' _ E.
  exact (GzReadCP0.gzgets_m_cp0 strerr _ _ (@GzReadCP0.rd_look_keep strerr) (@GzReadCP0.rd_decomp_keep strerr fuelS)
           (ZHooksS.hooksS ZHooksD.G0) (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g gh a gh' C E).
Qed.

 
Lemma gg_FTSZ : forall g f, GzReadRun.gz_rinvE g -> GzReadRun.gz_rdW g -> SZ0 g ->
  gg_keeps (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
    (fun r => SZ0 (snd r)).
Proof.
  intros g f [[RH _] _] _ SZ gh a gh' _ E.
  exact (proj1 (GzReadSzPf.fetch_sz ZHooksD.G0 f f g SZ (GzReadSzPf.rhinv_want g RH) gh a gh' E)).
Qed.

Lemma gg_SKSZ : forall g f sf, GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SZ0 g ->
  gg_keeps (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                        hk sf f g)
    (fun r => SZ0 (snd r)).
Proof.
  intros g f sf [RH _] _ SZ gh a gh' _ E.
  exact (proj1 (GzReadSzPf.skip_sz ZHooksD.G0 f sf f g SZ (GzReadSzPf.rhinv_want g RH) gh a gh' E)).
Qed.

 
Lemma gg_oi_of_parts : forall g kept, INVW g -> CP0 g -> SZ0 g -> Permutation (gz_blks g) kept -> NoDup kept -> OIG g.
Proof.
  intros g kept [[RH MO] [HB [HQ HU]]] C SZ P ND.
  apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz g)).
  split; [exact (Permutation_NoDup (Permutation_sym P) ND)|].
  split; [left; exact (conj (proj1 RH) (conj RH (conj HQ (conj HU (conj HB (conj C SZ))))))| exact MO].
Qed.

Lemma gg_parts_of_OI : forall g, OIG g -> gz_mode g = GZ_READ -> INVW g /\ CP0 g /\ SZ0 g.
Proof.
  intros g OI EM.
  apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz g)) in OI
    as (_ & [(_ & RH & HQ & HU & HB & C & SZ) | (WM & _ & _)] & MO).
  - exact (conj (conj (conj RH MO) (GzRdWBridge.gz_rdW_of_oi g HQ HU HB)) (conj C SZ)).
  - rewrite EM in WM. discriminate WM.
Qed.

 
Lemma gg_INVW_of_entry : forall g, GzCloseRunS.gzclose_ok g -> gz_mode g = GZ_READ ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g -> INVW g.
Proof.
  intros g (_ & [[_ RH] | [WM _]] & _ & MO) EM HQ HU HB; [| rewrite EM in WM; discriminate WM].
  exact (conj (conj RH MO) (GzRdWBridge.gz_rdW_of_oi g HQ HU HB)).
Qed.

 
Lemma gg_consume_xfer : forall n g, GzGetsM.gz_x_consume n g
  = GzReadM.gz_set_xfer (gz_have g - n) (gz_next g + n) (SysState.s64 (gz_pos g + n)) (gz_skip g) g.
Proof. intros n g. destruct g. reflexivity. Qed.

Lemma gg_psiL_consume : forall n g, psiL (GzGetsM.gz_x_consume n g) = psiL g.
Proof. intros n g. destruct g. reflexivity. Qed.

Lemma gg_blks_consume : forall n g, gz_blks (GzGetsM.gz_x_consume n g) = gz_blks g.
Proof. intros n g. rewrite gg_consume_xfer. apply GzReadReadW.rdl_blks_xfer. Qed.

Lemma gg_self_consume : forall n g, gz_self (GzGetsM.gz_x_consume n g) = gz_self g.
Proof. intros n g. destruct g. reflexivity. Qed.

Lemma gg_INVW_consume : forall n g, INVW g -> 0 < gz_have g -> 0 <= n <= gz_have g -> INVW (GzGetsM.gz_x_consume n g).
Proof. intros n g HI H0 Hn. rewrite gg_consume_xfer. apply GzReadReadW.rdl_INVW_copy; assumption. Qed.

Lemma gg_eol_range : forall l i k, GzGetsM.eol_index l i = Some k -> i <= k < i + Z.of_nat (length l).
Proof.
  induction l as [|b t IH]; intros i k E; cbn in E; [discriminate E|].
  destruct (b =? 10).
  - injection E as <-. cbn [length]. lia.
  - apply IH in E. cbn [length]. lia.
Qed.

Lemma gg_firstn_len : forall (l : list Z) m, (length (firstn m l) <= m)%nat.
Proof. intros l m. rewrite firstn_length. lia. Qed.

 
Lemma gg_SZ0_consume : forall n g, SZ0 g -> SZ0 (GzGetsM.gz_x_consume n g).
Proof. intros n g H. destruct g. exact H. Qed.

Lemma gg_SZ0_past1 : forall g, SZ0 g -> SZ0 (gz_set_past 1 g).
Proof. intros g H. destruct g. exact H. Qed.

Lemma gg_SZ0_error : forall g err msg alloc, SZ0 g -> SZ0 (gz_error_m g err msg alloc).
Proof.
  intros g err msg alloc SZ. destruct (GzErrorRun.gz_error_m_errmsg g err msg alloc) as (e & m & E & _).
  rewrite E. exact SZ.
Qed.

Section GetsX.
   
  Hypothesis PDL : GzReadRunL.gz_fetch_runPdL_stmt.
   
  Variable X : gzst -> Prop.
  Hypothesis X_consume : forall n g, X g -> X (GzGetsM.gz_x_consume n g).
  Hypothesis X_past1 : forall g, X g -> X (gz_set_past 1 g).
  Hypothesis X_error : forall g err msg alloc, X g -> X (gz_error_m g err msg alloc).
  Hypothesis FTX : forall g f, GzReadRun.gz_rinvE g -> GzReadRun.gz_rdW g -> X g ->
    gg_keeps (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
      (fun r => X (snd r)).
  Hypothesis SKX : forall g f sf, GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> X g ->
    gg_keeps (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                          hk sf f g)
      (fun r => X (snd r)).

  Definition INVX (g : gzst) : Prop := INVW g /\ X g.

  

  Lemma gzgets_loop_runX : forall fuel f left acc g, 0 < left -> INVX g ->
    GzRunFacts.gz_runL (psiL g + 1) (psiL g + 1) ZHooksD.G0
      (fun hk => GzGetsM.gzgets_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                   fuel f left acc g)
      (gz_blks g) (GzReadRun.rrelI INVX g).
  Proof using PDL X_consume X_past1 FTX.
    induction fuel as [|fu IH]; intros f left acc g LP [HI XG]; pose proof (GzReadSkipW.psiL_range g) as PR.
    - cbn [GzGetsM.gzgets_loop]. apply GzRunFacts.gz_runL_ret; [lia | lia |].
      split; [exact (conj HI XG)|]. split; [apply Permutation_refl | reflexivity].
    - cbn [GzGetsM.gzgets_loop].
       
      assert (COPY : forall g1 kept budget, INVX g1 -> 0 < gz_have g1 -> Permutation (gz_blks g1) kept ->
                gz_self g1 = gz_self g -> psiL g1 + 1 <= budget ->
                GzRunFacts.gz_runL budget budget ZHooksD.G0
                  (fun hk =>
                     let n0 := Z.min (gz_have g1) left in
                     let chunk := firstn (Z.to_nat n0) (GzGetsM.gz_x_avail g1) in
                     let '(n, found) := match GzGetsM.eol_index chunk 0 with Some i => (i + 1, true) | None => (n0, false) end in
                     let g2 := GzGetsM.gz_x_consume n g1 in
                     let acc2 := acc ++ firstn (Z.to_nat n) chunk in
                     if (left - n =? 0) || found then ZIface.sret (acc2, g2)
                     else GzGetsM.gzgets_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                            fu f (left - n) acc2 g2)
                  kept (GzReadRun.rrelI INVX g)).
      { intros g1 kept budget [HI1 X1] H1 P1 S1 BU. cbv zeta.
        pose proof (GzReadSkipW.psiL_range g1) as PR1.
        set (n0 := Z.min (gz_have g1) left).
        set (chunk := firstn (Z.to_nat n0) (GzGetsM.gz_x_avail g1)).
        assert (N0 : 1 <= n0 <= gz_have g1 /\ n0 <= left) by (unfold n0; lia).
        assert (NB : exists n found, (match GzGetsM.eol_index chunk 0 with Some i => (i + 1, true) | None => (n0, false) end)
                                     = (n, found) /\ 1 <= n <= n0).
        { destruct (GzGetsM.eol_index chunk 0) as [i|] eqn:EI.
          - exists (i + 1), true. split; [reflexivity|].
            apply gg_eol_range in EI. pose proof (gg_firstn_len (GzGetsM.gz_x_avail g1) (Z.to_nat n0)) as FL.
            fold chunk in FL. lia.
          - exists n0, false. split; [reflexivity | lia]. }
        destruct NB as (n & found & EN & Hn). rewrite EN.
        assert (HI2 : INVX (GzGetsM.gz_x_consume n g1)).
        { split; [apply gg_INVW_consume; [exact HI1 | exact H1 | lia] | apply X_consume; exact X1]. }
        destruct ((left - n =? 0) || found) eqn:ED.
        - apply GzRunFacts.gz_runL_ret; [lia | lia |].
          split; [exact HI2|]. split; [rewrite gg_blks_consume; exact P1 | rewrite gg_self_consume; exact S1].
        - apply orb_false_iff in ED as [ED _]. apply Z.eqb_neq in ED.
          pose proof (IH f (left - n) (acc ++ firstn (Z.to_nat n) chunk) (GzGetsM.gz_x_consume n g1)
                        ltac:(lia) HI2) as HR.
          rewrite gg_psiL_consume, gg_blks_consume in HR.
          eapply GzRunFacts.gz_runL_perm; [exact P1 | intros a k k' Pk H; exact (GzReadLoopDS.rrelI_perm INVX g a k k' Pk H) |].
          eapply GzRunFacts.gz_runL_weaken; [| | | exact HR]; [lia | lia |].
          intros a k H. exact (GzReadLoopDS.rrelI_trans INVX g _ a k (eq_trans (gg_self_consume n g1) S1) H). }
      destruct (gz_have g =? 0) eqn:EH.
      +  
        apply Z.eqb_eq in EH.
        pose proof HI as [[RH M] W].
        assert (RI : GzReadRun.gz_rinvE g) by exact (conj (conj RH EH) M).
        apply (GzReadLoopDS.lpd_runL_repeak (psiL g + 1) (5 + (psiL g + 1))). apply GzReadReadW.rdl_runL_of_runLd.
        eapply (GzReadLoopDS.lpd_runLd_bindD (GzReadRunL.gz_fetch_nL g) (fun _ => psiL g + 1) 5 (psiL g + 1));
          [lia | exact (gg_runLd_keep (PDL g f RI W) (FTX g f RI W XG)) |].
        intros [rc g1] kept [((((RH1 & M1) & P & S) & W1) & PL1 & AT1 & _) X1]. cbn [fst snd] in *. cbv beta iota.
        pose proof (GzReadSkipW.psiL_range g1) as PR1.
        assert (HI1 : INVW g1) by exact (conj (conj RH1 M1) W1).
        destruct (true && (rc =? -1) && (gz_have g1 =? 0)) eqn:EX.
        *  
          apply GzReadLoopDS.lpd_runLd_ret; [| lia |].
          -- unfold GzReadRunL.gz_fetch_nL, GzReadRun.gz_exitR. cbn [fst snd]. cbn [andb] in EX. rewrite EX. lia.
          -- split; [exact (conj HI1 X1)|]. exact (conj P S).
        * assert (EXR : GzReadRun.gz_exitR (rc, g1) = false) by exact EX.
          pose proof (PL1 EXR) as PL2.
          assert (NL : GzReadRunL.gz_fetch_nL g (rc, g1) = psiL g - psiL g1 + GzReadRun.gz_chg g)
            by (unfold GzReadRunL.gz_fetch_nL; rewrite EXR; reflexivity).
          assert (CH : 0 <= GzReadRun.gz_chg g <= 1)
            by (unfold GzReadRun.gz_chg; destruct (negb (GzReadM.gz_serious g) && GzReadRun.gz_atE g && (gz_how g =? GZIP)); lia).
          destruct (gz_have g1 =? 0) eqn:EH1.
          --  
             apply GzReadLoopDS.lpd_runLd_ret; [rewrite NL; lia | lia |].
             destruct (GzReadReadW.rdl_INVW_past1 g1 HI1) as [RH2 W2].
             split; [exact (conj (conj RH2 W2) (X_past1 g1 X1))|]. exact (conj P S).
          --  
             apply Z.eqb_neq in EH1.
             assert (C0 : GzReadRun.gz_chg g = 0).
             { unfold GzReadRun.gz_chg.
               destruct (negb (GzReadM.gz_serious g) && GzReadRun.gz_atE g && (gz_how g =? GZIP)) eqn:EC; [| reflexivity].
               apply andb_true_iff in EC as [EC EG]. apply andb_true_iff in EC as [_ EA].
               apply Z.eqb_eq in EG. exfalso. apply EH1. apply AT1; [exact EA | rewrite EG; discriminate]. }
             assert (H1 : 0 < gz_have g1) by (pose proof (GzReadSkipW.INVW_have_nonneg g1 HI1); lia).
             apply GzRunFacts.gz_runLd_of_runL.
             eapply GzRunFacts.gz_runL_weaken with (n := psiL g1 + 1) (j := psiL g1 + 1); [| | intros a k H; exact H |].
             ++ rewrite NL. lia.
             ++ lia.
             ++ apply COPY; [exact (conj HI1 X1) | exact H1 | exact P | exact S | lia].
      +  
        apply Z.eqb_neq in EH.
        assert (H0 : 0 < gz_have g) by (pose proof (GzReadSkipW.INVW_have_nonneg g HI); lia).
        eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := psiL g + 1) (j2 := psiL g + 1)
          (R1 := fun r kept => r = (0, g) /\ kept = gz_blks g);
          [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
        intros r0 kept [-> ->]. cbv beta iota.
        replace (false && (0 =? -1) && (gz_have g =? 0)) with false by reflexivity.
        assert (EH' : (gz_have g =? 0) = false) by (apply Z.eqb_neq; exact EH). rewrite EH'.
        apply COPY; [exact (conj HI XG) | exact H0 | apply Permutation_refl | reflexivity | lia].
  Qed.

   
  Lemma gzgets_runX : forall g len, gz_mode g = GZ_READ -> INVX g -> 0 <= len ->
    GzRunFacts.gz_runL GzGetsDinv43S.GZGETS_TICKS_S 8 ZHooksD.G0 (GGM g len) (gz_blks g)
      (fun r kept => Permutation (gz_blks (snd r)) kept /\ INVX (snd r)).
  Proof using PDL X_consume X_past1 X_error FTX SKX.
    intros g len EM [HI XG] LN. unfold GzGetsDinv43S.GZGETS_TICKS_S, GzGetsM.gzgets_m.
    destruct (len <? 1) eqn:EL1.
    { apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | exact (conj HI XG)]]. }
    apply Z.ltb_ge in EL1.
    assert (EM' : (gz_mode g =? GZ_READ) = true) by (apply Z.eqb_eq; exact EM). rewrite EM'. cbn [negb].
    destruct (negb (gz_err g =? ZIface.Z_OK) && negb (gz_err g =? ZIface.Z_BUF_ERROR) && (gz_again g =? 0)
              && (gz_have g =? 0)).
    { apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | exact (conj HI XG)]]. }
     
    eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 8) (j2 := 8)
      (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ INVX g1); [lia | lia | lia | |].
    { destruct (negb (gz_again g =? 0)).
      - eapply GzRunFacts.gz_runL_weaken;
          [| | | apply GzErrorRun.gz_error_none_runL; [exact (GzReadSkipW.INVW_msgok g HI) | apply Permutation_refl]];
          [lia | lia |].
        intros g1 kept [P ->].
        split; [exact P|].
        split; [apply GzReadReadW.rdl_INVW_error; [exact HI | cbn; left; reflexivity] | apply X_error; exact XG].
      - apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | exact (conj HI XG)]]. }
    intros g1 kept [P1 HI1]. cbv beta.
    pose proof (GzReadSkipW.psiL_range g1) as PR.
     
    assert (TAIL : forall g0 kept0 budget, Permutation (gz_blks g0) kept0 -> INVX g0 -> psiL g0 + 1 <= budget ->
      GzRunFacts.gz_runL budget budget ZHooksD.G0
        (fun hk => ZIface.sbind
           (if len - 1 =? 0 then ZIface.sret ([], g0)
            else GzGetsM.gzgets_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr fuelS) hk
                   (Z.to_nat (len - 1)) fuelS (len - 1) [] g0)
           (fun '(bytes, g2) =>
              if (length bytes =? 0)%nat && (1 <? len) then ZIface.sret (None, g2) else ZIface.sret (Some (bytes ++ [0]), g2)))
        kept0 (fun r kept => Permutation (gz_blks (snd r)) kept /\ INVX (snd r))).
    { intros g0 kept0 budget P0 HI0 BU. pose proof (GzReadSkipW.psiL_range g0) as PR0.
      destruct (len - 1 =? 0) eqn:EZ.
      - eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
          (R1 := fun r k => r = ([], g0) /\ k = kept0);
          [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
        intros r kk [-> ->]. cbv beta iota.
        destruct (_ && _); apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj P0 HI0) | lia | lia | exact (conj P0 HI0)].
      - apply Z.eqb_neq in EZ.
        eapply GzReadRunPf.gz_runL_bindN with (n1 := psiL g0 + 1) (j1 := psiL g0 + 1) (n2 := 0) (j2 := 0);
          [lia | lia | lia | |].
        + eapply GzRunFacts.gz_runL_perm;
            [exact P0 | intros a k k' Pk H; exact (GzReadLoopDS.rrelI_perm INVX g0 a k k' Pk H) |].
          apply gzgets_loop_runX; [lia | exact HI0].
        + intros [bytes g2] kept2 (HI2 & P2 & _). cbv beta iota.
          destruct (_ && _); apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj P2 HI2) | lia | lia | exact (conj P2 HI2)]. }
    destruct (negb (gz_skip g1 =? 0)) eqn:EK.
    -  
      destruct HI1 as [[HR1 HW1] X1].
      apply (GzReadLoopDS.lpd_runL_repeak 8 (psiL g1 + 1 + 8)). apply GzReadReadW.rdl_runL_of_runLd.
      eapply (GzReadLoopDS.lpd_runLd_bindD (GzReadLoopDS.nsk psiL g1) (fun _ => 8) (psiL g1 + 1) 8);
        [lia | eapply GzRunFacts.gz_runLd_perm;
                 [exact P1 | | exact (gg_runLd_keep
                                        (GzReadRunW2Pf.gz_skip_runWd2_of_PdL PDL g1 fuelS (GzRdSFuel.GZ_RD_SFUEL g) HR1 HW1)
                                        (SKX g1 fuelS (GzRdSFuel.GZ_RD_SFUEL g) HR1 HW1 X1))] |].
      { intros a k k' Pk [H XA]. exact (conj (GzReadLoopDS.rrelI_perm INVW g1 a k k' Pk H) XA). }
      intros [rc0 g0] kept0 [(HI0 & P0 & _) X0]. cbn [fst snd] in *. cbv beta iota.
      pose proof (GzReadSkipW.psiL_range g0) as PR0. pose proof (GzReadLoopDS.eofc_range g0) as EC0.
      destruct (rc0 =? -1) eqn:ER.
      + apply GzReadLoopDS.lpd_runLd_ret; [unfold GzReadLoopDS.nsk; cbn [fst]; rewrite ER; lia | lia |].
        exact (conj P0 (conj HI0 X0)).
      + assert (NS : GzReadLoopDS.nsk psiL g1 (rc0, g0) = psiL g1 - psiL g0 + GzReadLoopDS.eofc g0)
          by (unfold GzReadLoopDS.nsk; cbn [fst snd]; rewrite ER; reflexivity).
        apply GzRunFacts.gz_runLd_of_runL.
        eapply GzRunFacts.gz_runL_weaken with (n := psiL g0 + 1) (j := psiL g0 + 1); [| | intros a k H; exact H |].
        * rewrite NS. lia.
        * lia.
        * apply TAIL; [exact P0 | exact (conj HI0 X0) | lia].
    -  
      eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 8) (j2 := 8)
        (R1 := fun r k => r = (0, g1) /\ k = kept);
        [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
      intros r0 kept' [-> ->]. cbv beta iota.
      replace (0 =? -1) with false by reflexivity.
      apply TAIL; [exact P1 | exact HI1 | lia].
  Qed.
End GetsX.

 
Lemma gzgets_runW : forall (PDL : GzReadRunL.gz_fetch_runPdL_stmt) g len, gz_mode g = GZ_READ -> INVW g -> 0 <= len ->
  GzRunFacts.gz_runL GzGetsDinv43S.GZGETS_TICKS_S 8 ZHooksD.G0 (GGM g len) (gz_blks g)
    (fun r kept => Permutation (gz_blks (snd r)) kept /\ INVW (snd r)).
Proof.
  intros PDL g len EM HI LN.
  eapply GzRunFacts.gz_runL_weaken; [| | |
    exact (gzgets_runX PDL (fun _ => True) (fun _ _ _ => I) (fun _ _ => I) (fun _ _ _ _ _ => I)
             (fun _ _ _ _ _ _ _ _ _ _ => I) (fun _ _ _ _ _ _ _ _ _ _ _ => I) g len EM (conj HI I) LN)]; [lia | lia |].
  intros r kept [P [HIr _]]. exact (conj P HIr).
Qed.



Theorem gzgets_runOI_of : GzReadRunL.gz_fetch_runPdL_stmt -> gzgets_runOI_stmt.
Proof.
  intros PDL g len OI LN. exists 8.
  destruct (gz_mode g =? GZ_READ) eqn:EM.
  - apply Z.eqb_eq in EM.
    destruct (gg_parts_of_OI g OI EM) as (HI & C & SZ).
    pose proof (gzgets_runX PDL SZ0 gg_SZ0_consume gg_SZ0_past1 gg_SZ0_error gg_FTSZ gg_SKSZ g len EM (conj HI SZ) LN)
      as H6.
    eapply GzRunFacts.gz_runL_weaken; [| | | exact (gg_runL_keep H6 (gg_keeps_cp0 g len C))]; [lia | lia |].
    intros r kept [[P [HIr SZr]] Cr] ND. exact (conj P (gg_oi_of_parts _ _ HIr Cr SZr P ND)).
  - unfold GzGetsDinv43S.GZGETS_TICKS_S, GzGetsM.gzgets_m. rewrite EM. cbn [negb].
    destruct (len <? 1); apply GzRunFacts.gz_runL_ret; [lia | lia | | lia | lia |];
      intros _; exact (conj (Permutation_refl _) OI).
Qed.

 
Theorem gzgets_run_of_W : GzReadRunL.gz_fetch_runPdL_stmt -> GzGetsDinv43S.gzgets_run_stmt.
Proof.
  intros PDL g len OK WQ UI WB LN. exists 8.
  destruct (gz_mode g =? GZ_READ) eqn:EM.
  - apply Z.eqb_eq in EM.
    pose proof (gg_INVW_of_entry g OK EM (WQ EM) (UI EM) (WB EM)) as HI.
    eapply GzRunFacts.gz_runL_weaken; [| | | exact (gzgets_runW PDL g len EM HI LN)]; [lia | lia |].
    intros _ _ _. exact I.
  - unfold GzGetsDinv43S.GZGETS_TICKS_S, GzGetsM.gzgets_m. rewrite EM. cbn [negb].
    destruct (len <? 1); apply GzRunFacts.gz_runL_ret; [lia | lia | exact I | lia | lia | exact I].
Qed.

 
Theorem gzgets_runOI : forall (g : GzStateS.gzst) (len : Z), OIG g -> 0 <= len ->
  exists j, GzRunFacts.gz_runL GzGetsDinv43S.GZGETS_TICKS_S j ZHooksD.G0 (GGM g len)
    (GzStateS.gz_blks g) (fun r kept => NoDup kept -> Permutation (GzStateS.gz_blks (snd r)) kept /\ OIG (snd r)).
Proof. exact (gzgets_runOI_of GzReadRunPd.gz_fetch_runPdL). Qed.

Theorem gzgets_run_of_OI : GzGetsDinv43S.gzgets_run_stmt.
Proof. exact (gzgets_run_of_W GzReadRunPd.gz_fetch_runPdL). Qed.
