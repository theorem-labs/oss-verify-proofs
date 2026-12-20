(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzBytesS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzErrorRun GzReadM GzReadFuel GzRunFacts
     GzCloseRunS GzReadRun GzReadRunL GzReadRunPf GzReadRunPd GzRdWBridge GzGetsM DslZlibS SysState GzBytesL GzBytesLC
     GzReadCarPf GzReadSysPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsDinv43S GzRdDinvS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW GzReadReadW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation fuelS := GzReadM.GZ_RD_FUEL.
#[local] Abbreviation INVW := GzReadSkipW.INVW.
#[local] Abbreviation psiL := GzReadRunL.gz_psiL.
#[local] Abbreviation PDL := GzReadRunPd.gz_fetch_runPdL.
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation SWF := (fun gh : ZHooksS.zgS => SysState.sys_wf (ZHooksS.gs_sys gh)).

 
#[local] Abbreviation GGS g len sf :=
  (fun hk => GzGetsM.gzgets_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
               (@GzReadFuel.rd_decomp strerr fuelS) hk sf fuelS len g).

 
Definition gets_shape (len : Z) (r : option (list Z) * gzst) : Prop :=
  forall l, fst r = Some l ->
    exists bs, l = bs ++ [0] /\ Forall (fun b => 0 <= b < 256) bs /\ Z.of_nat (length l) <= len.

 
Lemma sbind_inv_sf : forall {St A B} (m : ZIface.SM St A) (f : A -> ZIface.SM St B) s b s',
  ZIface.sbind m f s = MRet (b, s') -> exists a s1, m s = MRet (a, s1) /\ f a s1 = MRet (b, s').
Proof.
  intros St A B m f s b s' E. unfold ZIface.sbind in E.
  destruct (m s) as [[a s1]| bs k| c| k] eqn:Em; cbn in E; try discriminate.
  exists a, s1. split; [reflexivity | exact E].
Qed.

Lemma sret_inv_sf : forall {St A} (a : A) (s : St) a' s', ZIface.sret a s = MRet (a', s') -> a' = a /\ s' = s.
Proof. intros St A a s a' s' E. unfold ZIface.sret in E. injection E as <- <-. split; reflexivity. Qed.

 
Lemma runLd_at_sf : forall {A} (n : A -> Z) j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) own R gh a gh',
  GzRunFacts.gz_runLd n j garb m own R -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  m (ZHooksS.hooksS garb) gh = MRet (a, gh') -> (exists k, R a k) /\ SysState.sys_wf (ZHooksS.gs_sys gh').
Proof.
  intros A n j garb m own R gh a gh' H SW E.
  destruct (H gh SW) as (a2 & gh2 & es & E2 & _ & _ & _ & _ & _ & _ & _ & _ & SW2 & HR).
  rewrite E in E2. injection E2 as <- <-. split; [exists (GzRunS.gz_kept own es); exact HR | exact SW2].
Qed.

Lemma runL_at_sf : forall {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) own R gh a gh',
  GzRunFacts.gz_runL n j garb m own R -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  m (ZHooksS.hooksS garb) gh = MRet (a, gh') -> (exists k, R a k) /\ SysState.sys_wf (ZHooksS.gs_sys gh').
Proof.
  intros A n j garb m own R gh a gh' H SW E.
  destruct (H gh SW) as (a2 & gh2 & es & E2 & _ & _ & _ & _ & _ & _ & _ & _ & SW2 & HR).
  rewrite E in E2. injection E2 as <- <-. split; [exists (GzRunS.gz_kept own es); exact HR | exact SW2].
Qed.

 
Lemma runL_addP_sf : forall {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) own R (P : A -> Prop),
  GzRunFacts.gz_runL n j garb m own R ->
  (forall gh a gh', SysState.sys_wf (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = MRet (a, gh') -> P a) ->
  GzRunFacts.gz_runL n j garb m own (fun a k => R a k /\ P a).
Proof.
  intros A n j garb m own R P H HP gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S1 & C & EV & T & N & Q & PK & SW' & HR).
  exists a, gh', es. do 10 (split; [assumption|]). split; [exact HR | exact (HP gh a gh' SW E)].
Qed.

 
 
Lemma gg_INVW_of_entry_sf : forall g, GzCloseRunS.gzclose_ok g -> gz_mode g = GZ_READ ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g -> INVW g.
Proof.
  intros g (_ & [[_ RH] | [WM _]] & _ & MO) EM HQ HU HB; [| rewrite EM in WM; discriminate WM].
  exact (conj (conj RH MO) (GzRdWBridge.gz_rdW_of_oi g HQ HU HB)).
Qed.

 
Lemma gg_consume_xfer_sf : forall n g, GzGetsM.gz_x_consume n g
  = GzReadM.gz_set_xfer (gz_have g - n) (gz_next g + n) (SysState.s64 (gz_pos g + n)) (gz_skip g) g.
Proof. intros n g. destruct g. reflexivity. Qed.

Lemma gg_psiL_consume_sf : forall n g, psiL (GzGetsM.gz_x_consume n g) = psiL g.
Proof. intros n g. destruct g. reflexivity. Qed.

Lemma gg_blks_consume_sf : forall n g, gz_blks (GzGetsM.gz_x_consume n g) = gz_blks g.
Proof. intros n g. rewrite gg_consume_xfer_sf. apply GzReadReadW.rdl_blks_xfer. Qed.

Lemma gg_self_consume_sf : forall n g, gz_self (GzGetsM.gz_x_consume n g) = gz_self g.
Proof. intros n g. destruct g. reflexivity. Qed.

Lemma gg_INVW_consume_sf : forall n g, INVW g -> 0 < gz_have g -> 0 <= n <= gz_have g -> INVW (GzGetsM.gz_x_consume n g).
Proof. intros n g HI H0 Hn. rewrite gg_consume_xfer_sf. apply GzReadReadW.rdl_INVW_copy; assumption. Qed.

Lemma gg_eol_range_sf : forall l i k, GzGetsM.eol_index l i = Some k -> i <= k < i + Z.of_nat (length l).
Proof.
  induction l as [|b t IH]; intros i k E; cbn in E; [discriminate E|].
  destruct (b =? 10).
  - injection E as <-. cbn [length]. lia.
  - apply IH in E. cbn [length]. lia.
Qed.

Lemma gg_firstn_len_sf : forall (l : list Z) m, (length (firstn m l) <= m)%nat.
Proof. intros l m. rewrite firstn_length. lia. Qed.


  

  Lemma gzgets_loop_runW_sf : forall fuel f left acc g, 0 < left -> INVW g ->
    GzRunFacts.gz_runL (psiL g + 1) (psiL g + 1) ZHooksD.G0
      (fun hk => GzGetsM.gzgets_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                   fuel f left acc g)
      (gz_blks g) (GzReadRun.rrelI INVW g).
  Proof.
    induction fuel as [|fu IH]; intros f left acc g LP HI; pose proof (GzReadSkipW.psiL_range g) as PR.
    - cbn [GzGetsM.gzgets_loop]. apply GzRunFacts.gz_runL_ret; [lia | lia |].
      split; [exact HI|]. split; [apply Permutation_refl | reflexivity].
    - cbn [GzGetsM.gzgets_loop].
       
      assert (COPY : forall g1 kept budget, INVW g1 -> 0 < gz_have g1 -> Permutation (gz_blks g1) kept ->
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
                  kept (GzReadRun.rrelI INVW g)).
      { intros g1 kept budget HI1 H1 P1 S1 BU. cbv zeta.
        pose proof (GzReadSkipW.psiL_range g1) as PR1.
        set (n0 := Z.min (gz_have g1) left).
        set (chunk := firstn (Z.to_nat n0) (GzGetsM.gz_x_avail g1)).
        assert (N0 : 1 <= n0 <= gz_have g1 /\ n0 <= left) by (unfold n0; lia).
        assert (NB : exists n found, (match GzGetsM.eol_index chunk 0 with Some i => (i + 1, true) | None => (n0, false) end)
                                     = (n, found) /\ 1 <= n <= n0).
        { destruct (GzGetsM.eol_index chunk 0) as [i|] eqn:EI.
          - exists (i + 1), true. split; [reflexivity|].
            apply gg_eol_range_sf in EI. pose proof (gg_firstn_len_sf (GzGetsM.gz_x_avail g1) (Z.to_nat n0)) as FL.
            fold chunk in FL. lia.
          - exists n0, false. split; [reflexivity | lia]. }
        destruct NB as (n & found & EN & Hn). rewrite EN.
        assert (HI2 : INVW (GzGetsM.gz_x_consume n g1)) by (apply gg_INVW_consume_sf; [exact HI1 | exact H1 | lia]).
        destruct ((left - n =? 0) || found) eqn:ED.
        - apply GzRunFacts.gz_runL_ret; [lia | lia |].
          split; [exact HI2|]. split; [rewrite gg_blks_consume_sf; exact P1 | rewrite gg_self_consume_sf; exact S1].
        - apply orb_false_iff in ED as [ED _]. apply Z.eqb_neq in ED.
          pose proof (IH f (left - n) (acc ++ firstn (Z.to_nat n) chunk) (GzGetsM.gz_x_consume n g1)
                        ltac:(lia) HI2) as HR.
          rewrite gg_psiL_consume_sf, gg_blks_consume_sf in HR.
          eapply GzRunFacts.gz_runL_perm; [exact P1 | intros a k k' Pk H; exact (GzReadLoopDS.rrelI_perm INVW g a k k' Pk H) |].
          eapply GzRunFacts.gz_runL_weaken; [| | | exact HR]; [lia | lia |].
          intros a k H. exact (GzReadLoopDS.rrelI_trans INVW g _ a k (eq_trans (gg_self_consume_sf n g1) S1) H). }
      destruct (gz_have g =? 0) eqn:EH.
      +  
        apply Z.eqb_eq in EH.
        pose proof HI as [[RH M] W].
        assert (RI : GzReadRun.gz_rinvE g) by exact (conj (conj RH EH) M).
        apply (GzReadLoopDS.lpd_runL_repeak (psiL g + 1) (5 + (psiL g + 1))). apply GzReadReadW.rdl_runL_of_runLd.
        eapply (GzReadLoopDS.lpd_runLd_bindD (GzReadRunL.gz_fetch_nL g) (fun _ => psiL g + 1) 5 (psiL g + 1));
          [lia | exact (PDL g f RI W) |].
        intros [rc g1] kept ((((RH1 & M1) & P & S) & W1) & PL1 & AT1 & _). cbn [fst snd] in *. cbv beta iota.
        pose proof (GzReadSkipW.psiL_range g1) as PR1.
        assert (HI1 : INVW g1) by exact (conj (conj RH1 M1) W1).
        destruct (true && (rc =? -1) && (gz_have g1 =? 0)) eqn:EX.
        *  
          apply GzReadLoopDS.lpd_runLd_ret; [| lia |].
          -- unfold GzReadRunL.gz_fetch_nL, GzReadRun.gz_exitR. cbn [fst snd]. cbn [andb] in EX. rewrite EX. lia.
          -- split; [exact HI1|]. exact (conj P S).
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
             split; [exact (conj RH2 W2)|]. exact (conj P S).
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
             ++ apply COPY; [exact HI1 | exact H1 | exact P | exact S | lia].
      +  
        apply Z.eqb_neq in EH.
        assert (H0 : 0 < gz_have g) by (pose proof (GzReadSkipW.INVW_have_nonneg g HI); lia).
        eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := psiL g + 1) (j2 := psiL g + 1)
          (R1 := fun r kept => r = (0, g) /\ kept = gz_blks g);
          [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
        intros r0 kept [-> ->]. cbv beta iota.
        replace (false && (0 =? -1) && (gz_have g =? 0)) with false by reflexivity.
        assert (EH' : (gz_have g =? 0) = false) by (apply Z.eqb_neq; exact EH). rewrite EH'.
        apply COPY; [exact HI | exact H0 | apply Permutation_refl | reflexivity | lia].
  Qed.

 
 
Lemma gz_skip_runWd_sf : forall g sf, GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g ->
  GzRunFacts.gz_runLd (GzReadLoopDS.nsk psiL g) (psiL g + 1) ZHooksD.G0
    (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr fuelS) hk sf fuelS g)
    (gz_blks g) (GzReadRun.rrelI INVW g).
Proof.
  intros g sf HR HW.
  exact (GzReadLoopDS.gz_skip_loop_runLd (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr fuelS) fuelS
           psiL INVW (GzReadSkipW.fetch_inst PDL fuelS) GzReadSkipW.INVW_msgok GzReadSkipW.INVW_path
           GzReadSkipW.INVW_skip_have GzReadSkipW.psiL_skip_have GzReadSkipW.INVW_have_nonneg GzReadSkipW.INVW_eof
           GzReadSkipW.INVW_eof_err GzReadSkipW.psiL_ge0 GzReadSkipW.psiL_eofres GzReadSkipW.psiL_eof_err sf g (conj HR HW)).
Qed.

 
Lemma again_runL_sf : forall g, INVW g ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None) (gz_blks g)
    (fun g1 kept => Permutation (gz_blks g1) kept /\ INVW g1).
Proof.
  intros g HI.
  eapply GzRunFacts.gz_runL_weaken;
    [| | | apply GzErrorRun.gz_error_none_runL; [exact (GzReadSkipW.INVW_msgok g HI) | apply Permutation_refl]];
    [lia | lia |].
  intros g1 kept [P ->].
  split; [exact P | apply GzReadReadW.rdl_INVW_error; [exact HI | cbn; left; reflexivity]].
Qed.

 
Lemma gzgets_runW_sf : forall g len sf, gz_mode g = GZ_READ -> INVW g -> 0 <= len ->
  GzRunFacts.gz_runL GzGetsDinv43S.GZGETS_TICKS_S 8 ZHooksD.G0 (GGS g len sf) (gz_blks g)
    (fun r kept => Permutation (gz_blks (snd r)) kept /\ INVW (snd r)).
Proof.
  intros g len sf EM HI LN. unfold GzGetsDinv43S.GZGETS_TICKS_S, GzGetsM.gzgets_m.
  destruct (len <? 1) eqn:EL1.
  { apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | exact HI]]. }
  apply Z.ltb_ge in EL1.
  assert (EM' : (gz_mode g =? GZ_READ) = true) by (apply Z.eqb_eq; exact EM). rewrite EM'. cbn [negb].
  destruct (negb (gz_err g =? ZIface.Z_OK) && negb (gz_err g =? ZIface.Z_BUF_ERROR) && (gz_again g =? 0)
            && (gz_have g =? 0)).
  { apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | exact HI]]. }
  eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 8) (j2 := 8)
    (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ INVW g1); [lia | lia | lia | |].
  { destruct (negb (gz_again g =? 0)).
    - exact (again_runL_sf g HI).
    - apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | exact HI]]. }
  intros g1 kept [P1 HI1]. cbv beta.
  pose proof (GzReadSkipW.psiL_range g1) as PR.
  assert (TAIL : forall g0 kept0 budget, Permutation (gz_blks g0) kept0 -> INVW g0 -> psiL g0 + 1 <= budget ->
    GzRunFacts.gz_runL budget budget ZHooksD.G0
      (fun hk => ZIface.sbind
         (if len - 1 =? 0 then ZIface.sret ([], g0)
          else GzGetsM.gzgets_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr fuelS) hk
                 (Z.to_nat (len - 1)) fuelS (len - 1) [] g0)
         (fun '(bytes, g2) =>
            if (length bytes =? 0)%nat && (1 <? len) then ZIface.sret (None, g2) else ZIface.sret (Some (bytes ++ [0]), g2)))
      kept0 (fun r kept => Permutation (gz_blks (snd r)) kept /\ INVW (snd r))).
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
          [exact P0 | intros a k k' Pk H; exact (GzReadLoopDS.rrelI_perm INVW g0 a k k' Pk H) |].
        apply gzgets_loop_runW_sf; [lia | exact HI0].
      + intros [bytes g2] kept2 (HI2 & P2 & _). cbv beta iota.
        destruct (_ && _); apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj P2 HI2) | lia | lia | exact (conj P2 HI2)]. }
  destruct (negb (gz_skip g1 =? 0)) eqn:EK.
  - destruct HI1 as [HR1 HW1].
    apply (GzReadLoopDS.lpd_runL_repeak 8 (psiL g1 + 1 + 8)). apply GzReadReadW.rdl_runL_of_runLd.
    eapply (GzReadLoopDS.lpd_runLd_bindD (GzReadLoopDS.nsk psiL g1) (fun _ => 8) (psiL g1 + 1) 8);
      [lia | eapply GzRunFacts.gz_runLd_perm; [exact P1 | | exact (gz_skip_runWd_sf g1 sf HR1 HW1)] |].
    { intros a k k' Pk H. exact (GzReadLoopDS.rrelI_perm INVW g1 a k k' Pk H). }
    intros [rc0 g0] kept0 (HI0 & P0 & _). cbn [fst snd] in *. cbv beta iota.
    pose proof (GzReadSkipW.psiL_range g0) as PR0. pose proof (GzReadLoopDS.eofc_range g0) as EC0.
    destruct (rc0 =? -1) eqn:ER.
    + apply GzReadLoopDS.lpd_runLd_ret; [unfold GzReadLoopDS.nsk; cbn [fst]; rewrite ER; lia | lia |].
      exact (conj P0 HI0).
    + assert (NS : GzReadLoopDS.nsk psiL g1 (rc0, g0) = psiL g1 - psiL g0 + GzReadLoopDS.eofc g0)
        by (unfold GzReadLoopDS.nsk; cbn [fst snd]; rewrite ER; reflexivity).
      apply GzRunFacts.gz_runLd_of_runL.
      eapply GzRunFacts.gz_runL_weaken with (n := psiL g0 + 1) (j := psiL g0 + 1); [| | intros a k H; exact H |].
      * rewrite NS. lia.
      * lia.
      * apply TAIL; [exact P0 | exact HI0 | lia].
  - eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 8) (j2 := 8)
      (R1 := fun r k => r = (0, g1) /\ k = kept);
      [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
    intros r0 kept' [-> ->]. cbv beta iota.
    replace (0 =? -1) with false by reflexivity.
    apply TAIL; [exact P1 | exact HI1 | lia].
Qed.



Lemma fetchb_sf : forall g gh r gh', INVW g -> gz_have g = 0 -> gz_bytes_ok g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr fuelS) HK fuelS g gh
  = MRet (r, gh') -> gz_bytes_ok (snd r).
Proof.
  intros g gh r gh' HI H0 HB SW E.
  assert (RB : GzBytesL.RB GzBytesLC.WBc g).
  { split; [exact HB|]. split.
    - intros z st Es. destruct HI as [_ [[WB _] _]]. exact (WB z st Es).
    - destruct HI as [[RH _] _]. pose proof (GzReadM.gz_rhinv_want g RH) as [W1 W2].
      destruct RH as (_ & _ & BUF & _).
      unfold GzBytesL.BND, GzBytesL.inlen_ok.
      destruct BUF as [(Z0 & Hi & _)|(Hp & bi & ii & bo & oo & Hi & Hl & _)]; rewrite Hi; lia. }
  assert (IB : GzBytesLC.Ib gh) by exact (GzBytesL.sys_wf_s_bytes _ SW).
  assert (FM : GzBytesL.sm_postI GzBytesLC.Ib (fun r0 => GzBytesL.RB GzBytesLC.WBc (snd r0))
                 (GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr fuelS) HK
                    fuelS g)).
  { apply (GzBytesL.gbo_gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr fuelS) HK
             GzBytesLC.Ib GzBytesLC.WBc).
    - intros g1 e msg H1 HM. apply GzBytesL.rb_gz_error_h;
        [ intros b; exact (GzBytesL.hooksS_free_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)) ZHooksD.G0 b)
        | intros k; exact (GzBytesL.hooksS_malloc_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)) ZHooksD.G0 k)
        | exact H1 | exact HM ].
    - exact GzBytesL.cb_strerror.
    - exact (GzBytesL.hooksS_read_bytes ZHooksD.G0).
    - intros v. exact (GzBytesL.hooksS_set_errno_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)) ZHooksD.G0 v).
    - exact (GzBytesL.hooksS_errno_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)) ZHooksD.G0).
    - intros g1 H1. exact (GzBytesLC.gbo_gz_look_m_hooksS GzReadCarPf.gz_init2_wb GzReadRunPf.gz_init2_zrng
        GzReadSysPf.gz_init2_sys GzReadCarPf.gz_resetH_wb GzReadRunPf.gz_resetH_zrng GzReadSysPf.gz_resetH_sys
        GzReadCarPf.gz_inflate_hm_wb_zc GzReadCarPf.gz_inflate_hm_olen GzReadCarPf.gz_inflate_hm_zrng
        GzReadSysPf.gz_inflate_hm_sys ZHooksD.G0 GzBytesL.G0_bytes g1 H1).
    - intros g1 t n H1 Hn. exact (GzBytesLC.gbo_gz_decomp_m_hooksS GzReadCarPf.gz_init2_wb GzReadRunPf.gz_init2_zrng
        GzReadSysPf.gz_init2_sys GzReadCarPf.gz_resetH_wb GzReadRunPf.gz_resetH_zrng GzReadSysPf.gz_resetH_sys
        GzReadCarPf.gz_inflate_hm_wb_zc GzReadCarPf.gz_inflate_hm_olen GzReadCarPf.gz_inflate_hm_zrng
        GzReadSysPf.gz_inflate_hm_sys ZHooksD.G0 GzBytesL.G0_bytes fuelS g1 t n H1 Hn).
    - exact RB. }
  exact (proj1 (proj1 (FM gh r gh' IB E))).
Qed.

 
Section Shape.
  

  Hypothesis FETCHB : forall g gh r gh', INVW g -> gz_have g = 0 -> gz_bytes_ok g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr fuelS) HK fuelS g gh
    = MRet (r, gh') -> gz_bytes_ok (snd r).

   
  Lemma fetch_INVW_sf : forall g gh r gh', INVW g -> gz_have g = 0 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr fuelS) HK fuelS g gh
    = MRet (r, gh') -> INVW (snd r) /\ SysState.sys_wf (ZHooksS.gs_sys gh').
  Proof using.
    intros g gh r gh' HI EH SW E. pose proof HI as [[RH M] W].
    assert (RI : GzReadRun.gz_rinvE g) by exact (conj (conj RH EH) M).
    destruct (runLd_at_sf _ _ _ _ _ _ gh r gh' (PDL g fuelS RI W) SW E) as [[k HR] SW'].
    destruct HR as ((((RH1 & M1) & _ & _) & W1) & _). exact (conj (conj (conj RH1 M1) W1) SW').
  Qed.

   
  Lemma skip_bytes_sf : forall fuel g gh r gh', INVW g -> gz_bytes_ok g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzReadM.gz_skip_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr fuelS) HK fuel fuelS g gh
    = MRet (r, gh') -> gz_bytes_ok (snd r).
  Proof using FETCHB.
    induction fuel as [|f IH]; intros g gh r gh' HI HB SW E; cbn [GzReadM.gz_skip_loop] in E.
    - apply sret_inv_sf in E as [-> ->]. exact HB.
    - cbv zeta in E. destruct (negb (gz_have g =? 0)) eqn:EH.
      + assert (H0 : 0 < gz_have g)
          by (pose proof (GzReadSkipW.INVW_have_nonneg g HI); apply negb_true_iff, Z.eqb_neq in EH; lia).
        pose proof (GzReadSkipW.INVW_skip_have g HI H0) as HI1.
        assert (HB1 : gz_bytes_ok (GzReadM.gz_skip_have_m g)).
        { unfold GzReadM.gz_skip_have_m, GzReadM.gz_set_xfer. apply gz_bytes_ok_set_skip, gz_bytes_ok_set_x. exact HB. }
        destruct (gz_skip (GzReadM.gz_skip_have_m g) =? 0).
        * apply sret_inv_sf in E as [-> ->]. exact HB1.
        * exact (IH _ _ _ _ HI1 HB1 SW E).
      + destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) eqn:EE.
        * apply sbind_inv_sf in E as (g1 & gh1 & E1 & E2). apply sret_inv_sf in E2 as [-> ->]. cbn [snd].
          assert (HB1 : gz_bytes_ok g1).
          { destruct ((gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK)).
            - refine (proj1 (GzBytesL.gz_error_h_bytesI HK SWF g _ _
                               (fun b => GzBytesL.hooksS_free_keep SysState.sys_wf ZHooksD.G0 b)
                               (fun n => GzBytesL.hooksS_malloc_keep SysState.sys_wf ZHooksD.G0 n) HB _ gh g1 gh1 SW E1)).
              intros s Es. injection Es as <-. exact GzBytesL.cb_msg_unexpected_eof.
            - apply sret_inv_sf in E1 as [-> ->]. exact HB. }
          apply gz_bytes_ok_set_past. unfold GzReadM.gz_set_xfer. apply gz_bytes_ok_set_skip, gz_bytes_ok_set_x. exact HB1.
        * apply sbind_inv_sf in E as ([rc g1] & gh1 & E1 & E2).
          assert (EH0 : gz_have g = 0) by (apply negb_false_iff, Z.eqb_eq in EH; exact EH).
          destruct (fetch_INVW_sf g gh (rc, g1) gh1 HI EH0 SW E1) as [HI1 SW1].
          pose proof (FETCHB g gh (rc, g1) gh1 HI EH0 HB SW E1) as HB1. cbn [snd] in HI1, HB1.
          cbv beta iota in E2.
          destruct ((rc =? -1) && (gz_have g1 =? 0)); [apply sret_inv_sf in E2 as [-> ->]; exact HB1|].
          destruct (gz_skip g1 =? 0); [apply sret_inv_sf in E2 as [-> ->]; exact HB1|].
          exact (IH _ _ _ _ HI1 HB1 SW1 E2).
  Qed.

   
  Lemma loop_shape_sf : forall fuel left acc g gh r gh', 0 < left -> INVW g -> gz_bytes_ok g ->
    SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzGetsM.gzgets_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr fuelS) HK fuel fuelS
      left acc g gh = MRet (r, gh') ->
    exists x, fst r = acc ++ x /\ Forall (fun b => 0 <= b < 256) x /\ Z.of_nat (length x) <= left.
  Proof using FETCHB.
    induction fuel as [|fu IH]; intros left acc g gh r gh' LP HI HB SW E; cbn [GzGetsM.gzgets_loop] in E.
    - apply sret_inv_sf in E as [-> ->]. exists []. rewrite app_nil_r. split; [reflexivity|]. split; [constructor | cbn; lia].
    - apply sbind_inv_sf in E as ([rc g1] & gh1 & E1 & E2).
      assert (G1 : INVW g1 /\ gz_bytes_ok g1 /\ SysState.sys_wf (ZHooksS.gs_sys gh1)).
      { destruct (gz_have g =? 0) eqn:EH.
        - apply Z.eqb_eq in EH. destruct (fetch_INVW_sf g gh (rc, g1) gh1 HI EH SW E1) as [H1 S1].
          exact (conj H1 (conj (FETCHB g gh (rc, g1) gh1 HI EH HB SW E1) S1)).
        - apply sret_inv_sf in E1 as [E1a ->]. injection E1a as _ ->. exact (conj HI (conj HB SW)). }
      destruct G1 as (HI1 & HB1 & SW1).
      cbv beta iota in E2.
      destruct ((gz_have g =? 0) && (rc =? -1) && (gz_have g1 =? 0)).
      { apply sret_inv_sf in E2 as [-> ->]. exists []. rewrite app_nil_r. split; [reflexivity|]. split; [constructor | cbn; lia]. }
      destruct (gz_have g1 =? 0) eqn:EH1.
      { apply sret_inv_sf in E2 as [-> ->]. exists []. rewrite app_nil_r. split; [reflexivity|]. split; [constructor | cbn; lia]. }
      apply Z.eqb_neq in EH1.
      assert (H1 : 0 < gz_have g1) by (pose proof (GzReadSkipW.INVW_have_nonneg g1 HI1); lia).
      cbv zeta in E2.
      remember (firstn (Z.to_nat (Z.min (gz_have g1) left)) (GzGetsM.gz_x_avail g1)) as chunk eqn:ECH.
      assert (CB : Forall (fun b => 0 <= b < 256) chunk).
      { subst chunk. apply (gbo_Forall_firstn (fun b => 0 <= b < 256)). unfold GzGetsM.gz_x_avail.
        pose proof (gz_bytes_ok_out g1 HB1) as BO. unfold buf_bytes_ok in BO.
        destruct (gz_out g1) as [[bo oo]|]; [| constructor].
        apply (gbo_Forall_firstn (fun b => 0 <= b < 256)). apply (gbo_Forall_skipn (fun b => 0 <= b < 256)). exact BO. }
      assert (CL : Z.of_nat (length chunk) <= Z.min (gz_have g1) left).
      { subst chunk. rewrite length_firstn. lia. }
      assert (FC : forall k, Forall (fun b => 0 <= b < 256) (firstn k chunk) /\ (length (firstn k chunk) <= length chunk)%nat).
      { intros k. split; [apply (gbo_Forall_firstn (fun b => 0 <= b < 256)); exact CB | rewrite length_firstn; lia]. }
      destruct (GzGetsM.eol_index chunk 0) as [i|] eqn:EI.
      + pose proof (gg_eol_range_sf chunk 0 i EI) as IR.
        destruct (FC (Z.to_nat (i + 1))) as [F1 L1].
        destruct (left - (i + 1) =? 0); cbn [orb] in E2; apply sret_inv_sf in E2 as [-> ->];
          exists (firstn (Z.to_nat (i + 1)) chunk); (split; [reflexivity|]); (split; [exact F1 | lia]).
      + set (n0 := Z.min (gz_have g1) left) in *.
        destruct (FC (Z.to_nat n0)) as [F1 L1].
        destruct (left - n0 =? 0) eqn:EL; cbn [orb] in E2.
        * apply sret_inv_sf in E2 as [-> ->]. exists (firstn (Z.to_nat n0) chunk).
          split; [reflexivity|]. split; [exact F1 | lia].
        * apply Z.eqb_neq in EL.
          assert (HI2 : INVW (GzGetsM.gz_x_consume n0 g1)) by (apply gg_INVW_consume_sf; [exact HI1 | exact H1 | lia]).
          assert (HB2 : gz_bytes_ok (GzGetsM.gz_x_consume n0 g1))
            by (unfold GzGetsM.gz_x_consume; apply gz_bytes_ok_set_x; exact HB1).
          destruct (IH (left - n0) _ _ _ _ _ ltac:(lia) HI2 HB2 SW1 E2) as (x & Ex & Fx & Lx).
          exists (firstn (Z.to_nat n0) chunk ++ x). rewrite Ex, app_assoc.
          split; [reflexivity|]. split; [apply Forall_app; split; assumption|]. rewrite length_app. lia.
  Qed.

   
  Lemma gets_shape_sf : forall g len sf gh r gh', INVW g -> gz_bytes_ok g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GGS g len sf HK gh = MRet (r, gh') -> gets_shape len r.
  Proof using FETCHB.
    intros g len sf gh r gh' HI HB SW E. cbv beta in E. unfold GzGetsM.gzgets_m in E.
    destruct (len <? 1) eqn:EL1; [apply sret_inv_sf in E as [-> ->]; intros l X; discriminate X|].
    apply Z.ltb_ge in EL1.
    destruct (negb (gz_mode g =? GZ_READ)); [apply sret_inv_sf in E as [-> ->]; intros l X; discriminate X|].
    destruct (_ && _ && _ && _); [apply sret_inv_sf in E as [-> ->]; intros l X; discriminate X|].
    apply sbind_inv_sf in E as (g0 & gh0 & E0 & E1).
    assert (G0 : INVW g0 /\ gz_bytes_ok g0 /\ SysState.sys_wf (ZHooksS.gs_sys gh0)).
    { destruct (negb (gz_again g =? 0)).
      - destruct (runL_at_sf _ _ _ _ _ _ gh g0 gh0 (again_runL_sf g HI) SW E0) as [[k [_ HI0]] SW0].
        pose proof (GzBytesL.gz_error_h_bytesI HK SWF g ZIface.Z_OK None
                      (fun b => GzBytesL.hooksS_free_keep SysState.sys_wf ZHooksD.G0 b)
                      (fun n => GzBytesL.hooksS_malloc_keep SysState.sys_wf ZHooksD.G0 n) HB
                      ltac:(intros s Es; discriminate Es) gh g0 gh0 SW E0) as [HB0 _].
        exact (conj HI0 (conj HB0 SW0)).
      - apply sret_inv_sf in E0 as [-> ->]. exact (conj HI (conj HB SW)). }
    destruct G0 as (HI0 & HB0 & SW0).
    apply sbind_inv_sf in E1 as ([rs g2] & gh2 & E2 & E3).
    assert (G2 : INVW g2 /\ gz_bytes_ok g2 /\ SysState.sys_wf (ZHooksS.gs_sys gh2)).
    { destruct (negb (gz_skip g0 =? 0)).
      - destruct HI0 as [HR0 HW0].
        destruct (runLd_at_sf _ _ _ _ _ _ gh0 (rs, g2) gh2 (gz_skip_runWd_sf g0 sf HR0 HW0) SW0 E2) as [[k (HI2 & _)] SW2].
        pose proof (skip_bytes_sf sf g0 gh0 (rs, g2) gh2 (conj HR0 HW0) HB0 SW0 E2) as HB2.
        exact (conj HI2 (conj HB2 SW2)).
      - apply sret_inv_sf in E2 as [E2a ->]. injection E2a as _ ->. exact (conj HI0 (conj HB0 SW0)). }
    destruct G2 as (HI2 & HB2 & SW2).
    cbv beta iota in E3.
    destruct (rs =? -1); [apply sret_inv_sf in E3 as [-> ->]; intros l X; discriminate X|].
    apply sbind_inv_sf in E3 as ([bytes g3] & gh3 & E4 & E5).
    assert (BX : Forall (fun b => 0 <= b < 256) bytes /\ Z.of_nat (length bytes) <= len - 1).
    { destruct (len - 1 =? 0) eqn:EZ.
      - apply sret_inv_sf in E4 as [E4a _]. injection E4a as -> _. split; [constructor | cbn; lia].
      - apply Z.eqb_neq in EZ.
        destruct (loop_shape_sf (Z.to_nat (len - 1)) (len - 1) [] g2 gh2 (bytes, g3) gh3 ltac:(lia) HI2 HB2 SW2 E4) as (x & Ex & Fx & Lx).
        cbn [fst app] in Ex. subst x. exact (conj Fx Lx). }
    destruct BX as [FB LB].
    cbv beta iota in E5.
    destruct (_ && _); apply sret_inv_sf in E5 as [-> ->]; intros l X; cbn [fst] in X; [discriminate X|].
    injection X as <-. exists bytes. split; [reflexivity|]. split; [exact FB|]. rewrite length_app. cbn [length]. lia.
  Qed.

   
  Theorem gzgets_runSF : forall (g : GzStateS.gzst) (len : Z) (sf : nat), GzRdDinvS.rd_entry g -> gz_bytes_ok g -> 0 <= len ->
    exists j, GzRunFacts.gz_runL GzGetsDinv43S.GZGETS_TICKS_S j ZHooksD.G0 (GGS g len sf) (GzStateS.gz_blks g)
      (fun r _ => gets_shape len r).
  Proof using FETCHB.
    intros g len sf [OK RD] HB LN. exists 8.
    destruct (gz_mode g =? GZ_READ) eqn:EM.
    - apply Z.eqb_eq in EM. destruct (RD EM) as (WQ & UI & WB).
      pose proof (gg_INVW_of_entry_sf g OK EM WQ UI WB) as HI.
      eapply GzRunFacts.gz_runL_weaken;
        [| | | apply runL_addP_sf with (P := gets_shape len);
                [exact (gzgets_runW_sf g len sf EM HI LN) |
                 intros gh a gh' SW E; exact (gets_shape_sf g len sf gh a gh' HI HB SW E)]];
        [unfold GzGetsDinv43S.GZGETS_TICKS_S; lia | lia |].
      intros a k [_ H]. exact H.
    - unfold GzGetsDinv43S.GZGETS_TICKS_S, GzGetsM.gzgets_m. rewrite EM. cbn [negb].
      destruct (len <? 1); apply GzRunFacts.gz_runL_ret; try lia; intros l X; discriminate X.
  Qed.
End Shape.

 
Theorem gzgets_runSF_closed : forall (g : GzStateS.gzst) (len : Z) (sf : nat), GzRdDinvS.rd_entry g -> gz_bytes_ok g ->
  0 <= len ->
  exists j, GzRunFacts.gz_runL GzGetsDinv43S.GZGETS_TICKS_S j ZHooksD.G0 (GGS g len sf) (GzStateS.gz_blks g)
    (fun r _ => gets_shape len r).
Proof. exact (gzgets_runSF fetchb_sf). Qed.
