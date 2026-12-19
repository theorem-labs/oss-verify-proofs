(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRunFacts
     GzReadRun GzReadRunL GzReadRunPf GzGetsM SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW GzReadReadW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation INVW := GzReadSkipW.INVW.
#[local] Abbreviation psiL := GzReadRunL.gz_psiL.

 
Lemma gzs43_consume_xfer : forall n g, GzGetsM.gz_x_consume n g
  = GzReadM.gz_set_xfer (gz_have g - n) (gz_next g + n) (SysState.s64 (gz_pos g + n)) (gz_skip g) g.
Proof. intros n g. destruct g. reflexivity. Qed.

Lemma gzs43_psiL_consume : forall n g, psiL (GzGetsM.gz_x_consume n g) = psiL g.
Proof. intros n g. destruct g. reflexivity. Qed.

Lemma gzs43_blks_consume : forall n g, gz_blks (GzGetsM.gz_x_consume n g) = gz_blks g.
Proof. intros n g. rewrite gzs43_consume_xfer. apply GzReadReadW.rdl_blks_xfer. Qed.

Lemma gzs43_self_consume : forall n g, gz_self (GzGetsM.gz_x_consume n g) = gz_self g.
Proof. intros n g. destruct g. reflexivity. Qed.

Lemma gzs43_INVW_consume : forall n g, INVW g -> 0 < gz_have g -> 0 <= n <= gz_have g -> INVW (GzGetsM.gz_x_consume n g).
Proof. intros n g HI H0 Hn. rewrite gzs43_consume_xfer. apply GzReadReadW.rdl_INVW_copy; assumption. Qed.

Lemma gzs43_eol_range : forall l i k, GzGetsM.eol_index l i = Some k -> i <= k < i + Z.of_nat (length l).
Proof.
  induction l as [|b t IH]; intros i k E; cbn in E; [discriminate E|].
  destruct (b =? 10).
  - injection E as <-. cbn [length]. lia.
  - apply IH in E. cbn [length]. lia.
Qed.

Lemma gzs43_firstn_len : forall (l : list Z) m, (length (firstn m l) <= m)%nat.
Proof. intros l m. rewrite firstn_length. lia. Qed.

Section GzsLoop43.
   
  Hypothesis PDL : GzReadRunL.gz_fetch_runPdL_stmt.

  

  Lemma gzs43_loop_runW : forall fuel f left acc g, 0 < left -> INVW g ->
    GzRunFacts.gz_runL (psiL g + 1) (psiL g + 1) ZHooksD.G0
      (fun hk => GzGetsM.gzgets_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                   fuel f left acc g)
      (gz_blks g) (GzReadRun.rrelI INVW g).
  Proof using PDL.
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
            apply gzs43_eol_range in EI. pose proof (gzs43_firstn_len (GzGetsM.gz_x_avail g1) (Z.to_nat n0)) as FL.
            fold chunk in FL. lia.
          - exists n0, false. split; [reflexivity | lia]. }
        destruct NB as (n & found & EN & Hn). rewrite EN.
        assert (HI2 : INVW (GzGetsM.gz_x_consume n g1)) by (apply gzs43_INVW_consume; [exact HI1 | exact H1 | lia]).
        destruct ((left - n =? 0) || found) eqn:ED.
        - apply GzRunFacts.gz_runL_ret; [lia | lia |].
          split; [exact HI2|]. split; [rewrite gzs43_blks_consume; exact P1 | rewrite gzs43_self_consume; exact S1].
        - apply orb_false_iff in ED as [ED _]. apply Z.eqb_neq in ED.
          pose proof (IH f (left - n) (acc ++ firstn (Z.to_nat n) chunk) (GzGetsM.gz_x_consume n g1)
                        ltac:(lia) HI2) as HR.
          rewrite gzs43_psiL_consume, gzs43_blks_consume in HR.
          eapply GzRunFacts.gz_runL_perm; [exact P1 | intros a k k' Pk H; exact (GzReadLoopDS.rrelI_perm INVW g a k k' Pk H) |].
          eapply GzRunFacts.gz_runL_weaken; [| | | exact HR]; [lia | lia |].
          intros a k H. exact (GzReadLoopDS.rrelI_trans INVW g _ a k (eq_trans (gzs43_self_consume n g1) S1) H). }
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
End GzsLoop43.
