(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzRunS GzRunFacts GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS GzErrorRun GzReadRunPf.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

 
Definition eofres (g : gzst) : gzst := gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g).

 
Definition eofc (g : gzst) : Z := if GzReadRun.gz_atE g && negb (gz_err g =? Z_OK) then 1 else 0.

Lemma eofc_range : forall g, 0 <= eofc g <= 1.
Proof. intros g. unfold eofc. destruct (_ && _); lia. Qed.

Lemma eofc_eofres : forall g, eofc (eofres g) = eofc g.
Proof. intros g. reflexivity. Qed.

 
Lemma eofc_eof_err : forall g alloc, (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true ->
  eofc (eofres (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)) = 1.
Proof.
  intros g alloc EE. unfold eofc, GzReadRun.gz_atE.
  assert (E1 : gz_eof (eofres (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)) = gz_eof g)
    by (destruct alloc; reflexivity).
  assert (E2 : gz_avail_in (eofres (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc))
               = gz_avail_in g) by (destruct alloc; reflexivity).
  assert (E3 : (gz_err (eofres (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)) =? Z_OK)
               = false) by (destruct alloc; reflexivity).
  rewrite E1, E2, E3, EE. reflexivity.
Qed.

Lemma rrelI_trans : forall {A} (I : gzst -> Prop) g g1 (r : A * gzst) kept, gz_self g1 = gz_self g ->
  GzReadRun.rrelI I g1 r kept -> GzReadRun.rrelI I g r kept.
Proof. intros A I g g1 r kept S (HI & P & S1). split; [exact HI|]. split; [exact P | rewrite S1; exact S]. Qed.

Lemma rrelI_perm : forall {A} (I : gzst -> Prop) g (r : A * gzst) k k', Permutation k k' ->
  GzReadRun.rrelI I g r k -> GzReadRun.rrelI I g r k'.
Proof.
  intros A I g r k k' P (HI & P1 & S1). split; [exact HI|]. split; [eapply perm_trans; [exact P1 | exact P] | exact S1].
Qed.

 
Lemma lpd_peak_le_ntick : forall es c, GzRunS.gz_peak c es <= c + Z.of_nat (GzRunS.gz_ntick es).
Proof.
  induction es as [|e es IH]; intros c; cbn [GzRunS.gz_peak GzRunS.gz_ntick]; [lia|].
  destruct e as [b req|i|b]; cbn [GzRunS.gz_peak GzRunS.gz_ntick].
  - specialize (IH (c + 1)). lia.
  - specialize (IH c). lia.
  - specialize (IH (c - 1)). lia.
Qed.

Lemma lpd_peak0_le_ntick : forall es, GzRunS.gz_peak 0 es <= Z.of_nat (GzRunS.gz_ntick es).
Proof. intros es. pose proof (lpd_peak_le_ntick es 0) as H. lia. Qed.

 
Lemma lpd_runL_repeak : forall {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) own R,
  GzRunFacts.gz_runL n j garb m own R -> GzRunFacts.gz_runL n n garb m own R.
Proof.
  intros A n j garb m own R H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & N & Q & P & SW' & HR).
  pose proof (lpd_peak0_le_ntick es) as PK.
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [exact T|]. split; [exact N|]. split; [exact Q|]. split; [lia|]. split; [exact SW' | exact HR].
Qed.

 
Lemma lpd_skip_have_blks : forall g, gz_blks (GzReadM.gz_skip_have_m g) = gz_blks g.
Proof. intros g. reflexivity. Qed.

Lemma lpd_skip_have_self : forall g, gz_self (GzReadM.gz_skip_have_m g) = gz_self g.
Proof. intros g. reflexivity. Qed.



Lemma lpd_runLd_ret : forall {A} (n : A -> Z) j garb (a : A) own R, 0 <= n a -> 0 <= j -> R a own ->
  GzRunFacts.gz_runLd n j garb (fun _ => ZIface.sret a) own R.
Proof.
  intros A n j garb a own R N0 J0 HR gh SW. exists a, gh, [].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact I|]. split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|].
  split; [cbn; lia|]. split; [exact SW | exact HR].
Qed.

Lemma lpd_runLd_weakenR : forall {A} (n n' : A -> Z) j j' garb (m : GH -> SMG A) own R R',
  (forall a kept, R a kept -> n a <= n' a /\ R' a kept) -> j <= j' ->
  GzRunFacts.gz_runLd n j garb m own R -> GzRunFacts.gz_runLd n' j' garb m own R'.
Proof.
  intros A n n' j j' garb m own R R' HR Hj H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & SW' & R0).
  destruct (HR a _ R0) as [Hn HR'].
  exists a, gh', es. repeat (split; [eassumption|]). split; [lia|]. split; [exact Q|].
  split; [lia|]. split; [exact SW' | exact HR'].
Qed.

Lemma lpd_runLd_repeak : forall {A} (n : A -> Z) N j garb (m : GH -> SMG A) own R,
  (forall a, n a <= N) -> GzRunFacts.gz_runLd n j garb m own R -> GzRunFacts.gz_runLd n N garb m own R.
Proof.
  intros A n N j garb m own R HN H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & SW' & HR).
  pose proof (lpd_peak0_le_ntick es) as PK. pose proof (HN a) as HNa.
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [exact T|]. split; [exact K|]. split; [exact Q|]. split; [lia|]. split; [exact SW' | exact HR].
Qed.

Lemma lpd_runLd_bindD : forall {A B} (n1 : A -> Z) (N : B -> Z) j1 j2 garb (m : GH -> SMG A)
    (k : A -> GH -> SMG B) own R1 R,
  0 <= j2 -> GzRunFacts.gz_runLd n1 j1 garb m own R1 ->
  (forall a kept, R1 a kept -> GzRunFacts.gz_runLd (fun b => N b - n1 a) j2 garb (k a) kept R) ->
  GzRunFacts.gz_runLd N (j1 + j2) garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B n1 N j1 j2 garb m k own R1 R J2 H1 H2 gh SW.
  destruct (H1 gh SW) as (a & gh1 & es1 & E1 & L1 & S1 & C1 & EV1 & T1 & N1 & Q1 & P1 & SW1 & HR1).
  destruct (H2 a _ HR1 gh1 SW1) as (b & gh2 & es2 & E2 & L2 & S2 & C2 & EV2 & T2 & N2 & Q2 & P2 & SW2 & HR2).
  exists b, gh2, (es1 ++ es2).
  split; [unfold ZIface.sbind; rewrite E1; cbn [Prog.mbind fst snd]; exact E2|].
  split; [rewrite L2, L1, rev_app_distr, app_assoc; reflexivity|].
  split; [rewrite S2, S1; reflexivity|]. split; [rewrite C2, C1; reflexivity|].
  split.
  { apply GzRunFacts.gz_events_ok_app. split; [exact EV1|]. rewrite <- T1.
    eapply GzRunFacts.gz_events_ok_mono2; [exact EV2 | | intros x []].
    intros x Hx. destruct (GzRunFacts.gz_kept_incl es1 own x Hx) as [Hx'|Hx']; [left; exact Hx'|].
    right. rewrite app_nil_r. apply in_rev. rewrite rev_involutive. exact Hx'. }
  split; [rewrite T2, T1, GzRunFacts.gz_tick_end_app; reflexivity|].
  split; [rewrite GzRunFacts.gz_ntick_app, Nat2Z.inj_add; lia|].
  split; [apply Forall_app; split; [exact Q1 | exact Q2]|].
  split; [exact (GzRunFacts.gz_peak_app_le es1 es2 j1 j2 P1 P2 J2)|].
  split; [exact SW2|]. rewrite GzRunS.gz_kept_app. exact HR2.
Qed.

Section SkipLoop.
  Variable look : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> ZIface.SM G (Z * gzst).
  Variable decomp : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> GzReadM.gz_target -> Z -> ZIface.SM G (Z * list Z * gzst).
  Variable ffuel : nat.
  Variable psi : gzst -> Z.
  Variable INV : gzst -> Prop.

   
  Hypothesis FETCH : forall g, INV g -> gz_have g = 0 -> (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = false ->
    GzRunFacts.gz_runLd (fun r => if GzReadRun.gz_exitR r then psi g else psi g - psi (snd r)) 5 ZHooksD.G0
      (fun hk => GzReadM.gz_fetch_m strerr gzerr (@look) (@decomp) hk ffuel g) (gz_blks g)
      (fun r kept => GzReadRun.rrelI INV g r kept /\ (GzReadRun.gz_exitR r = false -> psi (snd r) <= psi g)).
  Hypothesis INV_msgok : forall g, INV g -> GzReadRun.gz_msgok g.
  Hypothesis INV_path : forall g, INV g -> GzPathS.gz_path_ok g.
  Hypothesis INV_skip_have : forall g, INV g -> 0 < gz_have g -> INV (GzReadM.gz_skip_have_m g).
  Hypothesis psi_skip_have : forall g, psi (GzReadM.gz_skip_have_m g) = psi g.
  Hypothesis psi_nonneg : forall g, INV g -> 0 <= psi g.
   
  Hypothesis psi_eofmsg : forall g, INV g -> (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true ->
    (gz_how g =? GZIP) && (gz_err g =? Z_OK) = true -> 1 <= psi g.
  Hypothesis INV_have_nonneg : forall g, INV g -> 0 <= gz_have g.
   
  Hypothesis INV_eof : forall g, INV g -> (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true -> INV (eofres g).
  Hypothesis INV_eof_err : forall g alloc, INV g -> (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true ->
    (gz_how g =? GZIP) && (gz_err g =? Z_OK) = true ->
    INV (eofres (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)).

  Lemma gz_skip_loop_runL : forall fuel g, INV g ->
    GzRunFacts.gz_runL (psi g) (psi g) ZHooksD.G0
      (fun hk => GzReadM.gz_skip_loop strerr gzerr (@look) (@decomp) hk fuel ffuel g) (gz_blks g) (GzReadRun.rrelI INV g).
  Proof using FETCH INV_msgok INV_path INV_skip_have psi_skip_have psi_nonneg psi_eofmsg INV_have_nonneg INV_eof
    INV_eof_err.
    induction fuel as [|f IH]; intros g HI; pose proof (psi_nonneg g HI) as PN.
    - cbn [GzReadM.gz_skip_loop]. apply GzRunFacts.gz_runL_ret; [lia | lia |].
      split; [exact HI|]. split; [apply Permutation_refl | reflexivity].
    - cbn [GzReadM.gz_skip_loop]. cbv zeta.
      destruct (negb (gz_have g =? 0)) eqn:EH.
      +  
        assert (H0 : 0 < gz_have g) by (pose proof (INV_have_nonneg g HI); apply negb_true_iff, Z.eqb_neq in EH; lia).
        pose proof (INV_skip_have g HI H0) as HI1.
        destruct (gz_skip (GzReadM.gz_skip_have_m g) =? 0).
        * apply GzRunFacts.gz_runL_ret; [lia | lia |].
          split; [exact HI1|]. split; [rewrite lpd_skip_have_blks; apply Permutation_refl | reflexivity].
        * pose proof (IH _ HI1) as H1. rewrite psi_skip_have, lpd_skip_have_blks in H1.
          eapply (GzRunFacts.gz_runL_weaken (psi g) (psi g)); [lia | lia | | exact H1].
          intros a kept HR. exact (rrelI_trans INV g _ a kept (lpd_skip_have_self g) HR).
      + destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) eqn:EE.
        *  
          destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)) eqn:EG.
          -- pose proof (psi_eofmsg g HI EE EG) as P1.
             eapply GzRunFacts.gz_runL_weaken with (n := 1) (j := 1); [lia | lia | intros a k H; exact H |].
             eapply GzReadRunPf.gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
             ++ apply GzErrorRun.gz_error_runL; [exact (INV_msgok g HI) | apply Permutation_refl |].
                intros s Es b. injection Es as <-. apply GzReadRunPf.req_ok_msg; [exact (INV_path g HI)|].
                apply Nat.leb_le. reflexivity.
             ++ intros g2 kept E. cbv beta in E. destruct E as (P & alloc & ->).
                apply GzRunFacts.gz_runL_ret; [lia | lia |].
                destruct (GzReadRunPf.error_m_fields g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)
                  as (S1 & _).
                split; [exact (INV_eof_err g alloc HI EE EG)|]. split; [exact P | exact S1].
          -- eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
               (R1 := fun g1 kept => g1 = g /\ kept = gz_blks g); [lia | lia | lia | |].
             ++ apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity].
             ++ intros g2 kept [-> ->]. apply GzRunFacts.gz_runL_ret; [lia | lia |].
                split; [exact (INV_eof g HI EE)|]. split; [apply Permutation_refl | reflexivity].
        *  
          assert (H0 : gz_have g = 0) by (apply negb_false_iff, Z.eqb_eq in EH; exact EH).
          apply (lpd_runL_repeak (psi g) (5 + psi g)).
          eapply (GzRunFacts.gz_runLd_bind (fun r => if GzReadRun.gz_exitR r then psi g else psi g - psi (snd r))
                    (fun r => if GzReadRun.gz_exitR r then 0 else psi (snd r)) 5 (psi g) (psi g)).
          ++ lia.
          ++ intros a. destruct (GzReadRun.gz_exitR a); lia.
          ++ exact (FETCH g HI H0 EE).
          ++ intros [rc g1] kept ((HI1 & P & S) & HN). cbn [fst snd] in *. unfold GzReadRun.gz_exitR at 1. cbn [fst snd].
             destruct ((rc =? -1) && (gz_have g1 =? 0)) eqn:EX.
             ** cbv beta iota. apply GzRunFacts.gz_runL_ret; [lia | lia |].
                split; [exact HI1|]. exact (conj P S).
             ** cbv beta iota.
                assert (EX' : GzReadRun.gz_exitR (rc, g1) = false) by (unfold GzReadRun.gz_exitR; cbn [fst snd]; exact EX).
                pose proof (HN EX') as PL.
                pose proof (psi_nonneg g1 HI1) as PN1.
                destruct (gz_skip g1 =? 0).
                --- apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [exact HI1|]. exact (conj P S).
                --- pose proof (IH g1 HI1) as H1.
                    eapply GzRunFacts.gz_runL_perm; [exact P | intros a k k' Pk HR; exact (rrelI_perm INV g a k k' Pk HR) |].
                    eapply (GzRunFacts.gz_runL_weaken (psi g1) (psi g1)); [lia | lia | | exact H1].
                    intros a k HR. exact (rrelI_trans INV g g1 a k S HR).
  Qed.

   
  Hypothesis psi_ge0 : forall g, 0 <= psi g.
  Hypothesis psi_eofres : forall g, psi (eofres g) = psi g.
  Hypothesis psi_eof_err : forall g alloc, INV g -> (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true ->
    (gz_how g =? GZIP) && (gz_err g =? Z_OK) = true ->
    psi (eofres (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)) <= psi g.

   
  Definition nsk (g : gzst) (r : Z * gzst) : Z := if fst r =? -1 then psi g else psi g - psi (snd r) + eofc (snd r).
  Lemma nsk_0 : forall g x, nsk g (0, x) = psi g - psi x + eofc x.
  Proof. reflexivity. Qed.
  Lemma nsk_m1 : forall g x, nsk g (-1, x) = psi g.
  Proof. reflexivity. Qed.
  Lemma nsk_le : forall g a, nsk g a <= psi g + 1.
  Proof using psi_ge0.
    intros g a. unfold nsk. pose proof (psi_ge0 g). pose proof (psi_ge0 (snd a)). pose proof (eofc_range (snd a)).
    destruct (fst a =? -1); lia.
  Qed.

  Lemma gz_skip_loop_runLd : forall fuel g, INV g ->
    GzRunFacts.gz_runLd (nsk g) (psi g + 1) ZHooksD.G0
      (fun hk => GzReadM.gz_skip_loop strerr gzerr (@look) (@decomp) hk fuel ffuel g) (gz_blks g) (GzReadRun.rrelI INV g).
  Proof using FETCH INV_msgok INV_path INV_skip_have psi_skip_have INV_have_nonneg INV_eof INV_eof_err psi_ge0
    psi_eofres psi_eof_err.
    induction fuel as [|f IH]; intros g HI; pose proof (psi_ge0 g) as PN.
    - cbn [GzReadM.gz_skip_loop]. apply lpd_runLd_ret; [rewrite nsk_m1; lia | lia |].
      split; [exact HI|]. split; [apply Permutation_refl | reflexivity].
    - cbn [GzReadM.gz_skip_loop]. cbv zeta.
      destruct (negb (gz_have g =? 0)) eqn:EH.
      +  
        assert (H0 : 0 < gz_have g) by (pose proof (INV_have_nonneg g HI); apply negb_true_iff, Z.eqb_neq in EH; lia).
        pose proof (INV_skip_have g HI H0) as HI1.
        destruct (gz_skip (GzReadM.gz_skip_have_m g) =? 0).
        * apply lpd_runLd_ret; [| lia |].
          -- rewrite nsk_0, psi_skip_have. pose proof (eofc_range (GzReadM.gz_skip_have_m g)). lia.
          -- split; [exact HI1|]. split; [rewrite lpd_skip_have_blks; apply Permutation_refl | reflexivity].
        * pose proof (IH _ HI1) as H1. rewrite psi_skip_have, lpd_skip_have_blks in H1.
          eapply lpd_runLd_weakenR; [| | exact H1]; [| lia].
          intros a kept HR. split.
          -- unfold nsk. rewrite psi_skip_have. lia.
          -- exact (rrelI_trans INV g _ a kept (lpd_skip_have_self g) HR).
      + destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) eqn:EE.
        *  
          destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)) eqn:EG.
          --  
             apply (lpd_runLd_weakenR (fun _ => 1) (nsk g) 1 (psi g + 1) ZHooksD.G0 _ _
                      (fun r kept => GzReadRun.rrelI INV g r kept /\ exists alloc,
                         r = (0, eofres (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)))).
             ++ intros r kept [HR [alloc ->]]. split; [|exact HR].
                rewrite nsk_0, (eofc_eof_err g alloc EE). pose proof (psi_eof_err g alloc HI EE EG). lia.
             ++ lia.
             ++ apply GzRunFacts.gz_runLd_of_runL.
                eapply GzReadRunPf.gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
                ** apply GzErrorRun.gz_error_runL; [exact (INV_msgok g HI) | apply Permutation_refl |].
                   intros s Es b. injection Es as <-. apply GzReadRunPf.req_ok_msg; [exact (INV_path g HI)|].
                   apply Nat.leb_le. reflexivity.
                ** intros g2 kept E. cbv beta in E. destruct E as (P & alloc & ->).
                   apply GzRunFacts.gz_runL_ret; [lia | lia |].
                   destruct (GzReadRunPf.error_m_fields g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)
                     as (S1 & _).
                   split; [| exists alloc; reflexivity].
                   split; [exact (INV_eof_err g alloc HI EE EG)|]. split; [exact P | exact S1].
          --  
             apply (lpd_runLd_repeak (nsk g) (psi g + 1) (0 + 0)); [apply nsk_le|].
             eapply (lpd_runLd_bindD (fun _ => 0) (nsk g) 0 0 ZHooksD.G0 _ _ _
                       (fun g1 kept => g1 = g /\ kept = gz_blks g)); [lia | |].
             ++ apply lpd_runLd_ret; [lia | lia | split; reflexivity].
             ++ intros g2 kept [-> ->]. apply lpd_runLd_ret; [| lia |].
                ** rewrite nsk_0, psi_eofres, eofc_eofres. pose proof (eofc_range g). lia.
                ** split; [exact (INV_eof g HI EE)|]. split; [apply Permutation_refl | reflexivity].
        *  
          assert (H0 : gz_have g = 0) by (apply negb_false_iff, Z.eqb_eq in EH; exact EH).
          apply (lpd_runLd_repeak (nsk g) (psi g + 1) (5 + (psi g + 1))); [apply nsk_le|].
          eapply (lpd_runLd_bindD (fun r => if GzReadRun.gz_exitR r then psi g else psi g - psi (snd r)) (nsk g)
                    5 (psi g + 1)); [lia | exact (FETCH g HI H0 EE) |].
          intros [rc g1] kept ((HI1 & P & S) & HN). cbn [fst snd] in *.
          destruct ((rc =? -1) && (gz_have g1 =? 0)) eqn:EX.
          -- assert (EXR : GzReadRun.gz_exitR (rc, g1) = true) by (unfold GzReadRun.gz_exitR; cbn [fst snd]; exact EX).
             cbv beta iota. apply lpd_runLd_ret; [| lia |].
             ++ rewrite EXR, nsk_m1. lia.
             ++ split; [exact HI1|]. exact (conj P S).
          -- assert (EXR : GzReadRun.gz_exitR (rc, g1) = false) by (unfold GzReadRun.gz_exitR; cbn [fst snd]; exact EX).
             pose proof (HN EXR) as PL. pose proof (psi_ge0 g1) as PN1.
             cbv beta iota. destruct (gz_skip g1 =? 0).
             ++ apply lpd_runLd_ret; [| lia |].
                ** rewrite EXR, nsk_0. pose proof (eofc_range g1). lia.
                ** split; [exact HI1|]. exact (conj P S).
             ++ pose proof (IH g1 HI1) as H1.
                eapply GzRunFacts.gz_runLd_perm; [exact P | intros a k k' Pk HR; exact (rrelI_perm INV g a k k' Pk HR) |].
                eapply lpd_runLd_weakenR; [| | exact H1]; [| lia].
                intros a k HR. split.
                ** rewrite EXR. unfold nsk. destruct (fst a =? -1); lia.
                ** exact (rrelI_trans INV g g1 a k S HR).
  Qed.
End SkipLoop.
