(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader Deflate DeflateGz DeflInvBk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZDefKeepG ZDefStatus.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunFacts GzWriteRun GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunNoWf GzCompRunNoWf GzWriteRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzSetparamsM GzSetparamsRun GzSetparamsRunPf.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
Definition gzsetparams_run_stmt_nowf : Prop :=
  forall g level strategy, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzRunNoWf.gz_runL_nowf 9 9 ZHooksD.G0
      (fun hk => GzSetparamsM.gzsetparams_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g level strategy)
      (gz_blks g) (GzSetparamsRun.sprel g).

 
Definition gzsetparams_run_mode_stmt_nowf : Prop :=
  forall g level strategy, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzRunNoWf.gz_runL_nowf 9 9 ZHooksD.G0
      (fun hk => GzSetparamsM.gzsetparams_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g level strategy)
      (gz_blks g) (GzSetparamsRun.sprel_m g).

 
Local Lemma gz_runLd_perm_nowf : forall {A} (n : A -> Z) j garb (m : GH -> SMG A) own own' R,
  Permutation own own' -> (forall a k k', Permutation k k' -> R a k -> R a k') ->
  GzRunNoWf.gz_runLd_nowf n j garb m own R -> GzRunNoWf.gz_runLd_nowf n j garb m own' R.
Proof.
  intros A n j garb m own own' R P HR H gh.
  destruct (H gh) as (a & gh' & es & E & L & S & C & EV & T & K & Q & Pk & R0).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|].
  split; [eapply GzRunFacts.gz_events_ok_mono2;
          [exact EV | intros b Hb; left; eapply Permutation_in; [exact P | exact Hb] | intros b Hb; exact Hb]|].
  split; [exact T|]. split; [exact K|]. split; [exact Q|]. split; [exact Pk|].
  exact (HR _ _ _ (GzRunFacts.gz_kept_perm es own own' P) R0).
Qed.

Section RunPfNoWf.
   
  Ltac tail_tac_nw g g2 kk lv st W2 P2 S2 :=
    let XB2 := fresh "XB2" in pose proof W2 as (_ & _ & XB2 & _);
    destruct (gz_size g2 =? 0) eqn:SZ;
    [ eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 0 0) with (R1 := fun a k' => a = (0, g2) /\ k' = kk);
        [lia | lia | lia | apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; reflexivity] |];
      intros ? ? (-> & ->); cbv beta iota; replace (0 =? -1) with false by reflexivity;
      apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; [exact P2 | exact S2]]
    | destruct (gz_avail_in g2 =? 0) eqn:AV;
      [ eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 0 0)
          with (R1 := fun a k' => a = (0, GzSetparamsM.params_step g2 lv st) /\ k' = kk);
          [lia | lia | lia | apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; reflexivity] |];
        intros ? ? (-> & ->); cbv beta iota; replace (0 =? -1) with false by reflexivity;
        apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |];
        let PB := fresh "PB" in let PS := fresh "PS" in
        destruct (GzSetparamsRunPf.params_step_blks g2 lv st (fun z ds E => proj1 (XB2 z ds E))) as [PB PS];
        split; cbn [snd];
        [ match goal with |- Permutation (gz_blks ?y) _ =>
            change (gz_blks y) with (gz_blks (GzSetparamsM.params_step g2 lv st)) end;
          rewrite PB; exact P2
        | match goal with |- gz_self ?y = _ =>
            change (gz_self y) with (gz_self (GzSetparamsM.params_step g2 lv st)) end;
          rewrite PS; exact S2 ]
      | eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 0 0)
          with (R1 := fun a k' => Permutation (gz_blks (snd a)) k' /\ gz_self (snd a) = gz_self g);
          [lia | lia | lia | |];
        [ eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 0 0); [lia | lia | lia | |];
          [ eapply GzRunNoWf.gz_runL_perm_nowf; [exact P2 | |
              apply GzCompRunNoWf.gz_comp_run_bufs_nowf; [exact W2 | exact GzSetparamsRunPf.ZB5 | apply Z.eqb_neq; exact SZ]];
            intros ? ? ? Pk (Wa & Pa & Sa); split; [exact Wa | split; [eapply Permutation_trans; [exact Pa | exact Pk] | exact Sa]]
          | let r2 := fresh "r2" in let g3 := fresh "g3" in let k3 := fresh "k3" in
            let W3 := fresh "W3" in let P3 := fresh "P3" in let S3 := fresh "S3" in
            intros [r2 g3] k3 (W3 & P3 & S3 & _); cbn [snd] in W3, P3, S3; cbv beta iota;
            apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |];
            let XB3 := fresh "XB3" in pose proof W3 as (_ & _ & XB3 & _);
            destruct (r2 =? -1); cbn [snd];
            [ split; [exact P3 | rewrite S3; exact S2]
            | let PB := fresh "PB" in let PS := fresh "PS" in
              destruct (GzSetparamsRunPf.params_step_blks g3 lv st (fun z ds E => proj1 (XB3 z ds E))) as [PB PS];
              split; [rewrite PB; exact P3 | rewrite PS, S3; exact S2] ] ]
        | let r2 := fresh "r2" in let g4 := fresh "g4" in let k4 := fresh "k4" in
          let P4 := fresh "P4" in let S4 := fresh "S4" in
          intros [r2 g4] k4 (P4 & S4); cbn [snd] in P4, S4; cbv beta iota;
          destruct (r2 =? -1); apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; [exact P4 | exact S4]
                                                             | lia | lia | split; [exact P4 | exact S4]] ] ] ].

  Theorem gzsetparams_run_nowf : gzsetparams_run_stmt_nowf.
  Proof.
    intros g lv st WOK. unfold GzSetparamsM.gzsetparams_m.
    destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0)) || negb (gz_direct g =? 0))
      eqn:C.
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; [apply Permutation_refl | reflexivity]]. }
    assert (MW : gz_mode g = GZ_WRITE).
    { apply orb_false_iff in C as [C _]. apply orb_false_iff in C as [C _]. apply negb_false_iff, Z.eqb_eq in C. exact C. }
    pose proof (WOK MW) as W. pose proof W as (WK & XA & XB & XC).
     
    eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 9 9);
      [lia | lia | lia | exact (GzWriteRunNoWf.gz_error_none_runL_nowf ZHooksD.G0 g Z_OK (gz_blks g) XA (Permutation_refl _)) |].
    intros g1 k1 (P1 & E1). subst g1.
    pose proof (GzErrorRun.gz_error_m_wokw g Z_OK None None W) as W1.
    destruct (GzErrorRun.gz_error_m_errmsg g Z_OK None None) as (e & mm & EM & _).
    assert (S1 : gz_self (gz_error_m g Z_OK None None) = gz_self g) by (rewrite EM; reflexivity).
    assert (K1 : gz_skip (gz_error_m g Z_OK None None) = gz_skip g) by (rewrite EM; reflexivity).
    set (g1 := gz_error_m g Z_OK None None) in *.
    destruct ((lv =? gz_level g1) && (st =? gz_strategy g1)).
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; [exact P1 | exact S1]]. }
    destruct (gz_skip g1 =? 0) eqn:SK.
    -  
      eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 1 1) with (R1 := fun a k => a = (0, g1) /\ k = k1);
        [lia | lia | lia | apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; reflexivity] |].
      intros a k (-> & ->). cbv beta iota. replace (0 =? -1) with false by reflexivity.
      eapply GzRunNoWf.gz_runL_weaken_nowf with (n := if gz_size g1 =? 0 then 0 else 1) (j := 1);
        [destruct (gz_size g1 =? 0); lia | lia | intros a k HR; exact HR |].
      tail_tac_nw g g1 k1 lv st W1 P1 S1.
    -  
      pose proof W1 as ((_ & _ & _ & _ & SK1 & _) & _).
      eapply (GzRunNoWf.gz_runLd_bind_nowf (fun r => if gz_size (snd r) =? 0 then 7 else 8)
                (fun r => if gz_size (snd r) =? 0 then 0 else 1) 8 1 9);
        [lia | intros a; destruct (gz_size (snd a) =? 0); lia | |].
      + eapply gz_runLd_perm_nowf with (R := GzWriteRun.wrel g1); [exact P1 | |].
        * intros a k k' Pk (Wa & Pa & Sa). split; [exact Wa | split; [eapply Permutation_trans; [exact Pa | exact Pk] | exact Sa]].
        * apply GzCompRunNoWf.gz_zero_run_fine_nowf; [exact W1 | apply Z.eqb_neq in SK; lia].
      + intros [r1 g2] k2 (W2 & P2 & S2 & _). cbv beta iota. cbn [snd] in W2, P2, S2 |- *.
        assert (S2' : gz_self g2 = gz_self g) by (rewrite S2; exact S1).
        destruct (r1 =? -1).
        * apply GzRunNoWf.gz_runL_ret_nowf; [destruct (gz_size g2 =? 0); lia | lia | split; [exact P2 | exact S2']].
        * tail_tac_nw g g2 k2 lv st W2 P2 S2'.
  Qed.

  

  Ltac tail_tac_m_nw g g2 kk lv st W2 P2 S2 MWg :=
    let XB2 := fresh "XB2" in pose proof W2 as (_ & _ & XB2 & _);
    let M2 := fresh "M2" in pose proof (proj1 (proj1 W2)) as M2;
    destruct (gz_size g2 =? 0) eqn:SZ;
    [ eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 0 0) with (R1 := fun a k' => a = (0, g2) /\ k' = kk);
        [lia | lia | lia | apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; reflexivity] |];
      intros ? ? (-> & ->); cbv beta iota; replace (0 =? -1) with false by reflexivity;
      apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; [split; [exact P2 | exact S2] | rewrite MWg; exact M2]]
    | destruct (gz_avail_in g2 =? 0) eqn:AV;
      [ eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 0 0)
          with (R1 := fun a k' => a = (0, GzSetparamsM.params_step g2 lv st) /\ k' = kk);
          [lia | lia | lia | apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; reflexivity] |];
        intros ? ? (-> & ->); cbv beta iota; replace (0 =? -1) with false by reflexivity;
        apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |];
        let PB := fresh "PB" in let PS := fresh "PS" in
        destruct (GzSetparamsRunPf.params_step_blks g2 lv st (fun z ds E => proj1 (XB2 z ds E))) as [PB PS];
        split;
        [ split; cbn [snd];
          [ match goal with |- Permutation (gz_blks ?y) _ =>
              change (gz_blks y) with (gz_blks (GzSetparamsM.params_step g2 lv st)) end;
            rewrite PB; exact P2
          | match goal with |- gz_self ?y = _ =>
              change (gz_self y) with (gz_self (GzSetparamsM.params_step g2 lv st)) end;
            rewrite PS; exact S2 ]
        | cbn [snd];
          match goal with |- gz_mode ?y = _ =>
            change (gz_mode y) with (gz_mode (GzSetparamsM.params_step g2 lv st)) end;
          rewrite GzSetparamsRunPf.params_step_mode, MWg; exact M2 ]
      | eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 0 0)
          with (R1 := fun a k' => (Permutation (gz_blks (snd a)) k' /\ gz_self (snd a) = gz_self g)
                                  /\ gz_mode (snd a) = GZ_WRITE);
          [lia | lia | lia | |];
        [ eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 0 0); [lia | lia | lia | |];
          [ eapply GzRunNoWf.gz_runL_perm_nowf; [exact P2 | |
              apply GzCompRunNoWf.gz_comp_run_bufs_nowf; [exact W2 | exact GzSetparamsRunPf.ZB5 | apply Z.eqb_neq; exact SZ]];
            intros ? ? ? Pk (Wa & Pa & Sa); split; [exact Wa | split; [eapply Permutation_trans; [exact Pa | exact Pk] | exact Sa]]
          | let r2 := fresh "r2" in let g3 := fresh "g3" in let k3 := fresh "k3" in
            let W3 := fresh "W3" in let P3 := fresh "P3" in let S3 := fresh "S3" in
            intros [r2 g3] k3 (W3 & P3 & S3 & _); cbn [snd] in W3, P3, S3; cbv beta iota;
            apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |];
            let XB3 := fresh "XB3" in pose proof W3 as (_ & _ & XB3 & _);
            let M3 := fresh "M3" in pose proof (proj1 (proj1 W3)) as M3;
            destruct (r2 =? -1); cbn [snd];
            [ split; [split; [exact P3 | rewrite S3; exact S2] | exact M3]
            | let PB := fresh "PB" in let PS := fresh "PS" in
              destruct (GzSetparamsRunPf.params_step_blks g3 lv st (fun z ds E => proj1 (XB3 z ds E))) as [PB PS];
              split; [split; [rewrite PB; exact P3 | rewrite PS, S3; exact S2] | rewrite GzSetparamsRunPf.params_step_mode; exact M3] ] ]
        | let r2 := fresh "r2" in let g4 := fresh "g4" in let k4 := fresh "k4" in
          let P4 := fresh "P4" in let S4 := fresh "S4" in let M4 := fresh "M4" in
          intros [r2 g4] k4 ((P4 & S4) & M4); cbn [snd] in P4, S4, M4; cbv beta iota;
          destruct (r2 =? -1);
          apply GzRunNoWf.gz_runL_ret_nowf;
          [lia | lia | split; [split; [exact P4 | exact S4] | rewrite MWg; exact M4]
          | lia | lia | split; [split; [exact P4 | exact S4] | rewrite MWg; exact M4]] ] ] ].

   
  Theorem gzsetparams_run_mode_nowf : gzsetparams_run_mode_stmt_nowf.
  Proof.
    intros g lv st WOK. unfold GzSetparamsM.gzsetparams_m.
    destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0)) || negb (gz_direct g =? 0))
      eqn:C.
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; [split; [apply Permutation_refl | reflexivity] | reflexivity]]. }
    assert (MW : gz_mode g = GZ_WRITE).
    { apply orb_false_iff in C as [C _]. apply orb_false_iff in C as [C _]. apply negb_false_iff, Z.eqb_eq in C. exact C. }
    pose proof (WOK MW) as W. pose proof W as (WK & XA & XB & XC).
    eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 9 9);
      [lia | lia | lia | exact (GzWriteRunNoWf.gz_error_none_runL_nowf ZHooksD.G0 g Z_OK (gz_blks g) XA (Permutation_refl _)) |].
    intros g1 k1 (P1 & E1). subst g1.
    pose proof (GzErrorRun.gz_error_m_wokw g Z_OK None None W) as W1.
    destruct (GzErrorRun.gz_error_m_errmsg g Z_OK None None) as (e & mm & EM & _).
    assert (S1 : gz_self (gz_error_m g Z_OK None None) = gz_self g) by (rewrite EM; reflexivity).
    assert (K1 : gz_skip (gz_error_m g Z_OK None None) = gz_skip g) by (rewrite EM; reflexivity).
    set (g1 := gz_error_m g Z_OK None None) in *.
    pose proof (proj1 (proj1 W1)) as M1.
    destruct ((lv =? gz_level g1) && (st =? gz_strategy g1)).
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; [split; [exact P1 | exact S1] | rewrite MW; exact M1]]. }
    destruct (gz_skip g1 =? 0) eqn:SK.
    - eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 1 1) with (R1 := fun a k => a = (0, g1) /\ k = k1);
        [lia | lia | lia | apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; reflexivity] |].
      intros a k (-> & ->). cbv beta iota. replace (0 =? -1) with false by reflexivity.
      eapply GzRunNoWf.gz_runL_weaken_nowf with (n := if gz_size g1 =? 0 then 0 else 1) (j := 1);
        [destruct (gz_size g1 =? 0); lia | lia | intros a k HR; exact HR |].
      tail_tac_m_nw g g1 k1 lv st W1 P1 S1 MW.
    - pose proof W1 as ((_ & _ & _ & _ & SK1 & _) & _).
      eapply (GzRunNoWf.gz_runLd_bind_nowf (fun r => if gz_size (snd r) =? 0 then 7 else 8)
                (fun r => if gz_size (snd r) =? 0 then 0 else 1) 8 1 9);
        [lia | intros a; destruct (gz_size (snd a) =? 0); lia | |].
      + eapply gz_runLd_perm_nowf with (R := GzWriteRun.wrel g1); [exact P1 | |].
        * intros a k k' Pk (Wa & Pa & Sa). split; [exact Wa | split; [eapply Permutation_trans; [exact Pa | exact Pk] | exact Sa]].
        * apply GzCompRunNoWf.gz_zero_run_fine_nowf; [exact W1 | apply Z.eqb_neq in SK; lia].
      + intros [r1 g2] k2 (W2 & P2 & S2 & _). cbv beta iota. cbn [snd] in W2, P2, S2 |- *.
        assert (S2' : gz_self g2 = gz_self g) by (rewrite S2; exact S1).
        destruct (r1 =? -1).
        * apply GzRunNoWf.gz_runL_ret_nowf; [destruct (gz_size g2 =? 0); lia | lia |
            split; [split; [exact P2 | exact S2'] | rewrite MW; exact (proj1 (proj1 W2))]].
        * tail_tac_m_nw g g2 k2 lv st W2 P2 S2' MW.
  Qed.
End RunPfNoWf.
