(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzErrorS GzRunS GzRunFacts GzPathS
  GzErrorRun StrError GzReadM GzReadFacts GzReadRun GzqS GzWriteRunPf GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState Inflate InflateSync InflateHead InflateInvCall
  InflateResFacts GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadCarS GzReadCarPf GzReadDeadS GzReadDeadPf GzReadRunL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadUiPf GzReadErrdeadPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzReadRunPf.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

 
 
Lemma gz_runLd_conj : forall {A} (n n' : A -> Z) j j' garb (m : GH -> SMG A) own R1 R2,
  GzRunFacts.gz_runLd n j garb m own R1 -> GzRunFacts.gz_runLd n' j' garb m own R2 ->
  GzRunFacts.gz_runLd n j garb m own (fun a k => R1 a k /\ R2 a k).
Proof.
  intros A n n' j j' garb m own R1 R2 H1 H2 gh SW.
  destruct (H1 gh SW) as (a & gh1 & es & E & L & S & C & EV & T & K & Q & P & SW' & R0).
  destruct (H2 gh SW) as (a2 & gh2 & es2 & E2 & L2 & _ & _ & _ & _ & _ & _ & _ & _ & R0').
  rewrite E in E2. injection E2 as <- <-. rewrite L in L2. apply app_inv_tail in L2.
  apply (f_equal (@rev _)) in L2. rewrite !rev_involutive in L2. subst es2.
  exists a, gh1, es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [exact T|]. split; [exact K|]. split; [exact Q|]. split; [exact P|]. split; [exact SW'|]. exact (conj R0 R0').
Qed.

 
Lemma gz_runLd_peak_from : forall {A} N J (n : A -> Z) j garb (m : GH -> SMG A) own R1 R,
  GzRunFacts.gz_runL N J garb m own R1 -> GzRunFacts.gz_runLd n j garb m own R ->
  GzRunFacts.gz_runLd n J garb m own R.
Proof.
  intros A N J n j garb m own R1 R H1 H gh SW.
  destruct (H gh SW) as (a & gh1 & es & E & L & S & C & EV & T & K & Q & P & SW' & R0).
  destruct (H1 gh SW) as (a2 & gh2 & es2 & E2 & L2 & _ & _ & _ & _ & _ & _ & P2 & _ & _).
  rewrite E in E2. injection E2 as <- <-. rewrite L in L2. apply app_inv_tail in L2.
  apply (f_equal (@rev _)) in L2. rewrite !rev_involutive in L2. subst es2.
  exists a, gh1, es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [exact T|]. split; [exact K|]. split; [exact Q|]. split; [exact P2|]. split; [exact SW'|]. exact R0.
Qed.

Lemma notser_ok : forall g, GzReadM.gz_serious g = false -> gz_err g = ZIface.Z_OK \/ gz_err g = ZIface.Z_BUF_ERROR.
Proof.
  intros g S. unfold GzReadM.gz_serious in S.
  destruct (gz_err g =? ZIface.Z_OK) eqn:E0; [left; apply Z.eqb_eq; exact E0|].
  destruct (gz_err g =? ZIface.Z_BUF_ERROR) eqn:E1; [right; apply Z.eqb_eq; exact E1|].
  rewrite ?E0, ?E1 in S. cbn in S. discriminate S.
Qed.

Lemma error_m_how : forall g e msg alloc, gz_how (gz_error_m g e msg alloc) = gz_how g.
Proof.
  intros g e [s|] alloc; cbn [gz_error_m]; [|reflexivity].
  destruct (e =? Z_MEM_ERROR); [reflexivity|]. destruct alloc; reflexivity.
Qed.
Lemma error_m_eof : forall g e msg alloc, gz_eof (gz_error_m g e msg alloc) = gz_eof g.
Proof.
  intros g e [s|] alloc; cbn [gz_error_m]; [|reflexivity].
  destruct (e =? Z_MEM_ERROR); [reflexivity|]. destruct alloc; reflexivity.
Qed.

 
 
Lemma load_pure : forall garb g len gh rc bytes g1 gh',
  GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS garb) g len gh = Prog.MRet ((rc, bytes, g1), gh') ->
  (rc <> -1 -> gz_err g1 = gz_err g /\ (gz_eof g <> 0 -> gz_eof g1 <> 0))
  /\ (rc = -1 -> bytes <> [] -> gz_again g1 = 0 /\ GzReadM.gz_serious g1 = true).
Proof.
  intros garb g len gh rc bytes g1 gh' E.
  pose proof (load_m_err garb g len gh rc bytes g1 gh' E) as (LE1 & LE2).
  unfold GzReadM.gz_load_m in E. cbv zeta in E. unfold ZIface.sbind in E.
  destruct (ZHooksS.gh_set_errno (ZHooksS.hooksS garb) 0 gh) as [[u gh0]| | |];
    cbn [Prog.mbind fst snd] in E; try discriminate E.
  destruct (GzReadM.gz_load_loop (ZHooksS.hooksS garb) (S (Z.to_nat len)) (gz_fd g) len [] gh0)
    as [[[ret bs0] gh2]| | |]; cbn [Prog.mbind fst snd] in E; try discriminate E.
  cbv beta iota in E.
  destruct (ret <? 0).
  - unfold ZIface.sbind in E.
    destruct (ZHooksS.gh_errno (ZHooksS.hooksS garb) gh2) as [[e gh3]| | |]; cbn [Prog.mbind fst snd] in E;
      try discriminate E.
    assert (ERR4 : forall g0 m, ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g0 ZIface.Z_ERRNO m)
                                  (fun g2 => ZIface.sret (-1, bs0, g2)) gh3 = Prog.MRet ((rc, bytes, g1), gh') ->
                    rc = -1 /\ bytes = bs0 /\ exists alloc, g1 = gz_error_m g0 ZIface.Z_ERRNO m alloc).
    { intros g0 m X. unfold ZIface.sbind in X.
      destruct (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g0 ZIface.Z_ERRNO m gh3) as [[g4 gh4]| | |] eqn:EH;
        cbn [Prog.mbind fst snd] in X; try discriminate X.
      unfold ZIface.sret in X. injection X as X1 X2 X3 _. split; [symmetry; exact X1|]. split; [symmetry; exact X2|].
      subst g1. exact (GzReadFacts.gz_error_h_shape _ _ _ _ _ _ _ _ EH). }
    destruct (e =? SysState.EAGAIN); [destruct (negb (length bs0 =? 0)%nat) eqn:LB|].
    + unfold ZIface.sret in E. injection E as E1 _ E3 _. subst rc g1.
      split; [intros _; split; [reflexivity | cbn; tauto] | intros X; discriminate X].
    + destruct (ERR4 _ _ E) as (-> & -> & alloc & ->). split; [intros X; exfalso; exact (X eq_refl)|].
      intros _ NB. exfalso. apply NB. destruct bs0; [reflexivity | cbn in LB; discriminate LB].
    + destruct (ERR4 _ _ E) as (-> & -> & alloc & ->). split; [intros X; exfalso; exact (X eq_refl)|].
      intros _ _. split; [rewrite error_m_again; reflexivity | exact (LE1 eq_refl)].
  - destruct (ret =? 0); unfold ZIface.sret in E; injection E as E1 _ E3 _; subst rc g1;
      (split; [intros _; split; [reflexivity | cbn; intros X; lia] | intros X; discriminate X]).
Qed.

 
Lemma sbind_ret_inv : forall {St A B} (m : ZIface.SM St A) (k : A -> ZIface.SM St B) s b s',
  ZIface.sbind m k s = Prog.MRet (b, s') -> exists a s1, m s = Prog.MRet (a, s1) /\ k a s1 = Prog.MRet (b, s').
Proof.
  intros St A B m k s b s' E. unfold ZIface.sbind in E.
  destruct (m s) as [[a s1]| | |]; cbn [Prog.mbind fst snd] in E; try discriminate E.
  exists a, s1. split; [reflexivity | exact E].
Qed.

Ltac sinv E := let a := fresh "a" in let s := fresh "s" in let M := fresh "M" in let E' := fresh "E" in
  destruct (sbind_ret_inv _ _ _ _ _ E) as (a & s & M & E'); clear E M; cbv beta in E'; rename E' into E.
Ltac alloc_fail E FIN SM :=
  let g4 := fresh "g4" in let gh7 := fresh "gh7" in let EH := fresh "EH" in let E5 := fresh "E5" in
  let alloc := fresh "alloc" in
  sinv E; sinv E;
  destruct (sbind_ret_inv _ _ _ _ _ E) as (g4 & gh7 & EH & E5); clear E; cbv beta in E5;
  unfold ZIface.sret in E5; injection E5 as <- <- _;
  apply FIN; split; [reflexivity|];
  destruct (GzReadFacts.gz_error_h_shape _ _ _ _ _ _ _ _ EH) as (alloc & ->); apply SM.

 
Lemma alloc_pure : forall garb g gh ok g1 gh',
  GzReadM.gz_look_alloc gzerr (ZHooksS.hooksS garb) g gh = Prog.MRet ((ok, g1), gh') ->
  (ok = true -> gz_err g1 = gz_err g /\ gz_again g1 = gz_again g /\ gz_eof g1 = gz_eof g
                /\ (gz_size g <> 0 -> g1 = g) /\ (gz_size g = 0 -> gz_avail_in g1 = 0))
  /\ (ok = false -> GzReadM.gz_serious g1 = true).
Proof.
  intros garb g gh ok g1 gh' E. unfold GzReadM.gz_look_alloc in E.
  destruct (gz_size g =? 0) eqn:S0; cbn [negb] in E.
  2:{ unfold ZIface.sret in E. injection E as <- <- _. apply Z.eqb_neq in S0.
      split; [intros _|intros X; discriminate X]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [intros _; reflexivity | intros X; exfalso; exact (S0 X)]. }
  apply Z.eqb_eq in S0. cbv zeta in E.
  assert (SM : forall g0 alloc, GzReadM.gz_serious (gz_error_m g0 Z_MEM_ERROR (Some GzqS.gz_oom_bytes) alloc) = true).
  { intros g0 alloc. apply serious_of_err. right; left.
    destruct (err_error_m g0 Z_MEM_ERROR (Some GzqS.gz_oom_bytes) alloc) as [X|X]; exact X. }
  assert (FIN : ok = false /\ GzReadM.gz_serious g1 = true ->
                (ok = true -> gz_err g1 = gz_err g /\ gz_again g1 = gz_again g /\ gz_eof g1 = gz_eof g
                   /\ (gz_size g <> 0 -> g1 = g) /\ (gz_size g = 0 -> gz_avail_in g1 = 0))
                /\ (ok = false -> GzReadM.gz_serious g1 = true)).
  { intros (-> & S). split; [intros X; discriminate X | intros _; exact S]. }
  destruct (sbind_ret_inv _ _ _ _ _ E) as (ri & gh2 & _ & E2). clear E. cbv beta in E2.
  destruct (sbind_ret_inv _ _ _ _ _ E2) as (ro & gh3 & _ & E3). clear E2. cbv beta in E3.
  destruct ri as [[bi fi]|]; destruct ro as [[bo fo]|]; cbv iota in E3.
  - destruct (sbind_ret_inv _ _ _ _ _ E3) as ([ost zr] & gh4 & EI & E4). clear E3 EI. cbv beta iota in E4.
    destruct ost as [st|]; cbv iota in E4.
    + unfold ZIface.sret in E4. injection E4 as <- <- _.
      split; [intros _ | intros X; discriminate X]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [intros X; exfalso; exact (X S0) | intros _; reflexivity].
    + alloc_fail E4 FIN SM.
  - alloc_fail E3 FIN SM.
  - alloc_fail E3 FIN SM.
  - alloc_fail E3 FIN SM.
Qed.

 
Lemma reset_pure : forall garb g gh g3 gh', GzReadM.gz_inf_reset (ZHooksS.hooksS garb) g gh = Prog.MRet (g3, gh') ->
  gz_err g3 = gz_err g /\ gz_again g3 = gz_again g /\ gz_eof g3 = gz_eof g /\ gz_avail_in g3 = gz_avail_in g
  /\ gz_have g3 = gz_have g /\ gz_size g3 = gz_size g.
Proof.
  intros garb g gh g3 gh' E. unfold GzReadM.gz_inf_reset in E.
  destruct (gz_strm g) as [|z ds|z st] eqn:ES.
  1,2: unfold ZIface.sret in E; injection E as <- _; repeat split; reflexivity.
  unfold ZIface.sbind in E.
  destruct (InflateSync.inflateResetH_m (ZHooksS.gh_z (ZHooksS.hooksS garb)) st z gh) as [[[[st' z'] rc] gh1]| | |];
    cbn [Prog.mbind fst snd] in E; try discriminate E.
  cbv beta iota in E. unfold ZIface.sret in E. injection E as <- _. repeat split; reflexivity.
Qed.

 
Lemma avail_at_eof : forall garb g gh rc g2 gh',
  GzReadM.gz_avail_m strerr gzerr (ZHooksS.hooksS garb) g gh = Prog.MRet ((rc, g2), gh') -> rc <> -1 ->
  GzReadRun.gz_atE g = true -> g2 = g.
Proof.
  intros garb g gh rc g2 gh' E RC A. destruct (avail_err garb g gh rc g2 gh' E) as (_ & E2).
  destruct (E2 RC) as (_ & NS). apply notser_ok in NS.
  unfold GzReadRun.gz_atE in A. apply andb_true_iff in A. destruct A as (A1 & _).
  assert (EOF : gz_eof g <> 0) by (intros X; rewrite X in A1; cbn in A1; discriminate A1).
  rewrite (GzReadFacts.gz_avail_m_eof strerr _ _ g gh NS EOF) in E. injection E as _ <- _. reflexivity.
Qed.

Lemma atE_parts : forall g, GzReadRun.gz_atE g = true -> gz_eof g <> 0 /\ gz_avail_in g = 0.
Proof.
  intros g A. unfold GzReadRun.gz_atE in A. apply andb_true_iff in A. destruct A as (A1 & A2).
  split; [intros X; rewrite X in A1; cbn in A1; discriminate A1 | apply Z.eqb_eq; exact A2].
Qed.

Lemma wq_of_strm : forall g g', gz_strm g' = gz_strm g -> GzReadRun.gz_wq g -> GzReadRun.gz_wq g'.
Proof. intros g g' T W z st X. apply (W z st). rewrite <- T. exact X. Qed.

 
Definition lookF (g : gzst) (r : Z * gzst) : Prop :=
  (fst r = -1 -> gz_have (snd r) = gz_have g /\ GzReadM.gz_serious (snd r) = true)
  /\ (fst r <> -1 -> gz_err (snd r) = gz_err g)
  /\ (fst r <> -1 -> GzReadM.gz_serious g = true -> gz_again (snd r) = gz_again g /\ gz_avail_in (snd r) = gz_avail_in g)
  /\ (fst r <> -1 -> GzReadRun.gz_atE g = true -> GzReadRun.gz_atE (snd r) = true /\ gz_have (snd r) = gz_have g)
  /\ (fst r <> -1 -> GzReadRun.gz_phi (snd r) <= GzReadRun.gz_phi g).

Ltac commit_inv E ER g3 gh3 :=
  match type of E with Prog.mbind ?X _ = _ => destruct X as [[g3 gh3]| | |] eqn:ER end;
  cbn [Prog.mbind fst snd] in E; try discriminate E; unfold ZIface.sret in E; injection E as <- <- _.

Lemma look_pure : forall (UI2 : GzReadCarS.gz_init2_ui_stmt) garb g gh rc g1 gh',
  (forall x y, 0 <= garb x y < 256) -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  ilt g -> GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g ->
  GzReadM.gz_look_m strerr gzerr (ZHooksS.hooksS garb) g gh = Prog.MRet ((rc, g1), gh') -> lookF g (rc, g1).
Proof.
  intros UI2 garb g gh rc g1 gh' GB W IL RH RW E.
  pose proof IL as (MO & PO & AI & WN & Z0).
  destruct (look_alloc_runLd UI2 garb g GB IL RH RW gh W)
    as ([ok g1a] & gh1 & es & EA & _ & _ & _ & _ & _ & _ & _ & _ & W1 & RLA).
  destruct RLA as ((P1 & IL1 & S1 & PB1 & H1 & HW1 & D1 & J1 & SZ1) & RH1 & RW1). cbn [fst snd] in *.
  pose proof (alloc_pure garb g gh ok g1a gh1 EA) as (AT & AF).
  unfold GzReadM.gz_look_m in E. unfold ZIface.sbind in E.
  match type of E with Prog.mbind ?X _ = _ =>
    assert (EX : X = Prog.MRet ((ok, g1a), gh1)) by exact EA; rewrite EX in E end.
  cbn [Prog.mbind fst snd] in E. cbv beta iota zeta in E.
  destruct ok; cbn [negb] in E.
  2:{ cbv iota in E. unfold ZIface.sret in E. injection E as <- <- _.
      unfold lookF; cbn [fst snd]. split; [intros _; split; [exact H1 | exact (AF eq_refl)]|].
      split; [intros X; exfalso; exact (X eq_refl)|]. split; [intros X; exfalso; exact (X eq_refl)|].
      split; intros X; exfalso; exact (X eq_refl). }
  cbv iota in E.
  destruct (AT eq_refl) as (AE1 & AA1 & AO1 & AS1 & AV1).
  assert (PHA : GzReadRun.gz_phi g1a <= GzReadRun.gz_phi g).
  { destruct (gz_size g =? 0) eqn:SG.
    - apply Z.eqb_eq in SG. destruct (Z0 SG) as (_ & _ & N0). pose proof (phi_range g1a).
      assert (GzReadRun.gz_phi g = 4) by (unfold GzReadRun.gz_phi, GzReadRun.gz_nowin; rewrite SG, N0; reflexivity). lia.
    - apply Z.eqb_neq in SG. rewrite (AS1 SG). lia. }
  assert (AVA : gz_avail_in g1a = gz_avail_in g).
  { destruct (gz_size g =? 0) eqn:SG; [apply Z.eqb_eq in SG; rewrite (AV1 SG); lia
                                     | apply Z.eqb_neq in SG; rewrite (AS1 SG); reflexivity]. }
  assert (ATE : GzReadRun.gz_atE g1a = GzReadRun.gz_atE g) by (unfold GzReadRun.gz_atE; rewrite AO1, AVA; reflexivity).
  assert (SER : GzReadM.gz_serious g1a = GzReadM.gz_serious g) by (unfold GzReadM.gz_serious; rewrite AE1; reflexivity).
  pose proof (proj1 (proj2 RW1)) as WQ1.
   
  assert (AV0 : forall rc2 g2 gh2, GzReadM.gz_avail_m strerr gzerr (ZHooksS.hooksS garb) g1a gh1 = Prog.MRet ((rc2, g2), gh2) ->
            rc2 <> -1 -> gz_err g2 = gz_err g /\ GzReadM.gz_serious g = false
            /\ (GzReadRun.gz_atE g = true -> g2 = g1a)).
  { intros rc2 g2 gh2 ER RC. destruct (avail_err garb g1a gh1 rc2 g2 gh2 ER) as (_ & X). destruct (X RC) as (EE & NS).
    split; [rewrite EE; exact AE1|]. split; [rewrite <- SER; exact NS|].
    intros A. apply (avail_at_eof garb g1a gh1 rc2 g2 gh2 ER RC). rewrite ATE. exact A. }
  destruct ((gz_direct g1a =? -1) || (gz_junk g1a =? 0)) eqn:DJ; cbv iota in E.
  - destruct ((gz_junk g1a =? 0) && (gz_avail_in g1a =? 0)) eqn:JA; cbv iota in E.
    + destruct (gz_avail_runLd2 garb g1a IL1 gh1 W1)
        as ([rc2 g2] & gh2 & es2 & ER & _ & _ & _ & _ & _ & _ & _ & _ & W2 & RAV).
      destruct RAV as (P2 & IL2 & S2 & Z2 & O2 & T2 & I2 & H2 & HW2 & D2 & J2 & PB2). cbn [fst snd] in *.
      match type of E with Prog.mbind ?X _ = _ =>
        assert (EX2 : X = Prog.MRet ((rc2, g2), gh2)) by exact ER; rewrite EX2 in E end.
      cbn [Prog.mbind fst snd] in E. cbv beta iota in E.
      assert (PH2 : GzReadRun.gz_phi g2 = GzReadRun.gz_phi g1a)
        by (unfold GzReadRun.gz_phi, GzReadRun.gz_nowin; rewrite Z2, T2; reflexivity).
      destruct (rc2 =? -1) eqn:R2; cbv iota in E.
      { apply Z.eqb_eq in R2. unfold ZIface.sret in E. injection E as <- <- _.
        unfold lookF; cbn [fst snd]. split; [intros _; split; [rewrite H2; exact H1 | exact (proj1 (avail_err garb g1a gh1 rc2 g2 gh2 ER) R2)]|].
        split; [intros X; exfalso; exact (X eq_refl)|]. split; [intros X; exfalso; exact (X eq_refl)|].
        split; intros X; exfalso; exact (X eq_refl). }
      apply Z.eqb_neq in R2. destruct (AV0 rc2 g2 gh2 ER R2) as (EE & NS & AE).
      destruct (gz_avail_in g2 =? 0) eqn:A2; cbv iota in E.
      * unfold ZIface.sret in E. injection E as <- <- _.
        unfold lookF; cbn [fst snd]. split; [intros X; discriminate X|]. split; [intros _; exact EE|].
        split; [intros _ X; rewrite NS in X; discriminate X|].
        split; [intros _ A; rewrite (AE A), ATE; split; [exact A | exact H1]|]. intros _. lia.
      * commit_inv E ER3 g3 gh3.
        destruct (reset_pure garb g2 gh2 g3 gh3 ER3) as (RE & RA & RO & RV & RHv & RZ).
        assert (NW3 : GzReadRun.gz_nowin g3 = GzReadRun.gz_nowin g2)
          by exact (inf_reset_nowin garb g2 gh2 g3 gh3 (wq_of_strm g1a g2 T2 WQ1) ER3).
        unfold lookF; cbn [fst snd]. split; [intros X; discriminate X|]. split; [intros _; change (gz_err g3 = gz_err g); rewrite RE; exact EE|].
        split; [intros _ X; rewrite NS in X; discriminate X|].
        split; [intros _ A; exfalso; rewrite (AE A) in A2; apply Z.eqb_neq in A2; apply A2;
                apply Z.eqb_eq; apply andb_true_iff in JA; exact (proj2 JA)|].
        intros _. change (GzReadRun.gz_phi g3 <= GzReadRun.gz_phi g).
        unfold GzReadRun.gz_phi at 1. rewrite RZ, NW3. fold (GzReadRun.gz_phi g2). lia.
    + commit_inv E ER3 g3 gh3.
      destruct (reset_pure garb g1a gh1 g3 gh3 ER3) as (RE & RA & RO & RV & RHv & RZ).
      assert (NW3 : GzReadRun.gz_nowin g3 = GzReadRun.gz_nowin g1a)
        by exact (inf_reset_nowin garb g1a gh1 g3 gh3 WQ1 ER3).
      unfold lookF; cbn [fst snd]. split; [intros X; discriminate X|].
      split; [intros _; change (gz_err g3 = gz_err g); rewrite RE; exact AE1|].
      split; [intros _ _; change (gz_again g3 = gz_again g /\ gz_avail_in g3 = gz_avail_in g);
              rewrite RA, RV; split; [exact AA1 | exact AVA]|].
      split; [intros _ A; split; [change (GzReadRun.gz_atE g3 = true); unfold GzReadRun.gz_atE; rewrite RO, RV;
                                 fold (GzReadRun.gz_atE g1a); rewrite ATE; exact A | change (gz_have g3 = gz_have g);
                                 rewrite RHv; exact H1]|].
      intros _. change (GzReadRun.gz_phi g3 <= GzReadRun.gz_phi g).
      unfold GzReadRun.gz_phi at 1. rewrite RZ, NW3. fold (GzReadRun.gz_phi g1a). lia.
  - destruct (gz_avail_runLd2 garb g1a IL1 gh1 W1)
      as ([rc2 g2] & gh2 & es2 & ER & _ & _ & _ & _ & _ & _ & _ & _ & W2 & RAV).
    destruct RAV as (P2 & IL2 & S2 & Z2 & O2 & T2 & I2 & H2 & HW2 & D2 & J2 & PB2). cbn [fst snd] in *.
    match type of E with Prog.mbind ?X _ = _ =>
      assert (EX2 : X = Prog.MRet ((rc2, g2), gh2)) by exact ER; rewrite EX2 in E end.
    cbn [Prog.mbind fst snd] in E. cbv beta iota in E.
    assert (PH2 : GzReadRun.gz_phi g2 = GzReadRun.gz_phi g1a)
      by (unfold GzReadRun.gz_phi, GzReadRun.gz_nowin; rewrite Z2, T2; reflexivity).
    destruct (rc2 =? -1) eqn:R2; cbv iota in E.
    { apply Z.eqb_eq in R2. unfold ZIface.sret in E. injection E as <- <- _.
      unfold lookF; cbn [fst snd]. split; [intros _; split; [rewrite H2; exact H1 | exact (proj1 (avail_err garb g1a gh1 rc2 g2 gh2 ER) R2)]|].
      split; [intros X; exfalso; exact (X eq_refl)|]. split; [intros X; exfalso; exact (X eq_refl)|].
      split; intros X; exfalso; exact (X eq_refl). }
    apply Z.eqb_neq in R2. destruct (AV0 rc2 g2 gh2 ER R2) as (EE & NS & AE).
    assert (NE : GzReadRun.gz_atE g = true -> gz_avail_in g2 = 0).
    { intros A. rewrite (AE A). rewrite <- ATE in A. exact (proj2 (atE_parts g1a A)). }
    destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4))) eqn:B; cbv iota in E.
    { unfold ZIface.sret in E. injection E as <- <- _.
      unfold lookF; cbn [fst snd]. split; [intros X; discriminate X|]. split; [intros _; exact EE|].
      split; [intros _ X; rewrite NS in X; discriminate X|].
      split; [intros _ A; rewrite (AE A), ATE; split; [exact A | exact H1]|]. intros _. lia. }
    assert (NA : GzReadRun.gz_atE g = false).
    { destruct (GzReadRun.gz_atE g) eqn:A; [|reflexivity]. rewrite (NE eq_refl) in B. cbn in B. discriminate B. }
    destruct ((3 <? gz_avail_in g2) && GzReadM.gz_magic4 (GzReadM.gz_in_bytes g2)) eqn:MG; cbv iota in E.
    + commit_inv E ER3 g3 gh3.
      destruct (reset_pure garb g2 gh2 g3 gh3 ER3) as (RE & RA & RO & RV & RHv & RZ).
      assert (NW3 : GzReadRun.gz_nowin g3 = GzReadRun.gz_nowin g2)
        by exact (inf_reset_nowin garb g2 gh2 g3 gh3 (wq_of_strm g1a g2 T2 WQ1) ER3).
      unfold lookF; cbn [fst snd]. split; [intros X; discriminate X|]. split; [intros _; change (gz_err g3 = gz_err g); rewrite RE; exact EE|].
      split; [intros _ X; rewrite NS in X; discriminate X|].
      split; [intros _ A; rewrite NA in A; discriminate A|].
      intros _. change (GzReadRun.gz_phi g3 <= GzReadRun.gz_phi g).
      unfold GzReadRun.gz_phi at 1. rewrite RZ, NW3. fold (GzReadRun.gz_phi g2). lia.
    + unfold ZIface.sret in E. injection E as <- <- _.
      unfold lookF; cbn [fst snd]. split; [intros X; discriminate X|].
      split; [intros _; destruct (gz_out g2) as [[bo oo]|]; exact EE|].
      split; [intros _ X; rewrite NS in X; discriminate X|].
      split; [intros _ A; rewrite NA in A; discriminate A|].
      intros _. destruct (gz_out g2) as [[bo oo]|];
        (change (GzReadRun.gz_phi g2 <= GzReadRun.gz_phi g); lia).
Qed.

 
Lemma load_how : forall garb g len gh rc bytes g1 gh',
  GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS garb) g len gh = Prog.MRet ((rc, bytes, g1), gh') ->
  gz_how g1 = gz_how g.
Proof.
  intros garb g len gh rc bytes g1 gh' E. unfold GzReadM.gz_load_m in E. cbv zeta in E.
  destruct (sbind_ret_inv _ _ _ _ _ E) as (u & gh0 & _ & E1). clear E. cbv beta in E1.
  destruct (sbind_ret_inv _ _ _ _ _ E1) as ([ret bs0] & gh2 & _ & E2). clear E1. cbv beta iota in E2.
  destruct (ret <? 0); cbv iota in E2.
  - destruct (sbind_ret_inv _ _ _ _ _ E2) as (e & gh3 & _ & E3). clear E2. cbv beta in E3.
    destruct (e =? SysState.EAGAIN); cbv iota in E3; [destruct (negb (length bs0 =? 0)%nat); cbv iota in E3|].
    + unfold ZIface.sret in E3. injection E3 as _ _ <- _. reflexivity.
    + destruct (sbind_ret_inv _ _ _ _ _ E3) as (g4 & gh4 & EH & E4). clear E3. cbv beta in E4.
      unfold ZIface.sret in E4. injection E4 as _ _ <- _.
      destruct (GzReadFacts.gz_error_h_shape _ _ _ _ _ _ _ _ EH) as (alloc & ->). rewrite error_m_how. reflexivity.
    + destruct (sbind_ret_inv _ _ _ _ _ E3) as (g4 & gh4 & EH & E4). clear E3. cbv beta in E4.
      unfold ZIface.sret in E4. injection E4 as _ _ <- _.
      destruct (GzReadFacts.gz_error_h_shape _ _ _ _ _ _ _ _ EH) as (alloc & ->). rewrite error_m_how. reflexivity.
  - destruct (ret =? 0); cbv iota in E2; unfold ZIface.sret in E2; injection E2 as _ _ <- _; reflexivity.
Qed.

Lemma avail_how : forall garb g gh rc g1 gh',
  GzReadM.gz_avail_m strerr gzerr (ZHooksS.hooksS garb) g gh = Prog.MRet ((rc, g1), gh') -> gz_how g1 = gz_how g.
Proof.
  intros garb g gh rc g1 gh' E.
  destruct ((gz_err g =? Z_OK) || (gz_err g =? ZIface.Z_BUF_ERROR)) eqn:SER.
  2:{ rewrite (GzReadFacts.gz_avail_m_err strerr _ _ g gh) in E.
      - injection E as _ <- _. reflexivity.
      - intros X. rewrite X in SER. cbn in SER. discriminate SER.
      - intros X. rewrite X in SER. cbn in SER. try rewrite orb_true_r in SER. discriminate SER. }
  assert (OK : gz_err g = ZIface.Z_OK \/ gz_err g = ZIface.Z_BUF_ERROR).
  { apply orb_true_iff in SER. destruct SER as [X|X]; apply Z.eqb_eq in X; [left | right]; exact X. }
  destruct (gz_eof g =? 0) eqn:EOF.
  2:{ apply Z.eqb_neq in EOF. rewrite (GzReadFacts.gz_avail_m_eof strerr _ _ g gh OK EOF) in E.
      injection E as _ <- _. reflexivity. }
  apply Z.eqb_eq in EOF.
  destruct (gz_in g) as [[bi ii]|] eqn:EI.
  2:{ unfold GzReadM.gz_avail_m in E. rewrite SER, EOF, EI in E. cbn in E. injection E as _ <- _. reflexivity. }
  destruct (GzReadFacts.gz_avail_m_load strerr _ (ZHooksS.hooksS garb) g bi ii gh OK EOF EI) as (k & Ek & Hk).
  rewrite Ek in E.
  destruct (GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS garb) (gz_set_in (Some (bi, GzReadFacts.gz_avail_ii g ii)) g)
              (gz_size g - gz_avail_in g) gh) as [[[[rc0 bytes] g1'] gh1]| | |] eqn:EL;
    cbn [Prog.mbind] in E; try discriminate E.
  rewrite Hk in E. injection E as E1 _.
  pose proof (load_how garb _ _ gh rc0 bytes g1' gh1 EL) as LH.
  unfold GzReadFacts.gz_avail_tail in E1.
  destruct (rc0 =? -1); injection E1 as _ <-; (transitivity (gz_how g1'); [reflexivity | exact LH]).
Qed.

Ltac dif := match goal with |- context [if ?b then _ else _] => destruct b end.
Ltac in_errs := cbn [In]; repeat (first [left; reflexivity | right]).

Lemma atE_error_m : forall g e msg alloc, GzReadRun.gz_atE (gz_error_m g e msg alloc) = GzReadRun.gz_atE g.
Proof.
  intros g e msg alloc. destruct (error_m_keep g e msg alloc) as (_ & _ & _ & _ & _ & Ee & Ea).
  unfold GzReadRun.gz_atE. rewrite Ee, Ea. reflexivity.
Qed.

 
Lemma refill_pure : forall garb g gh rc g1 gh',
  (if gz_avail_in g =? 0 then GzReadM.gz_avail_m strerr gzerr (ZHooksS.hooksS garb) g else ZIface.sret (0, g)) gh
    = Prog.MRet ((rc, g1), gh') ->
  gz_how g1 = gz_how g /\ (gz_avail_in g <> 0 -> rc = 0 /\ g1 = g)
  /\ (rc = -1 -> gz_avail_in g1 = 0) /\ (rc <> -1 -> gz_err g1 = gz_err g)
  /\ (GzReadM.gz_serious g = true -> gz_avail_in g = 0 -> rc = -1 /\ g1 = g)
  /\ (GzReadRun.gz_atE g = true -> GzReadM.gz_serious g = false -> rc = 0 /\ g1 = g)
  /\ (rc <> -1 -> gz_avail_in g = 0 -> GzReadM.gz_serious g = false).
Proof.
  intros garb g gh rc g1 gh' E. destruct (gz_avail_in g =? 0) eqn:A0; cbv beta iota in E.
  2:{ unfold ZIface.sret in E. injection E as <- <- _. apply Z.eqb_neq in A0.
      split; [reflexivity|]. split; [intros _; split; reflexivity|]. split; [intros X; discriminate X|].
      split; [intros _; reflexivity|]. split; [intros _ X; exfalso; exact (A0 X)|].
      split; [intros A; exfalso; exact (A0 (proj2 (atE_parts g A)))|]. intros _ X; exfalso; exact (A0 X). }
  apply Z.eqb_eq in A0. destruct (avail_err garb g gh rc g1 gh' E) as (EM1 & EN1).
  split; [exact (avail_how garb g gh rc g1 gh' E)|]. split; [intros X; exfalso; exact (X A0)|].
  split; [intros RC; subst rc; rewrite (avail_m1_avail garb g gh g1 gh' E); exact A0|].
  split; [intros RC; exact (proj1 (EN1 RC))|].
  split.
  { intros S _. assert (ES : gz_err g <> ZIface.Z_OK /\ gz_err g <> ZIface.Z_BUF_ERROR).
    { unfold GzReadM.gz_serious in S. split; intros X; rewrite X in S; cbn in S; discriminate S. }
    rewrite (GzReadFacts.gz_avail_m_err strerr _ _ g gh (proj1 ES) (proj2 ES)) in E.
    injection E as <- <- _. split; reflexivity. }
  split.
  { intros A NS. apply notser_ok in NS. destruct (atE_parts g A) as (EOF & _).
    rewrite (GzReadFacts.gz_avail_m_eof strerr _ _ g gh NS EOF) in E. injection E as <- <- _. split; reflexivity. }
  intros RC _. exact (proj2 (EN1 RC)).
Qed.

Definition rdlD (g : gzst) (had ret : Z) (acc : list Z) (r : Z * list Z * gzst) : Prop :=
  (GzReadM.gz_serious g = true -> GzReadRun.gz_dead g = true \/ gz_avail_in g = 0 -> Z.of_nat (length acc) <= had ->
     snd (fst r) = acc /\ (ret_ok (fst (fst r)) = true -> gz_avail_in (snd r) = 0 \/ (snd r = g /\ fst (fst r) = ret)))
  /\ (GzReadRun.gz_atE g = true -> snd (fst r) = acc /\ GzReadRun.gz_atE (snd r) = true)
  /\ (ret_ok (fst (fst r)) = false -> GzReadM.gz_serious (snd r) = true ->
        GzReadM.gz_serious g = false \/ inflerr (fst (fst r)) = true ->
        gz_again (snd r) = 0 \/ (GzReadRun.gz_dead (snd r) = true /\ gz_how (snd r) = gz_how g)
        \/ gz_avail_in (snd r) = 0)
  /\ (GzReadM.gz_serious g = true -> gz_again (snd r) = gz_again g).

Lemma loopD : forall (D2 : GzReadCarS.gz_inflate_hm_errdead_stmt) garb fuel had ret acc g gh r gh',
  inflerr ret = false ->
  GzReadM.gz_decomp_loop strerr gzerr (ZHooksS.hooksS garb) fuel had ret acc g gh = Prog.MRet (r, gh') ->
  rdlD g had ret acc r.
Proof.
  intros D2 garb fuel. induction fuel as [|f IH]; intros had ret acc g gh r gh' HR E.
  { cbn [GzReadM.gz_decomp_loop] in E. unfold ZIface.sret in E. injection E as <- _.
    unfold rdlD; cbn [fst snd]. split; [intros _ _ _; split; [reflexivity | intros _; right; split; reflexivity]|].
    split; [intros A; split; [reflexivity | exact A]|].
    split; [|intros _; reflexivity].
    intros _ S [NS|IE]; [rewrite S in NS; discriminate NS | rewrite HR in IE; discriminate IE]. }
  cbn [GzReadM.gz_decomp_loop] in E. cbv zeta in E.
  destruct (sbind_ret_inv _ _ _ _ _ E) as ([rc g1] & gh1 & ER & E2). clear E. cbv beta iota in E2.
  destruct (refill_pure garb g gh rc g1 gh1 ER) as (HW & RC0 & RM1 & RE & RSA & RAT & RNS).
  destruct (rc =? -1) eqn:RCm; cbv iota in E2.
  { apply Z.eqb_eq in RCm. unfold ZIface.sret in E2. injection E2 as <- _.
    unfold rdlD; cbn [fst snd].
    split; [intros _ _ _; split; [reflexivity | intros _; left; exact (RM1 RCm)]|].
    split.
    { intros A. split; [reflexivity|]. destruct (GzReadM.gz_serious g) eqn:SG.
      - destruct (RSA ltac:(first [exact SG | reflexivity]) (proj2 (atE_parts g A))) as (_ & ->). exact A.
      - destruct (RAT A ltac:(first [exact SG | reflexivity])) as (X & _). rewrite X in RCm. discriminate RCm. }
    split; [intros _ _ _; right; right; exact (RM1 RCm)|].
    intros S. destruct (Z.eq_dec (gz_avail_in g) 0) as [X|X]; [destruct (RSA S X) as (_ & ->); reflexivity|].
    exfalso. destruct (RC0 X) as (Y & _). rewrite Y in RCm. discriminate RCm. }
  apply Z.eqb_neq in RCm.
   
  assert (NA1 : GzReadRun.gz_atE g = true -> g1 = g).
  { intros A. destruct (GzReadM.gz_serious g) eqn:SG.
    - exfalso. destruct (RSA ltac:(first [exact SG | reflexivity]) (proj2 (atE_parts g A))) as (X & _). exact (RCm X).
    - exact (proj2 (RAT A ltac:(first [exact SG | reflexivity]))). }
  assert (G1 : GzReadM.gz_serious g = true -> g1 = g /\ gz_avail_in g <> 0).
  { intros S. destruct (Z.eq_dec (gz_avail_in g) 0) as [X|X].
    - exfalso. exact (RCm (proj1 (RSA S X))).
    - split; [exact (proj2 (RC0 X)) | exact X]. }
  destruct (gz_avail_in g1 =? 0) eqn:AI1; cbv iota in E2.
  { apply Z.eqb_eq in AI1.
    assert (AG0 : gz_avail_in g = 0).
    { destruct (Z.eq_dec (gz_avail_in g) 0) as [X|X]; [exact X|]. destruct (RC0 X) as (_ & E0). rewrite E0 in AI1.
      exfalso; exact (X AI1). }
    pose proof (RNS RCm AG0) as NSg.
    destruct (gz_again g1 =? 0) eqn:AG1; cbv iota in E2.
    - destruct (sbind_ret_inv _ _ _ _ _ E2) as (g2 & gh2 & EH & E3). clear E2. cbv beta in E3.
      unfold ZIface.sret in E3. injection E3 as <- _.
      destruct (GzReadFacts.gz_error_h_shape _ _ _ _ _ _ _ _ EH) as (alloc & ->).
      match goal with |- context [gz_error_m g1 ?e ?m alloc] =>
        destruct (error_m_keep g1 e m alloc) as (_ & _ & _ & _ & _ & _ & Ea) end.
      unfold rdlD; cbn [fst snd].
      split; [intros S; rewrite NSg in S; discriminate S|].
      split; [intros A; split; [reflexivity|]; rewrite atE_error_m, (NA1 A); exact A|].
      split; [|intros S; rewrite NSg in S; discriminate S].
      intros _ _ _. right; right. rewrite Ea. exact AI1.
    - unfold ZIface.sret in E2. injection E2 as <- _.
      unfold rdlD; cbn [fst snd].
      split; [intros S; rewrite NSg in S; discriminate S|].
      split; [intros A; split; [reflexivity|]; rewrite (NA1 A); exact A|].
      split; [|intros S; rewrite NSg in S; discriminate S].
      intros _ _ _. right; right. exact AI1. }
  apply Z.eqb_neq in AI1.
  assert (NA : GzReadRun.gz_atE g = true -> False).
  { intros A. rewrite (NA1 A) in AI1. exact (AI1 (proj2 (atE_parts g A))). }
  destruct (gz_strm g1) as [|z ds|z st] eqn:ES; cbv iota in E2.
  1,2: unfold ZIface.sret in E2; injection E2 as <- _; unfold rdlD; cbn [fst snd];
       (split; [intros _ _ _; split; [reflexivity | intros X; cbn in X; discriminate X]|]);
       (split; [intros A; exfalso; exact (NA A)|]);
       (split; [|intros S; rewrite (proj1 (G1 S)); reflexivity]);
       intros _ _ _; right; left; split; [unfold GzReadRun.gz_dead; rewrite ES; reflexivity | exact HW].
  destruct (sbind_ret_inv _ _ _ _ _ E2) as ([[st' zr] hd'] & gh2 & EIH & E3). clear E2. cbv beta iota zeta in E3.
  pose proof (D2 _ _ _ _ _ _ _ _ _ _ _ EIH) as D2f.
  assert (D1f : GzReadCarS.deadst st = true -> Z.of_nat (length acc) <= had ->
                ZIface.zr_output zr = [] /\
                In (ZIface.zr_rc zr) [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT]).
  { intros DS HA. assert (ROOM : 0 <= ZIface.zc_avail_out
                                      (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z))
      by (cbn [ZIface.zc_avail_out]; lia).
    destruct (GzReadDeadPf.gz_inflate_hm_deadR _ _ _ _ _ _ _ _ _ _ _ DS ROOM EIH) as (O & _ & IN).
    exact (conj O IN). }
   
  assert (DD : GzReadM.gz_serious g = true -> GzReadRun.gz_dead g = true \/ gz_avail_in g = 0 ->
               Z.of_nat (length acc) <= had ->
               ZIface.zr_output zr = [] /\
               In (ZIface.zr_rc zr) [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT]).
  { intros S DA HA. destruct (G1 S) as (E1 & AN). destruct DA as [DG|AZ]; [|exfalso; exact (AN AZ)].
    apply D1f; [|exact HA]. rewrite <- E1 in DG. unfold GzReadRun.gz_dead in DG. rewrite ES in DG. exact DG. }
  match type of E3 with context [if 0 <? ?L then gz_set_junk 0 ?G else ?G] =>
    remember (if 0 <? L then gz_set_junk 0 G else G) as g2 eqn:EG2 end.
  assert (EE2 : gz_err g2 = gz_err g1) by (rewrite EG2; dif; reflexivity).
  assert (HW2 : gz_how g2 = gz_how g1) by (rewrite EG2; dif; reflexivity).
  assert (T2 : gz_strm g2 = GzInf (ZIface.zr_strm zr) st') by (rewrite EG2; dif; reflexivity).
  assert (AG2 : gz_again g2 = gz_again g1) by (rewrite EG2; dif; reflexivity).
  assert (AGg : GzReadM.gz_serious g = true -> gz_again g2 = gz_again g)
    by (intros S; rewrite AG2, (proj1 (G1 S)); reflexivity).
  assert (SER : GzReadM.gz_serious g2 = GzReadM.gz_serious g)
    by (unfold GzReadM.gz_serious; rewrite EE2, (RE RCm); reflexivity).
  assert (ERRX : forall e m a, In (ZIface.zr_rc zr)
                   [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT] ->
            GzReadRun.gz_dead (gz_error_m g2 e m a) = true /\ gz_how (gz_error_m g2 e m a) = gz_how g).
  { intros e m a IN. destruct (error_m_keep g2 e m a) as (_ & _ & Et & _ & _ & _ & _).
    split; [unfold GzReadRun.gz_dead; rewrite Et, T2; exact (D2f IN) | rewrite error_m_how, HW2; exact HW]. }
  assert (OUT : GzReadM.gz_serious g = true ->GzReadRun.gz_dead g = true \/ gz_avail_in g = 0 ->
            Z.of_nat (length acc) <= had -> acc ++ ZIface.zr_output zr = acc).
  { intros S DA HA. rewrite (proj1 (DD S DA HA)). apply app_nil_r. }
  clear EG2.
   
  assert (EMSG : forall e m rc0, In (ZIface.zr_rc zr)
                    [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT] ->
            ret_ok rc0 = false -> rc0 = ZIface.zr_rc zr ->
            ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g2 e m)
              (fun g3 => ZIface.sret (rc0, acc ++ ZIface.zr_output zr, g3)) gh2 = Prog.MRet (r, gh') ->
            rdlD g had ret acc r).
  { intros e m rc0 IN NOK -> X. destruct (sbind_ret_inv _ _ _ _ _ X) as (g3 & gh3 & EH & X2). cbv beta in X2.
    unfold ZIface.sret in X2. injection X2 as <- _.
    destruct (GzReadFacts.gz_error_h_shape _ _ _ _ _ _ _ _ EH) as (alloc & ->).
    unfold rdlD; cbn [fst snd]. rewrite NOK.
    split; [intros S DA HA; split; [exact (OUT S DA HA) | intros Y; discriminate Y]|].
    split; [intros A; exfalso; exact (NA A)|].
    split; [|intros S; rewrite error_m_again; exact (AGg S)].
    intros _ _ _. right; left. exact (ERRX e m alloc IN). }
  match type of E3 with (if ?b then _ else _) _ = _ => destruct b eqn:B1 end; cbv iota in E3.
  { assert (IN : In (ZIface.zr_rc zr) [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT])
      by (apply orb_true_iff in B1; destruct B1 as [X|X]; apply Z.eqb_eq in X; rewrite X; in_errs).
    assert (NOK : ret_ok (ZIface.zr_rc zr) = false)
      by (apply orb_true_iff in B1; destruct B1 as [X|X]; apply Z.eqb_eq in X; rewrite X; reflexivity).
    exact (EMSG _ _ _ IN NOK eq_refl E3). }
  match type of E3 with (if ?b then _ else _) _ = _ => destruct b eqn:B2 end; cbv iota in E3.
  { apply Z.eqb_eq in B2.
    assert (IN : In (ZIface.zr_rc zr) [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT])
      by (rewrite B2; in_errs).
    assert (NOK : ret_ok (ZIface.zr_rc zr) = false) by (rewrite B2; reflexivity).
    exact (EMSG _ _ _ IN NOK eq_refl E3). }
  match type of E3 with (if ?b then _ else _) _ = _ => destruct b eqn:B3 end; cbv iota in E3.
  { apply Z.eqb_eq in B3.
    assert (IN : In (ZIface.zr_rc zr) [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT])
      by (rewrite B3; in_errs).
    assert (NOK : ret_ok (ZIface.zr_rc zr) = false) by (rewrite B3; reflexivity).
    match type of E3 with (if ?b then _ else _) _ = _ => destruct b eqn:J1 end; cbv iota in E3.
    - unfold ZIface.sret in E3. injection E3 as <- _.
      unfold rdlD; cbn [fst snd].
      split; [intros S DA HA; split; [exact (OUT S DA HA) | intros _; left; reflexivity]|].
      split; [intros A; exfalso; exact (NA A)|].
      split; [intros X; cbn in X; discriminate X | intros S; exact (AGg S)].
    - exact (EMSG _ _ _ IN NOK eq_refl E3). }
   
  assert (NDD : GzReadM.gz_serious g = true -> GzReadRun.gz_dead g = true \/ gz_avail_in g = 0 ->
                Z.of_nat (length acc) <= had -> False).
  { intros S DA HA. exact (in_errs_b _ (proj2 (DD S DA HA)) B1 B2 B3). }
  assert (IEf : inflerr (ZIface.zr_rc zr) = false) by (unfold inflerr; rewrite B1, B2, B3; reflexivity).
  match type of E3 with (if ?b then _ else _) _ = _ => destruct b eqn:B4 end; cbv iota in E3.
  { unfold ZIface.sret in E3. injection E3 as <- _.
    unfold rdlD; cbn [fst snd].
    split; [intros S DA HA; exfalso; exact (NDD S DA HA)|].
    split; [intros A; exfalso; exact (NA A)|].
    split; [|intros S; exact (AGg S)].
    intros _ S [NS|IE]; [rewrite SER in S; rewrite S in NS; discriminate NS | rewrite IEf in IE; discriminate IE]. }
  destruct (IH had (ZIface.zr_rc zr) (acc ++ ZIface.zr_output zr) g2 gh2 r gh' IEf E3) as (_ & _ & Y3 & Y4).
  unfold rdlD.
  split; [intros S DA HA; exfalso; exact (NDD S DA HA)|].
  split; [intros A; exfalso; exact (NA A)|].
  split; [|intros S; rewrite (Y4 (eq_trans SER S)), (AGg S); reflexivity].
  intros OK S X. rewrite SER in Y3. destruct (Y3 OK S X) as [Y|[(Y & Yh)|Y]]; [left; exact Y | | right; right; exact Y].
  right; left. split; [exact Y | rewrite Yh, HW2; exact HW].
Qed.

 
Ltac hb H := first [exact H | reflexivity].

Lemma mpL_range : forall g, 0 <= GzReadRunL.gz_mpL g <= 2.
Proof.
  intros g. unfold GzReadRunL.gz_mpL.
  destruct (GzReadM.gz_serious g); [destruct (gz_again g =? 0); [|destruct (_ || _)] | destruct (GzReadRun.gz_atE g)];
    cbv iota; lia.
Qed.

Lemma mpL_pos : forall g, (GzReadM.gz_serious g = true -> gz_again g <> 0) -> 1 <= GzReadRunL.gz_mpL g.
Proof.
  intros g H. unfold GzReadRunL.gz_mpL. destruct (GzReadM.gz_serious g) eqn:S.
  - assert (A : (gz_again g =? 0) = false) by (apply Z.eqb_neq; exact (H ltac:(hb S))). rewrite A.
    cbv iota. destruct (_ || _); cbv iota; lia.
  - destruct (GzReadRun.gz_atE g); cbv iota; lia.
Qed.

Lemma mpL_atE : forall g, GzReadRun.gz_atE g = true -> GzReadRunL.gz_mpL g <= 1.
Proof.
  intros g A. pose proof (proj2 (atE_parts g A)) as A0. unfold GzReadRunL.gz_mpL. rewrite A, A0.
  change (0 =? 0) with true. rewrite orb_true_r.
  destruct (GzReadM.gz_serious g); [destruct (gz_again g =? 0)|]; cbv iota; lia.
Qed.

Lemma mpL_ser_le1 : forall g, GzReadM.gz_serious g = true ->
  gz_again g = 0 \/ (GzReadRun.gz_dead g = true /\ gz_how g <> LOOK) \/ gz_avail_in g = 0 ->
  GzReadRunL.gz_mpL g <= 1.
Proof.
  intros g S H. unfold GzReadRunL.gz_mpL. rewrite S.
  destruct (gz_again g =? 0) eqn:AE; cbv iota; [lia|].
  destruct H as [A|[(D & HL)|A0]].
  - apply Z.eqb_neq in AE. exfalso. exact (AE A).
  - rewrite D. assert (HL' : (gz_how g =? LOOK) = false) by (apply Z.eqb_neq; exact HL). rewrite HL'.
    cbn [negb andb orb]. lia.
  - rewrite A0. change (0 =? 0) with true. rewrite orb_true_r. cbv iota. lia.
Qed.

Lemma mpL_two : forall g,
  (GzReadM.gz_serious g = true -> gz_again g <> 0 /\ GzReadRun.gz_dead g = false /\ gz_avail_in g <> 0) ->
  GzReadRun.gz_atE g = false -> GzReadRunL.gz_mpL g = 2.
Proof.
  intros g H A. unfold GzReadRunL.gz_mpL. destruct (GzReadM.gz_serious g) eqn:S.
  - destruct (H ltac:(hb S)) as (A1 & D & A0).
    apply Z.eqb_neq in A1. apply Z.eqb_neq in A0. rewrite A1, D, A0. reflexivity.
  - rewrite A. reflexivity.
Qed.

Lemma mpL_look : forall g rc g1, lookF g (rc, g1) -> rc <> -1 -> gz_how g = LOOK ->
  GzReadRunL.gz_mpL g1 <= GzReadRunL.gz_mpL g.
Proof.
  intros g rc g1 (_ & L2 & L3 & L4 & _) RC HL. cbn [fst snd] in L2, L3, L4.
  specialize (L2 RC).
  assert (SE : GzReadM.gz_serious g1 = GzReadM.gz_serious g) by (unfold GzReadM.gz_serious; rewrite L2; reflexivity).
  unfold GzReadRunL.gz_mpL. rewrite SE. destruct (GzReadM.gz_serious g) eqn:S.
  - destruct (L3 RC ltac:(hb S)) as (A1 & A2). rewrite A1, A2.
    rewrite HL. change (LOOK =? LOOK) with true. cbn [negb]. rewrite andb_false_r. cbn [orb].
    destruct (gz_again g =? 0); cbv iota; [lia|].
    destruct (gz_avail_in g =? 0); cbv iota; [rewrite orb_true_r; cbv iota; lia|].
    destruct (_ || _); cbv iota; lia.
  - destruct (GzReadRun.gz_atE g) eqn:A.
    + destruct (L4 RC ltac:(hb A)) as (A1 & _). rewrite A1. cbv iota. lia.
    + destruct (GzReadRun.gz_atE g1); cbv iota; lia.
Qed.

Lemma mpL_core : forall g g1, GzReadM.gz_serious g1 = GzReadM.gz_serious g -> gz_strm g1 = gz_strm g ->
  gz_how g1 = gz_how g -> gz_avail_in g1 = gz_avail_in g -> (gz_eof g <> 0 -> gz_eof g1 <> 0) ->
  (GzReadM.gz_serious g = true -> gz_again g <> 0) -> GzReadRunL.gz_mpL g1 <= GzReadRunL.gz_mpL g.
Proof.
  intros g g1 SE ST HW AV EO AG. unfold GzReadRunL.gz_mpL.
  assert (DE : GzReadRun.gz_dead g1 = GzReadRun.gz_dead g) by (unfold GzReadRun.gz_dead; rewrite ST; reflexivity).
  rewrite SE, DE, HW, AV. destruct (GzReadM.gz_serious g) eqn:S.
  - assert (A : (gz_again g =? 0) = false) by (apply Z.eqb_neq; exact (AG ltac:(hb S))).
    rewrite A. cbv iota. destruct (_ || _); destruct (gz_again g1 =? 0); cbv iota; lia.
  - destruct (GzReadRun.gz_atE g) eqn:A.
    + assert (A1 : GzReadRun.gz_atE g1 = true).
      { destruct (atE_parts g A) as (E1 & A0). unfold GzReadRun.gz_atE. rewrite AV, A0.
        destruct (gz_eof g1 =? 0) eqn:X; [apply Z.eqb_eq in X; exfalso; exact (EO E1 X) | reflexivity]. }
      rewrite A1. cbv iota. lia.
    + destruct (GzReadRun.gz_atE g1); cbv iota; lia.
Qed.

Lemma chg_range : forall g, 0 <= GzReadRun.gz_chg g <= 1.
Proof. intros g. unfold GzReadRun.gz_chg. destruct (_ && _ && _); cbv iota; lia. Qed.
Lemma chg_notE : forall g, GzReadRun.gz_atE g = false -> GzReadRun.gz_chg g = 0.
Proof. intros g A. unfold GzReadRun.gz_chg. rewrite A, andb_false_r. reflexivity. Qed.
Lemma chg_one : forall g, GzReadM.gz_serious g = false -> GzReadRun.gz_atE g = true -> gz_how g = GZIP ->
  GzReadRun.gz_chg g = 1.
Proof. intros g S A H. unfold GzReadRun.gz_chg. rewrite S, A, H. reflexivity. Qed.

Lemma exitR_exit : forall (g' : gzst), gz_have g' = 0 -> GzReadRun.gz_exitR (-1, g') = true.
Proof. intros g' H. unfold GzReadRun.gz_exitR. cbn [fst snd]. rewrite H. reflexivity. Qed.
Lemma exitR_ok : forall rc (g' : gzst), rc <> -1 -> GzReadRun.gz_exitR (rc, g') = false.
Proof. intros rc g' H. unfold GzReadRun.gz_exitR. cbn [fst]. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.
Lemma nL_exit : forall g g', gz_have g' = 0 -> GzReadRunL.gz_fetch_nL g (-1, g') = GzReadRunL.gz_psiL g.
Proof. intros g g' H. unfold GzReadRunL.gz_fetch_nL. rewrite (exitR_exit g' H). reflexivity. Qed.
Lemma nL_m1 : forall g g', gz_have g' <> 0 ->
  GzReadRunL.gz_fetch_nL g (-1, g') = GzReadRunL.gz_psiL g - GzReadRunL.gz_psiL g' + GzReadRun.gz_chg g.
Proof.
  intros g g' H. unfold GzReadRunL.gz_fetch_nL, GzReadRun.gz_exitR. cbn [fst snd]. apply Z.eqb_neq in H. rewrite H.
  reflexivity.
Qed.
Lemma nL_ok : forall g rc g', rc <> -1 ->
  GzReadRunL.gz_fetch_nL g (rc, g') = GzReadRunL.gz_psiL g - GzReadRunL.gz_psiL g' + GzReadRun.gz_chg g.
Proof. intros g rc g' H. unfold GzReadRunL.gz_fetch_nL. rewrite (exitR_ok rc g' H). reflexivity. Qed.
Lemma nS_m1 : forall g g', GzReadRun.gz_fetch_nS g (-1, g') = GzReadRun.gz_phi g + 1.
Proof. reflexivity. Qed.
Lemma nS_ok : forall g rc g', rc <> -1 -> GzReadRun.gz_fetch_nS g (rc, g') = GzReadRun.gz_phi g - GzReadRun.gz_phi g'.
Proof.
  intros g rc g' H. unfold GzReadRun.gz_fetch_nS. cbn [fst snd]. apply Z.eqb_neq in H. rewrite H. reflexivity.
Qed.

Lemma cont_parts : forall g, (gz_have g =? 0) && ((gz_eof g =? 0) || (0 <? gz_avail_in g)) = true ->
  gz_have g = 0 /\ GzReadRun.gz_atE g = false.
Proof.
  intros g AG. apply andb_true_iff in AG. destruct AG as [H AG]. split; [apply Z.eqb_eq; exact H|].
  unfold GzReadRun.gz_atE. apply orb_true_iff in AG. destruct AG as [AG | AG].
  - rewrite AG. reflexivity.
  - apply Z.ltb_lt in AG. destruct (negb (gz_eof g =? 0)); [|reflexivity]. cbn. apply Z.eqb_neq. lia.
Qed.

 
Definition nOL (g : gzst) (r : Z * list Z * gzst) : Z := GzReadRunL.gz_fetch_nL g (fst (fst r), snd r).
Lemma nOL_val : forall g rc (b : list Z) g', nOL g (rc, b, g') = GzReadRunL.gz_fetch_nL g (rc, g').
Proof. reflexivity. Qed.
Definition nOS (g : gzst) (r : Z * list Z * gzst) : Z := GzReadRun.gz_fetch_nS g (fst (fst r), snd r).
Lemma nOS_val : forall g rc (b : list Z) g', nOS g (rc, b, g') = GzReadRun.gz_fetch_nS g (rc, g').
Proof. reflexivity. Qed.

Definition RdL (g : gzst) (r : Z * list Z * gzst) (kept : list N) : Prop :=
  GzReadRun.rrelW g r kept
  /\ (GzReadRun.gz_exitR (fst (fst r), snd r) = false -> GzReadRunL.gz_psiL (snd r) <= GzReadRunL.gz_psiL g)
  /\ (GzReadRun.gz_atE g = true -> gz_have (snd r) = 0)
  /\ (fst (fst r) <> -1 -> GzReadM.gz_serious (snd r) = true ->
        GzReadM.gz_serious g = true \/ (gz_err (snd r) = Z_MEM_ERROR /\ GzReadRun.gz_atE (snd r) = true))
  /\ (fst (fst r) <> -1 -> gz_have (snd r) = 0 -> GzReadRun.gz_atE (snd r) = false ->
        GzReadRun.gz_atE g = false /\ GzReadM.gz_serious (snd r) = GzReadM.gz_serious g
        /\ (GzReadM.gz_serious (snd r) = true -> gz_again (snd r) <> 0)).
Definition RdS (g : gzst) (r : Z * list Z * gzst) (kept : list N) : Prop :=
  GzReadRun.rrelW g r kept /\ ((fst (fst r) =? -1) = false -> GzReadRun.gz_phi (snd r) <= GzReadRun.gz_phi g)
  /\ GzReadM.gz_serious (snd r) = true.
Lemma RdL_perm : forall g a k k', Permutation k k' -> RdL g a k -> RdL g a k'.
Proof. intros g a k k' Pk (W & X). exact (conj (rrelW_perm g a k k' Pk W) X). Qed.
Lemma RdS_perm : forall g a k k', Permutation k k' -> RdS g a k -> RdS g a k'.
Proof. intros g a k k' Pk (W & X). exact (conj (rrelW_perm g a k k' Pk W) X). Qed.

Lemma decomp_outL : forall (UIH : GzReadCarS.gz_inflate_hm_ui_stmt) (D2 : GzReadCarS.gz_inflate_hm_errdead_stmt) garb f g,
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> gz_how g = GZIP -> gz_have g = 0 ->
  (GzReadM.gz_serious g = true -> gz_again g <> 0) ->
  GzRunFacts.gz_runLd (nOL g) 2 garb
    (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToOut (2 * gz_size g)) (gz_blks g) (RdL g).
Proof.
  intros UIH D2 garb f g (RH & MO) RW HG H0 AG.
  pose proof (size_pos_gzip g RH HG) as SZ.
  assert (D : dinv g) by exact (conj (conj RH MO) (conj SZ RW)).
  pose proof RH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R15 & _).
  unfold GzReadFuel.rd_decomp, GzReadM.gz_decomp_m.
  eapply (gz_runLd_bindS (n_dlR g) (nOL g) 2 0 2 garb); [lia | lia | |].
  { apply gz_runLd_eqP with (P := fun r => rdlD g (2 * gz_size g) Z_OK [] r).
    - apply decomp_loop_runLP; [exact UIH | exact D2 | exact D | lia | lia].
    - intros gh r gh' _ E. eapply (loopD D2 garb _ _ _ _ g gh r gh'); [reflexivity | exact E]. }
  intros [[ret bytes] g1] kept ((DL0 & XX) & DL). pose proof DL0 as (D1 & P1 & S1 & L1 & H1 & NW & Z1).
  cbn [fst snd] in D1, P1, S1, L1, H1, NW, Z1.
  cbv beta iota zeta.
  pose proof D1 as ((RH1 & MO1) & SZ1 & RW1).
  pose proof RH1 as (_ & _ & R3' & _).
  destruct R3' as [(Z0 & _) | (_ & bi & ii & bo & oo & EI & LI & EO & LO)]; [lia|].
  rewrite EO. cbv iota.
  set (g2 := gz_set_x (Z.of_nat (length bytes)) 0 (gz_pos g1) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1)).
  assert (RX : GzReadM.gz_rhinv g2) by (apply rhinv_out_x; [exact RH1 | exact SZ1 | exact EO | lia]).
  assert (PB : Permutation (gz_blks g2) kept).
  { unfold g2. rewrite (blks_cong g1); [exact P1 | reflexivity | reflexivity | reflexivity | cbn; rewrite EO; reflexivity
                                       | reflexivity | reflexivity]. }
  pose proof DL as (DL1 & DL2 & DL3 & DL4). cbn [fst snd] in DL1, DL2, DL3, DL4.
  pose proof XX as (X1 & X2 & X3 & X4). cbn [fst snd] in X1, X2, X3, X4.
  pose proof (nowin_range g) as NR0. pose proof (nowin_range g1) as NR1.
  pose proof (msgR_range g (ret, bytes, g1)) as MR. pose proof (phi_nowin g) as PH0.
  pose proof (mpL_range g) as ML0. pose proof (mpL_pos g AG) as MP. pose proof (chg_range g) as CR.
  assert (PSI1 : GzReadRun.gz_phi g1 = GzReadRun.gz_phi g - GzReadRun.gz_nowin g + GzReadRun.gz_nowin g1)
    by (unfold GzReadRun.gz_phi; rewrite Z1; lia).
  assert (HA0 : Z.of_nat (length (@nil Z)) <= 2 * gz_size g) by (cbn; lia).
   
  assert (M2 : bytes <> [] -> GzReadRunL.gz_mpL g = 2).
  { intros NB. apply mpL_two.
    - intros S. split; [exact (AG S)|].
      destruct (GzReadRun.gz_dead g) eqn:DG.
      + exfalso. apply NB. exact (proj1 (DL1 S ltac:(first [left; exact DG | left; reflexivity]) HA0)).
      + split; [reflexivity|]. intros A0. apply NB. exact (proj1 (DL1 S (or_intror A0) HA0)).
    - destruct (GzReadRun.gz_atE g) eqn:A; [|reflexivity]. exfalso. apply NB. exact (proj1 (DL2 ltac:(hb A))). }
  assert (TAIL : forall g3 rc,
    GzReadRun.gz_rhinvE g3 -> Permutation (gz_blks g3) kept -> gz_self g3 = gz_self g -> GzReadRun.gz_rdW g3 ->
    gz_err g3 = gz_err g1 -> gz_again g3 = gz_again g1 -> gz_strm g3 = gz_strm g1 -> gz_avail_in g3 = gz_avail_in g1 ->
    gz_eof g3 = gz_eof g1 -> gz_size g3 = gz_size g1 -> gz_have g3 = Z.of_nat (length bytes) ->
    (gz_how g3 = gz_how g1 \/ ret = ZIface.Z_STREAM_END) ->
    (rc = 0 \/ rc = -1) -> (rc = -1 <-> ret_ok ret = false) ->
    0 <= GzReadRunL.gz_fetch_nL g (rc, g3) - n_dlR g (ret, bytes, g1) /\ RdL g (rc, bytes, g3) kept).
  { intros g3 rc RE3 P3 S3 W3 Er Ea Es Eav Eeo Esz Eh HW3 RC RCok.
    assert (SE3 : GzReadM.gz_serious g3 = GzReadM.gz_serious g1) by (unfold GzReadM.gz_serious; rewrite Er; reflexivity).
    assert (AT3 : GzReadRun.gz_atE g3 = GzReadRun.gz_atE g1) by (unfold GzReadRun.gz_atE; rewrite Eeo, Eav; reflexivity).
    assert (PH3 : GzReadRun.gz_phi g3 = GzReadRun.gz_phi g1)
      by (unfold GzReadRun.gz_phi, GzReadRun.gz_nowin; rewrite Esz, Es; reflexivity).
    assert (DE3 : GzReadRun.gz_dead g3 = GzReadRun.gz_dead g1) by (unfold GzReadRun.gz_dead; rewrite Es; reflexivity).
    pose proof (mpL_range g3) as ML3.
    assert (ND : n_dlR g (ret, bytes, g1) = GzReadRun.gz_nowin g - GzReadRun.gz_nowin g1 + msgR g (ret, bytes, g1))
      by reflexivity.
    assert (RW3 : GzReadRun.rrelW g (rc, bytes, g3) kept) by exact (conj (conj RE3 (conj P3 S3)) W3).
    destruct (ret_ok ret) eqn:OK.
    -  
      assert (R0 : rc <> -1) by (intros X; apply RCok in X; try rewrite OK in X; discriminate X).
      rewrite (nL_ok g rc g3 R0).
      assert (KEY : msgR g (ret, bytes, g1) + GzReadRunL.gz_mpL g3 <= GzReadRunL.gz_mpL g + GzReadRun.gz_chg g
                    /\ GzReadRunL.gz_mpL g3 <= GzReadRunL.gz_mpL g).
      { destruct (GzReadM.gz_serious g) eqn:SG.
        - assert (S1' : GzReadM.gz_serious g1 = true) by exact (X4 ltac:(hb SG)).
          assert (M0 : msgR g (ret, bytes, g1) = 0) by exact (okf_serious g (ret, bytes, g1) SG OK XX).
          rewrite M0.
          destruct (GzReadRun.gz_dead g || (gz_avail_in g =? 0)) eqn:DA.
          + assert (DA' : GzReadRun.gz_dead g = true \/ gz_avail_in g = 0)
              by (apply orb_true_iff in DA; destruct DA as [X|X]; [left; exact X | right; apply Z.eqb_eq; exact X]).
            destruct (DL1 ltac:(hb SG) DA' HA0) as (_ & Y). destruct (Y ltac:(hb OK)) as [A0 | (E1 & ER)].
            * assert (M3 : GzReadRunL.gz_mpL g3 <= 1)
                by (apply mpL_ser_le1; [rewrite SE3; exact S1' | right; right; rewrite Eav; exact A0]).
              lia.
            * assert (HW3' : gz_how g3 = gz_how g1).
              { destruct HW3 as [X|X]; [exact X|]. exfalso. rewrite ER in X. cbv in X. discriminate X. }
              assert (M3 : GzReadRunL.gz_mpL g3 <= GzReadRunL.gz_mpL g).
              { apply mpL_core; [rewrite SE3, E1; reflexivity | rewrite Es, E1; reflexivity | rewrite HW3', E1; reflexivity
                                 | rewrite Eav, E1; reflexivity | rewrite Eeo, E1; intros X; exact X
                                 | intros X; exact (AG ltac:(hb X))]. }
              lia.
          + assert (DA' : GzReadRun.gz_dead g = false /\ gz_avail_in g <> 0).
            { apply orb_false_iff in DA. destruct DA as (X & Y). split; [exact X | apply Z.eqb_neq; exact Y]. }
            assert (M2' : GzReadRunL.gz_mpL g = 2).
            { apply mpL_two; [intros _; split; [exact (AG ltac:(hb SG)) | exact DA'] |].
              unfold GzReadRun.gz_atE. destruct DA' as (_ & Y). apply Z.eqb_neq in Y. rewrite Y. apply andb_false_r. }
            lia.
        - destruct (GzReadRun.gz_atE g) eqn:A.
          + destruct (DL2 ltac:(hb A)) as (_ & A1).
            assert (MG : GzReadRunL.gz_mpL g = 1) by (unfold GzReadRunL.gz_mpL; rewrite SG, A; reflexivity).
            assert (CG : GzReadRun.gz_chg g = 1) by exact (chg_one g SG A HG).
            assert (M3 : GzReadRunL.gz_mpL g3 <= 1)
              by (apply mpL_atE; first [exact (eq_trans AT3 A1) | exact AT3]).
            lia.
          + assert (MG : GzReadRunL.gz_mpL g = 2) by (unfold GzReadRunL.gz_mpL; rewrite SG, A; reflexivity).
            destruct (GzReadRun.gz_atE g1) eqn:A1.
            * assert (M3 : GzReadRunL.gz_mpL g3 <= 1)
                by (apply mpL_atE; first [exact (eq_trans AT3 A1) | exact AT3]).
              lia.
            * assert (M0 : msgR g (ret, bytes, g1) = 0)
                by (unfold msgR; cbn [fst snd]; rewrite OK, A1, andb_false_r; reflexivity).
              lia. }
      split; [rewrite ND; unfold GzReadRunL.gz_psiL; rewrite PH3; lia|].
      unfold RdL; cbn [fst snd].
      split; [exact RW3|].
      split; [intros _; unfold GzReadRunL.gz_psiL; rewrite PH3; lia|].
      split; [intros A; rewrite Eh; destruct (DL2 A) as (Bn & _); rewrite Bn; reflexivity|].
      split.
      { intros _ S3'. rewrite SE3 in S3'. destruct (X1 ltac:(hb OK)) as [Y|(Y1 & Y2 & Y3 & Y4)];
          [left; rewrite <- Y; exact S3' |].
        right. split; [rewrite Er; exact Y4 | rewrite AT3; exact Y3]. }
      intros _ Hh A3. rewrite AT3 in A3.
      assert (AE : GzReadRun.gz_atE g = false).
      { destruct (GzReadRun.gz_atE g) eqn:A; [|reflexivity]. destruct (DL2 ltac:(hb A)) as (_ & Y).
        rewrite Y in A3. discriminate A3. }
      assert (SEg : GzReadM.gz_serious g1 = GzReadM.gz_serious g).
      { destruct (X1 ltac:(hb OK)) as [Y|(_ & _ & Y3 & _)]; [exact Y | rewrite Y3 in A3; discriminate A3]. }
      split; [exact AE|]. split; [rewrite SE3; exact SEg|].
      intros S3'. rewrite Ea. rewrite SE3, SEg in S3'. rewrite (DL4 S3'). exact (AG S3').
    -  
      assert (R1 : rc = -1) by (apply RCok; hb OK). subst rc.
      assert (HW3' : gz_how g3 = gz_how g1).
      { destruct HW3 as [X|X]; [exact X|]. exfalso. rewrite X in OK. cbn in OK. discriminate OK. }
      destruct (Nat.eq_dec (length bytes) 0) as [B0|B1].
      + assert (HZ : gz_have g3 = 0) by (rewrite Eh, B0; reflexivity).
        rewrite (nL_exit g g3 HZ).
        split; [rewrite ND; unfold GzReadRunL.gz_psiL; lia|].
        unfold RdL; cbn [fst snd].
        split; [exact RW3|].
        split; [intros X; rewrite (exitR_exit g3 HZ) in X; discriminate X|].
        split; [intros _; exact HZ|].
        split; intros X; exfalso; exact (X eq_refl).
      + assert (NB : bytes <> []) by (intros X; apply B1; rewrite X; reflexivity).
        assert (HN : gz_have g3 <> 0) by (rewrite Eh; lia).
        pose proof (M2 NB) as M2g.
        assert (M3 : msgR g (ret, bytes, g1) = 1 -> GzReadRunL.gz_mpL g3 <= 1).
        { unfold msgR. cbn [fst snd]. rewrite OK. cbv iota.
          destruct (GzReadRun.gz_atE g1) eqn:A1.
          - intros _. apply mpL_atE. first [exact (eq_trans AT3 A1) | exact AT3].
          - rewrite orb_false_r.
            match goal with |- (if ?b then _ else _) = _ -> _ => destruct b eqn:Q end; cbv iota;
              [intros _ | intros X; discriminate X].
            apply andb_true_iff in Q. destruct Q as (Q1 & Q2).
            assert (Q2' : GzReadM.gz_serious g = false \/ inflerr ret = true).
            { apply orb_true_iff in Q2. destruct Q2 as [Y|Y]; [left; apply negb_true_iff in Y; exact Y | right; exact Y]. }
            destruct (DL3 ltac:(hb OK) Q1 Q2') as [Y|[(Y & Yh)|Y]].
            + apply mpL_ser_le1; [rewrite SE3; exact Q1 | left; rewrite Ea; exact Y].
            + apply mpL_ser_le1; [rewrite SE3; exact Q1 | right; left; split; [rewrite DE3; exact Y|]].
              rewrite HW3', Yh, HG. intros X. cbv in X. discriminate X.
            + apply mpL_ser_le1; [rewrite SE3; exact Q1 | right; right; rewrite Eav; exact Y]. }
        rewrite (nL_m1 g g3 HN).
        assert (KEY : msgR g (ret, bytes, g1) + GzReadRunL.gz_mpL g3 <= 2).
        { destruct (Z.eq_dec (msgR g (ret, bytes, g1)) 1) as [X|X]; [pose proof (M3 X); lia | lia]. }
        split; [rewrite ND; unfold GzReadRunL.gz_psiL; rewrite PH3; lia|].
        unfold RdL; cbn [fst snd].
        split; [exact RW3|].
        split; [intros _; unfold GzReadRunL.gz_psiL; rewrite PH3; lia|].
        split; [intros A; exfalso; apply NB; exact (proj1 (DL2 A))|].
        split; intros X; exfalso; exact (X eq_refl). }
  destruct (ret =? ZIface.Z_STREAM_END) eqn:RS.
  { apply Z.eqb_eq in RS.
    assert (TT : 0 <= GzReadRunL.gz_fetch_nL g (0, gz_set_how LOOK (gz_set_junk 0 g2)) - n_dlR g (ret, bytes, g1)
                 /\ RdL g (0, bytes, gz_set_how LOOK (gz_set_junk 0 g2)) kept).
    { apply TAIL; [split; [apply rhinv_set_how_look, rhinv_set_junk; exact RX | exact MO1] | exact PB | exact S1
                  | exact RW1 | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
                  | reflexivity | right; exact RS | left; reflexivity |].
      split; [intros X; discriminate X | intros X; unfold ret_ok in X; rewrite RS in X; cbn in X; discriminate X]. }
    apply gz_runLd_ret; [cbv beta; rewrite nOL_val; exact (proj1 TT) | lia | exact (proj2 TT)]. }
  match goal with |- context [if ret =? ?K then 0 else -1] => destruct (ret =? K) eqn:RO end.
  { apply Z.eqb_eq in RO.
    assert (TT : 0 <= GzReadRunL.gz_fetch_nL g (0, g2) - n_dlR g (ret, bytes, g1) /\ RdL g (0, bytes, g2) kept).
    { apply TAIL; [split; [exact RX | exact MO1] | exact PB | exact S1 | exact RW1
                  | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
                  | left; reflexivity | left; reflexivity |].
      split; [intros X; discriminate X | intros X; unfold ret_ok in X; rewrite RO in X; cbn in X; discriminate X]. }
    apply gz_runLd_ret; [cbv beta iota; rewrite nOL_val; exact (proj1 TT) | lia | exact (proj2 TT)]. }
  assert (TT : 0 <= GzReadRunL.gz_fetch_nL g (-1, g2) - n_dlR g (ret, bytes, g1) /\ RdL g (-1, bytes, g2) kept).
  { apply TAIL; [split; [exact RX | exact MO1] | exact PB | exact S1 | exact RW1
                | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
                | left; reflexivity | right; reflexivity |].
    split; [|intros _; reflexivity]. intros _. unfold ret_ok. apply orb_false_iff.
    split; [apply Z.eqb_neq; apply Z.eqb_neq in RO; exact RO | exact RS]. }
  apply gz_runLd_ret; [cbv beta iota; rewrite nOL_val; exact (proj1 TT) | lia | exact (proj2 TT)].
Qed.

Lemma decomp_outS : forall (UIH : GzReadCarS.gz_inflate_hm_ui_stmt) (D2 : GzReadCarS.gz_inflate_hm_errdead_stmt) garb f g,
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> gz_how g = GZIP -> GzReadM.gz_serious g = true ->
  GzRunFacts.gz_runLd (nOS g) 2 garb
    (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToOut (2 * gz_size g)) (gz_blks g) (RdS g).
Proof.
  intros UIH D2 garb f g (RH & MO) RW HG SG.
  pose proof (size_pos_gzip g RH HG) as SZ.
  assert (D : dinv g) by exact (conj (conj RH MO) (conj SZ RW)).
  pose proof RH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R15 & _).
  unfold GzReadFuel.rd_decomp, GzReadM.gz_decomp_m.
  eapply (gz_runLd_bindS (n_dlR g) (nOS g) 2 0 2 garb); [lia | lia |
    apply decomp_loop_runLP; [exact UIH | exact D2 | exact D | lia | lia] |].
  intros [[ret bytes] g1] kept ((D1 & P1 & S1 & L1 & H1 & NW & Z1) & XX).
  cbn [fst snd] in D1, P1, S1, L1, H1, NW, Z1.
  cbv beta iota zeta.
  pose proof D1 as ((RH1 & MO1) & SZ1 & RW1).
  pose proof RH1 as (_ & _ & R3' & _).
  destruct R3' as [(Z0 & _) | (_ & bi & ii & bo & oo & EI & LI & EO & LO)]; [lia|].
  rewrite EO. cbv iota.
  set (g2 := gz_set_x (Z.of_nat (length bytes)) 0 (gz_pos g1) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1)).
  assert (RX : GzReadM.gz_rhinv g2) by (apply rhinv_out_x; [exact RH1 | exact SZ1 | exact EO | lia]).
  assert (PB : Permutation (gz_blks g2) kept).
  { unfold g2. rewrite (blks_cong g1); [exact P1 | reflexivity | reflexivity | reflexivity | cbn; rewrite EO; reflexivity
                                       | reflexivity | reflexivity]. }
  pose proof XX as (_ & _ & _ & X4). cbn [snd] in X4. pose proof (X4 SG) as SG1.
  pose proof (nowin_range g) as NR0. pose proof (nowin_range g1) as NR1.
  pose proof (msgR_range g (ret, bytes, g1)) as MRr. pose proof (phi_nowin g) as PH0.
  assert (PSI1 : GzReadRun.gz_phi g1 = GzReadRun.gz_phi g - GzReadRun.gz_nowin g + GzReadRun.gz_nowin g1)
    by (unfold GzReadRun.gz_phi; rewrite Z1; lia).
  assert (GOOD : ret_ok ret = true -> n_dlR g (ret, bytes, g1) <= GzReadRun.gz_phi g - GzReadRun.gz_phi g1).
  { intros OKr. pose proof (okf_serious g (ret, bytes, g1) SG OKr XX) as O0. unfold n_dlR. cbn [snd]. lia. }
  assert (BAD : n_dlR g (ret, bytes, g1) <= GzReadRun.gz_phi g + 1) by (unfold n_dlR; cbn [snd]; lia).
  assert (PG3 : forall g3, GzReadRun.gz_phi g3 = GzReadRun.gz_phi g1 -> GzReadM.gz_serious g3 = GzReadM.gz_serious g1 ->
            GzReadRun.gz_rhinvE g3 -> Permutation (gz_blks g3) kept -> gz_self g3 = gz_self g -> GzReadRun.gz_rdW g3 ->
            forall rc, RdS g (rc, bytes, g3) kept).
  { intros g3 PH3 SE3 RE3 P3 S3 W3 rc. unfold RdS; cbn [fst snd].
    split; [exact (conj (conj RE3 (conj P3 S3)) W3)|].
    split; [intros _; rewrite PH3; lia | rewrite SE3; exact SG1]. }
  destruct (ret =? ZIface.Z_STREAM_END) eqn:RS.
  { assert (OKr : ret_ok ret = true) by (unfold ret_ok; rewrite RS, orb_true_r; reflexivity).
    pose proof (GOOD OKr) as G1.
    apply gz_runLd_ret; [cbv beta; rewrite nOS_val, (nS_ok g 0 _ ltac:(discriminate));
                          change (GzReadRun.gz_phi (gz_set_how LOOK (gz_set_junk 0 g2))) with (GzReadRun.gz_phi g1); lia
                        | lia |].
    apply PG3; [reflexivity | reflexivity | split; [apply rhinv_set_how_look, rhinv_set_junk; exact RX | exact MO1]
               | exact PB | exact S1 | exact RW1]. }
  match goal with |- context [if ret =? ?K then 0 else -1] => destruct (ret =? K) eqn:RO end.
  { assert (OKr : ret_ok ret = true).
    { apply Z.eqb_eq in RO. unfold ret_ok. apply orb_true_iff. left. apply Z.eqb_eq. exact RO. }
    pose proof (GOOD OKr) as G1.
    apply gz_runLd_ret; [cbv beta iota; rewrite nOS_val, (nS_ok g 0 _ ltac:(discriminate));
                          change (GzReadRun.gz_phi g2) with (GzReadRun.gz_phi g1); lia | lia |].
    apply PG3; [reflexivity | reflexivity | split; [exact RX | exact MO1] | exact PB | exact S1 | exact RW1]. }
  apply gz_runLd_ret; [cbv beta iota; rewrite nOS_val, nS_m1; lia | lia |].
  apply PG3; [reflexivity | reflexivity | split; [exact RX | exact MO1] | exact PB | exact S1 | exact RW1].
Qed.

 
Definition RelL (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
  GzReadRun.rrelW g r kept
  /\ (GzReadRun.gz_exitR r = false -> GzReadRunL.gz_psiL (snd r) <= GzReadRunL.gz_psiL g)
  /\ (GzReadRun.gz_atE g = true -> gz_how g <> COPY -> gz_have (snd r) = 0)
  /\ (fst r = 0 -> GzReadM.gz_serious (snd r) = true ->
        GzReadM.gz_serious g = true \/ (gz_err (snd r) = Z_MEM_ERROR /\ GzReadRun.gz_atE (snd r) = true)).
Definition RelS (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
  GzReadRun.rrelW g r kept /\ ((fst r =? -1) = false -> GzReadRun.gz_phi (snd r) <= GzReadRun.gz_phi g)
  /\ GzReadM.gz_serious (snd r) = true.

 
Definition loadP (g0 : gzst) (r : Z * list Z * gzst) : Prop :=
  GzReadM.gz_rhinv (snd r)
  /\ ((fst (fst r) <> -1 -> gz_err (snd r) = gz_err g0 /\ (gz_eof g0 <> 0 -> gz_eof (snd r) <> 0))
      /\ (fst (fst r) = -1 -> snd (fst r) <> [] -> gz_again (snd r) = 0 /\ GzReadM.gz_serious (snd r) = true))
  /\ (fst (fst r) = -1 -> GzReadM.gz_serious (snd r) = true).

Lemma copy_load_run : forall garb g K, GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> 0 < gz_size g ->
  Permutation (gz_blks g) K ->
  GzRunFacts.gz_runLd n_rc1 1 garb
    (fun hk => GzReadM.gz_load_m strerr gzerr hk (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g)
                 (2 * gz_size g))
    K (fun r kept => rload2 (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g) (2 * gz_size g) r kept
                     /\ loadP (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g) r).
Proof.
  intros garb g K RH MO SZ P.
  assert (RH0 : GzReadM.gz_rhinv (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g)) by exact (rhinv_xfer0 g RH).
  apply gz_runLd_eqP.
  - apply gz_load_runLd2; [lia | exact MO | exact (GzReadM.gz_rhinv_path _ RH0) | exact P].
  - intros gh [[rc bytes] g1] gh' _ E. unfold loadP; cbn [fst snd].
    destruct (GzReadFacts.gz_load_m_keeps strerr _ _ _ (2 * gz_size g) gh rc bytes g1 gh' E) as (_ & _ & _ & _ & _ & _ & K7).
    split; [exact (K7 RH0)|]. split; [exact (load_pure garb _ (2 * gz_size g) gh rc bytes g1 gh' E)|].
    exact (proj1 (load_m_err garb _ (2 * gz_size g) gh rc bytes g1 gh' E)).
Qed.

Lemma fetch_loopL : forall (UI2 : GzReadCarS.gz_init2_ui_stmt) (UIR : GzReadCarS.gz_resetH_ui_stmt)
  (UIH : GzReadCarS.gz_inflate_hm_ui_stmt) (D2 : GzReadCarS.gz_inflate_hm_errdead_stmt) garb f fuel g K,
  (forall x y, 0 <= garb x y < 256) ->
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> Permutation (gz_blks g) K -> gz_have g = 0 ->
  (GzReadM.gz_serious g = true -> gz_again g <> 0) ->
  GzRunFacts.gz_runLd (GzReadRunL.gz_fetch_nL g) (4 * Z.of_nat fuel) garb
    (fun hk => GzReadM.gz_fetch_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fuel g)
    K (RelL g).
Proof.
  intros UI2 UIR UIH D2 garb f fuel; induction fuel as [|fu IH]; intros g K GB (RH & MO) RW P H0 AG;
    pose proof (mpL_pos g AG) as MP; pose proof (phi_range g) as PG; pose proof (mpL_range g) as ML;
    pose proof (chg_range g) as CR.
  { cbn [GzReadM.gz_fetch_loop]. apply gz_runLd_ret; [rewrite (nL_exit g g H0); unfold GzReadRunL.gz_psiL; lia | lia |].
    unfold RelL; cbn [fst snd].
    split; [exact (conj (conj (conj RH MO) (conj P eq_refl)) RW)|].
    split; [intros _; lia|]. split; [intros _ _; exact H0 | intros X; discriminate X]. }
  cbn [GzReadM.gz_fetch_loop]. cbv zeta.
   
  assert (GO : forall g1 K1 (c : Z), GzReadRun.gz_rhinvE g1 -> GzReadRun.gz_rdW g1 -> Permutation (gz_blks g1) K1 ->
             gz_self g1 = gz_self g -> gz_have g1 = 0 -> (GzReadM.gz_serious g1 = true -> gz_again g1 <> 0) ->
             GzReadRun.gz_atE g1 = false -> GzReadRun.gz_atE g = false ->
             (GzReadM.gz_serious g1 = true -> GzReadM.gz_serious g = true) ->
             GzReadRunL.gz_psiL g1 <= GzReadRunL.gz_psiL g -> c <= GzReadRunL.gz_psiL g - GzReadRunL.gz_psiL g1 ->
             GzRunFacts.gz_runLd (fun b => GzReadRunL.gz_fetch_nL g b - c) (4 * Z.of_nat fu) garb
               (fun hk => GzReadM.gz_fetch_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                            hk fu g1) K1 (RelL g)).
  { intros g1 K1 c RE1 RW1 P1 S1 H1 AG1 AE1 AE SS PL C1.
    apply (gz_runLd_weakenRR (GzReadRunL.gz_fetch_nL g1) _ _ garb _ K1 (RelL g1)); [|exact (IH g1 K1 GB RE1 RW1 P1 H1 AG1)].
    intros [r0 g'] kept (((RHx & Px & Sx) & Wx) & Q2 & Q3 & Q4). cbn [fst snd] in Q2, Q3, Q4.
    pose proof (chg_notE g1 AE1) as C0. pose proof (chg_notE g AE) as Cg.
    split.
    - unfold GzReadRunL.gz_fetch_nL. destruct (GzReadRun.gz_exitR (r0, g')); lia.
    - unfold RelL; cbn [fst snd].
      split; [exact (conj (conj RHx (conj Px (eq_trans Sx S1))) Wx)|].
      split; [intros X; pose proof (Q2 X); lia|].
      split; [intros A; rewrite AE in A; discriminate A|].
      intros F S'. destruct (Q4 F S') as [Y|Y]; [left; exact (SS Y) | right; exact Y]. }
  destruct (gz_how g =? LOOK) eqn:HL.
  - apply Z.eqb_eq in HL.
    eapply (gz_runLd_bindS (n_look g) (GzReadRunL.gz_fetch_nL g) 4 (4 * Z.of_nat fu) (4 * Z.of_nat (S fu)) garb);
      [lia | lia | |].
    { apply (GzRunFacts.gz_runLd_perm (n_look g) 4 garb _ (gz_blks g) K (fun a kept => rlookW g a kept /\ lookF g a));
        [exact P | |].
      - intros a k k' Pk (((Pa & S & IL') & R2) & LF). exact (conj (conj (conj (perm_trans Pa Pk) (conj S IL')) R2) LF).
      - apply gz_runLd_eqP.
        + apply gz_look_runLdW; [exact UI2 | exact UIR | exact GB | apply ilt_of_rhinvE; exact (conj RH MO) | exact RH
                                 | exact RW].
        + intros gh [rc g1] gh' SW E.
          apply (look_pure UI2 garb g gh rc g1 gh' GB SW); [apply ilt_of_rhinvE; exact (conj RH MO) | exact RH | exact RW
                                                           | exact E]. }
    intros [rc g1] K1 (((P1 & S1 & IL1) & RH1 & RW1) & LF). cbn [fst snd] in P1, S1, IL1, RH1, RW1. cbv beta iota.
    pose proof (phi_range g1) as PG1. pose proof (mpL_range g1) as ML1.
    pose proof LF as (L1 & L2 & L3 & L4 & L5). cbn [fst snd] in L1, L2, L3, L4, L5.
    assert (REL : forall r0 : Z, GzReadRun.rrelW g (r0, g1) K1)
      by (intros r0; exact (conj (conj (conj RH1 (proj1 IL1)) (conj P1 S1)) RW1)).
    destruct (rc =? -1) eqn:RC.
    { pose proof (proj1 (Z.eqb_eq rc (-1)) RC) as RC'. destruct (L1 RC') as (Hh1 & _). rewrite H0 in Hh1.
      apply gz_runLd_ret; [cbv beta; rewrite (nL_exit g g1 Hh1), n_look_val, RC; unfold GzReadRunL.gz_psiL; cbv iota; lia
                          | lia |].
      unfold RelL; cbn [fst snd].
      split; [apply REL|].
      split; [intros X; rewrite (exitR_exit g1 Hh1) in X; discriminate X|].
      split; [intros _ _; exact Hh1 | intros X; discriminate X]. }
    pose proof (proj1 (Z.eqb_neq rc (-1)) RC) as RC'.
    pose proof (mpL_look g rc g1 LF RC' HL) as MLk.
    specialize (L2 RC'). specialize (L5 RC').
    assert (SE1 : GzReadM.gz_serious g1 = GzReadM.gz_serious g) by (unfold GzReadM.gz_serious; rewrite L2; reflexivity).
    assert (NL : n_look g (rc, g1) = GzReadRun.gz_phi g - GzReadRun.gz_phi g1) by (rewrite n_look_val, RC; reflexivity).
    assert (PL1 : GzReadRunL.gz_psiL g1 <= GzReadRunL.gz_psiL g) by (unfold GzReadRunL.gz_psiL; lia).
    assert (R0 : RelL g (0, g1) K1).
    { unfold RelL; cbn [fst snd].
      split; [apply REL|]. split; [intros _; exact PL1|].
      split; [intros A _; destruct (L4 RC' A) as (_ & X); rewrite X; exact H0|].
      intros _ S'. left. rewrite <- SE1. exact S'. }
    destruct (gz_how g1 =? LOOK).
    { apply gz_runLd_ret; [cbv beta; rewrite (nL_ok g 0 g1 ltac:(discriminate)), NL; unfold GzReadRunL.gz_psiL; lia
                          | lia | exact R0]. }
    destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))) eqn:AGn.
    + destruct (cont_parts g1 AGn) as (HZ1 & AE1).
      assert (AE : GzReadRun.gz_atE g = false).
      { destruct (GzReadRun.gz_atE g) eqn:A; [|reflexivity]. destruct (L4 RC' ltac:(hb A)) as (X & _).
        rewrite X in AE1. discriminate AE1. }
      rewrite NL.
      apply GO; [exact (conj RH1 (proj1 IL1)) | exact RW1 | exact P1 | exact S1 | exact HZ1 | | exact AE1 | exact AE
                | | exact PL1 | unfold GzReadRunL.gz_psiL; lia].
      * intros S'. rewrite SE1 in S'. destruct (L3 RC' S') as (X & _). rewrite X. exact (AG S').
      * intros S'. rewrite <- SE1. exact S'.
    + apply gz_runLd_ret; [cbv beta; rewrite (nL_ok g 0 g1 ltac:(discriminate)), NL; unfold GzReadRunL.gz_psiL; lia
                          | lia | exact R0].
  - destruct (gz_how g =? COPY) eqn:HC.
    + apply Z.eqb_eq in HC.
      destruct (gz_out g) as [[bo oo]|] eqn:EO.
      2:{ apply gz_runLd_ret; [rewrite (nL_exit g g H0); unfold GzReadRunL.gz_psiL; lia | lia |].
          unfold RelL; cbn [fst snd].
          split; [exact (conj (conj (conj RH MO) (conj P eq_refl)) RW)|].
          split; [intros _; lia|]. split; [intros _ _; exact H0 | intros X; discriminate X]. }
      pose proof RH as (_ & _ & R3 & _).
      assert (SZ : 0 < gz_size g) by (destruct R3 as [(_ & _ & X) | (S0 & _)]; [rewrite EO in X; discriminate X | exact S0]).
      eapply (gz_runLd_bindS n_rc1 (GzReadRunL.gz_fetch_nL g) 1 0 (4 * Z.of_nat (S fu)) garb);
        [lia | lia | apply copy_load_run; [exact RH | exact MO | exact SZ | exact P] |].
      intros [[rc bytes] g1] K1 ((P1 & M1 & C1 & L1) & RH1 & (LP1 & LP2) & LP3).
      cbn [fst snd] in P1, M1, C1, L1, RH1, LP1, LP2, LP3. cbv beta iota.
      destruct C1 as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15).
      cbn [gz_self gz_path_blk gz_path gz_size gz_want gz_in gz_out gz_strm gz_avail_in gz_next_in gz_have gz_next gz_how
           gz_direct gz_junk GzReadM.gz_set_xfer] in C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, C12, C13, C14, C15.
      set (g2 := gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1)).
      assert (RH2 : GzReadM.gz_rhinv g2)
        by (apply rhinv_out_have; [exact RH1 | rewrite C4; exact SZ | rewrite C7; exact EO | exact C12 | rewrite C4; exact L1]).
      assert (RW2 : GzReadRun.gz_rdW g2).
      { unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui in RW |- *. cbn. rewrite C8, C6.
        exact RW. }
      assert (P2 : Permutation (gz_blks g2) K1).
      { unfold g2. rewrite (blks_cong g1); [exact P1 | reflexivity | reflexivity | reflexivity
                                           | cbn; rewrite C7; cbn; rewrite EO; reflexivity | reflexivity | reflexivity]. }
      assert (PH2 : GzReadRun.gz_phi g2 = GzReadRun.gz_phi g)
        by (unfold GzReadRun.gz_phi, GzReadRun.gz_nowin; cbn; rewrite C4, C8; reflexivity).
      assert (REL : forall r0 : Z, GzReadRun.rrelW g (r0, g2) K1)
        by (intros r0; exact (conj (conj (conj RH2 M1) (conj P2 C1)) RW2)).
      assert (MPe : GzReadRunL.gz_mpL g2 = GzReadRunL.gz_mpL g1) by reflexivity.
      destruct (rc =? -1) eqn:RC.
      * pose proof (proj1 (Z.eqb_eq rc (-1)) RC) as RC'.
        destruct (Nat.eq_dec (length bytes) 0) as [B0|B1].
        -- assert (HZ : gz_have g2 = 0) by (unfold g2; cbn; rewrite B0; reflexivity).
           apply gz_runLd_ret; [cbv beta; rewrite (nL_exit g g2 HZ), n_rc1_val, RC; unfold GzReadRunL.gz_psiL;
                                cbv iota; lia | lia |].
           unfold RelL; cbn [fst snd].
           split; [apply REL|]. split; [intros X; rewrite (exitR_exit g2 HZ) in X; discriminate X|].
           split; [intros _ X; exfalso; exact (X HC) | intros X; discriminate X].
        -- assert (NB : bytes <> []) by (intros X; apply B1; rewrite X; reflexivity).
           assert (HN : gz_have g2 <> 0) by (unfold g2; cbn; lia).
           destruct (LP2 RC' NB) as (A1 & S1').
           assert (M0 : GzReadRunL.gz_mpL g2 = 0)
             by (rewrite MPe; unfold GzReadRunL.gz_mpL; rewrite S1', A1; reflexivity).
           apply gz_runLd_ret; [cbv beta; rewrite (nL_m1 g g2 HN), n_rc1_val, RC; unfold GzReadRunL.gz_psiL;
                                rewrite PH2, M0; cbv iota; lia | lia |].
           unfold RelL; cbn [fst snd].
           split; [apply REL|]. split; [intros _; unfold GzReadRunL.gz_psiL; rewrite PH2, M0; lia|].
           split; [intros _ X; exfalso; exact (X HC) | intros X; discriminate X].
      * pose proof (proj1 (Z.eqb_neq rc (-1)) RC) as RC'.
        destruct (LP1 RC') as (Er1 & Ee1).
        assert (SE2 : GzReadM.gz_serious g2 = GzReadM.gz_serious g).
        { unfold GzReadM.gz_serious. change (gz_err g2) with (gz_err g1). rewrite Er1. reflexivity. }
        assert (ML2 : GzReadRunL.gz_mpL g2 <= GzReadRunL.gz_mpL g).
        { rewrite MPe. apply mpL_core; [unfold GzReadM.gz_serious; rewrite Er1; reflexivity | exact C8 | exact C13
                                        | exact C9 | exact Ee1 | exact AG]. }
        apply gz_runLd_ret; [cbv beta; rewrite (nL_ok g 0 g2 ltac:(discriminate)), n_rc1_val, RC;
                             unfold GzReadRunL.gz_psiL; rewrite PH2; cbv iota; lia | lia |].
        unfold RelL; cbn [fst snd].
        split; [apply REL|]. split; [intros _; unfold GzReadRunL.gz_psiL; rewrite PH2; lia|].
        split; [intros _ X; exfalso; exact (X HC)|].
        intros _ S'. left. rewrite <- SE2. exact S'.
    + destruct (gz_how g =? GZIP) eqn:HG.
      * apply Z.eqb_eq in HG.
        eapply (gz_runLd_bindS (nOL g) (GzReadRunL.gz_fetch_nL g) 2 (4 * Z.of_nat fu) (4 * Z.of_nat (S fu)) garb);
          [lia | lia | |].
        { apply (GzRunFacts.gz_runLd_perm (nOL g) 2 garb _ (gz_blks g) K (RdL g));
            [exact P | intros a k k' Pk X; exact (RdL_perm g a k k' Pk X) |].
          apply decomp_outL; [exact UIH | exact D2 | exact (conj RH MO) | exact RW | exact HG | exact H0 | exact AG]. }
        intros [[rc bytes] g3] K1 (((RE1 & P1 & S1) & RW1) & Q2 & Q3 & Q4 & Q5).
        cbn [fst snd] in RE1, P1, S1, RW1, Q2, Q3, Q4, Q5. cbv beta iota.
        assert (REL : forall r0 : Z, GzReadRun.rrelW g (r0, g3) K1) by (intros r0; exact (conj (conj RE1 (conj P1 S1)) RW1)).
        rewrite nOL_val.
        destruct (rc =? -1) eqn:RC.
        -- pose proof (proj1 (Z.eqb_eq rc (-1)) RC) as RC'. subst rc.
           apply gz_runLd_ret; [cbv beta; lia | lia |].
           unfold RelL; cbn [fst snd].
           split; [apply REL|]. split; [exact Q2|]. split; [intros A _; exact (Q3 A) | intros X; discriminate X].
        -- pose proof (proj1 (Z.eqb_neq rc (-1)) RC) as RC'.
           rewrite (nL_ok g rc g3 RC').
           pose proof (Q2 (exitR_ok rc g3 RC')) as PL3.
           assert (R0 : RelL g (0, g3) K1).
           { unfold RelL; cbn [fst snd].
             split; [apply REL|]. split; [intros _; exact PL3|]. split; [intros A _; exact (Q3 A)|].
             intros _ S'. exact (Q4 RC' S'). }
           destruct ((gz_have g3 =? 0) && ((gz_eof g3 =? 0) || (0 <? gz_avail_in g3))) eqn:AGn.
           ++ destruct (cont_parts g3 AGn) as (HZ3 & AE3).
              destruct (Q5 RC' HZ3 AE3) as (AE & SE3 & AG3).
              apply GO; [exact RE1 | exact RW1 | exact P1 | exact S1 | exact HZ3 | exact AG3 | exact AE3 | exact AE
                        | intros S'; rewrite <- SE3; exact S' | exact PL3 | rewrite (chg_notE g AE); lia].
           ++ apply gz_runLd_ret; [cbv beta; rewrite (nL_ok g 0 g3 ltac:(discriminate)); lia | lia | exact R0].
      * eapply (gz_runLd_bindS (fun _ => 1) (GzReadRunL.gz_fetch_nL g) 1 0 (4 * Z.of_nat (S fu)) garb); [lia | lia | |].
        { apply GzRunFacts.gz_runLd_of_runL. apply GzErrorRun.gz_error_runL; [exact MO | exact P |].
          intros s Es b. injection Es as <-. apply req_ok_msg; [exact (GzReadM.gz_rhinv_path g RH)|].
          apply Nat.leb_le; vm_compute; reflexivity. }
        intros g1 K1 (P1 & alloc & ->). cbv beta.
        destruct (error_m_keep g GzReadM.Z_STREAM_ERROR (Some GzReadM.msg_state_corrupt) alloc)
          as (Es & Eh & Et & Ez & Ei & _ & _).
        assert (HZ : gz_have (gz_error_m g GzReadM.Z_STREAM_ERROR (Some GzReadM.msg_state_corrupt) alloc) = 0)
          by (rewrite Eh; exact H0).
        apply gz_runLd_ret; [cbv beta; rewrite (nL_exit g _ HZ); unfold GzReadRunL.gz_psiL; lia | lia |].
        unfold RelL; cbn [fst snd].
        split.
        { split; [split; [split; [apply GzReadFacts.rhinv_error_m; [exact RH | cbn; tauto] | apply msgok_error_m]|]|].
          { split; [exact P1 | exact Es]. }
          unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui in RW |- *. cbn [snd]. rewrite Et, Ei.
          exact RW. }
        split; [intros X; rewrite (exitR_exit _ HZ) in X; discriminate X|].
        split; [intros _ _; exact HZ | intros X; discriminate X].
Qed.

Lemma fetch_loopS : forall (UI2 : GzReadCarS.gz_init2_ui_stmt) (UIR : GzReadCarS.gz_resetH_ui_stmt)
  (UIH : GzReadCarS.gz_inflate_hm_ui_stmt) (D2 : GzReadCarS.gz_inflate_hm_errdead_stmt) garb f fuel g K,
  (forall x y, 0 <= garb x y < 256) ->
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> Permutation (gz_blks g) K -> GzReadM.gz_serious g = true ->
  GzRunFacts.gz_runLd (GzReadRun.gz_fetch_nS g) (4 * Z.of_nat fuel) garb
    (fun hk => GzReadM.gz_fetch_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fuel g)
    K (RelS g).
Proof.
  intros UI2 UIR UIH D2 garb f fuel; induction fuel as [|fu IH]; intros g K GB (RH & MO) RW P SG;
    pose proof (phi_range g) as PG.
  { cbn [GzReadM.gz_fetch_loop]. apply gz_runLd_ret; [rewrite nS_m1; lia | lia |].
    unfold RelS; cbn [fst snd].
    split; [exact (conj (conj (conj RH MO) (conj P eq_refl)) RW)|]. split; [intros X; cbn in X; discriminate X | exact SG]. }
  cbn [GzReadM.gz_fetch_loop]. cbv zeta.
  assert (GO : forall g1 K1 (c : Z), GzReadRun.gz_rhinvE g1 -> GzReadRun.gz_rdW g1 -> Permutation (gz_blks g1) K1 ->
             gz_self g1 = gz_self g -> GzReadM.gz_serious g1 = true ->
             GzReadRun.gz_phi g1 <= GzReadRun.gz_phi g -> c <= GzReadRun.gz_phi g - GzReadRun.gz_phi g1 ->
             GzRunFacts.gz_runLd (fun b => GzReadRun.gz_fetch_nS g b - c) (4 * Z.of_nat fu) garb
               (fun hk => GzReadM.gz_fetch_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                            hk fu g1) K1 (RelS g)).
  { intros g1 K1 c RE1 RW1 P1 S1 SG1 PL C1.
    apply (gz_runLd_weakenRR (GzReadRun.gz_fetch_nS g1) _ _ garb _ K1 (RelS g1)); [|exact (IH g1 K1 GB RE1 RW1 P1 SG1)].
    intros [r0 g'] kept (((RHx & Px & Sx) & Wx) & Q2 & Q3). cbn [fst snd] in Q2, Q3.
    split.
    - unfold GzReadRun.gz_fetch_nS. cbn [fst snd]. destruct (r0 =? -1); lia.
    - unfold RelS; cbn [fst snd]. split; [exact (conj (conj RHx (conj Px (eq_trans Sx S1))) Wx)|].
      split; [intros X; pose proof (Q2 X); lia | exact Q3]. }
  destruct (gz_how g =? LOOK) eqn:HL.
  - eapply (gz_runLd_bindS (n_look g) (GzReadRun.gz_fetch_nS g) 4 (4 * Z.of_nat fu) (4 * Z.of_nat (S fu)) garb);
      [lia | lia | |].
    { apply (GzRunFacts.gz_runLd_perm (n_look g) 4 garb _ (gz_blks g) K (fun a kept => rlookW g a kept /\ lookF g a));
        [exact P | |].
      - intros a k k' Pk (((Pa & S & IL') & R2) & LF). exact (conj (conj (conj (perm_trans Pa Pk) (conj S IL')) R2) LF).
      - apply gz_runLd_eqP.
        + apply gz_look_runLdW; [exact UI2 | exact UIR | exact GB | apply ilt_of_rhinvE; exact (conj RH MO) | exact RH
                                 | exact RW].
        + intros gh [rc g1] gh' SW E.
          apply (look_pure UI2 garb g gh rc g1 gh' GB SW); [apply ilt_of_rhinvE; exact (conj RH MO) | exact RH | exact RW
                                                           | exact E]. }
    intros [rc g1] K1 (((P1 & S1 & IL1) & RH1 & RW1) & LF). cbn [fst snd] in P1, S1, IL1, RH1, RW1. cbv beta iota.
    pose proof (phi_range g1) as PG1.
    pose proof LF as (L1 & L2 & L3 & L4 & L5). cbn [fst snd] in L1, L2, L3, L4, L5.
    assert (REL : forall r0 : Z, GzReadRun.rrelW g (r0, g1) K1)
      by (intros r0; exact (conj (conj (conj RH1 (proj1 IL1)) (conj P1 S1)) RW1)).
    destruct (rc =? -1) eqn:RC.
    { pose proof (proj1 (Z.eqb_eq rc (-1)) RC) as RC'. destruct (L1 RC') as (_ & Sr1).
      apply gz_runLd_ret; [cbv beta; rewrite nS_m1, n_look_val, RC; cbv iota; lia | lia |].
      unfold RelS; cbn [fst snd]. split; [apply REL|]. split; [intros X; cbn in X; discriminate X | exact Sr1]. }
    pose proof (proj1 (Z.eqb_neq rc (-1)) RC) as RC'.
    specialize (L2 RC'). specialize (L5 RC').
    assert (SG1 : GzReadM.gz_serious g1 = true) by (unfold GzReadM.gz_serious in SG |- *; rewrite L2; exact SG).
    assert (NL : n_look g (rc, g1) = GzReadRun.gz_phi g - GzReadRun.gz_phi g1) by (rewrite n_look_val, RC; reflexivity).
    assert (R0 : RelS g (0, g1) K1).
    { unfold RelS; cbn [fst snd]. split; [apply REL|]. split; [intros _; exact L5 | exact SG1]. }
    destruct (gz_how g1 =? LOOK).
    { apply gz_runLd_ret; [cbv beta; rewrite (nS_ok g 0 g1 ltac:(discriminate)), NL; lia | lia | exact R0]. }
    destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))) eqn:AGn.
    + rewrite NL. apply GO; [exact (conj RH1 (proj1 IL1)) | exact RW1 | exact P1 | exact S1 | exact SG1 | exact L5 | lia].
    + apply gz_runLd_ret; [cbv beta; rewrite (nS_ok g 0 g1 ltac:(discriminate)), NL; lia | lia | exact R0].
  - destruct (gz_how g =? COPY) eqn:HC.
    + destruct (gz_out g) as [[bo oo]|] eqn:EO.
      2:{ apply gz_runLd_ret; [rewrite nS_m1; lia | lia |].
          unfold RelS; cbn [fst snd].
          split; [exact (conj (conj (conj RH MO) (conj P eq_refl)) RW)|].
          split; [intros X; cbn in X; discriminate X | exact SG]. }
      pose proof RH as (_ & _ & R3 & _).
      assert (SZ : 0 < gz_size g) by (destruct R3 as [(_ & _ & X) | (S0 & _)]; [rewrite EO in X; discriminate X | exact S0]).
      eapply (gz_runLd_bindS n_rc1 (GzReadRun.gz_fetch_nS g) 1 0 (4 * Z.of_nat (S fu)) garb);
        [lia | lia | apply copy_load_run; [exact RH | exact MO | exact SZ | exact P] |].
      intros [[rc bytes] g1] K1 ((P1 & M1 & C1 & L1) & RH1 & (LP1 & LP2) & LP3).
      cbn [fst snd] in P1, M1, C1, L1, RH1, LP1, LP2, LP3. cbv beta iota.
      destruct C1 as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15).
      cbn [gz_self gz_path_blk gz_path gz_size gz_want gz_in gz_out gz_strm gz_avail_in gz_next_in gz_have gz_next gz_how
           gz_direct gz_junk GzReadM.gz_set_xfer] in C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, C12, C13, C14, C15.
      set (g2 := gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1)).
      assert (RH2 : GzReadM.gz_rhinv g2)
        by (apply rhinv_out_have; [exact RH1 | rewrite C4; exact SZ | rewrite C7; exact EO | exact C12 | rewrite C4; exact L1]).
      assert (RW2 : GzReadRun.gz_rdW g2).
      { unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui in RW |- *. cbn. rewrite C8, C6.
        exact RW. }
      assert (P2 : Permutation (gz_blks g2) K1).
      { unfold g2. rewrite (blks_cong g1); [exact P1 | reflexivity | reflexivity | reflexivity
                                           | cbn; rewrite C7; cbn; rewrite EO; reflexivity | reflexivity | reflexivity]. }
      assert (PH2 : GzReadRun.gz_phi g2 = GzReadRun.gz_phi g)
        by (unfold GzReadRun.gz_phi, GzReadRun.gz_nowin; cbn; rewrite C4, C8; reflexivity).
      assert (REL : forall r0 : Z, GzReadRun.rrelW g (r0, g2) K1)
        by (intros r0; exact (conj (conj (conj RH2 M1) (conj P2 C1)) RW2)).
      destruct (rc =? -1) eqn:RC.
      * pose proof (proj1 (Z.eqb_eq rc (-1)) RC) as RC'.
        apply gz_runLd_ret; [cbv beta; rewrite nS_m1, n_rc1_val, RC; cbv iota; lia | lia |].
        unfold RelS; cbn [fst snd]. split; [apply REL|]. split; [intros X; cbn in X; discriminate X|].
        change (GzReadM.gz_serious g2) with (GzReadM.gz_serious g1). exact (LP3 RC').
      * pose proof (proj1 (Z.eqb_neq rc (-1)) RC) as RC'.
        destruct (LP1 RC') as (Er1 & _).
        apply gz_runLd_ret; [cbv beta; rewrite (nS_ok g 0 g2 ltac:(discriminate)), n_rc1_val, RC, PH2; cbv iota; lia
                            | lia |].
        unfold RelS; cbn [fst snd]. split; [apply REL|]. split; [intros _; rewrite PH2; lia|].
        unfold GzReadM.gz_serious in SG |- *. change (gz_err g2) with (gz_err g1). rewrite Er1. exact SG.
    + destruct (gz_how g =? GZIP) eqn:HG.
      * apply Z.eqb_eq in HG.
        eapply (gz_runLd_bindS (nOS g) (GzReadRun.gz_fetch_nS g) 2 (4 * Z.of_nat fu) (4 * Z.of_nat (S fu)) garb);
          [lia | lia | |].
        { apply (GzRunFacts.gz_runLd_perm (nOS g) 2 garb _ (gz_blks g) K (RdS g));
            [exact P | intros a k k' Pk X; exact (RdS_perm g a k k' Pk X) |].
          apply decomp_outS; [exact UIH | exact D2 | exact (conj RH MO) | exact RW | exact HG | exact SG]. }
        intros [[rc bytes] g3] K1 (((RE1 & P1 & S1) & RW1) & Q2 & Q3). cbn [fst snd] in RE1, P1, S1, RW1, Q2, Q3.
        cbv beta iota.
        assert (REL : forall r0 : Z, GzReadRun.rrelW g (r0, g3) K1) by (intros r0; exact (conj (conj RE1 (conj P1 S1)) RW1)).
        rewrite nOS_val.
        destruct (rc =? -1) eqn:RC.
        -- pose proof (proj1 (Z.eqb_eq rc (-1)) RC) as RC'. subst rc.
           apply gz_runLd_ret; [cbv beta; lia | lia |].
           unfold RelS; cbn [fst snd]. split; [apply REL|]. split; [intros X; cbn in X; discriminate X | exact Q3].
        -- pose proof (proj1 (Z.eqb_neq rc (-1)) RC) as RC'.
           rewrite (nS_ok g rc g3 RC').
           assert (PL3 : GzReadRun.gz_phi g3 <= GzReadRun.gz_phi g) by (apply Q2; hb RC).
           assert (R0 : RelS g (0, g3) K1)
             by (unfold RelS; cbn [fst snd]; split; [apply REL|]; split; [intros _; exact PL3 | exact Q3]).
           destruct ((gz_have g3 =? 0) && ((gz_eof g3 =? 0) || (0 <? gz_avail_in g3))) eqn:AGn.
           ++ apply GO; [exact RE1 | exact RW1 | exact P1 | exact S1 | exact Q3 | exact PL3 | lia].
           ++ apply gz_runLd_ret; [cbv beta; rewrite (nS_ok g 0 g3 ltac:(discriminate)); lia | lia | exact R0].
      * eapply (gz_runLd_bindS (fun _ => 1) (GzReadRun.gz_fetch_nS g) 1 0 (4 * Z.of_nat (S fu)) garb); [lia | lia | |].
        { apply GzRunFacts.gz_runLd_of_runL. apply GzErrorRun.gz_error_runL; [exact MO | exact P |].
          intros s Es b. injection Es as <-. apply req_ok_msg; [exact (GzReadM.gz_rhinv_path g RH)|].
          apply Nat.leb_le; vm_compute; reflexivity. }
        intros g1 K1 (P1 & alloc & ->). cbv beta.
        destruct (error_m_keep g GzReadM.Z_STREAM_ERROR (Some GzReadM.msg_state_corrupt) alloc)
          as (Es & Eh & Et & Ez & Ei & _ & _).
        apply gz_runLd_ret; [cbv beta; rewrite nS_m1; lia | lia |].
        unfold RelS; cbn [fst snd].
        split.
        { split; [split; [split; [apply GzReadFacts.rhinv_error_m; [exact RH | cbn; tauto] | apply msgok_error_m]|]|].
          { split; [exact P1 | exact Es]. }
          unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui in RW |- *. cbn [snd]. rewrite Et, Ei.
          exact RW. }
        split; [intros X; cbn in X; discriminate X|].
        apply serious_of_err.
        destruct (err_error_m g GzReadM.Z_STREAM_ERROR (Some GzReadM.msg_state_corrupt) alloc) as [X|X];
          [left; exact X | right; left; exact X].
Qed.

 


Lemma gz_fetch_runPdL_of : GzReadCarS.gz_init2_ui_stmt -> GzReadCarS.gz_resetH_ui_stmt ->
  GzReadCarS.gz_inflate_hm_ui_stmt -> GzReadCarS.gz_inflate_hm_errdead_stmt -> GzReadRunL.gz_fetch_runPdL_stmt.
Proof.
  intros UI2 UIR UIH D2 g f ((RH & H0) & MO) RW.
  apply (gz_runLd_peak_from 5 5 _ (4 * Z.of_nat f) ZHooksD.G0 _ _ (GzReadRun.rrelW g));
    [exact (gz_fetch_runW_ui UI2 UIR UIH g f (conj (conj RH H0) MO) RW) |].
  apply (gz_runLd_weakenRR (GzReadRunL.gz_fetch_nL g) _ _ _ _ _ (RelL g)); [intros a kept X; split; [lia | exact X]|].
  unfold GzReadM.gz_fetch_m.
  destruct (GzReadM.gz_serious g && (gz_again g =? 0)) eqn:GA.
  - assert (R0 : RelL g (-1, g) (gz_blks g)).
    { unfold RelL; cbn [fst snd].
      split; [exact (conj (conj (conj RH MO) (conj (Permutation_refl _) eq_refl)) RW)|].
      split; [intros _; lia|]. split; [intros _ _; exact H0 | intros X; discriminate X]. }
    apply gz_runLd_ret; [rewrite (nL_exit g g H0); unfold GzReadRunL.gz_psiL; pose proof (phi_range g);
                         pose proof (mpL_range g); lia | lia | exact R0].
  - assert (AG : GzReadM.gz_serious g = true -> gz_again g <> 0).
    { intros S. rewrite S in GA. cbn [andb] in GA. apply Z.eqb_neq. exact GA. }
    apply fetch_loopL; [exact UI2 | exact UIR | exact UIH | exact D2 | intros x y; unfold ZHooksD.G0; lia
                       | exact (conj RH MO) | exact RW | apply Permutation_refl | exact H0 | exact AG].
Qed.

 
Lemma gz_fetch_runPdS_of : GzReadCarS.gz_init2_ui_stmt -> GzReadCarS.gz_resetH_ui_stmt ->
  GzReadCarS.gz_inflate_hm_ui_stmt -> GzReadCarS.gz_inflate_hm_errdead_stmt -> GzReadRun.gz_fetch_runPdS_stmt.
Proof.
  intros UI2 UIR UIH D2 g f ((RH & H0) & MO) RW SG.
  apply (gz_runLd_peak_from 5 5 _ (4 * Z.of_nat f) ZHooksD.G0 _ _ (GzReadRun.rrelW g));
    [exact (gz_fetch_runW_ui UI2 UIR UIH g f (conj (conj RH H0) MO) RW) |].
  apply (gz_runLd_weakenRR (GzReadRun.gz_fetch_nS g) _ _ _ _ _ (RelS g)); [intros a kept X; split; [lia | exact X]|].
  unfold GzReadM.gz_fetch_m.
  destruct (GzReadM.gz_serious g && (gz_again g =? 0)) eqn:GA.
  - assert (R0 : RelS g (-1, g) (gz_blks g)).
    { unfold RelS; cbn [fst snd].
      split; [exact (conj (conj (conj RH MO) (conj (Permutation_refl _) eq_refl)) RW)|].
      split; [intros X; cbn in X; discriminate X | exact SG]. }
    apply gz_runLd_ret; [rewrite nS_m1; pose proof (phi_range g); lia | lia | exact R0].
  - apply fetch_loopS; [exact UI2 | exact UIR | exact UIH | exact D2 | intros x y; unfold ZHooksD.G0; lia
                       | exact (conj RH MO) | exact RW | apply Permutation_refl | exact SG].
Qed.

 
Lemma gz_look_runW : GzReadRun.gz_look_runW_stmt.
Proof. exact (gz_look_runW_ui GzReadUiPf.gz_init2_ui GzReadUiPf.gz_resetH_ui). Qed.
Lemma gz_decomp_out_runW : GzReadRun.gz_decomp_out_runW_stmt.
Proof. exact (gz_decomp_out_runW_ui GzReadUiPf.gz_inflate_hm_ui). Qed.
Lemma gz_decomp_user_runW : GzReadRun.gz_decomp_user_runW_stmt.
Proof. exact (gz_decomp_user_runW_ui GzReadUiPf.gz_inflate_hm_ui). Qed.
Lemma gz_fetch_runW : GzReadRun.gz_fetch_runW_stmt.
Proof. exact (gz_fetch_runW_ui GzReadUiPf.gz_init2_ui GzReadUiPf.gz_resetH_ui GzReadUiPf.gz_inflate_hm_ui). Qed.
Lemma gz_decomp_user_runPd : GzReadRun.gz_decomp_user_runPd_stmt.
Proof. exact (gz_decomp_user_runPd_of GzReadUiPf.gz_inflate_hm_ui GzReadErrdeadPf.gz_inflate_hm_errdead). Qed.
Lemma gz_decomp_user_runPdS : GzReadRun.gz_decomp_user_runPdS_stmt.
Proof. exact (gz_decomp_user_runPdS_of GzReadUiPf.gz_inflate_hm_ui GzReadErrdeadPf.gz_inflate_hm_errdead). Qed.
Lemma gz_fetch_runPdL : GzReadRunL.gz_fetch_runPdL_stmt.
Proof.
  exact (gz_fetch_runPdL_of GzReadUiPf.gz_init2_ui GzReadUiPf.gz_resetH_ui GzReadUiPf.gz_inflate_hm_ui
           GzReadErrdeadPf.gz_inflate_hm_errdead).
Qed.
Lemma gz_fetch_runPdS : GzReadRun.gz_fetch_runPdS_stmt.
Proof.
  exact (gz_fetch_runPdS_of GzReadUiPf.gz_init2_ui GzReadUiPf.gz_resetH_ui GzReadUiPf.gz_inflate_hm_ui
           GzReadErrdeadPf.gz_inflate_hm_errdead).
Qed.
