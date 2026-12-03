(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRunFacts GzReadRun
  GzReadRunPf GzqS GzqM GzBytesL GzReadCarS GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState Inflate InflateSync.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.

 
Definition rdir55 (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
  Permutation (gz_blks (snd r)) kept /\ gz_self (snd r) = gz_self g /\ GzReadRun.gz_msgok (snd r).

Lemma skip_have_blks55 : forall g, gz_blks (GzReadM.gz_skip_have_m g) = gz_blks g.
Proof. intros g. destruct g. reflexivity. Qed.
Lemma skip_have_self55 : forall g, gz_self (GzReadM.gz_skip_have_m g) = gz_self g.
Proof. intros g. destruct g. reflexivity. Qed.
Lemma skip_have_msgok55 : forall g, GzReadRun.gz_msgok g -> GzReadRun.gz_msgok (GzReadM.gz_skip_have_m g).
Proof. intros g H. destruct g. exact H. Qed.

Lemma gzdirect_runB55 : forall g, (GzqS.gzdirect_looks g = true -> GzReadRun.gz_rinvE g) -> GzReadRun.gz_msgok g ->
  GzRunFacts.gz_runL 4 4 ZHooksD.G0 (fun hk => GzqM.gzdirect_hm hk g) (gz_blks g) (rdir55 g).
Proof.
  intros g RI MO. unfold GzqM.gzdirect_hm.
  destruct (GzqS.gzdirect_looks g) eqn:LK.
  - eapply (GzRunFacts.gz_runL_weaken ((4 + 0) + 0) ((4 + 0) + 0) 4 4); [lia | lia | intros a k H; exact H |].
    eapply (GzRunFacts.gz_runL_bind (4 + 0) (4 + 0) 0 0 ZHooksD.G0 _ _ (gz_blks g)
              (fun g1 kept => Permutation (gz_blks g1) kept /\ gz_self g1 = gz_self g /\ GzReadRun.gz_msgok g1));
      [lia | |].
    + eapply (GzRunFacts.gz_runL_bind 4 4 0 0 ZHooksD.G0 (fun hk => @GzReadFuel.rd_look strerr _ hk g) _ (gz_blks g)
                (GzReadRun.rrelB g)); [lia | exact (GzReadRunPf.gz_look_runB g (RI eq_refl)) |].
      intros [r0 g0] kept (P & S & M). cbn [snd] in P, S, M.
      apply GzRunFacts.gz_runL_ret; [lia | lia |].
      rewrite skip_have_blks55, skip_have_self55. split; [exact P|]. split; [exact S | exact (skip_have_msgok55 _ M)].
    + intros g1 kept (P & S & M). apply GzRunFacts.gz_runL_ret; [lia | lia |].
      unfold rdir55. cbn [snd]. split; [exact P|]. split; [exact S | exact M].
  - eapply (GzRunFacts.gz_runL_weaken (0 + 0) (0 + 0) 4 4); [lia | lia | intros a k H; exact H |].
    eapply (GzRunFacts.gz_runL_bind 0 0 0 0 ZHooksD.G0 (fun _ => ZIface.sret g) _ (gz_blks g)
              (fun g1 kept => g1 = g /\ kept = gz_blks g)); [lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
    intros g1 kept (-> & ->). apply GzRunFacts.gz_runL_ret; [lia | lia |].
    unfold rdir55. cbn [snd]. split; [apply Permutation_refl|]. split; [reflexivity | exact MO].
Qed.

 


Definition kp55 (g g' : gzst) : Prop :=
  gz_mode g' = gz_mode g /\ gz_pos g' = gz_pos g /\ gz_skip g' = gz_skip g
  /\ 0 <= gz_avail_in g' /\ 0 <= gz_have g' /\ GzReadRun.gz_wq g'.

Ltac kpg := unfold kp55, GzReadRun.gz_wq in *; cbn in *; intuition (try lia; eauto).

Section Keeps.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.
  #[local] Abbreviation T := (fun _ : G => True).

  Lemma any_post55 : forall {A} (m : ZIface.SM G A), GzBytesL.sm_postI T (fun _ => True) m.
  Proof using. intros A m s a s' _ _. split; exact I. Qed.

  Lemma kp55_error_m : forall g0 g e msg al, kp55 g0 g -> kp55 g0 (gz_error_m g e msg al).
  Proof using.
    intros g0 g e msg al K. unfold gz_error_m.
    destruct msg as [s|]; [destruct (e =? Z_MEM_ERROR); [| destruct al] |]; destruct g; kpg.
  Qed.

  Lemma kp55_error_h : forall g0 g e msg, kp55 g0 g ->
    GzBytesL.sm_postI T (kp55 g0) (GzErrorS.gz_error_h hk g e msg).
  Proof using.
    intros g0 g e msg K. unfold GzErrorS.gz_error_h.
    eapply GzBytesL.sm_postI_bindQ; [apply any_post55|]. intros _ _.
    destruct msg as [s|]; [destruct (e =? Z_MEM_ERROR) |].
    - apply GzBytesL.sm_postI_ret. exact (kp55_error_m _ _ _ _ _ K).
    - eapply GzBytesL.sm_postI_bindQ; [apply any_post55|]. intros r _.
      apply GzBytesL.sm_postI_ret. exact (kp55_error_m _ _ _ _ _ K).
    - apply GzBytesL.sm_postI_ret. exact (kp55_error_m _ _ _ _ _ K).
  Qed.

  Lemma kp55_load : forall g0 g len, kp55 g0 g ->
    GzBytesL.sm_postI T (fun r => kp55 g0 (snd r)) (GzReadM.gz_load_m strerr (@GzErrorS.gz_error_h) hk g len).
  Proof using.
    intros g0 g len K. unfold GzReadM.gz_load_m. cbv zeta.
    assert (K0 : kp55 g0 (gz_set_again 0 g)) by (destruct g; kpg).
    assert (K1 : kp55 g0 (gz_set_again 1 (gz_set_again 0 g))) by (destruct g; kpg).
    eapply GzBytesL.sm_postI_bindQ; [apply any_post55|]. intros _ _.
    eapply GzBytesL.sm_postI_bindQ; [apply any_post55|]. intros [ret bytes] _.
    destruct (ret <? 0).
    - eapply GzBytesL.sm_postI_bindQ; [apply any_post55|]. intros e _.
      destruct (e =? GzReadM.EAGAIN).
      + destruct (negb _); [apply GzBytesL.sm_postI_ret; exact K1|].
        eapply GzBytesL.sm_postI_bindQ; [apply kp55_error_h; exact K1|]. intros g2 H2. apply GzBytesL.sm_postI_ret. exact H2.
      + eapply GzBytesL.sm_postI_bindQ; [apply kp55_error_h; exact K0|]. intros g2 H2. apply GzBytesL.sm_postI_ret. exact H2.
    - destruct (ret =? 0); apply GzBytesL.sm_postI_ret; cbn [snd]; [destruct g; kpg | exact K0].
  Qed.

  Lemma kp55_avail : forall g0 g, kp55 g0 g ->
    GzBytesL.sm_postI T (fun r => kp55 g0 (snd r)) (GzReadM.gz_avail_m strerr (@GzErrorS.gz_error_h) hk g).
  Proof using.
    intros g0 g K. unfold GzReadM.gz_avail_m.
    destruct (negb _); [apply GzBytesL.sm_postI_ret; exact K|]. destruct (negb _); [apply GzBytesL.sm_postI_ret; exact K|].
    destruct (gz_in g) as [[bi ii]|]; [| apply GzBytesL.sm_postI_ret; exact K]. cbv zeta.
    assert (KA : 0 <= gz_avail_in g) by (unfold kp55 in K; tauto).
    eapply GzBytesL.sm_postI_bindQ; [apply kp55_load; destruct g; kpg|].
    intros [[rc bytes] g1] K1. cbn [snd] in K1.
    destruct (rc =? -1); apply GzBytesL.sm_postI_ret; cbn [snd]; destruct g1; kpg.
  Qed.

   
  Lemma init_wq55 : GzBytesL.sm_postI T
      (fun r : option InflateState.inflate_state * ZIface.ZRet => match fst r with Some st => GzReadCarS.wq st | None => True end)
      (Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z hk) (ZIface.mkZCall [] 0 ZIface.zstrm0) 31).
  Proof using.
    intros s [ost zr] s' _ E. split; [| exact I].
    destruct ost as [st|]; [exact (GzReadRunPf.gz_init2_wq _ _ _ _ _ _ _ E) | exact I].
  Qed.

  Lemma reset_wq55 : forall st z, GzReadCarS.wq st -> GzBytesL.sm_postI T
      (fun r : InflateState.inflate_state * ZIface.zstrm * Z => GzReadCarS.wq (fst (fst r)))
      (InflateSync.inflateResetH_m (ZHooksS.gh_z hk) st z).
  Proof using.
    intros st z W s [[st' z'] rc] s' _ E. split; [| exact I]. exact (GzReadRunPf.gz_resetH_wq _ _ _ _ _ _ _ _ _ W E).
  Qed.

  Lemma kp55_reset : forall g0 g, kp55 g0 g -> GzBytesL.sm_postI T (kp55 g0) (GzReadM.gz_inf_reset hk g).
  Proof using.
    intros g0 g K. unfold GzReadM.gz_inf_reset.
    destruct (gz_strm g) as [|z ds|z st] eqn:ES; try (apply GzBytesL.sm_postI_ret; exact K).
    assert (W : GzReadCarS.wq st).
    { unfold kp55, GzReadRun.gz_wq in K. destruct K as (_ & _ & _ & _ & _ & K). exact (K z st ES). }
    eapply GzBytesL.sm_postI_bindQ; [apply reset_wq55; exact W|]. intros [[st' z'] x] W'. cbn [fst] in W'.
    apply GzBytesL.sm_postI_ret.
    destruct K as (K1 & K2 & K3 & K4 & K5 & _). destruct g. cbn in *.
    unfold kp55, GzReadRun.gz_wq. cbn. split; [exact K1|]. split; [exact K2|]. split; [exact K3|].
    split; [exact K4|]. split; [exact K5|]. intros z1 st1 E1. injection E1 as <- <-. exact W'.
  Qed.

  Lemma kp55_alloc : forall g0 g, kp55 g0 g ->
    GzBytesL.sm_postI T (fun r => kp55 g0 (snd r)) (GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) hk g).
  Proof using.
    intros g0 g K. unfold GzReadM.gz_look_alloc.
    destruct (negb _); [apply GzBytesL.sm_postI_ret; exact K|]. cbv zeta.
    eapply GzBytesL.sm_postI_bindQ; [apply any_post55|]. intros ri _.
    eapply GzBytesL.sm_postI_bindQ; [apply any_post55|]. intros ro _.
    assert (KE : kp55 g0 (gz_set_out None (gz_set_in None g))) by (destruct g; kpg).
    destruct ri as [[bi fi]|]; destruct ro as [[bo fo]|].
    - eapply GzBytesL.sm_postI_bindQ; [apply init_wq55|]. intros [ost zr] W. cbn [fst] in W. destruct ost as [st|].
      + apply GzBytesL.sm_postI_ret. cbn [snd].
        destruct K as (K1 & K2 & K3 & K4 & K5 & _). destruct g. cbn in *.
        unfold kp55, GzReadRun.gz_wq. cbn. split; [exact K1|]. split; [exact K2|]. split; [exact K3|].
        split; [lia|]. split; [exact K5|]. intros z1 st1 E1. injection E1 as <- <-. exact W.
      + eapply GzBytesL.sm_postI_bindQ; [apply any_post55|]. intros _ _.
        eapply GzBytesL.sm_postI_bindQ; [apply any_post55|]. intros _ _.
        eapply GzBytesL.sm_postI_bindQ; [apply kp55_error_h; destruct g; kpg|].
        intros g2 H2. apply GzBytesL.sm_postI_ret. exact H2.
    - eapply GzBytesL.sm_postI_bindQ; [apply any_post55|]. intros _ _.
      eapply GzBytesL.sm_postI_bindQ; [apply any_post55|]. intros _ _.
      eapply GzBytesL.sm_postI_bindQ; [apply kp55_error_h; exact KE|].
      intros g2 H2. apply GzBytesL.sm_postI_ret. exact H2.
    - eapply GzBytesL.sm_postI_bindQ; [apply any_post55|]. intros _ _.
      eapply GzBytesL.sm_postI_bindQ; [apply any_post55|]. intros _ _.
      eapply GzBytesL.sm_postI_bindQ; [apply kp55_error_h; exact KE|].
      intros g2 H2. apply GzBytesL.sm_postI_ret. exact H2.
    - eapply GzBytesL.sm_postI_bindQ; [apply any_post55|]. intros _ _.
      eapply GzBytesL.sm_postI_bindQ; [apply any_post55|]. intros _ _.
      eapply GzBytesL.sm_postI_bindQ; [apply kp55_error_h; exact KE|].
      intros g2 H2. apply GzBytesL.sm_postI_ret. exact H2.
  Qed.

  Lemma kp55_look : forall g, kp55 g g -> GzBytesL.sm_postI T (fun r => kp55 g (snd r)) (GzReadFuel.rd_look strerr hk g).
  Proof using.
    intros g K0. unfold GzReadFuel.rd_look, GzReadM.gz_look_m.
    eapply GzBytesL.sm_postI_bindQ; [apply kp55_alloc; exact K0|]. intros [ok g1] K1. cbn [snd] in K1.
    destruct (negb ok); [apply GzBytesL.sm_postI_ret; exact K1|]. cbv zeta.
    assert (HC : forall g2, kp55 g g2 ->
               GzBytesL.sm_postI T (fun r : Z * gzst => kp55 g (snd r))
                 (ZIface.sbind (GzReadM.gz_inf_reset hk g2)
                    (fun g3 => ZIface.sret (0, gz_set_direct 0 (gz_set_junk (if gz_junk g2 =? -1 then 0 else 1)
                                                                  (gz_set_how GZIP g3)))))).
    { intros g2 K2. eapply GzBytesL.sm_postI_bindQ; [apply kp55_reset; exact K2|]. intros g3 K3.
      apply GzBytesL.sm_postI_ret. cbn [snd]. destruct g3; kpg. }
    destruct (_ || _).
    - destruct (_ && _); [| apply HC; exact K1].
      eapply GzBytesL.sm_postI_bindQ; [apply kp55_avail; exact K1|]. intros [rc g2] K2. cbn [snd] in K2.
      destruct (rc =? -1); [apply GzBytesL.sm_postI_ret; exact K2|].
      destruct (gz_avail_in g2 =? 0); [apply GzBytesL.sm_postI_ret; exact K2|]. apply HC. exact K2.
    - eapply GzBytesL.sm_postI_bindQ; [apply kp55_avail; exact K1|]. intros [rc g2] K2. cbn [snd] in K2.
      destruct (rc =? -1); [apply GzBytesL.sm_postI_ret; exact K2|].
      destruct (_ || _); [apply GzBytesL.sm_postI_ret; exact K2|].
      destruct (_ && _).
      + eapply GzBytesL.sm_postI_bindQ; [apply kp55_reset; exact K2|]. intros g3 K3.
        apply GzBytesL.sm_postI_ret. cbn [snd]. destruct g3; kpg.
      + apply GzBytesL.sm_postI_ret. cbn [snd].
        destruct (gz_out g2) as [[bo oo]|]; destruct g2; kpg.
  Qed.

  

  Lemma gzdirect_keeps55 : forall g, (GzqS.gzdirect_looks g = true -> kp55 g g) -> GzBytesL.sm_postI T
      (fun r => fst r = GzqS.gzdirect_m (snd r)
                /\ ((GzqS.gzdirect_looks g = false /\ snd r = g)
                    \/ (GzqS.gzdirect_looks g = true /\ exists g0, kp55 g g0 /\ snd r = GzReadM.gz_skip_have_m g0)))
      (GzqM.gzdirect_hm hk g).
  Proof using.
    intros g K. unfold GzqM.gzdirect_hm.
    destruct (GzqS.gzdirect_looks g) eqn:LK.
    - eapply GzBytesL.sm_postI_bindQ with (Q := fun g1 => exists g0, kp55 g g0 /\ g1 = GzReadM.gz_skip_have_m g0).
      { eapply GzBytesL.sm_postI_bindQ; [apply kp55_look; exact (K eq_refl)|]. intros [r0 g0] K'. cbn [snd] in K'.
        apply GzBytesL.sm_postI_ret. exists g0. split; [exact K' | reflexivity]. }
      intros g1 H. apply GzBytesL.sm_postI_ret. cbn [fst snd]. split; [reflexivity|]. right. split; [reflexivity | exact H].
    - eapply GzBytesL.sm_postI_bindQ with (Q := fun g1 => g1 = g); [apply GzBytesL.sm_postI_ret; reflexivity|].
      intros g1 ->. apply GzBytesL.sm_postI_ret. cbn [fst snd]. split; [reflexivity|]. left. split; reflexivity.
  Qed.
End Keeps.

Lemma gzdirect_m_range55 : forall g, 0 <= GzqS.gzdirect_m g <= 1.
Proof using. intros g. unfold GzqS.gzdirect_m. destruct (gz_direct g =? 1); lia. Qed.

Lemma rhinv_have_le55 : forall g, GzReadM.gz_rhinv g -> 0 <= gz_have g <= 2 * 65536 /\ 0 <= gz_avail_in g.
Proof using.
  intros g (M & HW & B & H0 & H1 & A & NI & SK & AG & EO & PA & GZ & SZ & W & S & _).
  split; [| lia]. destruct (Z.lt_total 0 (gz_have g)) as [P|[P|P]]; [destruct (H1 P); lia | lia | lia].
Qed.

 
Lemma kp55_self : forall g, 0 <= gz_avail_in g -> 0 <= gz_have g -> GzReadRun.gz_wq g -> kp55 g g.
Proof using. intros g A H W. unfold kp55. tauto. Qed.

Lemma skip_have_mode55 : forall g, gz_mode (GzReadM.gz_skip_have_m g) = gz_mode g.
Proof using. intros g. destruct g. reflexivity. Qed.

 
Lemma skip_have_wq55 : forall g, GzReadRun.gz_wq g -> GzReadRun.gz_wq (GzReadM.gz_skip_have_m g).
Proof using. intros g W. destruct g. exact W. Qed.

 
Lemma s64_small55 : forall x, 0 <= x < 2^63 -> SysState.s64 x = x.
Proof using.
  intros x R. unfold SysState.s64, SysState.m64. rewrite Z.mod_small by lia.
  destruct (Z.ltb_spec x (2^63)); lia.
Qed.

Lemma skip_have_fields55 : forall g,
  gz_pos (GzReadM.gz_skip_have_m g) = SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))
  /\ gz_skip (GzReadM.gz_skip_have_m g) = gz_skip g - Z.min (gz_have g) (gz_skip g)
  /\ gz_have (GzReadM.gz_skip_have_m g) = gz_have g - Z.min (gz_have g) (gz_skip g).
Proof using. intros g. destruct g. split; [reflexivity | split; reflexivity]. Qed.

Lemma gz_runU_look55 : forall s g g0, 1 <= s <= 65536 -> GzBoundS.gz_runU (s - 1) g -> gz_have g = 0 -> kp55 g g0 ->
  gz_have (GzReadM.gz_skip_have_m g0) <= 2 * 65536 -> GzBoundS.gz_runU s (GzReadM.gz_skip_have_m g0).
Proof using.
  intros s g g0 S ((L1 & L2) & B) H0 (KM & KP & KS & KA & KH & _) HB.
  destruct (skip_have_fields55 g0) as (EP & ES & EH).
  unfold GzBoundS.gz_runU, GzBoundS.gz_lowU, GzBoundS.gz_sum in *. unfold GzBoundS.GZ_STEP in *.
  rewrite EP, ES, EH in *. rewrite KP, KS in *.
  set (n := Z.min (gz_have g0) (gz_skip g)) in *.
  assert (NR : 0 <= n <= gz_skip g /\ n <= gz_have g0) by (unfold n; lia).
  set (P := gz_pos g) in *. set (K := gz_skip g) in *. set (Hv := gz_have g0) in *.
  clearbody n P K Hv.
  rewrite s64_small55 by lia. lia.
Qed.

Lemma gz_runU_same55 : forall s g, 1 <= s -> GzBoundS.gz_runU (s - 1) g -> GzBoundS.gz_runU s g.
Proof using.
  intros s g S (L & B). split; [exact L|]. unfold GzBoundS.GZ_STEP in *. lia.
Qed.

Lemma gz_bndU_of_runU55 : forall s g, 0 <= s <= 65536 -> GzBoundS.gz_runU s g -> GzBoundS.gz_bndU g.
Proof using.
  intros s g S (L & B). split; [exact L|]. unfold GzBoundS.gz_sum, GzBoundS.GZ_STEP, GzBoundS.GZ_BND in *. lia.
Qed.


 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Lemma gz_msgok_of_rep55 : forall segs gd gi m L p g,
  GzStateP.gzrep segs gd gi m L p g -> GzReadRun.gz_msgok g.
Proof.
  intros segs gd gi m L p g HR.
  destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  _ & _ & _ & _ & _ & _ & _ & (_ & _ & MO & _) & _).
  unfold GzReadRun.gz_msgok, GzStateP.msg_ok in *. intros E.
  destruct (gz_msg g) as [|b s]; [reflexivity | destruct MO as [NE _]; contradiction].
Qed.
