(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRdOpsM GzGetsM DslZlibS
  GzRunBig GzRunBigPf GzReadBigPf GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsBigOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation RBI := GzReadBigPf.RBI.
#[local] Abbreviation kb := GzRunBigPf.kb.
#[local] Abbreviation OIG g := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g)).

 
 
 
Lemma bs_pk : forall {A} g (gof : A -> gzst) ex (m : GH -> SMG A) P (Q : A -> Prop),
  GzReadBigPf.big_step g gof ex m P -> (forall garb, GzReadSzPf.pk Q (m (ZHooksS.hooksS garb))) ->
  GzReadBigPf.big_step g gof ex m (fun a => P a /\ Q a).
Proof.
  intros A g gof ex m P Q H K garb gh a gh' E. destruct (H garb gh a gh' E) as (es & L & Pa & C).
  exists es. split; [exact L|]. split; [exact (conj Pa (K garb gh a gh' E)) | exact C].
Qed.

Lemma bigL0_of_step : forall {A} g (gof : A -> gzst) ex (m : GH -> SMG A) P,
  GzReadBigPf.big_step g gof ex m P -> kb g = 0%nat -> GzRunBigPf.gz_bigL 0 m (fun _ => True /\ True).
Proof.
  intros A g gof ex m P H K garb gh a gh' E. destruct (H garb gh a gh' E) as (es & L & _ & C).
  exists es. split; [exact L|]. split; [destruct C as [C | (C & _)]; lia | split; exact I].
Qed.

 
Lemma gs_take1 : forall g, GzRunBigPf.gsame g (GzRdOpsM.gz_take1 g).
Proof. intros g. unfold GzRunBigPf.gsame. destruct g; cbn; repeat split; reflexivity. Qed.
Lemma gs_push_empty : forall c g, GzRunBigPf.gsame g (GzRdOpsM.gz_push_empty c g).
Proof. intros c g. unfold GzRunBigPf.gsame. destruct g; cbn; repeat split; reflexivity. Qed.
Lemma gs_push : forall c g, GzRunBigPf.gsame g (GzRdOpsM.gz_push c g).
Proof. intros c g. unfold GzRunBigPf.gsame. destruct g; cbn; repeat split; reflexivity. Qed.
Lemma gs_slide : forall g, GzRunBigPf.gsame g (GzRdOpsM.gz_slide g).
Proof. intros g. unfold GzRunBigPf.gsame. destruct g; cbn; repeat split; reflexivity. Qed.

 
Lemma ops_msgs_len :
  Z.of_nat (length GzRdOpsM.msg_fread_ovf) <= GzRunBigPf.MSG_LEN_MAX
  /\ Z.of_nat (length GzRdOpsM.msg_ungetc_room) <= GzRunBigPf.MSG_LEN_MAX.
Proof. vm_compute. split; discriminate. Qed.

 
Lemma bg_again : forall g, GzRunBigPf.pbound g ->
  GzReadBigPf.big_step g (fun g0 => g0) (fun _ => False) (fun hk => GzRdOpsM.gz_again_clear gzerr hk g)
    (fun g0 => GzReadBigPf.rk g g0).
Proof.
  intros g PB. apply GzReadBigPf.big_step_of_bigL0.
  eapply (GzRunBigPf.bigL_weaken 0 0); [lia | intros g0 R; split; [exact R | rewrite (GzReadBigPf.kb_rk _ _ R); lia] |].
  unfold GzRdOpsM.gz_again_clear. destruct (negb (gz_again g =? 0)).
  - apply GzReadBigPf.big_gzerr; [apply GzReadBigPf.rk_refl | exact PB | intros s Es; discriminate Es].
  - apply GzRunBigPf.bigL_ret. apply GzReadBigPf.rk_refl.
Qed.

 
 
 
 
Lemma bg_getc : forall f fuel sfuel ffuel g, (gz_mode g = GZ_READ -> RBI g) ->
  GzReadBigPf.big_step g snd (fun _ => True)
    (fun hk => GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                 fuel sfuel ffuel g)
    (fun _ => True).
Proof.
  intros f fuel sfuel ffuel g HR. unfold GzRdOpsM.gzgetc_m.
  apply GzReadBigPf.big_step_if; intros HM; [apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]|].
  assert (RB : RBI g) by (apply HR; destruct (Z.eqb_spec (gz_mode g) GZ_READ); [assumption | discriminate HM]).
  assert (PB : GzRunBigPf.pbound g) by (destruct RB as (PB & _); exact PB).
  apply GzReadBigPf.big_step_if; intros _; [apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]|].
  apply (GzReadBigPf.big_step_bind g (fun g0 => g0) (fun _ => False) snd _ _ _ (fun g0 => GzReadBigPf.rk g g0));
    [exact (bg_again g PB) | | intros _ _ []].
  intros g0 R0. cbv beta.
  assert (RB0 : RBI g0) by exact (GzReadBigPf.RBI_rk g g0 R0 RB).
  apply GzReadBigPf.big_step_if; intros _.
  - apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; apply GzReadBigPf.kb_le_gsame; apply gs_take1].
  - apply (GzReadBigPf.big_step_bind g0 snd (fun _ => True) snd _ _ _ (fun r => RBI (snd r))).
    + eapply GzReadBigPf.big_step_weaken; [| | apply GzReadBigPf.big_read; exact RB0];
        [intros r (R & _); exact R | intros r _ X; exact X].
    + intros [bytes g1] _. cbn [fst snd].
      destruct bytes; (apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]).
    + intros [bytes g1] _ _. cbn [fst snd]. destruct bytes; (apply GzRunBigPf.bigL_ret; split; exact I).
Qed.

 
Lemma bg_getc_macro : forall f fuel sfuel ffuel g, (gz_mode g = GZ_READ -> RBI g) ->
  GzReadBigPf.big_step g snd (fun _ => True)
    (fun hk => GzRdOpsM.gzgetc_macro_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                 fuel sfuel ffuel g)
    (fun _ => True).
Proof.
  intros f fuel sfuel ffuel g HR. unfold GzRdOpsM.gzgetc_macro_m.
  apply GzReadBigPf.big_step_if; intros _.
  - apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; apply GzReadBigPf.kb_le_gsame; apply gs_take1].
  - exact (bg_getc f fuel sfuel ffuel g HR).
Qed.

 
Lemma bg_fread : forall f fuel sfuel ffuel size nitems g, (gz_mode g = GZ_READ -> RBI g) ->
  GzReadBigPf.big_step g (fun r => snd r) (fun _ => True)
    (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                 fuel sfuel ffuel size nitems g)
    (fun _ => True).
Proof.
  intros f fuel sfuel ffuel size nitems g HR. unfold GzRdOpsM.gzfread_m.
  apply GzReadBigPf.big_step_if; intros HM; [apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]|].
  assert (RB : RBI g) by (apply HR; destruct (Z.eqb_spec (gz_mode g) GZ_READ); [assumption | discriminate HM]).
  assert (PB : GzRunBigPf.pbound g) by (destruct RB as (PB & _); exact PB).
  apply GzReadBigPf.big_step_if; intros _; [apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]|].
  apply (GzReadBigPf.big_step_bind g (fun g0 => g0) (fun _ => False) (fun r => snd r) _ _ _
           (fun g0 => GzReadBigPf.rk g g0)); [exact (bg_again g PB) | | intros _ _ []].
  intros g0 R0. cbv beta.
  assert (RB0 : RBI g0) by exact (GzReadBigPf.RBI_rk g g0 R0 RB).
  assert (PB0 : GzRunBigPf.pbound g0) by (destruct RB0 as (PB0 & _); exact PB0).
  apply GzReadBigPf.big_step_if; intros _.
  - apply GzReadBigPf.big_step_if; intros _; [apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]|].
    apply GzReadBigPf.big_step_of_bigL0.
    apply (GzRunBigPf.bigL_bind0 _ _ (fun g1 => GzReadBigPf.rk g0 g1)).
    + apply GzReadBigPf.big_gzerr; [apply GzReadBigPf.rk_refl | exact PB0 | intros s Es; injection Es as <-;
        exact (proj1 ops_msgs_len)].
    + intros g1 R1. apply GzRunBigPf.bigL_ret. split; [exact I | cbn [snd]; rewrite (GzReadBigPf.kb_rk _ _ R1); lia].
  - apply GzReadBigPf.big_step_if; intros _; [apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]|].
    apply (GzReadBigPf.big_step_bind g0 snd (fun _ => True) (fun r => snd r) _ _ _ (fun r => RBI (snd r))).
    + eapply GzReadBigPf.big_step_weaken; [| | apply GzReadBigPf.big_read; exact RB0];
        [intros r (R & _); exact R | intros r _ X; exact X].
    + intros [bytes g1] _. cbn [fst snd]. apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia].
    + intros [bytes g1] _ _. cbn [fst snd]. apply GzRunBigPf.bigL_ret. split; exact I.
Qed.

 
Lemma bg_ungetc : forall f sfuel ffuel c g, (gz_mode g = GZ_READ -> RBI g /\ GzReadSzPf.SZ0 g) ->
  GzReadBigPf.big_step g snd (fun _ => True)
    (fun hk => GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                 sfuel ffuel c g)
    (fun _ => True).
Proof.
  intros f sfuel ffuel c g HR. unfold GzRdOpsM.gzungetc_m.
  apply GzReadBigPf.big_step_if; intros HM; [apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]|].
  destruct (HR ltac:(destruct (Z.eqb_spec (gz_mode g) GZ_READ); [assumption | discriminate HM])) as [RB Z0].
  assert (W0 : 0 < gz_want g) by (destruct RB as (_ & W & _); lia).
   
  match goal with
  | |- GzReadBigPf.big_step _ _ _ (fun hk => ZIface.sbind (@?M hk) (fun g1 => @?K hk g1)) _ =>
      assert (CONT : forall g1, RBI g1 ->
                GzReadBigPf.big_step g1 snd (fun _ => True) (fun hk => K hk g1) (fun _ => True))
  end.
  { intros g1 RB1. cbv beta.
    assert (PB1 : GzRunBigPf.pbound g1) by (destruct RB1 as (PB1 & _); exact PB1).
    apply GzReadBigPf.big_step_if; intros _; [apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]|].
    apply (GzReadBigPf.big_step_bind g1 (fun g2 => g2) (fun _ => False) snd _ _ _ (fun g2 => GzReadBigPf.rk g1 g2));
      [exact (bg_again g1 PB1) | | intros _ _ []].
    intros g2 R2. cbv beta.
    assert (RB2 : RBI g2) by exact (GzReadBigPf.RBI_rk g1 g2 R2 RB1).
    apply (GzReadBigPf.big_step_bind g2 snd (fun r => fst r = -1) snd _ _ _
             (fun r => RBI (snd r) /\ GzReadBigPf.pw g2 (snd r))).
    - destruct (negb (gz_skip g2 =? 0)).
      + unfold GzReadM.gz_skip_m. apply GzReadBigPf.big_skip_loop. exact RB2.
      + apply GzReadBigPf.big_step_ret; [split; [exact RB2 | apply GzReadBigPf.pw_refl] | cbn [snd]; lia].
    - intros [rs g3] [RB3 _]. cbn [fst snd] in RB3. cbv beta iota zeta. cbn [fst snd].
      assert (PB3 : GzRunBigPf.pbound g3) by (destruct RB3 as (PB3 & _); exact PB3).
      destruct (rs =? -1); [apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]|].
      destruct (c <? 0); [apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]|].
      destruct (gz_have g3 =? 0).
      + apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; apply GzReadBigPf.kb_le_gsame; apply gs_push_empty].
      + destruct (gz_have g3 =? 2 * gz_size g3).
        * destruct (GzReadM.gz_serious g3); [apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]|].
          apply GzReadBigPf.big_step_of_bigL0.
          apply (GzRunBigPf.bigL_bind0 _ _ (fun g4 => GzReadBigPf.rk g3 g4)).
          -- apply GzReadBigPf.big_gzerr; [apply GzReadBigPf.rk_refl | exact PB3 | intros s Es; injection Es as <-;
               exact (proj2 ops_msgs_len)].
          -- intros g4 R4. apply GzRunBigPf.bigL_ret.
             split; [exact I | cbn [snd]; rewrite (GzReadBigPf.kb_rk _ _ R4); lia].
        * apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; apply GzReadBigPf.kb_le_gsame].
          destruct (gz_next g3 =? 0).
          -- eapply GzRunBigPf.gsame_trans; [apply gs_slide | apply gs_push].
          -- apply gs_push.
    - intros [rs g3] _ E3. cbn [fst snd] in E3. subst rs. cbv beta iota zeta. cbn [fst snd].
      replace (-1 =? -1) with true by reflexivity. apply GzRunBigPf.bigL_ret. split; exact I. }
   
  destruct ((gz_how g =? LOOK) && (gz_have g =? 0)).
  - apply (GzReadBigPf.big_step_bind g (fun g1 => g1) (fun _ => True) snd _ _ _
             (fun g1 => RBI g1 /\ (gz_size g1 = 0 -> GzReadM.gz_serious g1 = true /\ gz_again g1 = 0))).
    + apply (GzReadBigPf.big_step_bind g snd (fun r => fst r = -1 /\ gz_have (snd r) = gz_have g) (fun g1 => g1) _ _ _
               (fun r => (RBI (snd r) /\ GzReadBigPf.pw g (snd r))
                         /\ (GzReadSzPf.szr g (snd r) /\ (gz_size (snd r) = 0 -> GzReadM.gz_serious (snd r) = true)))).
      * apply bs_pk; [apply GzReadBigPf.big_look; exact RB | intros garb; apply GzReadSzPf.look_sz; [exact Z0 | exact W0]].
      * intros r ((RB1 & _) & ((S1 & _ & _) & E1)). apply GzReadBigPf.big_step_ret; [| lia].
        split; [exact RB1|]. intros Hs. split; [exact (E1 Hs) | exact (proj2 (S1 Hs))].
      * intros r ((RB1 & _) & ((S1 & _ & _) & E1)) _. apply GzRunBigPf.bigL_ret.
        split; [split; [exact RB1 | intros Hs; split; [exact (E1 Hs) | exact (proj2 (S1 Hs))]] | exact I].
    + intros g1 [RB1 _]. exact (CONT g1 RB1).
    + intros g1 [RB1 SE1] _. cbv beta.
      destruct (Z.eq_dec (gz_size g1) 0) as [S0|S1].
      * destruct (SE1 S0) as [SR AG]. rewrite SR, AG, S0. cbn. apply GzRunBigPf.bigL_ret. split; exact I.
      * apply (bigL0_of_step g1 snd (fun _ => True) _ (fun _ => True)); [exact (CONT g1 RB1)|].
        unfold GzRunBigPf.kb. destruct (Z.eqb_spec (gz_size g1) 0); [contradiction | reflexivity].
  - apply (GzReadBigPf.big_step_bind g (fun g1 => g1) (fun _ => False) snd _ _ _ (fun g1 => g1 = g)).
    + apply GzReadBigPf.big_step_ret; [reflexivity | lia].
    + intros g1 ->. exact (CONT g RB).
    + intros _ _ [].
Qed.

 
Lemma bg_gets : forall f sf len g, (gz_mode g = GZ_READ -> RBI g) ->
  GzReadBigPf.big_step g snd (fun _ => True)
    (fun hk => GzGetsM.gzgets_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f len g)
    (fun _ => True).
Proof.
  intros f sf len g HR. unfold GzGetsM.gzgets_m.
  destruct (len <? 1). { apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]. }
  destruct (negb (gz_mode g =? GZ_READ)) eqn:EM. { apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]. }
  assert (RB : RBI g) by (apply HR; apply negb_false_iff, Z.eqb_eq in EM; exact EM).
  assert (PB : GzRunBigPf.pbound g) by (destruct RB as (PB & _); exact PB).
  destruct (negb (gz_err g =? ZIface.Z_OK) && negb (gz_err g =? ZIface.Z_BUF_ERROR) && (gz_again g =? 0)
            && (gz_have g =? 0)).
  { apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]. }
  apply (GzReadBigPf.big_step_bind g (fun g0 => g0) (fun _ => False) snd _ _ _ (fun g0 => GzReadBigPf.rk g g0)).
  - apply GzReadBigPf.big_step_of_bigL0.
    eapply (GzRunBigPf.bigL_weaken 0 0);
      [lia | intros g0 R; split; [exact R | rewrite (GzReadBigPf.kb_rk _ _ R); lia] |].
    destruct (negb (gz_again g =? 0));
      [apply GzReadBigPf.big_gzerr; [apply GzReadBigPf.rk_refl | exact PB | intros s Es; discriminate Es]
      | apply GzRunBigPf.bigL_ret; apply GzReadBigPf.rk_refl].
  - intros g0 R0. cbv beta.
    assert (RB0 : RBI g0) by exact (GzReadBigPf.RBI_rk g g0 R0 RB).
    apply (GzReadBigPf.big_step_bind g0 snd (fun r => fst r = -1) snd _ _ _ (fun r => RBI (snd r))).
    + destruct (negb (gz_skip g0 =? 0)).
      * eapply GzReadBigPf.big_step_weaken; [| | unfold GzReadM.gz_skip_m; apply GzReadBigPf.big_skip_loop; exact RB0];
          [intros r (R & _); exact R | intros r _ X; exact X].
      * apply GzReadBigPf.big_step_ret; [exact RB0 | cbn [snd]; lia].
    + intros [rs g1] RB1. cbn [fst snd] in RB1. cbv beta iota. cbn [fst snd].
      destruct (rs =? -1). { apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]. }
      cbv zeta.
      apply (GzReadBigPf.big_step_bind g1 snd (fun _ => True) snd _ _ _ (fun r => RBI (snd r))).
      * destruct (len - 1 =? 0). { apply GzReadBigPf.big_step_ret; [exact RB1 | cbn [snd]; lia]. }
        apply GzGetsBigOI.gb_loop. exact RB1.
      * intros [bytes g2] _. cbv beta iota.
        destruct ((length bytes =? 0)%nat && (1 <? len));
          (apply GzReadBigPf.big_step_ret; [exact I | cbn [snd]; lia]).
      * intros [bytes g2] _ _. cbv beta iota.
        destruct ((length bytes =? 0)%nat && (1 <? len)); (apply GzRunBigPf.bigL_ret; split; exact I).
    + intros [rs g1] _ E1. cbn [fst snd] in E1. subst rs. cbv beta iota.
      replace (-1 =? -1) with true by reflexivity.
      apply GzRunBigPf.bigL_ret. split; exact I.
  - intros _ _ [].
Qed.

 
 
 
Lemma rbi_of_oi : forall g, OIG g -> gz_mode g = GZ_READ -> RBI g.
Proof.
  intros g OI HM. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz in OI.
  destruct OI as (_ & [(_ & H & WQ & _) | (HW & _)] & _).
  - exact (GzReadBigPf.RBI_of_rhinv_wq g H WQ).
  - rewrite HM in HW. discriminate HW.
Qed.

Lemma rbi_sz_of_oi : forall g, OIG g -> gz_mode g = GZ_READ -> RBI g /\ GzReadSzPf.SZ0 g.
Proof.
  intros g OI HM. pose proof (rbi_of_oi g OI HM) as RB.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz in OI.
  destruct OI as (_ & [(_ & _ & _ & _ & _ & _ & SZ) | (HW & _)] & _).
  - exact (conj RB SZ).
  - rewrite HM in HW. discriminate HW.
Qed.

 
 
 
Theorem gzfread_big2 : forall (g : GzStateS.gzst) (size nitems : Z) (f sf : nat), OIG g -> 0 <= size -> 0 <= nitems ->
  GzRunBig.gz_big_run g (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr)
                           (@GzReadFuel.rd_decomp strerr f) hk f sf f size nitems g).
Proof.
  intros g size nitems f sf OI _ _. apply (GzReadBigPf.big_run_of_step g (fun r => snd r) (fun _ => True) _ (fun _ => True)).
  apply bg_fread. exact (rbi_of_oi g OI).
Qed.

Theorem gzgetc_big2 : forall (g : GzStateS.gzst) (f sf : nat), OIG g ->
  GzRunBig.gz_big_run g (fun hk => GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr)
                           (@GzReadFuel.rd_decomp strerr f) hk f sf f g).
Proof.
  intros g f sf OI. apply (GzReadBigPf.big_run_of_step g snd (fun _ => True) _ (fun _ => True)).
  apply bg_getc. exact (rbi_of_oi g OI).
Qed.

Theorem gzgetc_macro_big2 : forall (g : GzStateS.gzst) (f sf : nat), OIG g ->
  GzRunBig.gz_big_run g (fun hk => GzRdOpsM.gzgetc_macro_m strerr gzerr (@GzReadFuel.rd_look strerr)
                           (@GzReadFuel.rd_decomp strerr f) hk f sf f g).
Proof.
  intros g f sf OI. apply (GzReadBigPf.big_run_of_step g snd (fun _ => True) _ (fun _ => True)).
  apply bg_getc_macro. exact (rbi_of_oi g OI).
Qed.

Theorem gzungetc_big2 : forall (g : GzStateS.gzst) (c : Z) (f sf : nat), OIG g ->
  GzRunBig.gz_big_run g (fun hk => GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr)
                           (@GzReadFuel.rd_decomp strerr f) hk sf f c g).
Proof.
  intros g c f sf OI. apply (GzReadBigPf.big_run_of_step g snd (fun _ => True) _ (fun _ => True)).
  apply bg_ungetc. exact (rbi_sz_of_oi g OI).
Qed.

Theorem gzgets_big2 : forall (g : GzStateS.gzst) (len : Z) (f sf : nat), OIG g -> 0 <= len ->
  GzRunBig.gz_big_run g (fun hk => GzGetsM.gzgets_m strerr gzerr (@GzReadFuel.rd_look strerr)
                           (@GzReadFuel.rd_decomp strerr f) hk sf f len g).
Proof.
  intros g len f sf OI _. apply (GzReadBigPf.big_run_of_step g snd (fun _ => True) _ (fun _ => True)).
  apply bg_gets. exact (rbi_of_oi g OI).
Qed.
