(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzGetsM DslZlibS
     GzRunBig GzRunBigPf GzReadBigPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation fuelS := GzReadM.GZ_RD_FUEL.
#[local] Abbreviation RBI := GzReadBigPf.RBI.
#[local] Abbreviation kb := GzRunBigPf.kb.

 
#[local] Abbreviation OIG g := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g)).

 
#[local] Abbreviation GGM g len :=
  (fun hk => GzGetsM.gzgets_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
               (@GzReadFuel.rd_decomp strerr fuelS) hk fuelS fuelS len g).

 
Lemma gb_kb_consume : forall n g, kb (GzGetsM.gz_x_consume n g) = kb g.
Proof. intros n g. destruct g. reflexivity. Qed.

Lemma gb_RBI_consume : forall n g, RBI g -> RBI (GzGetsM.gz_x_consume n g).
Proof.
  intros n g R. apply (GzReadBigPf.RBI_eq g); [destruct g; reflexivity | destruct g; reflexivity | destruct g; reflexivity |
    exact R].
Qed.

Lemma gb_kb_past1 : forall g, kb (gz_set_past 1 g) = kb g.
Proof. intros g. destruct g. reflexivity. Qed.

Lemma gb_RBI_past1 : forall g, RBI g -> RBI (gz_set_past 1 g).
Proof.
  intros g R. apply (GzReadBigPf.RBI_eq g); [destruct g; reflexivity | destruct g; reflexivity | destruct g; reflexivity |
    exact R].
Qed.

 
Ltac gb_copy IH RB1 :=
  cbv beta iota zeta;
  destruct (GzGetsM.eol_index _ 0) as [i|]; cbv beta iota zeta;
  (destruct (_ || _);
   [ apply GzReadBigPf.big_step_ret; [ exact (gb_RBI_consume _ _ RB1) | cbn [snd]; rewrite gb_kb_consume; lia ]
   | eapply GzReadBigPf.big_step_kb; [| apply IH; exact (gb_RBI_consume _ _ RB1)]; apply gb_kb_consume ]).

 
Lemma gb_loop : forall fuel df ffuel left acc g, RBI g ->
  GzReadBigPf.big_step g snd (fun _ => True)
    (fun hk => GzGetsM.gzgets_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr df) hk
                 fuel ffuel left acc g)
    (fun r => RBI (snd r)).
Proof.
  intros fuel df ffuel. induction fuel as [|fu IH]; intros left acc g RB; cbn [GzGetsM.gzgets_loop].
  { apply GzReadBigPf.big_step_ret; [exact RB | cbn [snd]; lia]. }
  destruct (gz_have g =? 0) eqn:EH.
  -  
    apply Z.eqb_eq in EH.
    apply (GzReadBigPf.big_step_bind g snd (fun r => fst r = -1 /\ gz_have (snd r) = 0) snd _ _ _
             (fun r => RBI (snd r) /\ GzReadBigPf.pw g (snd r))); [apply GzReadBigPf.big_fetch; [exact RB | exact EH] | |].
    + intros [rc g1] (RB1 & _). cbn [fst snd] in RB1. cbv beta iota. cbn [fst snd].
      destruct (true && (rc =? -1) && (gz_have g1 =? 0)).
      { apply GzReadBigPf.big_step_ret; [exact RB1 | cbn [snd]; lia]. }
      destruct (gz_have g1 =? 0).
      { apply GzReadBigPf.big_step_ret; [exact (gb_RBI_past1 g1 RB1) | cbn [snd]; rewrite gb_kb_past1; lia]. }
      gb_copy IH RB1.
    + intros [rc g1] (RB1 & _) (F & H1). cbn [fst snd] in RB1, F, H1. subst rc. cbv beta iota.
      rewrite H1. replace (true && (-1 =? -1) && (0 =? 0)) with true by reflexivity.
      apply GzRunBigPf.bigL_ret. split; [exact RB1 | exact I].
  -  
    apply (GzReadBigPf.big_step_bind g snd (fun _ => False) snd _ _ _ (fun r => r = (0, g))).
    + apply GzReadBigPf.big_step_ret; [reflexivity | cbn [snd]; lia].
    + intros r ->. cbv beta iota. cbn [fst snd].
      replace (false && (0 =? -1) && (gz_have g =? 0)) with false by reflexivity.
      rewrite EH. gb_copy IH RB.
    + intros _ _ [].
Qed.

 
Lemma gb_gets : forall g len, (gz_mode g = GZ_READ -> RBI g) ->
  GzReadBigPf.big_step g snd (fun _ => True) (GGM g len) (fun _ => True).
Proof.
  intros g len HR. unfold GzGetsM.gzgets_m.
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
        apply gb_loop. exact RB1.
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

 
Theorem gzgets_bigOI : forall (g : GzStateS.gzst) (len : Z), OIG g -> 0 <= len -> GzRunBig.gz_big_run g (GGM g len).
Proof.
  intros g len OI _. apply (GzReadBigPf.big_run_of_step g snd (fun _ => True) _ (fun _ => True)).
  apply gb_gets. intros HM.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz in OI.
  destruct OI as (_ & [(_ & H & WQ & _) | (HW & _)] & _).
  - exact (GzReadBigPf.RBI_of_rhinv_wq g H WQ).
  - rewrite HM in HW. discriminate HW.
Qed.
