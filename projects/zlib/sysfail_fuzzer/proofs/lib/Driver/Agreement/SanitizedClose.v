(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA PairA OwnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.J3 Require Import PhiPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzOIPre GzCloseOI GzCloseM GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import J3CapSitesSA J3CapLawsSA RunDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require ZKillGzSA ZArmsAInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require SanitizedArms.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
Import ListNotations.
Open Scope Z_scope.

Section Close.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation RX := (RXP_A (OWN_A resv PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A)).
  #[local] Abbreviation liftP := (@ZHooksS.zliftS PState bptr raw_malloc raw_free Z ZHooksD.G0).
  #[local] Abbreviation liftA := (@ZHooksS.zliftS PStateA aptr (amallocD resv) afreeD Z ZHooksD.G0).
  #[local] Abbreviation RS := (RSimD.RSD (CAP:=CAP_A) nstep nstep PhiP PhiPA RX).
  #[local] Abbreviation RAt := (RSimD.RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RX).

  Lemma close_lift g : OIdef.OI_D (DslZlibS.ZO_gz g) ->
    RS (liftP (fun hk => GzCloseM.gzclose_m hk g)) (liftA (fun hk => GzCloseM.gzclose_m hk g)).
  Proof.
    intros HO E w. unfold RSimD.RSDat.
    eapply rsim_pre; [|intros s1 mo1 s2 mo2 [HX HC]; exact (conj HC (conj HX (ZKillGzSA.CAP_A_K _ _ _ _ HC)))].
    apply rsim_pure. intros HC. pose proof (CAP_A_kgz _ _ _ _ HC) as HK.
    eapply rsim_post.
    - exact (ZKillGzSA.zliftS_K nstep nstep PhiP PhiPA raw_malloc (amallocD resv) raw_free afreeD RX
        (ZArmsAInstSA.RXA_perm resv) (HM_A resv) (HF_A resv)
        _ _ _ _ _ (GzCloseRunNoWfPf.gzclose_run_nowf_pf g (GzCloseOI.gzclose_ok_of_OI_D g HO)) E w
        ltac:(rewrite ZKillGzSA.GZT_KGZ; exact HK)).
    - intros r1 r2 s1 m1 s2 m2 (w' & (Ha & Hl) & H1 & H2 & HX & HCK).
      exists w'. split; [exact Ha|]. split; [exact H1|]. split; [exact H2|].
      split; [exact HX|]. eapply ZKillGzSA.CAP_K_A; [exact HCK|lia].
  Qed.

  Local Lemma close_r_lift g : OIdef.OI_D (DslZlibS.ZO_gz g) ->
    (GzStateS.gz_mode g =? GzStateS.GZ_READ) = true ->
    RS (liftP (fun hk => GzCloseM.gzclose_r_m hk g)) (liftA (fun hk => GzCloseM.gzclose_r_m hk g)).
  Proof.
    intros H M. pose proof (close_lift _ H) as R. unfold GzCloseM.gzclose_m in R. rewrite M in R. exact R.
  Qed.

  Local Lemma close_w_lift g : OIdef.OI_D (DslZlibS.ZO_gz g) ->
    (GzStateS.gz_mode g =? GzStateS.GZ_READ) = false ->
    (GzStateS.gz_mode g =? GzStateS.GZ_WRITE) = true ->
    RS (liftP (fun hk => GzCloseM.gzclose_w_m hk g)) (liftA (fun hk => GzCloseM.gzclose_w_m hk g)).
  Proof.
    intros H M W. pose proof (close_lift _ H) as R. unfold GzCloseM.gzclose_m in R. rewrite M, W in R. exact R.
  Qed.

  Local Ltac lift_atom := idtac;
    lazymatch goal with
    | |- RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ _) _ _ =>
        first [apply close_lift | apply close_r_lift | apply close_w_lift]; assumption
    | _ => gratom_prim
    end.

  Lemma close_bridge : SanitizedArms.armI resv 58%N.
  Proof.
    intros E w HR HO.
    change (RAt E w (GzCloseArmS.op_gz_close raw_malloc raw_free ps_so set_so_ps)
      (GzCloseArmS.op_gz_close (amallocD resv) afreeD psa_so set_so_psa) eqA).
    pose proof (RXA_get resv) as HXget. pose proof (RXA_set resv) as HXset.
    pose proof (ZArmsAInstSA.RXA_perm resv) as HXperm.
    pose proof EquivD.sub1 as Hsub. pose proof EquivD.same1 as Hsame. pose proof EquivD.io1 as Hio.
    unfold GzCloseArmS.op_gz_close. eapply RSDat_bind with
      (QA := fun _ a b => a = b /\ match a with Some (_,e) => GzOIPre.oiE e | None => True end).
    { eapply RSDat_post.
      - exact (dsl_hget_Rk (LROOM:=LROOM_A) nstep nstep PhiP PhiPA RX Lz K_GZ ARM_ROOM E w
          GzOIPre.oiE (GzOIPre.oiE_OKH _ HO) GzOIPre.oiE_empty HR).
      - intros w' a b (-> & _ & Ha). split; [reflexivity|exact Ha]. }
    intros w1 a b (<- & Ha). destruct a as [[slot e]|]; [|solve [cbv beta iota; grchain_with gratom_prim]].
    destruct (h_p e) as [o|] eqn:Hp; [destruct o as [bs|bs|z ds|z st|g|fd]|];
      try solve [cbv beta iota; grchain_with gratom_prim].
    pose proof (GzOIPre.OI_D_of_oiE e g Hp Ha) as HG.
    unfold GzCloseArmS.gzc_call.
    destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ) eqn:MR;
      destruct (GzStateS.gz_mode g =? GzStateS.GZ_WRITE) eqn:MW.
    1: { apply Z.eqb_eq in MR, MW. rewrite MR in MW. discriminate. }
    all: cbv beta iota; grchain_with lift_atom.
  Qed.
End Close.
