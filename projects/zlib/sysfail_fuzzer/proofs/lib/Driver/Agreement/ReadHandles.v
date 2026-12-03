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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS ZHooksS GzOIPre GzqM GzDirectRunOI SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel GzRdOpsM GzGetsM.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef ZArmsGen DinvKeepS DinvKeepZ ZArmsModelS ZArmsModelSA ZArmsGenS ZArmsGenS48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS ArmsGz4951S GzRdArmsS GzGetsArmS GzGetsRunOI GzGetsDinv43S GzRdRunOIS GzRdDinvS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import J3CapSitesSA J3CapLawsSA RunDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require ZArmsAInstSA ZArmsRgzkSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require FrameSlots ReadResult SlotReads SanitizedArms ReadLog ReadArms SanitizedDispatch FlushLog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require MainCode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS GzCloseOI GzReadFuel GzErrorS StrError GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadArmS GzReadGzreadCS GzRdRun39.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import KillTblSA ZArmsKitkSA.
Import ListNotations.
Open Scope Z_scope.


Section Fetch.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation RX := (RXP_A (OWN_A resv PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A)).
  #[local] Abbreviation RW := (RSimD.RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RX).
  Local Ltac begin_hit op :=
    intros E w HR HO [[SW _] SI];
    unfold ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP,
      ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all;
    cbn [N.leb N.compare Pos.compare Pos.compare_cont]; unfold op;
    pose proof (RXA_get resv) as HXget; pose proof (RXA_set resv) as HXset;
    pose proof EquivD.sub1 as Hsub; pose proof EquivD.same1 as Hsame; pose proof EquivD.io1 as Hio;
    eapply RSDat_bind; [exact (SlotReads.hit_fields resv E w HR HO)|];
    intros w1 hit hit2 [(<- & HR1 & HB) F1];
    eapply RSDat_bind; [apply (SlotReads.bounded_fields resv)|];
    intros w2 b b2 [<- F2].

  Local Ltac inspect hit hb :=
    let slot := fresh "slot" in let e := fresh "e" in let o := fresh "o" in let g := fresh "g" in
    let Hp := fresh "Hp" in let He := fresh "He" in let OI := fresh "OI" in
    destruct hit as [[slot e]|]; [|solve [cbv beta iota; apply RSDat_ret]];
    destruct (h_p e) as [o|] eqn:Hp; [destruct o as [payload|payload|z ds|z st|g|fd]|];
      try solve [cbv beta iota; apply RSDat_ret];
    destruct hb as [OI [He|He]]; [|subst e; discriminate Hp];
    pose proof (GzOIPre.OI_D_of_oiE e g Hp OI) as HG; cbv beta iota zeta.

  Local Ltac primitive := idtac;
    lazymatch goal with
    | |- RSDat _ _ _ _ _ _ _ (ZArmsGen.hstore _ _ _ _) _ _ => unfold ZArmsGen.hstore; gropen
    | _ => gratom_prim
    end.

  Local Ltac counted req HR SW :=
    eapply RSDat_bind;
    [exact (ReadLog.zliftS_RbW nstep nstep PhiP PhiPA raw_malloc (amallocD resv) raw_free afreeD RX
       (ZArmsAInstSA.RXA_perm resv) (HM_A resv) CL_A (HF_A resv) _ _ _ req _ _ 0 ltac:(lia) HR SW)
    |intros ? ? ? [<- _]; grchain_with primitive].

  Lemma ungetc_bridge : SanitizedDispatch.arm_at resv 42%N.
  Proof.
    begin_hit @GzRdArmsS.op_gz_ungetc. unfold GzRdArmsS.gz_of. inspect hit HB.
    rewrite F1 in F2. unfold SlotReads.fields in F2. injection F2 as Hh Ht HL Ha.
    assert (SW2 : SysState.sys_wf (zt_sys (d_t w2))) by (rewrite Ht; exact SW).
    destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ) eqn:MR.
    - apply Z.eqb_eq in MR.
      pose proof (FrameSlots.read_space w e g SI He Hp (GzOIPre.gz_rhinv_of_OI_D g HG MR)) as L.
      destruct (GzRdRunOIS.gzungetc_runOI GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g (Z.of_N b - 1) HG) as [j R].
      assert (Hcap : LROOM_A (length (d_blocks w2)) (GzRdDinvS.GZUNGETC_RUN_TICKS+0)) by (change (Z.of_nat (length (d_blocks w2)) + 12 + 15 <= 185); lia).
      counted (ReadLog.count_runL _ _ _ _ _ _ R) Hcap SW2.
    - lazymatch goal with |- RSDat _ _ _ _ _ _ _ (bindD (ZHooksS.zliftS _ _ _ ?m) _) _ _ =>
        assert (Rq : ReadLog.log_reqsNSW 0 ZHooksD.G0 m) by
          (intros t sc cf sy er a gh HW T; unfold GzRdOpsM.gzungetc_m in T; rewrite MR in T;
           injection T as _ <-; split; [constructor|cbn; lia]);
        assert (Hcap : LROOM_A (length (d_blocks w2)) (0+0)) by (unfold LROOM_A, ARM_ROOM in *; lia); counted Rq Hcap SW2
      end.
  Qed.


  Local Lemma read_entry g : OIdef.OI_D (ZO_gz g) -> GzRdDinvS.rd_entry g.
  Proof.
    intros O. split; [exact (GzCloseOI.gzclose_ok_of_OI_D g O)|].
    intros M. apply (proj1 (OIdef.OI_D_gz g)) in O. destruct O as [_ [[(_ & _ & WQ & UI & WB & _)|(MW & _) ] _]].
    - exact (conj WQ (conj UI WB)).
    - rewrite M in MW. discriminate.
  Qed.

  Local Lemma keep_bytes E w bs : TBLk (d_h w) ->
    RW E w (ZArmsD.keepD raw_malloc raw_free K_RAW bs) (ZArmsD.keepD (amallocD resv) afreeD K_RAW bs)
      (fun w' x y => x=y /\ TBLk (d_h w')).
  Proof.
    intros HT. eapply ZArmsKitkSA.keepD_RT with (HKk:=_); try exact HT;
      first [exact (ZArmsAInstSA.RXA_perm resv)|exact (HM_A resv)|exact CL_A|exact (HF_A resv)|idtac].
    Unshelve. intros kind p n H. unfold z_killS. destruct p as [o|]; [destruct o|];
      first [apply ZArmsAInstSA.HKd_inst|apply ZArmsAInstSA.HKi_inst|apply (SanitizedArms.kill_gz resv _ H)|apply RSD_ret'].
  Qed.

  Lemma read_bridge : SanitizedDispatch.arm_at resv 39%N.
  Proof.
    begin_hit @GzReadArmS.op_gz_read.
    eapply RSDat_bind; [apply (SlotReads.flag_fields resv)|]. intros w3 keepit k2 [<- F3].
    inspect hit HB. rewrite F2, F1 in F3. unfold SlotReads.fields in F3. injection F3 as Hh Ht HL Ha.
    pose proof (read_entry g HG) as GE.
    destruct (GzReadGzreadCS.gzread_run g (Z.of_N b) GE (N2Z.is_nonneg _)) as [j R].
    assert (SW3 : SysState.sys_wf (zt_sys (d_t w3))) by (rewrite Ht; exact SW).
    assert (Hcap : LROOM_A (length (d_blocks w3)) (GzRdRun39.GZREAD_RUN_TICKS+0))
      by (unfold GzRdRun39.GZREAD_RUN_TICKS, LROOM_A, ARM_ROOM in *; lia).
    pose proof (FrameSlots.own_ids w e g SI He Hp) as Lo. destruct SI as (Ct & Room & _).
    eapply RSDat_bind.
    { eapply (RSDat_hkeep nstep nstep PhiP PhiPA RX); [apply HKEEP1_zliftS|].
      eapply RSDat_conj1 with (I:=fun v _ => GzCloseRunS.gzclose_ok (snd v)).
      - exact (ReadLog.zliftS_RbW nstep nstep PhiP PhiPA raw_malloc (amallocD resv) raw_free afreeD RX
          (ZArmsAInstSA.RXA_perm resv) (HM_A resv) CL_A (HF_A resv) _ _ _ (ReadLog.count_runL _ _ _ _ _ _ R)
          E w3 0 ltac:(lia) Hcap SW3).
      - intros s mo s2 m2 _ G tr v d' s' mo' HP.
        pose proof (ReadResult.zlift_value GzRdRun39.GZREAD_RUN_TICKS j _ _ _ _ (dmap fst w3) ltac:(unfold GzRdRun39.GZREAD_RUN_TICKS; lia) R
          (proj1 (proj1 GE)) ltac:(change (Forall (fun b => Z.of_N b < d_alloc_n w3) (GzStateS.gz_blks g)); now rewrite Ha)
          ltac:(change (0 <= d_alloc_n w3); lia) SW3
          ltac:(change (d_alloc_n w3 + 9 < 2 ^ 31); lia)) as K.
        destruct (MainCode.tall_tpath _ _ _ _ _ _ (K _ s eq_refl) HP) as (kept & [_ C] & ND).
        exact (C ND). }
    intros w4 [[r bs] g'] v [[[<- _] C] EH]. cbv beta iota zeta in C |- *.
    assert (TH : TBLk (d_h w4)) by (rewrite EH, Hh; apply TBLk_of_OKH; exact HO).
    eapply RSDat_bind; [eapply hstore_Rk; [exact C|exact TH]|]. intros w5 u1 u2 [_ T5].
    eapply RSDat_bind; [eapply RSDat_keepT; [hk_gen|gratom_prim|exact T5]|]. intros w6 u3 u4 [_ T6].
    eapply RSDat_bind_eq; [|intros; apply RSDat_ret].
    destruct (0 <? r); [|apply RSDat_ret].
    eapply RSDat_bind; [eapply RSDat_keepT; [hk_gen|gratom_prim|exact T6]|]. intros w7 u5 u6 [_ T7].
    destruct keepit; [|apply RSDat_ret].
    eapply RSDat_post; [exact (keep_bytes E w7 bs T7)|intros ? ? ? [Eq _]; exact Eq].
  Qed.
End Fetch.
