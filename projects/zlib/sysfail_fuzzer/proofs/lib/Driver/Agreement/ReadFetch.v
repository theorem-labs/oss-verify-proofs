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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require FrameInput ReadLog ReadArms SanitizedDispatch FlushLog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require MainCode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
Import ListNotations.
Open Scope Z_scope.


Section Fetch.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation RX := (RXP_A (OWN_A resv PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A)).
  #[local] Abbreviation RW := (RSimD.RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RX).
  Local Ltac start op :=
    intros E w HR HO [[SW _] _];
    unfold ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP,
      ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all;
    cbn [N.leb N.compare Pos.compare Pos.compare_cont]; unfold op;
    pose proof (RXA_get resv) as HXget; pose proof (RXA_set resv) as HXset;
    pose proof EquivD.sub1 as Hsub; pose proof EquivD.same1 as Hsame; pose proof EquivD.io1 as Hio;
    eapply RSDat_bind; [exact (ReadArms.read_hget resv E w HR HO SW)|];
    intros w1 hit hit2 [(<- & HR1 & Hb) SW1].

  Local Ltac operand arg :=
    let w := fresh "w" in let arg2 := fresh in let hr := fresh "HR" in let sw := fresh "SW" in
    eapply RSDat_bind;
    [eapply (ReadArms.read_operand resv);
      [first [apply DinvKeepS.KB_choice | apply DinvKeepZ.KB_bounded | apply DinvKeepS.KB_flag]
      |assumption|assumption|first [apply dsl_choice_R | apply dsl_bounded_R | apply dsl_flag_R]]
    |intros w arg arg2 [<- [hr sw]]].
  Local Ltac inspect_hit hit :=
    let slot := fresh "slot" in let e := fresh "e" in let o := fresh "o" in
    let g := fresh "g" in let Hp := fresh "Hp" in
    destruct hit as [[slot e]|]; [|solve [cbv beta iota; apply RSDat_ret]];
    destruct (h_p e) as [o|] eqn:Hp; [destruct o as [bs|bs|z ds|z st|g|fd]|];
      try solve [cbv beta iota; apply RSDat_ret];
    pose proof (GzOIPre.OI_D_of_oiE e g Hp ltac:(assumption)) as HG; cbv beta iota zeta.
  Local Ltac primitive := idtac;
    lazymatch goal with
    | |- RSDat _ _ _ _ _ _ _ (ZArmsGen.hstore _ _ _ _) _ _ => unfold ZArmsGen.hstore; gropen
    | _ => gratom_prim
    end.
  Local Ltac counted req :=
    eapply RSDat_bind;
    [eapply (ReadLog.zliftS_RbW nstep nstep PhiP PhiPA raw_malloc (amallocD resv) raw_free afreeD RX
       (ZArmsAInstSA.RXA_perm resv) (HM_A resv) CL_A (HF_A resv)
       _ _ _ req _ _ 0);
       [lia|unfold GzGetsDinv43S.GZGETS_TICKS_S, GzRdDinvS.GZGETC_RUN_TICKS,
          GzRdDinvS.GZFREAD_RUN_TICKS, ARM_ROOM, LROOM_A in *; lia|assumption]
    |intros ? ? ? [<- _]; grchain_with primitive].

  Local Ltac call run :=
    let j := fresh in let Hrun := fresh in destruct run as [j Hrun];
    counted (ReadLog.count_runL _ _ _ _ _ _ Hrun).
  Lemma flush_bridge : SanitizedDispatch.arm_at resv 49%N.
  Proof.
    start @ArmsGz4951S.op_gz_flush. operand c. inspect_hit hit.
    counted (ReadLog.log_reqsNSW_of_NS _ _ _ (ZArmsRgzkSA.log_reqsNS_of_runL_nowf _ _ _ _ _ _
      (FlushLog.flush_run g (Z.of_N c - 1) (GzOIPre.gz_wokw_of_OI_D g HG)))).
  Qed.

  Lemma gets_bridge : SanitizedDispatch.arm_at resv 43%N.
  Proof.
    start @GzGetsArmS.op_gz_gets. operand b. inspect_hit hit.
    call (GzGetsRunOI.gzgets_runOI g (Z.of_N b) HG ltac:(lia)).
  Qed.

  Lemma getc_bridge : SanitizedDispatch.arm_at resv 41%N.
  Proof.
    start @GzRdArmsS.op_gz_getc. operand v. unfold GzRdArmsS.gz_of. inspect_hit hit.
    destruct (v =? 0)%N.
    - call (GzRdRunOIS.gzgetc_macro_runOI GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g HG).
    - call (GzRdRunOIS.gzgetc_runOI GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g HG).
  Qed.

  Lemma fread_bridge : SanitizedDispatch.arm_at resv 40%N.
  Proof.
    start @GzRdArmsS.op_gz_fread. operand itemSize. operand nitems. operand ov.
    unfold GzRdArmsS.gz_of. inspect_hit hit.
    lazymatch goal with |- RSDat _ _ _ _ _ _ _ (bindD (ZHooksS.zliftS _ _ _ (fun hk =>
      GzRdOpsM.gzfread_m _ _ _ _ hk _ _ _ ?sz ?n _)) _) _ _ =>
      assert (HS : 0 <= sz) by (destruct ov; lia);
      assert (HN : 0 <= n) by
        (destruct ov; cbn beta iota; [lia|]; destruct (negb _ && _)%bool eqn:C;
         [apply Z.div_pos; [lia|apply Bool.andb_true_iff in C as [C _]; apply Bool.negb_true_iff in C;
            apply Z.eqb_neq in C; lia]|lia]);
      call (GzRdRunOIS.gzfread_runOI GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g sz n HG HS HN)
    end.
  Qed.
End Fetch.
