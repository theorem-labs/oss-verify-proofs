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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require WriteInputs ScratchAddress FrameInput ReadLog ReadArms SanitizedDispatch FlushLog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require MainCode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzPut_m GzWritePf StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzWriteArmS GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsFactsS44_58.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
Import ListNotations.
Open Scope Z_scope.


Section Fetch.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation RX := (RXP_A (OWN_A resv PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A)).
  #[local] Abbreviation RW := (RSimD.RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RX).
  Local Ltac start op :=
    intros E w HR HO [FI _]; rewrite (ScratchAddress.asan_steps_sc resv AddrAS.d_sc_io AddrPS.d_sc_io);
    unfold ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP,
      ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all;
    cbn [N.leb N.compare Pos.compare Pos.compare_cont]; unfold op;
    pose proof (RXA_get resv) as HXget; pose proof (RXA_set resv) as HXset;
    pose proof EquivD.sub1 as Hsub; pose proof EquivD.same1 as Hsame; pose proof EquivD.io1 as Hio;
    eapply RSDat_bind; [exact (WriteInputs.hget_input resv E w HR HO FI)|];
    intros w1 hit hit2 (<- & HR1 & Hb & FI1);
    eapply RSDat_bind; [exact (WriteInputs.stage_input resv SC_IO K_RAW E w1 HR1 FI1)|];
    intros w2 bs bs2 (<- & Hbs & Hl & HR2 & SW2);
    assert (HL : 0 <= Z.of_nat (length bs) <= 32768) by (unfold SC_IO in Hl; lia).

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
    destruct (h_p e) as [o|] eqn:Hp; [destruct o as [payload|payload|z ds|z st|g|fd]|];
      try solve [cbv beta iota; apply RSDat_ret];
    pose proof (GzOIPre.OI_D_of_oiE e g Hp ltac:(assumption)) as HG; cbv beta iota zeta.
  Local Ltac primitive := idtac;
    lazymatch goal with
    | |- RSDat _ _ _ _ _ _ _ (ZArmsGen.hstore _ _ _ _) _ _ => unfold ZArmsGen.hstore; gropen
    | |- RSDat _ _ _ _ _ _ _ (GzWriteArmS.gzw_hstore _ _ _ _) _ _ => unfold GzWriteArmS.gzw_hstore; gropen
    | |- RSDat _ _ _ _ _ _ _ (GzPutArmsS.gz_hstore _ _ _ _) _ _ => unfold GzPutArmsS.gz_hstore; gropen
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

  Lemma write_bridge : SanitizedDispatch.arm_at resv 44%N.
  Proof.
    start @GzWriteArmS.op_gz_write. operand sent. unfold GzWriteArmS.gzw_of. inspect_hit hit.
    lazymatch goal with |- RSDat _ _ _ _ _ _ _ (bindD (ZHooksS.zliftS _ _ _ (fun hk =>
        GzWrite_m.gzwrite_m _ _ _ _ ?addr _ ?len)) _) _ _ =>
      pose proof (GzWritePf.gzwrite_run g addr bs len (GzOIPre.gz_wokw_of_OI_D g HG)
        ltac:(destruct sent; unfold GzWriteArmS.GZW_SENT_LEN; lia)
        ltac:(destruct sent; unfold GzWriteArmS.GZW_SENT_LEN; [lia|]; intros _; split; [unfold GzWrite_m.zlen; lia|exact Hbs])) as RUN;
      counted (ReadLog.count_run _ _ _ _ _ _ RUN)
    end.
  Qed.

  Lemma fwrite_bridge : SanitizedDispatch.arm_at resv 45%N.
  Proof.
    start @GzPutArmsS.op_gz_fwrite.
    eapply RSDat_bind; [exact (WriteInputs.choice17 resv E w2 HR2 SW2)|].
    intros w3 size0 size2 (<- & HS & HR3 & SW3). operand ov. unfold GzPutArmsS.gz_of. inspect_hit hit.
    lazymatch goal with |- RSDat _ _ _ _ _ _ _ (bindD (ZHooksS.zliftS _ _ _ (fun hk =>
        GzPut_m.gzfwrite_m _ _ ?addr _ ?sz ?n)) _) _ _ =>
      pose proof (ZArmsFactsS44_58.put_fwrite_run g addr bs sz n (GzOIPre.gz_wokw_of_OI_D g HG)
        ltac:(destruct ov; lia)
        ltac:(destruct ov; [lia|]; destruct (Z.eqb_spec (Z.of_N size0) 0) as [S0|S0]; [lia|];
      pose proof (Z.div_pos (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia) ltac:(lia));
      pose proof (Z.mul_div_le (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia)); nia)
        ltac:(destruct ov; [right; left; lia|]; destruct (Z.eqb_spec (Z.of_N size0) 0) as [S0|S0]; [left; exact S0|];
      right; right; pose proof (Z.mul_div_le (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia)); lia)
        ltac:(destruct ov; [lia|]; destruct (Z.eqb_spec (Z.of_N size0) 0) as [S0|S0]; [lia|];
      intros _; pose proof (Z.mul_div_le (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia));
      split; [unfold GzWrite_m.zlen; lia| exact Hbs])
      ) as RUN; counted (ReadLog.count_run _ _ _ _ _ _ RUN)
    end.
  Qed.
End Fetch.
