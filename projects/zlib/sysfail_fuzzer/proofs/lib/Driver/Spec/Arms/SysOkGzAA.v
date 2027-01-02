(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBufferS GzCloseRunS GzCloseM ZHooksS GzOpenM GzDopenM GzOpenRunNoWf
     GzDopenRun GzPathS GzSetparamsRun GzSetparamsM GzErrorS StrError GzRunS GzWriteRun GzWrite_m GzPutRun GzPut_m
     GzRunFacts GzRdOpsM GzReadFuel GzReadM GzGetsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS GzOpenArmS GzCfgDinv37S GzCfgDinv38S GzWriteArmS
     GzPutArmsS GzWriteDinvS GzPutDinvS GzRdArmsS GzGetsArmS GzRdDinvS GzGetsDinv43S GzReadArmS GzRdRun39 GzReadDinv39S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGenS48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeep35 DinvKeepZ DinvKeepS DinvKeepH ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require Import SysWfSysS SysOkGzKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ArmSpecSA DinvKeep35A DinvKeepDA DinvKeepHA DinvKeepSA DinvKeepZA DinvLiftA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgDinv37SA GzGetsDinv43SA GzPutDinvSA GzRdDinvSA GzReadDinv39SA GzWriteDinvSA SysOkGzA SysWfSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require Import SysOkGzKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.

Section GzAAS.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDA := (DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
#[local] Abbreviation strerrA := StrError.strerror_m.
#[local] Abbreviation fuelSA := GzReadM.GZ_RD_FUEL.
#[local] Abbreviation LKA := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
#[local] Abbreviation DCA := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).

Ltac tk_tailA :=
  repeat first
    [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA
    | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA
    | (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [| intros ?])
    | (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_modifyA; let dd := fresh "dd" in intros dd; destruct dd; reflexivity)
    | progress unfold ZArmsGen.hstore, DslPrimD.modify, DslPrimD.ret, DslZlibDS.znote, DslZlibDS.zreport,
        DslPrimD.dsl_report
    | (lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA (if ?b then _ else _) => destruct b end)
    | (lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA (match ?x with _ => _ end) => destruct x end) ].

Lemma TK_hstoreA : forall slot kind p n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA (@ZArmsGen.hstore OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr slot kind p n).
Proof. intros slot kind p n. unfold ZArmsGen.hstore, DslPrimD.modify. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_modifyA. intros dd. destruct dd. reflexivity. Qed.

Lemma TK_extrasDA : forall k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_extrasD (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) k).
Proof.
  induction k as [|k IH]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_extrasD]; unfold DslPrimD.ret; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA|].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA| intros c]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [exact IH| intros t]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
Qed.

Lemma TK_modeDA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr)).
Proof.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD, DslPrimD.ret.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA| intros b]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA| intros nx].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply TK_extrasDA| intros xs]. cbv zeta. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
Qed.

Section GzA.
  Variable A : SysState.sysS -> Prop.

  #[local] Abbreviation PSOKA := (fun d : DSA => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) /\ A (zt_sys (d_t d))).

  Hypothesis KGZ_A : forall g gh a gh', GzCloseRunS.gzclose_ok g -> A (ZHooksS.gs_sys gh) ->
    GzCloseM.gzclose_m (ZHooksS.hooksS ZHooksD.G0) g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K35_A : forall path mode gh a gh', A (ZHooksS.gs_sys gh) ->
    GzOpenM.gzopen_m (ZHooksS.hooksS ZHooksD.G0) path mode gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K36_A : forall fd mode gh a gh', A (ZHooksS.gs_sys gh) ->
    GzDopenM.gzdopen_m (ZHooksS.hooksS ZHooksD.G0) fd mode gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K38_A : forall g level strategy, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzSetparamsM.gzsetparams_m (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0))
      StrError.strerror_m g level strategy gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K39_A : forall g len, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzReadM.gzread_m strerrA (@GzErrorS.gz_error_h) LKA DCA (ZHooksS.hooksS ZHooksD.G0) fuelSA (GzRdSFuel.GZ_RD_SFUEL g) fuelSA len g gh
      = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K40_A : forall g size nitems, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzRdOpsM.gzfread_m strerrA (@GzErrorS.gz_error_h) LKA DCA (ZHooksS.hooksS ZHooksD.G0) fuelSA (GzRdSFuel.GZ_RD_SFUEL g) fuelSA size nitems g gh
      = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K41_A : forall g, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzRdOpsM.gzgetc_m strerrA (@GzErrorS.gz_error_h) LKA DCA (ZHooksS.hooksS ZHooksD.G0) fuelSA (GzRdSFuel.GZ_RD_SFUEL g) fuelSA g gh
      = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K42_A : forall g c, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzRdOpsM.gzungetc_m strerrA (@GzErrorS.gz_error_h) LKA DCA (ZHooksS.hooksS ZHooksD.G0) (GzRdSFuel.GZ_RD_SFUEL g) fuelSA c g gh
      = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K43_A : forall g len, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzGetsM.gzgets_m strerrA (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerrA) (@GzReadFuel.rd_decomp strerrA fuelSA)
      (ZHooksS.hooksS ZHooksD.G0) (GzRdSFuel.GZ_RD_SFUEL g) fuelSA len g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K44_A : forall g addr src len, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzWrite_m.gzwrite_m (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0)) StrError.strerror_m
      g addr src len gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K45_A : forall g addr src size nitems, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzPut_m.gzfwrite_m (ZHooksS.hooksS ZHooksD.G0) g addr src size nitems gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').
  Hypothesis K46_A : forall g addr c, GzCloseRunS.gzclose_ok g -> forall gh a gh', A (ZHooksS.gs_sys gh) ->
    GzPut_m.gzputc_m (ZHooksS.hooksS ZHooksD.G0) g addr c gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

  Definition keeps_sysok_35_stmtA : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (GzOpenArmS.op_gz_open ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_35A : keeps_sysok_35_stmtA.
  Proof.
    unfold keeps_sysok_35_stmtA. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d ((Hd & Hr & Hp) & HA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOK_startA A d Hd Hr Hp HA) as S0.
    unfold GzOpenArmS.op_gz_open.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 0 d d _ _ S0 ltac:(lia) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeep35A.cstr255_JA RESV ) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.TK_of_KBA _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.KB_cstrA RESV 255))).
    intros pc d2 Vc S2.
    destruct pc as [l|]; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d d2 S2)].
    cbv beta iota zeta.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 _ d d2 _ _ S2 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeep35A.gz_modeD_JA TK_modeDA). intros [mode rw] d3 Vm S3. cbv beta iota.
    pose proof S3 as (((D3 & O3 & F3) & (_ & Han & _) & Hk3) & _).
    assert (R3 : d_alloc_n d3 + GzOpenRunNoWf.GZOPEN_TICKS < 2^31)
      by (destruct F3; unfold GzOpenRunNoWf.GZOPEN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in *; lia).
    assert (HL : Z.of_nat (length (firstn (DeflateApi2.zstrlen l) l)) <= GzPathS.GZ_PATH_MAX)
      by (rewrite length_firstn; specialize (Vc l eq_refl); unfold GzPathS.GZ_PATH_MAX; lia).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.zliftSOKA RESV A GzOpenRunNoWf.GZOPEN_TICKS _ _ _ _ d d3 _ _ S3 ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS; lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeep35A.gzopen_lift_JA RESV d3 _ mode D3 O3 HL R3)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.run_sokA_WA A _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzA.gzopen_m_wfk _ _ _) (K35_A _ _))).
    intros r d4 _ S4.
    pose proof S4 as (((D4 & O4 & _) & _ & _) & _).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOK_atA A _ _ 0 _ d d4 (fun t => t = d_t d4) _ S4 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d4 D4 O4) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_tgetA). intros t d5 _ S5.
    unfold DslZlibDS.znote.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.noteSOKA A _ _ _ d d5 _ S5 ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)). intros d6 S6.
    destruct r as [g|]; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d d6 S6)].
    pose proof S6 as (((D6 & O6 & _) & _ & _) & S6').
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.hput_lastSOKA RESV A KGZ_A K_GZ (Some (ZO_gz g)) _ _ d6 _ D6 O6 S6').
    intros slot d7 S7. apply dT_ret. intros d' ->. exact S7.
  Qed.

  Definition keeps_sysok_36_stmtA : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (GzCfgArmsS.op_gz_dopen (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_36A : keeps_sysok_36_stmtA.
  Proof.
    unfold keeps_sysok_36_stmtA. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d ((Hd & Hr & Hp) & HA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOK_startA A d Hd Hr Hp HA) as S0.
    unfold GzCfgArmsS.op_gz_dopen.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 _ d d _ _ S0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA 4)). intros src d2 _ S2.
    match goal with |- dT _ (bindD ?P ?K) _ =>
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A P K 0 _ d d2 (fun _ => True) _ S2 ltac:(lia)) end.
    { destruct (src =? 0)%N; [| destruct (src =? 1)%N; [| destruct (src =? 2)%N]]; cbv beta iota zeta.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_conseqA; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.hget_JA K_FD)| lia| intros; exact I]|]. intros w _. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA. exact I.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_conseqA; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 16)| lia| intros; exact I]|]. intros c _. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA. exact I.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA. exact I.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_conseqA; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA _)| lia| intros; exact I]|]. intros c _. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA. exact I. }
    { destruct (src =? 0)%N; [| destruct (src =? 1)%N; [| destruct (src =? 2)%N]]; cbv beta iota zeta.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_hgetA| intros w]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA| intros c]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA| intros c]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA. }
    intros fdo d3 _ S3.
    destruct fdo as [fd|]; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d d3 S3)]. cbv beta iota.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 _ d d3 _ _ S3 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeep35A.gz_modeD_JA TK_modeDA). intros [mode rw] d4 Vm S4. cbv beta iota.
    pose proof S4 as (((D4 & O4 & F4) & (_ & Han & _) & Hk4) & _).
    assert (R4 : d_alloc_n d4 + GzDopenRun.GZDOPEN_TICKS < 2^31)
      by (destruct F4; unfold GzDopenRun.GZDOPEN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in *; lia).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.zliftSOKA RESV A GzDopenRun.GZDOPEN_TICKS _ _ _ _ d d4 _ _ S4 ltac:(unfold GzDopenRun.GZDOPEN_TICKS; lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeep35A.zliftS_val_JA RESV GzDopenRun.GZDOPEN_TICKS _ _ _ _ d4 ltac:(unfold GzDopenRun.GZDOPEN_TICKS; lia)
                 (GzDopenRun.gzdopen_run ZHooksD.G0 fd mode) D4 O4 R4)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.run_sokA_WA A _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzA.gzdopen_m_wfk _ _ _) (K36_A _ _))).
    intros r d5 _ S5.
    unfold DslZlibDS.znote.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.noteSOKA A _ _ _ d d5 _ S5 ltac:(unfold GzDopenRun.GZDOPEN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)). intros d6 S6.
    destruct r as [g|]; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.retSOKA A _ _ d d6 S6)].
    pose proof S6 as (((D6 & O6 & _) & _ & _) & S6').
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.hput_lastSOKA RESV A KGZ_A K_GZ (Some (ZO_gz g)) _ _ d6 _ D6 O6 S6').
    intros slot d7 S7. apply dT_ret. intros d' ->. exact S7.
  Qed.

  Lemma TK_37A : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA (GzCfgArmsS.op_gz_buffer (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).
  Proof.
    unfold GzCfgArmsS.op_gz_buffer, DslPrimD.ret, DslPrimD.modify, DslZlibDS.znote.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_hgetA| intros w].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA| intros sel].
    destruct w as [[slot e]|]; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA].
    destruct (h_p e) as [o|]; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA].
    destruct o; try apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
    cbv zeta. destruct (GzBufferS.gzbuffer_m _ _) as [r g'].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_modifyA; intros d; destruct d; reflexivity| intros _].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_bindA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA| intros _]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_retA.
  Qed.

  Definition keeps_sysok_37_stmtA : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (GzCfgArmsS.op_gz_buffer (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_37A : keeps_sysok_37_stmtA.
  Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_TKA A _ TK_37A). Qed.

  Definition keeps_sysok_38_stmtA : Prop :=
    GzSetparamsRun.gzsetparams_run_stmt ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA
      (GzCfgArmsS.op_gz_setparams (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa StrError.strerror_m
         (@GzErrorS.gz_error_h)).

  Lemma keeps_sysok_38A : keeps_sysok_38_stmtA.
  Proof.
    unfold keeps_sysok_38_stmtA. intros RUN. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D0 & R0 & Hp) & HA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 Hp) as O0.
    assert (S0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d0))) by (split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 Hp)| exact HA]).
    unfold GzCfgArmsS.op_gz_setparams, DslPrimD.ret, DslPrimD.modify, DslZlibDS.znote.
    eapply dT_bind.
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.dT_andSA _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgDinv37SA.hget_slot37A K_GZ d0 D0 O0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_atA _ d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_hgetA K_GZ))). }
    intros w. apply dT_at. intros d1 [(Hw & _ & _) E1].
    eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_atA _ d1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA 14))|]. intros lv. apply dT_at. intros d2 E2.
    eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_atA _ d2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_choiceA 9))|]. intros sv. apply dT_at. intros d3 E3.
    assert (S3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d3))) by (rewrite E3, E2, E1; exact S0).
    cbv zeta.
    destruct w as [[slot e]|]; [| apply dT_ret; intros d ->; exact S3].
    destruct (Hw slot e eq_refl) as [Ee _].
    destruct (h_p e) as [o|] eqn:HP; [| apply dT_ret; intros d ->; exact S3].
    destruct o as [bs|bs|z ds|z st|g|fd]; try (apply dT_ret; intros d ->; exact S3).
    assert (OKg : GzCloseRunS.gzclose_ok g) by (apply (O0 slot g); rewrite <- Ee; exact HP).
    pose proof (RUN g (Z.of_N lv - 2) (Z.of_N sv - 2) (GzCfgDinv38S.gz_wmode38 g OKg)) as RL.
    eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.zliftS_sokAA RESV A _ _ d3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.run_sokA_LA A _ _ _ _ _ _ RL (K38_A g _ _ OKg)) S3)|].
    intros res. apply dT_at. intros d4 S4.
    destruct res as [r g']. cbv beta iota.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA.
    eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_atA _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA _))|]. intros u. apply dT_at. intros d6 E6.
    apply dT_ret. intros d ->. rewrite E6. destruct d4. exact S4.
  Qed.

  Lemma TK_closeA : forall {X} (m : MDA X) (d1 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TKA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d1)) ->
    dT (fun d => d = d1) m (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d))).
  Proof. intros X m d1 T S. eapply dT_conseq; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_atA m d1 T)| intros d E; exact E| intros a d E; rewrite E; exact S]. Qed.

  Lemma keepSOKA : forall kind p k (d0 d1 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOKA A k d0 d1 ->
    dT (fun d => d = d1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD kind p) (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d))).
  Proof.
    intros kind p k d0 d1 S1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD, DslPrimD.ret.
    destruct p as [|x p]; [apply dT_ret; intros d ->; exact (proj2 S1)|].
    cbv zeta.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 k d0 d1 _ _ S1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dup_JA RESV _ 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_dupA RESV _ 0)). intros q d2 _ S2.
    destruct q as [bs|]; [| apply dT_ret; intros d ->; exact (proj2 S2)].
    pose proof S2 as (((D2 & O2 & _) & _ & _) & S2').
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.hput_lastSOKA RESV A KGZ_A _ _ _ _ d2 _ D2 O2 S2'). intros slot d3 S3. apply dT_ret. intros d ->. exact S3.
  Qed.

  Definition keeps_sysok_39_stmtA : Prop :=
    GzRdRun39.gzread_run_stmt ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (@GzReadArmS.op_gz_read OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_39A : keeps_sysok_39_stmtA.
  Proof.
    unfold keeps_sysok_39_stmtA. intros GZREAD_RUN. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D & R & Hp) & HA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 Hp) as O. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_perm d0 Hp) as PM.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wq d0 Hp) as WQ0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_ui d0 Hp) as UI0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wb d0 Hp) as WB0.
    assert (S0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d0))) by (split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 Hp)| exact HA]).
    unfold GzReadArmS.op_gz_read.
    assert (HG : dT (fun d => d = d0) (dsl_hget (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz K_GZ)
                   (fun w d => ((forall slot e, w = Some (slot, e) -> 0 <= h_n e < 2^64 /\
                                  (forall o, h_p e = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)) /\
                                  (forall g, h_p e = Some (ZO_gz g) -> GzRdDinvS.rd_entry g))
                                /\ (forall slot e, w = Some (slot, e) -> e = nthN slot (d_h d0) h_empty))
                               /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA 0 d0 d)).
    { eapply dT_conseq; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.dT_andSA _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvSA.hget_rd_atA d0 D O WQ0 UI0 WB0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzReadDinv39SA.hget_slot_atA d0 D O))
                        | intros d E; exact E|].
      intros w d [[A1 M] B]. exact (conj (conj A1 B) M). }
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.stepWK_atA _ _ 0 0 d0 d0 _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_startA d0 D O R) ltac:(lia) HG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA K_GZ)).
    intros w d2 [Vw Vs] WK2.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.bounded_JA SC_IO) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.KB_boundedA SC_IO)).
    intros b d3 _ WK3.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0 + 0) d0 d3 _ _ WK3 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.flag_JA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_flagA).
    intros keepit d4 _ WK4.
    assert (S4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d4))) by (pose proof (proj2 WK4) as E4; injection E4 as _ E4; rewrite E4; exact S0).
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S4].
    destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
    pose proof (Vs slot e eq_refl) as Ee.
    destruct (h_p e) as [o|] eqn:Ep; cbv beta iota; [| apply dT_ret; intros d ->; exact S4].
    destruct o as [bs|bs|z ds|z st|g|fd]; cbv beta iota; try (apply dT_ret; intros d ->; exact S4).
    pose proof (Hok g eq_refl) as HE.
    assert (NDo : List.NoDup (GzStateS.gz_blks g)) by exact (proj1 (proj1 HE)).
    assert (Lo : Forall (fun b0 => Z.of_N b0 < d_alloc_n d4) (GzStateS.gz_blks g)).
    { assert (E0 : h_p (nthN slot (d_h d0) h_empty) = Some (ZO_gz g)) by (rewrite <- Ee; exact Ep).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzReadDinv39SA.gz_slot_ids_ltA d0 slot g D PM E0) as L0.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_alloc_nA _ _ _ (proj2 (proj2 (proj1 (proj1 WK4))))) as MA.
      eapply Forall_impl; [| exact L0]. cbv beta. intros b0 Hb0. lia. }
    cbv zeta.
    destruct (GZREAD_RUN g (Z.of_N b) HE (N2Z.is_nonneg b)) as [j RUN].
    pose proof (proj1 WK4) as W4. pose proof W4 as ((D4 & O4 & F4) & (_ & Han & _) & Hk4).
    assert (S4' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.SOKA A (0 + 0 + 0 + 0) d0 d4) by (split; [exact W4| exact S4]).
    assert (R4 : d_alloc_n d4 + GzRdRun39.GZREAD_RUN_TICKS < 2^31)
      by (destruct F4; unfold GzRdRun39.GZREAD_RUN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in *; lia).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.zliftSOKA RESV A GzRdRun39.GZREAD_RUN_TICKS _ _ _ _ d0 d4 _ _ S4' ltac:(unfold GzRdRun39.GZREAD_RUN_TICKS; lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzReadDinv39SA.zliftS_valW_JA RESV GzRdRun39.GZREAD_RUN_TICKS j ZHooksD.G0 _ _ _ d4
                 ltac:(unfold GzRdRun39.GZREAD_RUN_TICKS; lia) RUN NDo Lo D4 O4 (proj1 S4) R4)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.run_sokA_LA A _ _ _ _ _ _ RUN (K39_A g _ (proj1 HE)))).
    intros [[r bytes] g'] d5 [kept [[_ Hcl] Hnd]] S5. cbn [snd] in Hcl. pose proof (Hcl Hnd) as Hc. cbv beta iota zeta.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.stepSOKA A _ _ 0 _ d0 d5 _ _ S5 ltac:(lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.hstore_JA slot K_GZ (ZO_gz g') (h_n e) ltac:(unfold K_GZ; lia) Hn
                 ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok; intros bs' [E|E]; discriminate E)
                 ltac:(intros g0 E; injection E as <-; exact Hc))
              (TK_hstoreA _ _ _ _)).
    intros [] d6 _ S6.
    unfold DslZlibDS.znote.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.noteSOKA A _ _ _ d0 d6 _ S6 ltac:(unfold GzRdRun39.GZREAD_RUN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)). intros d7 S7.
    eapply (dT_bind _ _ _ (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d)))).
    - destruct (0 <? r).
      + unfold DslZlibDS.zreport, DslPrimD.dsl_report.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.noteSOKA A _ _ _ d0 d7 _ S7 ltac:(unfold GzRdRun39.GZREAD_RUN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)). intros d8 S8.
        destruct keepit; [exact (keepSOKA _ _ _ d0 d8 S8)| apply dT_ret; intros d ->; exact (proj2 S8)].
      + apply dT_ret. intros d ->. exact (proj2 S7).
    - intros _. apply dT_at. intros d9 S9. apply dT_ret. intros d ->. exact S9.
  Qed.

  Definition keeps_sysok_40_stmtA : Prop :=
    GzRdDinvS.gzfread_run_stmt ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA
      (@GzRdArmsS.op_gz_fread OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa StrError.strerror_m (@GzErrorS.gz_error_h) LKA DCA).

  Lemma keeps_sysok_40A : keeps_sysok_40_stmtA.
  Proof.
    unfold keeps_sysok_40_stmtA. intros HRUN. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D & R & Hp) & HA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 Hp) as O.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wq d0 Hp) as WQ0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_ui d0 Hp) as UI0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wb d0 Hp) as WB0.
    assert (S0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d0))) by (split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 Hp)| exact HA]).
    unfold GzRdArmsS.op_gz_fread.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.stepWK_atA _ _ 0 0 d0 d0 _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_startA d0 D O R) ltac:(lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvSA.hget_rd_atA d0 D O WQ0 UI0 WB0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA K_GZ)).
    intros w d2 Vw WK2.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 17) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_choiceA 17)).
    intros size0 d3 _ WK3.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0 + 0) d0 d3 _ _ WK3 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.bounded_JA 4096) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.KB_boundedA 4096)).
    intros nitems0 d4 _ WK4.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0 + 0 + 0) d0 d4 _ _ WK4 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.flag_JA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_flagA).
    intros ov d5 _ WK5.
    assert (S5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d5))) by (pose proof (proj2 WK5) as E5; injection E5 as _ E5; rewrite E5; exact S0).
    unfold GzRdArmsS.gz_of.
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S5].
    destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
    destruct (h_p e) as [o|] eqn:Ep; cbv beta iota; [| apply dT_ret; intros d ->; exact S5].
    destruct o as [bs|bs|z ds|z st|g|fd]; cbv beta iota; try (apply dT_ret; intros d ->; exact S5).
    pose proof (Hok g eq_refl) as HE.
    cbv zeta.
    assert (Hs : 0 <= (if ov then 4294967297 else Z.of_N size0)) by (destruct ov; cbv iota; lia).
    match goal with |- context [GzRdOpsM.gzfread_m _ _ _ _ _ _ _ _ _ ?ni _] =>
      assert (Hni : 0 <= ni)
        by (destruct ov; cbv iota; [lia|];
            match goal with |- context [if ?b then _ else _] =>
              destruct b eqn:Ec; cbv iota; [| lia];
              apply andb_true_iff in Ec; destruct Ec as [E1 _]; apply negb_true_iff, Z.eqb_neq in E1;
              apply Z.div_pos; lia
            end);
      destruct (HRUN g _ ni HE Hs Hni) as [j RUN]
    end.
    eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.zliftS_sokAA RESV A _ _ d5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.run_sokA_LA A _ _ _ _ _ _ RUN (K40_A g _ _ (proj1 HE))) S5)|].
    intros [[r bytes] g']. apply dT_at. intros d6 S6. cbv beta iota zeta.
    apply (TK_closeA _ d6); [tk_tailA| exact S6].
  Qed.

  Definition keeps_sysok_41_stmtA : Prop :=
    GzRdDinvS.gzgetc_run_stmt ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA
      (@GzRdArmsS.op_gz_getc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa StrError.strerror_m (@GzErrorS.gz_error_h) LKA DCA).

  Lemma keeps_sysok_41A : keeps_sysok_41_stmtA.
  Proof.
    unfold keeps_sysok_41_stmtA. intros HRUN. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D & R & Hp) & HA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 Hp) as O.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wq d0 Hp) as WQ0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_ui d0 Hp) as UI0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wb d0 Hp) as WB0.
    assert (S0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d0))) by (split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 Hp)| exact HA]).
    unfold GzRdArmsS.op_gz_getc.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.stepWK_atA _ _ 0 0 d0 d0 _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_startA d0 D O R) ltac:(lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvSA.hget_rd_atA d0 D O WQ0 UI0 WB0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA K_GZ)).
    intros w d2 Vw WK2.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 2) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_choiceA 2)).
    intros v d3 _ WK3.
    assert (S3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d3))) by (pose proof (proj2 WK3) as E3; injection E3 as _ E3; rewrite E3; exact S0).
    unfold GzRdArmsS.gz_of.
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S3].
    destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
    destruct (h_p e) as [o|] eqn:Ep; cbv beta iota; [| apply dT_ret; intros d ->; exact S3].
    destruct o as [bs|bs|z ds|z st|g|fd]; cbv beta iota; try (apply dT_ret; intros d ->; exact S3).
    pose proof (Hok g eq_refl) as HE.
    assert (RUN : exists j, GzRunFacts.gz_runL GzRdDinvS.GZGETC_RUN_TICKS j ZHooksD.G0
                    (fun hk => if (v =? 0)%N
                               then GzRdOpsM.gzgetc_macro_m strerrA (@GzErrorS.gz_error_h) LKA DCA hk fuelSA (GzRdSFuel.GZ_RD_SFUEL g) fuelSA g
                               else GzRdOpsM.gzgetc_m strerrA (@GzErrorS.gz_error_h) LKA DCA hk fuelSA (GzRdSFuel.GZ_RD_SFUEL g) fuelSA g)
                    (GzStateS.gz_blks g) (fun _ _ => True)).
    { destruct (v =? 0)%N; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvSA.gzgetc_macro_runA HRUN g HE)| exact (HRUN g HE)]. }
    destruct RUN as [j RUN].
    eapply dT_bind; [refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.zliftS_sokAA RESV A _ _ d3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.run_sokA_LA A _ _ _ _ _ _ RUN _) S3)|].
    { intros gh a gh' A0 E. cbv beta in E. destruct (v =? 0)%N; [| exact (K41_A g (proj1 HE) gh a gh' A0 E)].
      unfold GzRdOpsM.gzgetc_macro_m in E. destruct (GzStateS.gz_have g =? 0); cbn [negb] in E;
        [exact (K41_A g (proj1 HE) gh a gh' A0 E)| unfold ZIface.sret in E; inversion E; subst; exact A0]. }
    intros [c g']. apply dT_at. intros d4 S4. cbv beta iota zeta.
    apply (TK_closeA _ d4); [tk_tailA| exact S4].
  Qed.

  Definition keeps_sysok_42_stmtA : Prop :=
    GzRdDinvS.gzungetc_run_stmt ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA
      (@GzRdArmsS.op_gz_ungetc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa StrError.strerror_m (@GzErrorS.gz_error_h) LKA DCA).

  Lemma keeps_sysok_42A : keeps_sysok_42_stmtA.
  Proof.
    unfold keeps_sysok_42_stmtA. intros HRUN. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D & R & Hp) & HA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 Hp) as O.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wq d0 Hp) as WQ0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_ui d0 Hp) as UI0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wb d0 Hp) as WB0.
    assert (S0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d0))) by (split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 Hp)| exact HA]).
    unfold GzRdArmsS.op_gz_ungetc.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.stepWK_atA _ _ 0 0 d0 d0 _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_startA d0 D O R) ltac:(lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvSA.hget_rd_atA d0 D O WQ0 UI0 WB0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA K_GZ)).
    intros w d2 Vw WK2.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.bounded_JA 257) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.KB_boundedA 257)).
    intros b d3 _ WK3.
    assert (S3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d3))) by (pose proof (proj2 WK3) as E3; injection E3 as _ E3; rewrite E3; exact S0).
    cbv zeta. unfold GzRdArmsS.gz_of.
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S3].
    destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
    destruct (h_p e) as [o|] eqn:Ep; cbv beta iota; [| apply dT_ret; intros d ->; exact S3].
    destruct o as [bs|bs|z ds|z st|g|fd]; cbv beta iota; try (apply dT_ret; intros d ->; exact S3).
    pose proof (Hok g eq_refl) as HE.
    destruct (HRUN g (Z.of_N b - 1) HE) as [j RUN].
    eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.zliftS_sokAA RESV A _ _ d3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.run_sokA_LA A _ _ _ _ _ _ RUN (K42_A g _ (proj1 HE))) S3)|].
    intros [r g']. apply dT_at. intros d4 S4. cbv beta iota zeta.
    apply (TK_closeA _ d4); [tk_tailA| exact S4].
  Qed.

  Definition keeps_sysok_43_stmtA : Prop :=
    GzGetsDinv43S.gzgets_run_stmt ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (GzGetsArmS.op_gz_gets ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_43A : keeps_sysok_43_stmtA.
  Proof.
    unfold keeps_sysok_43_stmtA. intros HRUN. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D & R & Hp) & HA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 Hp) as O.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wq d0 Hp) as WQ0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_ui d0 Hp) as UI0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wb d0 Hp) as WB0.
    assert (S0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d0))) by (split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 Hp)| exact HA]).
    unfold GzGetsArmS.op_gz_gets.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.stepWK_atA _ _ 0 0 d0 d0 _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_startA d0 D O R) ltac:(lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsDinv43SA.hget_rd_atA d0 D O WQ0 UI0 WB0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA K_GZ)).
    intros w d2 Vw WK2.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.bounded_JA SC_IO) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.KB_boundedA SC_IO)).
    intros b d3 Vb WK3.
    assert (S3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d3))) by (pose proof (proj2 WK3) as E3; injection E3 as _ E3; rewrite E3; exact S0).
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S3].
    destruct (Vw slot e eq_refl) as (Hn & Hb & Hok).
    destruct (h_p e) as [o|] eqn:Ep; cbv beta iota; [| apply dT_ret; intros d ->; exact S3].
    destruct o as [bs|bs|z ds|z st|g|fd]; cbv beta iota; try (apply dT_ret; intros d ->; exact S3).
    destruct (Hok g eq_refl) as (Hc & Hwq & Hui & Hwb).
    destruct (HRUN g (Z.of_N b) Hc Hwq Hui Hwb ltac:(lia)) as [j RUN].
    cbv zeta.
    eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.zliftS_sokAA RESV A _ _ d3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.run_sokA_LA A _ _ _ _ _ _ RUN (K43_A g _ Hc)) S3)|].
    intros [out g']. apply dT_at. intros d4 S4. cbv beta iota zeta.
    apply (TK_closeA _ d4); [tk_tailA| exact S4].
  Qed.

  Definition keeps_sysok_44_stmtA : Prop :=
    GzWriteRun.gzwrite_run_stmt -> forall sc_io_addr : Z,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA
      (@GzWriteArmS.op_gz_write OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) sc_io_addr).

  Lemma keeps_sysok_44A : keeps_sysok_44_stmtA.
  Proof.
    unfold keeps_sysok_44_stmtA. intros HRUN sc_io_addr. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D0 & R0 & HPRE) & HA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 HPRE) as O0.
    assert (S0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d0))) by (split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 HPRE)| exact HA]).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_startA d0 D0 O0 R0) as WK0.
    unfold GzWriteArmS.op_gz_write, DslPrimD.ret, DslZlibDS.znote, GzWriteArmS.gzw_of.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 0 d0 d0 _ _ WK0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.hgetok_JA K_GZ) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA K_GZ)).
    intros w d1 Hw WK1.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0) d0 d1 _ _ WK1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzWriteDinvSA.stage_len_J44A SC_IO K_RAW)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.KB_stageA SC_IO K_RAW)).
    intros bs d2 [Hbs Hlen] WK2.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0 + 0) d0 d2 _ _ WK2 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.flag_JA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_flagA). intros sent d3 _ WK3.
    assert (S3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d3))) by (pose proof (proj2 WK3) as E3; injection E3 as _ E3; rewrite E3; exact S0).
    cbv zeta.
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S3].
    destruct (Hw slot e eq_refl) as (HN & _ & HOK).
    destruct (h_p e) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:HP; cbv beta iota; try (apply dT_ret; intros d ->; exact S3).
    pose proof (GzWriteDinvS.wok_of_ok44 g (HOK g eq_refl)) as WOK.
    assert (HL : 0 <= Z.of_nat (length bs) <= 32768) by (unfold SC_IO in Hlen; lia).
    eapply dT_bind.
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.zliftS_sokAA RESV A _ _ d3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.run_sokA_SA A _ _ _ _ _ _ (HRUN g sc_io_addr bs _ WOK _ _) (K44_A g _ _ _ (HOK g eq_refl))) S3).
      - destruct sent; unfold GzWriteArmS.GZW_SENT_LEN; lia.
      - destruct sent; unfold GzWriteArmS.GZW_SENT_LEN; [lia|]. intros _.
        split; [unfold GzWrite_m.zlen; lia | exact Hbs]. }
    intros [r g']. apply dT_at. intros d4 S4. cbv beta iota.
    unfold GzWriteArmS.gzw_hstore, DslPrimD.modify. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA.
    eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_atA _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA _))|]. intros u. apply dT_at. intros d6 E6.
    apply dT_ret. intros d ->. rewrite E6. destruct d4. exact S4.
  Qed.

  Definition keeps_sysok_45_stmtA : Prop :=
    GzPutRun.gzfwrite_run_stmt -> forall sc_io_addr : Z,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA
      (@GzPutArmsS.op_gz_fwrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) sc_io_addr).

  Lemma keeps_sysok_45A : keeps_sysok_45_stmtA.
  Proof.
    unfold keeps_sysok_45_stmtA. intros HRUN sc_io_addr. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D0 & R0 & HPRE) & HA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 HPRE) as O0.
    assert (S0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d0))) by (split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 HPRE)| exact HA]).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_startA d0 D0 O0 R0) as WK0.
    unfold GzPutArmsS.op_gz_fwrite, DslPrimD.ret, DslZlibDS.znote, GzPutArmsS.gz_of.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 0 d0 d0 _ _ WK0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.hgetok_JA K_GZ) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA K_GZ)).
    intros w d1 Hw WK1.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0) d0 d1 _ _ WK1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutDinvSA.stage_len_JA SC_IO K_RAW)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.KB_stageA SC_IO K_RAW)).
    intros bs d2 [Hbs Hlen] WK2.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0 + 0) d0 d2 _ _ WK2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 17) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_choiceA 17)).
    intros size0 d3 Hsz WK3. cbv beta in Hsz.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0 + 0 + 0) d0 d3 _ _ WK3 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.flag_JA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_flagA). intros ov d4 _ WK4.
    assert (S4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d4))) by (pose proof (proj2 WK4) as E4; injection E4 as _ E4; rewrite E4; exact S0).
    cbv zeta.
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S4].
    destruct (Hw slot e eq_refl) as (HN & _ & HOK).
    destruct (h_p e) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:HP; cbv beta iota; try (apply dT_ret; intros d ->; exact S4).
    pose proof (GzPutDinvS.wok_of_ok g (HOK g eq_refl)) as WOK.
    assert (HL : 0 <= Z.of_nat (length bs) <= 32768) by (unfold SC_IO in Hlen; lia).
    assert (HS : (size0 < 17)%N) by (apply Hsz; discriminate).
    eapply dT_bind.
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.zliftS_sokAA RESV A _ _ d4
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.run_sokA_SA A _ _ _ _ _ _ (HRUN g sc_io_addr bs _ _ WOK _ _ _ _) (K45_A g _ _ _ _ (HOK g eq_refl))) S4).
      - destruct ov; lia.
      - destruct ov; [lia|]. destruct (Z.eqb_spec (Z.of_N size0) 0) as [E0|E0]; [lia|].
        pose proof (Z.div_pos (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia) ltac:(lia)).
        pose proof (Z.mul_div_le (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia)). nia.
      - destruct ov; [right; left; lia|]. destruct (Z.eqb_spec (Z.of_N size0) 0) as [E0|E0]; [left; exact E0|].
        right; right. pose proof (Z.mul_div_le (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia)). lia.
      - destruct ov; [lia|]. destruct (Z.eqb_spec (Z.of_N size0) 0) as [E0|E0]; [lia|].
        intros _. pose proof (Z.mul_div_le (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia)).
        split; [unfold GzWrite_m.zlen; lia| exact Hbs]. }
    intros [r g']. apply dT_at. intros d5 S5. cbv beta iota.
    unfold GzPutArmsS.gz_hstore, DslPrimD.modify. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA.
    eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_atA _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA _))|]. intros u. apply dT_at. intros d6 E6.
    apply dT_ret. intros d ->. rewrite E6. destruct d5. exact S5.
  Qed.

  Definition keeps_sysok_46_stmtA : Prop :=
    GzPutRun.gzputc_run_stmt ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (@GzPutArmsS.op_gz_putc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

  Lemma keeps_sysok_46A : keeps_sysok_46_stmtA.
  Proof.
    unfold keeps_sysok_46_stmtA. intros HRUN. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokA_of_dTA. apply dT_at. intros d0 ((D0 & R0 & HPRE) & HA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 HPRE) as O0.
    assert (S0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d0))) by (split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 HPRE)| exact HA]).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_startA d0 D0 O0 R0) as WK0.
    unfold GzPutArmsS.op_gz_putc, DslPrimD.ret, DslZlibDS.znote, GzPutArmsS.gz_of.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 0 d0 d0 _ _ WK0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.hgetok_JA K_GZ) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA K_GZ)).
    intros w d1 Hw WK1.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0) d0 d1 _ _ WK1 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.u16_JA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_u16A). intros c d2 _ WK2.
    assert (S2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.sokAA A (zt_sys (d_t d2))) by (pose proof (proj2 WK2) as E2; injection E2 as _ E2; rewrite E2; exact S0).
    destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact S2].
    destruct (Hw slot e eq_refl) as (HN & _ & HOK).
    destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:HP; cbv beta iota; try (apply dT_ret; intros d ->; exact S2).
    pose proof (HRUN g GzPutArmsS.GZ_ADDR_ANY c (GzPutDinvS.wok_of_ok g (HOK g eq_refl))) as RUN.
    eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.zliftS_sokAA RESV A _ _ d2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.run_sokA_SA A _ _ _ _ _ _ RUN (K46_A g _ _ (HOK g eq_refl))) S2)|].
    intros [r g']. apply dT_at. intros d3 S3. cbv beta iota.
    unfold GzPutArmsS.gz_hstore, DslPrimD.modify. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA.
    eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_atA _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysSA.TK_noteA _))|]. intros u. apply dT_at. intros d6 E6.
    apply dT_ret. intros d ->. rewrite E6. destruct d3. exact S3.
  Qed.

  Theorem keeps_sysok_35_46A :
    GzSetparamsRun.gzsetparams_run_stmt -> GzRdRun39.gzread_run_stmt -> GzRdDinvS.gzfread_run_stmt ->
    GzRdDinvS.gzgetc_run_stmt -> GzRdDinvS.gzungetc_run_stmt -> GzGetsDinv43S.gzgets_run_stmt ->
    GzWriteRun.gzwrite_run_stmt -> GzPutRun.gzfwrite_run_stmt -> GzPutRun.gzputc_run_stmt ->
    forall sc k, (35 <= k <= 46)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzKitA.keeps_sokAA A PSOKA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.z_stepSA_all RESV sc k).
  Proof.
    intros SP RD FR GC UG GS WR FW PC sc k Hk.
    assert (E : k = 35%N \/ k = 36%N \/ k = 37%N \/ k = 38%N \/ k = 39%N \/ k = 40%N \/ k = 41%N \/ k = 42%N \/ k = 43%N
                \/ k = 44%N \/ k = 45%N \/ k = 46%N) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]].
    - exact keeps_sysok_35A.
    - exact keeps_sysok_36A.
    - exact keeps_sysok_37A.
    - exact (keeps_sysok_38A SP).
    - exact (keeps_sysok_39A RD).
    - exact (keeps_sysok_40A FR).
    - exact (keeps_sysok_41A GC).
    - exact (keeps_sysok_42A UG).
    - exact (keeps_sysok_43A GS).
    - exact (keeps_sysok_44A WR sc).
    - exact (keeps_sysok_45A FW sc).
    - exact (keeps_sysok_46A PC).
  Qed.
End GzA.

End GzAAS.
