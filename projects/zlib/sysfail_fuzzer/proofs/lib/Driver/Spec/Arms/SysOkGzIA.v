(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState SysAbsentOk SysReach.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzOpenM GzDopenM GzCloseRunS GzCloseM GzSetparamsM GzErrorS
     StrError GzReadM GzReadFuel GzRdOpsM GzGetsM GzWrite_m GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSysKeep GzSysKeepW GzReadKeepS GzRdOpsKeepS GzGetsKeepS
     GzParamsKeepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsRun GzWriteRun GzPutRun GzPrintfRun GzReadRun
     GzCloseRunNoWf GzqS GzqM GzFlushM GzSeekM GzPrintf_m GzSeekKeepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysOkGzA SysOkGzB GzRdRun39 GzRdDinvS GzGetsDinv43S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD ZArmsModelS ZArmsGenS48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP ZArmsD BudKeepD DinvLift DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA DinvKeepDA DinvLiftA ZArmsModelSA SysOkDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysOkGzI SysOkGzAA SysOkGzBA SysWfSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require Import SysOkGzKitA.

Section GzIAS.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

#[local] Abbreviation GHKA := (ZHooksS.gzhooks ZHooksS.zgS).

Section Pk.
  Variable P : SysState.sysS -> Prop.
  Lemma gz_pk_retA : forall {X} garb (a : X), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.gz_pk P garb (fun _ => ZIface.sret a).
  Proof. intros X garb a gh a' gh' W E. unfold ZIface.sret in E. inversion E; subst. exact W. Qed.

  Lemma gz_pk_bindA : forall {X Y} garb (m : GHKA -> ZIface.SM ZHooksS.zgS X) (k : X -> GHKA -> ZIface.SM ZHooksS.zgS Y),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.gz_pk P garb m -> (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.gz_pk P garb (k a)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.gz_pk P garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)).
  Proof.
    intros X Y garb m k Hm Hk gh b gh2 W E. unfold ZIface.sbind in E.
    destruct (m (ZHooksS.hooksS garb) gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [Prog.mbind fst snd] in E; try discriminate.
    exact (Hk a gh1 b gh2 (Hm gh a gh1 W E1) E).
  Qed.

  Lemma gz_pk_mallocA : forall garb size, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.gz_pk P garb (fun hk => ZHooksS.gh_malloc hk size).
  Proof.
    intros garb size gh a gh' W E. cbn [ZHooksS.hooksS ZHooksS.gh_malloc] in E. unfold ZHooksS.tramp_alloc in E.
    cbv beta zeta in E. match type of E with context [if ?c then _ else _] => destruct c end; inversion E; subst; exact W.
  Qed.

  Lemma gz_pk_freeA : forall garb b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.gz_pk P garb (fun hk => ZHooksS.gh_free hk b).
  Proof.
    intros garb b gh a gh' W E. cbn [ZHooksS.hooksS ZHooksS.gh_free] in E. unfold ZHooksS.tramp_free in E.
    inversion E; subst. exact W.
  Qed.

  Lemma gz_pk_errnoA : forall garb, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.gz_pk P garb (fun hk => ZHooksS.gh_errno hk).
  Proof. intros garb gh a gh' W E. cbn [ZHooksS.hooksS ZHooksS.gh_errno] in E. inversion E; subst. exact W. Qed.

  Lemma gz_pk_set_errnoA : forall garb v, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.gz_pk P garb (fun hk => ZHooksS.gh_set_errno hk v).
  Proof. intros garb v gh a gh' W E. cbn [ZHooksS.hooksS ZHooksS.gh_set_errno] in E. inversion E; subst. exact W. Qed.

  Lemma gz_pk_sys_stepA : forall {X} garb (f : SysState.sysS -> Z -> X * Z * SysState.sysS),
    (forall s e r e' s', f s e = (r, e', s') -> P s -> P s') -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.gz_pk P garb (fun _ => ZHooksS.sys_step f).
  Proof.
    intros X garb f Hf gh a gh' W E. unfold ZHooksS.sys_step in E.
    destruct (f (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh)) as [[r e'] s'] eqn:Ef. inversion E; subst.
    exact (Hf _ _ _ _ _ Ef W).
  Qed.
End Pk.

#[local] Abbreviation AOKA := SysAbsentOk.sys_absent_ok.

#[local] Abbreviation strerrA := StrError.strerror_m.
#[local] Abbreviation fuelSA := GzReadM.GZ_RD_FUEL.
#[local] Abbreviation LKA := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
#[local] Abbreviation DCA := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).
#[local] Abbreviation RO_ERA := SysReach.gz_runkeep_gz_error_h.
#[local] Abbreviation RO_LKA := (GzReadKeepS.rd_look_runkeep StrError.strerror_m).
#[local] Abbreviation RO_RDA := (GzReadKeepS.gz_read_m_runkeep_rd StrError.strerror_m GzReadM.GZ_RD_FUEL).
#[local] Abbreviation RO_SKA := (GzReadKeepS.gz_skip_m_runkeep_rd StrError.strerror_m GzReadM.GZ_RD_FUEL).

Lemma keeps_sysok_35_46_okA :
  GzSetparamsRun.gzsetparams_run_stmt -> GzRdRun39.gzread_run_stmt -> GzRdDinvS.gzfread_run_stmt ->
  GzRdDinvS.gzgetc_run_stmt -> GzRdDinvS.gzungetc_run_stmt -> GzGetsDinv43S.gzgets_run_stmt ->
  GzWriteRun.gzwrite_run_stmt -> GzPutRun.gzfwrite_run_stmt -> GzPutRun.gzputc_run_stmt ->
  forall sc k, (35 <= k <= 46)%N ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA (fun d => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) /\ SysOkD.sys_ok (zt_sys (d_t d)))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV sc k).
Proof.
  intros SP RD FR GC UG GS WR FW PC sc k Hk.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA_mono (fun d => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) /\ AOKA (zt_sys (d_t d)))).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzAA.keeps_sysok_35_46A RESV AOKA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.KGZ_AOK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K35_AOK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K36_AOK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K38_AOK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K39_AOK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K40_AOK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K41_AOK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K42_AOK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K43_AOK
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K44_AOK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K45_AOK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K46_AOK SP RD FR GC UG GS WR FW PC sc k Hk).
  - intros d [H [_ HA]]. exact (conj H HA).
Qed.

Lemma keeps_sysok_47_58_okA :
  GzPutRun.gzputs_run_stmt -> GzPrintfRun.gzprintf_run_stmt -> GzWriteRun.gz_comp_run_L_stmt ->
  GzWriteRun.gz_zero_run_fine_stmt -> GzReadRun.gz_look_runB_stmt -> GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc k, (47 <= k <= 58)%N ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA (fun d => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) /\ SysOkD.sys_ok (zt_sys (d_t d)))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV sc k).
Proof.
  intros PUTS PRINTF COMP ZERO LOOK CLOSE sc k Hk.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA_mono (fun d => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) /\ AOKA (zt_sys (d_t d)))).
  - refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzBA.keeps_sysok_47_58A RESV AOKA _ _ _ _ _ _ _ _ _ PUTS PRINTF COMP ZERO LOOK CLOSE sc k Hk).
    all: first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K53_AOK | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K56_AOK | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K55_AOK | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K49_AOK | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K50_AOK | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K51_AOK
               | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.KGZ_AOK | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K47_AOK | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.K48_AOK ].
  - intros d [H [_ HA]]. exact (conj H HA).
Qed.

Definition keeps_sysok_35_58_stmtA : Prop :=
  forall sc k, (35 <= k <= 58)%N ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA (fun d => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) /\ SysOkD.sys_ok (zt_sys (d_t d)))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV sc k).

Theorem keeps_sysok_35_58A :
  GzSetparamsRun.gzsetparams_run_stmt -> GzRdRun39.gzread_run_stmt -> GzRdDinvS.gzfread_run_stmt ->
  GzRdDinvS.gzgetc_run_stmt -> GzRdDinvS.gzungetc_run_stmt -> GzGetsDinv43S.gzgets_run_stmt ->
  GzWriteRun.gzwrite_run_stmt -> GzPutRun.gzfwrite_run_stmt -> GzPutRun.gzputc_run_stmt ->
  GzPutRun.gzputs_run_stmt -> GzPrintfRun.gzprintf_run_stmt -> GzWriteRun.gz_comp_run_L_stmt ->
  GzWriteRun.gz_zero_run_fine_stmt -> GzReadRun.gz_look_runB_stmt -> GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  keeps_sysok_35_58_stmtA.
Proof.
  intros SP RD FR GC UG GS WR FW PC PUTS PRINTF COMP ZERO LOOK CLOSE sc k Hk.
  destruct (N.leb_spec k 46) as [L|L].
  - exact (keeps_sysok_35_46_okA SP RD FR GC UG GS WR FW PC sc k ltac:(lia)).
  - exact (keeps_sysok_47_58_okA PUTS PRINTF COMP ZERO LOOK CLOSE sc k ltac:(lia)).
Qed.

End GzIAS.
