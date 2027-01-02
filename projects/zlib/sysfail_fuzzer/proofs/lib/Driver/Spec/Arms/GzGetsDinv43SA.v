(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS GzRunFacts SysState ZHooksS StrError
     GzErrorS GzReadM GzReadFuel GzGetsM GzqS GzRdSFuel.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepS DinvKeepZ DinvKeepH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA SpinePureSA DinvLiftA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA DinvKeepDA DinvKeepHA DinvKeepSA DinvKeepWA DinvKeepZA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsDinv43S.

Section GzGetsDinv43SA_R.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).    
#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

#[local] Abbreviation MDA := (DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

#[local] Abbreviation strerrA := StrError.strerror_m.

#[local] Abbreviation fuelSA := GzReadM.GZ_RD_FUEL.


#[local] Abbreviation GGMA g len :=
  (fun hk => GzGetsM.gzgets_m strerrA (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerrA)
               (@GzReadFuel.rd_decomp strerrA fuelSA) hk (GzRdSFuel.GZ_RD_SFUEL g) fuelSA len g).


Lemma hget_wq_atA : forall (d1 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.WQGA d1 ->
  dT (fun d => d = d1) (dsl_hget (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz K_GZ)
     (fun w d => (forall slot e, w = Some (slot, e) -> 0 <= h_n e < 2^64 /\
                    (forall o, h_p e = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)) /\
                    (forall g, h_p e = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g /\
                                (GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.WQ g)))
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA 0 d1 d).
Proof.
  intros d1 Hd Ho Hw.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.hgetok_JA K_GZ d1 Hd Ho) as HO.
  assert (HQ : dT (fun d => d = d1) (dsl_hget (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz K_GZ)
                 (fun w d => forall slot e g, w = Some (slot, e) -> h_p e = Some (ZO_gz g) ->
                               GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.WQ g)).
  { unfold dsl_hget.
    eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.JK_ofA _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA _) (KH_choice _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_choiceA _) d1 Hd Ho)|]. intros start.
    apply dT_pure. intros d2 [[_ _] [Eh _]]. cbv beta.
    destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start K_GZ (d_h d2)) as [slot|]; cbn [fst snd].
    - intros slot' e g E Eg Em. inversion E; subst. rewrite Eh in Eg. exact (Hw slot' g Eg Em).
    - intros slot' e g E. discriminate E. }
  eapply dT_conseq; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.dT_andA _ _ _ _ HO HQ)| intros d E; exact E|].
  intros w d [[V M] Q]. split; [| exact M].
  intros slot e E. destruct (V slot e E) as (A & B & C). split; [exact A|]. split; [exact B|].
  intros g Eg. split; [exact (C g Eg)| exact (Q slot e g E Eg)].
Qed.


Lemma hget_read_atA : forall (P : GzStateS.gzst -> Prop) (d1 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d1 ->
  (forall i g, h_p (nthN i (d_h d1) h_empty) = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> P g) ->
  dT (fun d => d = d1) (dsl_hget (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz K_GZ)
     (fun w d => forall slot e g, w = Some (slot, e) -> h_p e = Some (ZO_gz g) ->
                   GzStateS.gz_mode g = GzStateS.GZ_READ -> P g).
Proof.
  intros P d1 Hd Ho Hu. unfold dsl_hget.
  eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.JK_ofA _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA _) (KH_choice _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_choiceA _) d1 Hd Ho)|]. intros start.
  apply dT_pure. intros d2 [[_ _] [Eh _]]. cbv beta.
  destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start K_GZ (d_h d2)) as [slot|]; cbn [fst snd].
  - intros slot' e g E Eg Em. inversion E; subst. rewrite Eh in Eg. exact (Hu slot' g Eg Em).
  - intros slot' e g E. discriminate E.
Qed.


Lemma hget_rd_atA : forall (d1 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.WQGA d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.UIGA d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.WBGA d1 ->
  dT (fun d => d = d1) (dsl_hget (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz K_GZ)
     (fun w d => (forall slot e, w = Some (slot, e) -> 0 <= h_n e < 2^64 /\
                    (forall o, h_p e = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)) /\
                    (forall g, h_p e = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g /\
                                (GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.WQ g) /\
                                (GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.GzUI g) /\
                                (GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.GzWB g)))
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA 0 d1 d).
Proof.
  intros d1 Hd Ho Hw Hu Hb.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.dT_andA _ _ _ _ (hget_read_atA OIdef.GzUI d1 Hd Ho Hu) (hget_read_atA OIdef.GzWB d1 Hd Ho Hb)) as HUB.
  eapply dT_conseq; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.dT_andA _ _ _ _ (hget_wq_atA d1 Hd Ho Hw) HUB)| intros d E; exact E|].
  intros w d [[V M] [QU QB]]. split; [| exact M].
  intros slot e E. destruct (V slot e E) as (A & B & C). split; [exact A|]. split; [exact B|].
  intros g Eg. destruct (C g Eg) as [C1 C2]. split; [exact C1|]. split; [exact C2|].
  split; [exact (QU slot e g E Eg)| exact (QB slot e g E Eg)].
Qed.


Section GzGetsDinv43.

  Hypothesis GZGETS_RUN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsDinv43S.gzgets_run_stmt.


  Theorem ad_step_43A :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (GzGetsArmS.op_gz_gets ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).
  Proof using GZGETS_RUN.
    change (dT (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (GzGetsArmS.op_gz_gets ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa)
              (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d)).
    apply dT_at. intros d0 (D & R & Hp).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 Hp) as O. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 Hp) as SW. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wq d0 Hp) as WQ0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_ui d0 Hp) as UI0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wb d0 Hp) as WB0.
    unfold GzGetsArmS.op_gz_gets.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.stepWK_atA _ _ 0 0 d0 d0 _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_startA d0 D O R) ltac:(lia) (hget_rd_atA d0 D O WQ0 UI0 WB0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA K_GZ)).
    intros w d2 Vw WK2.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.bounded_JA SC_IO) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.KB_boundedA SC_IO)).
    intros b d3 Vb WK3.
    destruct w as [[slot e]|]; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA; exact (proj1 WK3)].
    destruct (Vw slot e eq_refl) as (Hn & Hb & Hok).
    destruct (h_p e) as [o|] eqn:Ep; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA; exact (proj1 WK3)].
    destruct o as [bs|bs|z ds|z st|g|fd]; try (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA; exact (proj1 WK3)).
    destruct (Hok g eq_refl) as (Hc & Hwq & Hui & Hwb).
    destruct (GZGETS_RUN g (Z.of_N b) Hc Hwq Hui Hwb ltac:(lia)) as [j RUN].
    eapply (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.zliftSWA RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsDinv43S.GZGETS_TICKS_S ZHooksD.G0 (GGMA g (Z.of_N b)) _ (0 + 0 + 0) d0 d3 _ (proj1 WK3) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_sysA _ _ _ WK3 SW)
              ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsDinv43S.GZGETS_TICKS_S; lia) ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsDinv43S.GZGETS_TICKS_S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.gzlogD_of_runLA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsDinv43S.GZGETS_TICKS_S j ZHooksD.G0 _ _ _ ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsDinv43S.GZGETS_TICKS_S; lia) RUN)).
    intros [out g'] d4 W4. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.TJ_of_WA in W4. cbv beta iota.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.hstoreTA slot K_GZ (ZO_gz g') (h_n e) _ _ d0 d4 _ W4);
      [ unfold K_GZ; lia | exact Hn | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok; intros bs' [E|E]; discriminate E | ].
    intros d5 T5.
    unfold znote. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.noteTA _ _ _ d0 d5 _ T5); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsDinv43S.GZGETS_TICKS_S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
    intros d6 T6.
    destruct out as [l|].
    -
      unfold zreport, DslPrimD.dsl_report. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.noteTA _ _ _ d0 d6 _ T6); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsDinv43S.GZGETS_TICKS_S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
      intros d7 T7. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.retTA; exact T7.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.retTA; exact T6.
  Qed.

End GzGetsDinv43.

End GzGetsDinv43SA_R.
