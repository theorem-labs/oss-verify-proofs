(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS GzRunFacts SysState ZHooksS StrError
     GzErrorS GzReadM GzReadFuel GzRdOpsM GzRdSFuel.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS.

Section GzRdDinvSA_R.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).    
#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

#[local] Abbreviation strerrA := StrError.strerror_m.

#[local] Abbreviation fuelSA := GzReadM.GZ_RD_FUEL.

#[local] Abbreviation LKA := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).

#[local] Abbreviation DCA := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).


Lemma hget_rd_atA : forall (d1 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.WQGA d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.UIGA d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.WBGA d1 ->
  dT (fun d => d = d1) (dsl_hget (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz K_GZ)
     (fun w d => (forall slot e, w = Some (slot, e) -> 0 <= h_n e < 2^64 /\
                    (forall o, h_p e = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)) /\
                    (forall g, h_p e = Some (ZO_gz g) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.rd_entry g))
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA 0 d1 d).
Proof.
  intros d1 Hd Ho Hw Hu Hb.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.hgetok_JA K_GZ d1 Hd Ho) as HO.
  assert (HQ : dT (fun d => d = d1) (dsl_hget (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz K_GZ)
                 (fun w d => forall slot e g, w = Some (slot, e) -> h_p e = Some (ZO_gz g) ->
                               GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.WQ g /\ OIdef.GzUI g /\ OIdef.GzWB g)).
  { unfold dsl_hget.
    eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.JK_ofA _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA _) (KH_choice _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_choiceA _) d1 Hd Ho)|]. intros start.
    apply dT_pure. intros d2 [[_ _] [Eh _]]. cbv beta.
    destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start K_GZ (d_h d2)) as [slot|]; cbn [fst snd].
    - intros slot' e g E Eg Em. inversion E; subst. rewrite Eh in Eg.
      exact (conj (Hw slot' g Eg Em) (conj (Hu slot' g Eg Em) (Hb slot' g Eg Em))).
    - intros slot' e g E. discriminate E. }
  eapply dT_conseq; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.dT_andA _ _ _ _ HO HQ)| intros d E; exact E|].
  intros w d [[V M] Q]. split; [| exact M].
  intros slot e E. destruct (V slot e E) as (A & B & C). split; [exact A|]. split; [exact B|].
  intros g Eg. split; [exact (C g Eg)| exact (Q slot e g E Eg)].
Qed.


Section GzRdDinv.

  Hypothesis GZGETC_RUN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.gzgetc_run_stmt.

  Hypothesis GZFREAD_RUN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.gzfread_run_stmt.

  Hypothesis GZUNGETC_RUN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.gzungetc_run_stmt.


  Lemma gzgetc_macro_runA : forall g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.rd_entry g ->
    exists j, GzRunFacts.gz_runL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzgetc_macro_m strerrA (@GzErrorS.gz_error_h) LKA DCA hk
                   fuelSA (GzRdSFuel.GZ_RD_SFUEL g) fuelSA g)
      (GzStateS.gz_blks g) (fun _ _ => True).
  Proof using GZGETC_RUN.
    intros g HE. unfold GzRdOpsM.gzgetc_macro_m.
    destruct (GzStateS.gz_have g =? 0); cbn [negb].
    - exact (GZGETC_RUN g HE).
    - exists 0. apply GzRunFacts.gz_runL_ret; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZGETC_RUN_TICKS; lia| lia| exact I].
  Qed.


  Theorem ad_step_40A :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d)
      (@GzRdArmsS.op_gz_fread OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa StrError.strerror_m (@GzErrorS.gz_error_h)
         LKA DCA).
  Proof using GZFREAD_RUN.
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA ?P ?m => change (dT P m (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d)) end.
    apply dT_at. intros d0 (D & R & Hp).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 Hp) as O. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 Hp) as SW.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wq d0 Hp) as WQ0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_ui d0 Hp) as UI0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wb d0 Hp) as WB0.
    unfold GzRdArmsS.op_gz_fread.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.stepWK_atA _ _ 0 0 d0 d0 _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_startA d0 D O R) ltac:(lia) (hget_rd_atA d0 D O WQ0 UI0 WB0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA K_GZ)).
    intros w d2 Vw WK2.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 17) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_choiceA 17)).
    intros size0 d3 _ WK3.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0 + 0) d0 d3 _ _ WK3 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.bounded_JA 4096) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.KB_boundedA 4096)).
    intros nitems0 d4 _ WK4.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0 + 0 + 0) d0 d4 _ _ WK4 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.flag_JA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_flagA).
    intros ov d5 _ WK5.
    unfold GzRdArmsS.gz_of.
    destruct w as [[slot e]|]; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA; exact (proj1 WK5)].
    destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
    destruct (h_p e) as [o|] eqn:Ep; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA; exact (proj1 WK5)].
    destruct o as [bs|bs|z ds|z st|g|fd]; try (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA; exact (proj1 WK5)).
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
      destruct (GZFREAD_RUN g _ ni HE Hs Hni) as [j RUN]
    end.
    eapply (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.zliftSWA RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZFREAD_RUN_TICKS ZHooksD.G0 _ _ (0 + 0 + 0 + 0 + 0) d0 d5 _ (proj1 WK5) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_sysA _ _ _ WK5 SW)
              ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZFREAD_RUN_TICKS; lia) ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZFREAD_RUN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.gzlogD_of_runLA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZFREAD_RUN_TICKS j ZHooksD.G0 _ _ _ ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZFREAD_RUN_TICKS; lia) RUN)).
    intros [[r bytes] g'] d6 W6. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.TJ_of_WA in W6. cbv beta iota zeta.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.hstoreTA slot K_GZ (ZO_gz g') (h_n e) _ _ d0 d6 _ W6);
      [ unfold K_GZ; lia | exact Hn | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok; intros bs' [E|E]; discriminate E | ].
    intros d7 T7.
    unfold znote. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.noteTA _ _ _ d0 d7 _ T7); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZFREAD_RUN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
    intros d8 T8.
    match goal with |- dT _ (bindD (if ?b then _ else _) _) _ => destruct b end.
    - unfold zreport, DslPrimD.dsl_report. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.noteTA _ _ _ d0 d8 _ T8); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZFREAD_RUN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
      intros d9 T9. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.retTA; exact T9.
    - eapply (dT_bind _ _ _ (fun _ d => d = d8)); [apply dT_ret; intros d E; exact E|].
      intros _. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.retTA; exact T8.
  Qed.


  Theorem ad_step_41A :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d)
      (@GzRdArmsS.op_gz_getc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa StrError.strerror_m (@GzErrorS.gz_error_h)
         LKA DCA).
  Proof using GZGETC_RUN.
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA ?P ?m => change (dT P m (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d)) end.
    apply dT_at. intros d0 (D & R & Hp).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 Hp) as O. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 Hp) as SW.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wq d0 Hp) as WQ0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_ui d0 Hp) as UI0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wb d0 Hp) as WB0.
    unfold GzRdArmsS.op_gz_getc.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.stepWK_atA _ _ 0 0 d0 d0 _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_startA d0 D O R) ltac:(lia) (hget_rd_atA d0 D O WQ0 UI0 WB0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA K_GZ)).
    intros w d2 Vw WK2.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 2) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_choiceA 2)).
    intros v d3 _ WK3.
    unfold GzRdArmsS.gz_of.
    destruct w as [[slot e]|]; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA; exact (proj1 WK3)].
    destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
    destruct (h_p e) as [o|] eqn:Ep; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA; exact (proj1 WK3)].
    destruct o as [bs|bs|z ds|z st|g|fd]; try (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA; exact (proj1 WK3)).
    pose proof (Hok g eq_refl) as HE.
    assert (RUN : exists j, GzRunFacts.gz_runL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZGETC_RUN_TICKS j ZHooksD.G0
                    (fun hk => if (v =? 0)%N
                               then GzRdOpsM.gzgetc_macro_m strerrA (@GzErrorS.gz_error_h) LKA DCA hk
                                      fuelSA (GzRdSFuel.GZ_RD_SFUEL g) fuelSA g
                               else GzRdOpsM.gzgetc_m strerrA (@GzErrorS.gz_error_h) LKA DCA hk
                                      fuelSA (GzRdSFuel.GZ_RD_SFUEL g) fuelSA g)
                    (GzStateS.gz_blks g) (fun _ _ => True)).
    { destruct (v =? 0)%N; [exact (gzgetc_macro_runA g HE)| exact (GZGETC_RUN g HE)]. }
    destruct RUN as [j RUN].
    eapply (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.zliftSWA RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZGETC_RUN_TICKS ZHooksD.G0 _ _ (0 + 0 + 0) d0 d3 _ (proj1 WK3) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_sysA _ _ _ WK3 SW)
              ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZGETC_RUN_TICKS; lia) ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZGETC_RUN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.gzlogD_of_runLA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZGETC_RUN_TICKS j ZHooksD.G0 _ _ _ ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZGETC_RUN_TICKS; lia) RUN)).
    intros [c g'] d4 W4. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.TJ_of_WA in W4. cbv beta iota.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.hstoreTA slot K_GZ (ZO_gz g') (h_n e) _ _ d0 d4 _ W4);
      [ unfold K_GZ; lia | exact Hn | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok; intros bs' [E|E]; discriminate E | ].
    intros d5 T5.
    unfold znote. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.noteTA _ _ _ d0 d5 _ T5); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZGETC_RUN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
    intros d6 T6. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.retTA; exact T6.
  Qed.


  Theorem ad_step_42A :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d)
      (@GzRdArmsS.op_gz_ungetc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa StrError.strerror_m (@GzErrorS.gz_error_h)
         LKA DCA).
  Proof using GZUNGETC_RUN.
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA ?P ?m => change (dT P m (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d)) end.
    apply dT_at. intros d0 (D & R & Hp).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 Hp) as O. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 Hp) as SW.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wq d0 Hp) as WQ0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_ui d0 Hp) as UI0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_wb d0 Hp) as WB0.
    unfold GzRdArmsS.op_gz_ungetc.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.stepWK_atA _ _ 0 0 d0 d0 _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_startA d0 D O R) ltac:(lia) (hget_rd_atA d0 D O WQ0 UI0 WB0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA K_GZ)).
    intros w d2 Vw WK2.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.bounded_JA 257) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.KB_boundedA 257)).
    intros b d3 _ WK3.
    cbv zeta. unfold GzRdArmsS.gz_of.
    destruct w as [[slot e]|]; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA; exact (proj1 WK3)].
    destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
    destruct (h_p e) as [o|] eqn:Ep; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA; exact (proj1 WK3)].
    destruct o as [bs|bs|z ds|z st|g|fd]; try (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.retWA; exact (proj1 WK3)).
    pose proof (Hok g eq_refl) as HE.
    destruct (GZUNGETC_RUN g (Z.of_N b - 1) HE) as [j RUN].
    eapply (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.zliftSWA RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZUNGETC_RUN_TICKS ZHooksD.G0 _ _ (0 + 0 + 0) d0 d3 _ (proj1 WK3) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_sysA _ _ _ WK3 SW)
              ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZUNGETC_RUN_TICKS; lia) ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZUNGETC_RUN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.gzlogD_of_runLA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZUNGETC_RUN_TICKS j ZHooksD.G0 _ _ _ ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZUNGETC_RUN_TICKS; lia) RUN)).
    intros [r g'] d4 W4. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.TJ_of_WA in W4. cbv beta iota.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.hstoreTA slot K_GZ (ZO_gz g') (h_n e) _ _ d0 d4 _ W4);
      [ unfold K_GZ; lia | exact Hn | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok; intros bs' [E|E]; discriminate E | ].
    intros d5 T5.
    unfold znote. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.noteTA _ _ _ d0 d5 _ T5); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.GZUNGETC_RUN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
    intros d6 T6. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.retTA; exact T6.
  Qed.

End GzRdDinv.

End GzRdDinvSA_R.
