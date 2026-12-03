(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Trees DeflateLz Deflate
     DeflateParams InflateState Inflate InflateSync Uncompr ZChecksum GzHeader ZApiMisc DeflateApi2 InflateApi2 DeflateGz InflateHead InfBack.
Import -(notations) ZIface DeflateState Trees DeflateLz Deflate DeflateParams InflateState Inflate InflateSync Uncompr ZChecksum GzHeader ZApiMisc
     DeflateApi2 InflateApi2 DeflateGz InflateHead InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzCloseRunNoWf.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepA DinvKeepB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogDefInit.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA DinvKeepAA DinvKeepBA DinvKeepDA DinvKeepGzA DinvKeepWA ZLiftFactsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepI ZLiftFacts.

Section DinvKeepIA_R.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).    
Ltac rm := cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S] in *; lia.
Ltac st t := eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.stepPA; [t| eassumption| rm|].
Ltac lf := eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.leafPA; [| eassumption| rm].
Lemma logD_iinitA : forall zc wb, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA 1 req_fa G0 (fun hk => inflateInit2_m ivar_16 hk zc wb).
Proof.
  intros zc wb t sc cf a g' Ht Hr E. cbv beta in E.
  change (mkG t sc cf []) with (ZLogDefInit.ggh t sc cf 0 []) in E.
  unfold inflateInit2_m in E. cbv zeta in E.
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (ZLogDefInit.zalloc_ggh req_fa t sc cf 0 [] 1 SIZEOF_inflate_state)) in E.
  unfold ZLogDefInit.ggr in E. destruct (ZLogDefInit.gden t sc cf 0) eqn:F0; cbv beta iota in E.
  - rewrite ZLogFacts.sret_run in E. injection E as Ea Eg. subst a g'.
    cbn [ZLogDefInit.ggh zg_tick zg_log]. unfold ZLogDefInit.gtk. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq by lia.
    split; [lia| left]. unfold ZLogDefInit.gev. rewrite F0. split; cbn; constructor.
  - match type of E with context [ZIface.sbind (inflateReset2 ?iv ?hk ?s ?z ?w) ?f ?g] =>
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.ireset2_none hk s z w g eq_refl) as [r Er]; rewrite (ZLogFacts.sbind_run _ _ _ _ _ Er) in E end.
    destruct r as [[s' z'] ret]. cbv beta iota in E.
    destruct (negb (ret =? Z_OK)).
    + rewrite (ZLogFacts.sbind_run _ _ _ _ _ (ZLogFacts.zfree_run req_fa G0 _ _)) in E. rewrite ZLogFacts.sret_run in E.
      injection E as Ea Eg. subst a g'.
      cbn [ZLogDefInit.ggh zg_tick zg_log]. unfold ZLogDefInit.gtk. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq by lia. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.m32_1 by lia.
      split; [lia| left]. unfold ZLogDefInit.gev. rewrite F0. unfold ZLogDefInit.gtk. cbn [rev app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.za_list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks].
      split; [constructor; [lia| constructor]| constructor; [intros [] | constructor]].
    + rewrite ZLogFacts.sret_run in E. injection E as Ea Eg. subst a g'.
      cbn [ZLogDefInit.ggh zg_tick zg_log]. unfold ZLogDefInit.gtk. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq by lia. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.m32_1 by lia.
      split; [lia| left]. unfold ZLogDefInit.gev. rewrite F0. unfold ZLogDefInit.gtk. cbn [rev app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.za_list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks].
      split; [constructor; [lia| constructor]| constructor; [intros [] | constructor]].
Qed.


Lemma hb_infA : forall kind z st n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok {| h_kind := kind; h_p := Some (ZO_inf z st); h_n := n |}.
Proof. intros kind z st n bs [E|E]; cbn in E; discriminate E. Qed.

Lemma WP_ib_putA : forall id b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 0 (@ib_put OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr id b) (fun _ => True).
Proof. intros id b. unfold ib_put. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_bind0A; [lia| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_tgetA|]. intros t _. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_tputA. Qed.


Lemma WP_want_infA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 17 (@want_inf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.WINF.
Proof.
  intros KG k d0 d1 W1 Hk. unfold want_inf.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_hgetA). intros g d2 Hg W2.
  destruct g as [[slot e]|].
  - destruct (h_p e) as [o|] eqn:Ep; [destruct o as [bs|bs|z ds|z st|gg|fd]|]; lf; try exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.WINF_None.
    intros slot' hn z' st' E. injection E as <- <- <- <-. exact (proj1 (Hg slot e eq_refl)).
  - st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zallocA RESV )). intros ok d3 _ W3.
    destruct (negb ok); [lf; exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.WINF_None|].
    st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_choiceA). intros bs d4 Hbs W4.
    st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_choiceA). intros md d5 _ W5.
    st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zliftA RESV ); [apply logD_iinitA| lia]). intros r d6 _ W6.
    destruct r as [os zr].
    st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d7 _ W7.
    destruct os as [st|]; [| lf; exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.WINF_None].
    destruct (zr_rc zr =? Z_OK); [| lf; exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.WINF_None].
    st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_hputA RESV ); [exact KG| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.kB_inf| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.want_inf_n; apply Hbs; discriminate| apply hb_infA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.gz_infS]).
    intros slot d8 _ W8.
    lf. intros slot' hn z' st' E. injection E as _ <- _ _. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.want_inf_n. apply Hbs. discriminate.
Qed.


Ltac stwi KG := st ltac:(apply WP_want_infA; exact KG).


Lemma op14_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 17 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 14) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_inf_new.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_choiceA). intros bs d2 Hbs W2.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_choiceA). intros md d3 _ W3.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_flagA). intros plain d4 _ W4.
  st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zallocA RESV )). intros ok d5 _ W5.
  destruct (negb ok); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zliftA RESV ); [apply logD_iinitA| lia]). intros r d6 _ W6.
  destruct r as [os zr].
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d7 _ W7.
  destruct os as [st|].
  - destruct (zr_rc zr =? Z_OK).
    + st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_hputA RESV ); [exact KG| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.kB_inf| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.inf_new_n; apply Hbs; discriminate| apply hb_infA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.gz_infS]).
      intros slot d8 _ W8. unfold DslPrimD.ret. lf. exact I.
    + st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_note_msgA). intros [] d8 _ W8. unfold DslPrimD.ret. lf. exact I.
  - st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_note_msgA). intros [] d8 _ W8. unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op17_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 34 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 17) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_inf_getdict.
  stwi KG. intros w d2 Hw W2.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_tgetA). intros t d3 _ W3.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  destruct (negb (zt_dict_ok t)); [unfold DslPrimD.ret; lf; exact I|].
  match goal with |- context [inflateGetDictionary_m ?a] => destruct (inflateGetDictionary_m a) as [rc dd] end.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d4 _ W4.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.stepPA _ _ 16 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (_ && _)%bool.
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_bindjA _ _ 1 15 16); [lia| lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_reportA|].
      intros _ _. apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_keepA RESV ); [exact KG| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_raw| left; reflexivity].
    - unfold DslPrimD.ret. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_retjA; [lia| exact I]. }
  intros _ d5 _ W5. unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op18_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 18 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 18) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_inf_header.
  stwi KG. intros w d2 Hw W2.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z st eq_refl) as Hn.
  st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zallocA RESV )). intros ok d3 _ W3.
  destruct (negb ok); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_boundedA). intros em d4 _ W4.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_boundedA). intros nm d5 _ W5.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_boundedA). intros cm d6 _ W6.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.stepPA _ _ 0 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (em =? 0)%N; [unfold DslPrimD.ret; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_retA; exact I| apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zallocA RESV )]. }
  intros eok d7 _ W7.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.stepPA _ _ 0 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (nm =? 0)%N; [unfold DslPrimD.ret; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_retA; exact I| apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zallocA RESV )]. }
  intros nok d8 _ W8.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.stepPA _ _ 0 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (cm =? 0)%N; [unfold DslPrimD.ret; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_retA; exact I| apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zallocA RESV )]. }
  intros cok d9 _ W9.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_hd_newA). intros hid d10 _ W10.
  st ltac:(apply WP_ib_putA). intros [] d11 _ W11.
  match goal with |- context [inflateGetHeader_m ?a ?b ?c] => destruct (inflateGetHeader_m a b c) as [[st' rc] h'] end.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_hd_putA). intros [] d12 _ W12.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.kB_inf| exact Hn| apply hb_infA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.gz_inf]). intros [] d13 _ W13.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d14 _ W14.
  destruct (rc =? Z_OK); [| unfold DslPrimD.ret; lf; exact I].
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_tgetA). intros t d15 _ W15.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_tputA). intros [] d16 _ W16.
  unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op19_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 18 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 19) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_inf_prime.
  stwi KG. intros w d2 Hw W2.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_choiceA). intros b d3 _ W3.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_u16A). intros value d4 _ W4.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z st eq_refl) as Hn.
  match goal with |- context [inflatePrime_m ?a ?b ?c] => destruct (inflatePrime_m a b c) as [st' rc] end.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.kB_inf| exact Hn| apply hb_infA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.gz_inf]). intros [] d5 _ W5.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d6 _ W6.
  unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op21_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 18 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 21) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_inf_query_r2.
  stwi KG. intros w d2 Hw W2.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d3 _ W3.
  unfold DslPrimD.ret. lf. exact I.
Qed.


Ltac adI opW j := intros RUN d s (D & R & Hp);
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_dinvA j _ _ d (opW (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGzA.KGZ_J_of_runA RESV ) RUN)) ltac:(cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX]; lia) D (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d Hp) R d s eq_refl).


Lemma ad_step_14A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 14).
Proof. adI op14_WPA 17. Qed.

Lemma ad_step_17A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 17).
Proof. adI op17_WPA 34. Qed.

Lemma ad_step_18A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 18).
Proof. adI op18_WPA 18. Qed.

Lemma ad_step_19A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 19).
Proof. adI op19_WPA 18. Qed.

Lemma ad_step_21A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 21).
Proof. adI op21_WPA 18. Qed.

End DinvKeepIA_R.
