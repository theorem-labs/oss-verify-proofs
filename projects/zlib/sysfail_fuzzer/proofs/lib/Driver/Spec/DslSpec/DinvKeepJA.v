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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepA DinvKeepB DinvKeepI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepGz.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA DinvKeepAA DinvKeepBA DinvKeepDA DinvKeepGzA DinvKeepIA DinvKeepWA ZLiftFactsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepJ ZLiftFacts.

Section DinvKeepJA_R.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).    
Ltac rm := cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S] in *; lia.
Ltac st t := eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.stepPA; [t| eassumption| rm|].
Ltac lf := eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.leafPA; [| eassumption| rm].
Ltac stw KG := st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_want_defA RESV ); exact KG).
Ltac stwi KG := st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepIA.WP_want_infA RESV ); exact KG).
Lemma logD_of_RAA : forall {A} n req garb (m : zhooks zghost -> SM zghost A), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepJ.RA n (m (hooksD req garb)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA n req garb m.
Proof.
  intros A n req garb m H t sc cf a g' Ht Hr E. destruct (H (mkG t sc cf []) a g' Ht Hr E) as (T & l & El & Hids).
  cbn [zg_tick zg_log] in T, El, Hids. rewrite app_nil_r in El. rewrite El. split; [exact T| left; exact Hids].
Qed.


Ltac rb j1 j2 := eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepJ.RA_bind _ _ j1 j2); [lia| lia| lia| |].

Ltac rpure := cbv zeta; repeat (match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepJ.RA _ (if ?c then _ else _) => destruct c end); apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepJ.RA_ret; lia.


Lemma logD_resetHA : forall s z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA 0 req_fa G0 (fun hk => InflateSync.inflateResetH_m hk s z).
Proof. intros s z. apply logD_of_RAA. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepJ.RA_resetH s z). Qed.

Lemma logD_reset2A : forall s z wb, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA 0 req_fa G0 (fun hk => inflateReset2_m hk s z wb).
Proof. intros s z wb. apply logD_of_RAA. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepJ.RA_reset2 s z wb). Qed.

Lemma logD_syncA : forall iv s zc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA 0 req_fa G0 (fun hk => InflateSync.V14.inflateSync_m iv hk s zc).
Proof. intros iv s zc. apply logD_of_RAA. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepJ.RA_sync iv s zc). Qed.

Lemma logD_setdictA : forall s zc dict, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA 1 req_fa G0 (fun hk => inflateSetDictionary_m hk s zc dict).
Proof. intros s zc dict. apply logD_of_RAA. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepJ.RA_setdict s zc dict). Qed.

Lemma logD_inflate_hmA : forall iv s zc flush hd, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA 1 req_fa G0 (fun hk => inflate_hm iv hk s zc flush hd).
Proof. intros iv s zc flush hd. apply logD_of_RAA. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepJ.RA_inflate_hm iv s zc flush hd). Qed.

Lemma logD_backinitA : forall z wb wn, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA 1 req_fa G0 (fun hk => inflateBackInit_m hk z wb wn).
Proof. intros z wb wn. apply logD_of_RAA. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepJ.RA_backinit z wb wn). Qed.

Lemma logD_backendA : forall s z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA 0 req_fa G0 (fun hk => inflateBackEnd_m hk s z).
Proof. intros s z. apply logD_of_RAA. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepJ.RA_backend s z). Qed.

Lemma logD_icopyA : forall s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA 2 req_fa G0 (fun hk => Api14.inflateCopy14_m hk s).
Proof. intros s. apply logD_of_RAA. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepJ.RA_icopy s). Qed.

Lemma logD_dcopyA : forall s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA 5 req_fa G0 (fun hk => Api14.deflateCopy14_m hk s).
Proof. intros s. apply logD_of_RAA. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepJ.RA_dcopy s). Qed.


Lemma WP_hd_put_syncA : forall id h, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 0 (@hd_put_sync OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr id h) (fun _ => True).
Proof.
  intros id h. unfold hd_put_sync, DslPrimD.ret. destruct (id =? 0); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_retA; exact I|].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_bind0A; [lia| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_hd_putA|]. intros _ _. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_bind0A; [lia| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_tgetA|]. intros t _. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_tputA.
Qed.


Lemma WP_report_ihdrA : forall what, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 4 (@report_ihdr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa what) (fun _ => True).
Proof.
  intros what. unfold report_ihdr, DslPrimD.ret. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_bind0A; [lia| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_tgetA|]. intros t _.
  destruct (zt_ihdr t =? 0); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_retjA; [lia| exact I]|]. cbv zeta.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_bindjA _ _ 1 3 4); [lia| lia| lia| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA|]. intros _ _.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_bindjA _ _ 1 2 3); [lia| lia| lia| destruct (ib_extra _); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_reportA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_retjA; [lia| exact I]]|]. intros _ _.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_bindjA _ _ 1 1 2); [lia| lia| lia| destruct (ib_name _); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_reportA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_retjA; [lia| exact I]]|]. intros _ _.
  destruct (ib_comm _); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_reportA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_retjA; [lia| exact I]].
Qed.


Lemma op12_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 42 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 12) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_def_copy.
  stw KG. intros w d2 Hw W2.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zallocA RESV )). intros ok d3 _ W3.
  destruct (negb ok); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zliftA RESV ); [apply logD_dcopyA| lia]). intros r d4 _ W4.
  destruct r as [od rc].
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d5 _ W5.
  destruct od as [dd|]; [| unfold DslPrimD.ret; lf; exact I].
  destruct (rc =? Z_OK); [| unfold DslPrimD.ret; lf; exact I].
  st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_hputA RESV ); [exact KG| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_def| exact Hn| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.hb_defA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.gz_defS]).
  intros slot' d6 _ W6. unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op15_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 18 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 15) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_inf_reset_r2.
  stwi KG. intros w d2 Hw W2.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_choiceA). intros which d3 _ W3.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z st eq_refl) as Hn.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.stepPA _ _ 0 _ _ _ (fun r => forall st' z' rc wb' hn', r = (st', z', rc, wb', hn') -> 0 <= hn' < 2^64));
    [| eassumption| rm|].
  { unfold DslPrimD.ret. destruct (which =? 0)%N.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_bind0A; [lia| apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zliftA RESV ); [apply logD_resetHA| lia]|]. intros [[st' z'] rc] _.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_retA. intros st'' z'' rc'' wb' hn' E. injection E as _ _ _ _ <-. exact Hn.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_bind0A; [lia| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_choiceA|]. intros bs Hbs.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_bind0A; [lia| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_choiceA|]. intros md _.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_bind0A; [lia| apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zliftA RESV ); [apply logD_reset2A| lia]|]. intros [[st' z'] rc] _.
      destruct (rc =? Z_OK).
      + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_retA. intros st'' z'' rc'' wb' hn' E. injection E as _ _ _ _ <-. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.want_inf_n. apply Hbs. discriminate.
      + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_retA. intros st'' z'' rc'' wb' hn' E. injection E as _ _ _ _ <-. exact Hn. }
  intros r d4 Hr W4.
  destruct r as [[[[st' z'] rc] wb'] hn'].
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.kB_inf| exact (Hr st' z' rc wb' hn' eq_refl)| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepIA.hb_infA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.gz_inf]). intros [] d5 _ W5.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d6 _ W6.
  unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op16_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 20 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 16) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_inf_setdict.
  stwi KG. intros w d2 Hw W2.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_tgetA). intros t d3 _ W3.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z st eq_refl) as Hn.
  destruct (negb (zt_dict_ok t)); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_stageA). intros dd d4 _ W4.
  st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zliftA RESV ); [apply logD_setdictA| lia]). intros r d5 _ W5.
  destruct r as [st' zr].
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.kB_inf| exact Hn| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepIA.hb_infA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.gz_inf]). intros [] d6 _ W6.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d7 _ W7.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_note_msgA). intros [] d8 _ W8.
  unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op20_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 41 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 20) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_inf_push.
  stwi KG. intros w d2 Hw W2.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_tgetA). intros t d3 _ W3.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z st eq_refl) as Hn.
  destruct (negb _); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_stageA). intros inb d4 _ W4.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_boundedA). intros oc d5 _ W5.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_choiceA). intros fl d6 _ W6.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_hd_getA). intros hd d7 _ W7.
  st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zliftA RESV ); [apply logD_inflate_hmA| lia]). intros r d8 _ W8.
  destruct r as [[st' zr] hd'].
  st ltac:(apply WP_hd_put_syncA). intros [] d9 _ W9.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.kB_inf| exact Hn| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepIA.hb_infA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.gz_inf]). intros [] d10 _ W10.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d11 _ W11.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_reportA). intros [] d12 _ W12.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_note_countersA). intros [] d13 _ W13.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_note_msgA). intros [] d14 _ W14.
  st ltac:(apply WP_report_ihdrA). intros [] d15 _ W15.
  st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_keepA RESV ); [exact KG| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_raw| left; reflexivity]). intros [] d16 _ W16.
  unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op22_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 19 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 22) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_inf_sync_r2.
  stwi KG. intros w d2 Hw W2.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_tgetA). intros t d3 _ W3.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z st eq_refl) as Hn.
  destruct (negb (zt_in_ok t)); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_stageA). intros inb d4 _ W4.
  st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zliftA RESV ); [apply logD_syncA| lia]). intros r d5 _ W5.
  destruct r as [st' zr].
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.kB_inf| exact Hn| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepIA.hb_infA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.gz_inf]). intros [] d6 _ W6.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d7 _ W7.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_note_msgA). intros [] d8 _ W8.
  unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op23_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 35 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 23) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_inf_copy.
  stwi KG. intros w d2 Hw W2.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z st eq_refl) as Hn.
  st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zallocA RESV )). intros ok d3 _ W3.
  destruct (negb ok); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zliftA RESV ); [apply logD_icopyA| lia]). intros r d4 _ W4.
  destruct r as [od rc].
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d5 _ W5.
  destruct od as [dd|]; [| unfold DslPrimD.ret; lf; exact I].
  destruct (rc =? Z_OK); [| unfold DslPrimD.ret; lf; exact I].
  st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_hputA RESV ); [exact KG| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.kB_inf| exact Hn| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepIA.hb_infA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepI.gz_infS]).
  intros slot' d6 _ W6. unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op24_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WPA 4 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 24) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_inf_back.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_choiceA). intros wbc d2 _ W2.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_flagA). intros prefeed d3 _ W3.
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_tgetA). intros t d4 _ W4.
  destruct (negb _); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_stageA). intros inb d5 _ W5.
  st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zliftA RESV ); [apply logD_backinitA| lia]). intros r d6 _ W6.
  destruct r as [[os z1] rc0].
  destruct os as [st|].
  - destruct (negb (rc0 =? Z_OK)).
    + st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d7 _ W7. unfold DslPrimD.ret. lf. exact I.
    + st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_tgetA). intros t1 d7 _ W7. cbv zeta.
      st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_tputA). intros [] d8 _ W8.
      st ltac:(apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_zliftA RESV ); [apply logD_backendA| lia]). intros e d9 _ W9.
      destruct e as [z2 rce].
      st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d10 _ W10.
      st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d11 _ W11.
      unfold DslPrimD.ret. lf. exact I.
  - st ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_znoteA). intros [] d7 _ W7. unfold DslPrimD.ret. lf. exact I.
Qed.


Ltac adJ opW j := intros RUN d s (D & R & Hp);
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepBA.WP_dinvA j _ _ d (opW (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGzA.KGZ_J_of_runA RESV ) RUN)) ltac:(cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX]; lia) D (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d Hp) R d s eq_refl).


Lemma ad_step_12A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 12).
Proof. adJ op12_WPA 42. Qed.

Lemma ad_step_15A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 15).
Proof. adJ op15_WPA 18. Qed.

Lemma ad_step_16A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 16).
Proof. adJ op16_WPA 20. Qed.

Lemma ad_step_20A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 20).
Proof. adJ op20_WPA 41. Qed.

Lemma ad_step_22A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 22).
Proof. adJ op22_WPA 19. Qed.

Lemma ad_step_23A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 23).
Proof. adJ op23_WPA 35. Qed.

Lemma ad_step_24A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 24).
Proof. adJ op24_WPA 4. Qed.

End DinvKeepJA_R.
