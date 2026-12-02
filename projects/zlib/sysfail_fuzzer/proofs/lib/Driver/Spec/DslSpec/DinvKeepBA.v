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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFacts12 ZLogCompress ZLogDefInit ZLogUncompress.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA DinvKeepAA DinvKeepDA DinvKeepGzA DinvKeepWA ZLiftFactsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftBridgeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepB ZLiftFacts.

Section DinvKeepBA_R.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).    
#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

#[local] Abbreviation MDA := (DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

#[local] Abbreviation KILLPA := (@z_killS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV ) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV ) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV )).


Definition WPA {A} (j : Z) (m : MDA A) (V : A -> Prop) : Prop :=
  forall k (d0 d1 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA k d0 d1 -> k + j <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX -> dT (fun d => d = d1) m (fun a d => V a /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA (k + j) d0 d).


Lemma stepPA : forall {A B} (m : MDA A) (g : A -> MDA B) j k (d0 d1 : DSA) (V : A -> Prop) (Q : B -> DSA -> Prop),
  WPA j m V -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA k d0 d1 -> k + j <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX ->
  (forall a d2, V a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q Hm W1 Hk Hg. eapply dT_bind; [exact (Hm k d0 d1 W1 Hk)|].
  intros a. apply dT_at. intros d [Va W2]. exact (Hg a d Va W2).
Qed.


Lemma leafPA : forall {A} (a : A) (V : A -> Prop) k k' (d0 d1 : DSA), V a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA k d0 d1 -> k <= k' ->
  dT (fun d => d = d1) (retD a : MDA A) (fun x d => V x /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA k' d0 d).
Proof. intros A a V k k' d0 d1 Va W1 Hk. apply dT_ret. intros d ->. split; [exact Va| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_monoA; [exact W1| exact Hk]]. Qed.


Lemma WP_monoA : forall {A} j j' (m : MDA A) (V V' : A -> Prop), WPA j m V -> 0 <= j -> j <= j' -> (forall a, V a -> V' a) ->
  WPA j' m V'.
Proof.
  intros A j j' m V V' Hm Hj Hj' HV k d0 d1 W1 Hk.
  eapply dT_conseq; [exact (Hm k d0 d1 W1 ltac:(lia))| intros d E; exact E|].
  intros a d [Va W2]. split; [exact (HV a Va)| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_monoA; [exact W2| lia]].
Qed.


Lemma WP_bindA : forall {A B} (m : MDA A) (g : A -> MDA B) j1 j2 (V : A -> Prop) (U : B -> Prop),
  0 <= j1 -> 0 <= j2 -> WPA j1 m V -> (forall a, V a -> WPA j2 (g a) U) -> WPA (j1 + j2) (bindD m g) U.
Proof.
  intros A B m g j1 j2 V U H1 H2 Hm Hg k d0 d1 W1 Hk.
  eapply (stepPA m g j1 k d0 d1 V _ Hm W1 ltac:(lia)). intros a d2 Va W2.
  eapply dT_conseq; [exact (Hg a Va (k + j1) d0 d2 W2 ltac:(lia))| intros d E; exact E|].
  intros b d [Ub W3]. split; [exact Ub| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_monoA; [exact W3| lia]].
Qed.


Lemma WP_bindjA : forall {A B} (m : MDA A) (g : A -> MDA B) j1 j2 j (V : A -> Prop) (U : B -> Prop),
  0 <= j1 -> 0 <= j2 -> j1 + j2 <= j -> WPA j1 m V -> (forall a, V a -> WPA j2 (g a) U) -> WPA j (bindD m g) U.
Proof.
  intros A B m g j1 j2 j V U H1 H2 H3 Hm Hg.
  eapply WP_monoA; [exact (WP_bindA m g j1 j2 V U H1 H2 Hm Hg)| lia| exact H3| intros b Ub; exact Ub].
Qed.


Lemma WP_bind0A : forall {A B} (m : MDA A) (g : A -> MDA B) j (V : A -> Prop) (U : B -> Prop),
  0 <= j -> WPA 0 m V -> (forall a, V a -> WPA j (g a) U) -> WPA j (bindD m g) U.
Proof. intros A B m g j V U Hj Hm Hg. exact (WP_bindjA m g 0 j j V U ltac:(lia) Hj ltac:(lia) Hm Hg). Qed.


Lemma WP_retA : forall {A} (a : A) (V : A -> Prop), V a -> WPA 0 (retD a : MDA A) V.
Proof. intros A a V Va k d0 d1 W1 Hk. apply dT_ret. intros d ->. split; [exact Va| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_monoA; [exact W1| lia]]. Qed.


Lemma WP_retjA : forall {A} (a : A) j (V : A -> Prop), 0 <= j -> V a -> WPA j (retD a : MDA A) V.
Proof. intros A a j V Hj Va. exact (WP_monoA 0 j _ V V (WP_retA a V Va) ltac:(lia) Hj (fun b Vb => Vb)). Qed.


Lemma WP_JAtA : forall {A} j (m : MDA A) (V : A -> Prop), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAtA j m V -> 0 <= j -> WPA j m V.
Proof.
  intros A j m V Hm Hj k d0 d1 W1 Hk. destruct W1 as (M1 & R & Hk0). pose proof M1 as (D1 & O1 & _).
  eapply dT_conseq; [exact (Hm d1 D1 O1)| intros d E; exact E|].
  intros a d [Va M2]. split; [exact Va|]. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJ_transA k j d0 d1 d M1 M2 Hk0 Hj)| split; [exact R| lia]].
Qed.


Lemma WP_dinvA : forall {A} j (m : MDA A) (V : A -> Prop) (d0 : DSA), WPA j m V -> 0 <= j <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d0 -> dT (fun d => d = d0) m (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d).
Proof.
  intros A j m V d0 Hm Hj D O R. eapply dT_conseq; [exact (Hm 0 d0 d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_startA d0 D O R) ltac:(lia))| intros d E; exact E|].
  intros a d [_ ((D' & _) & _)]. exact D'.
Qed.


Lemma WP_choiceA : forall n, WPA 0 (@dsl_choice OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj n) (fun c => n <> 0%N -> (c < n)%N).
Proof. intros n. apply WP_JAtA; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA n)| lia]. Qed.

Lemma WP_flagA : WPA 0 (@dsl_flag OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj) (fun _ => True).
Proof. apply WP_JAtA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.flag_JA| lia]. Qed.

Lemma WP_u16A : WPA 0 (@dsl_u16 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj) (fun _ => True).
Proof. apply WP_JAtA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.u16_JA| lia]. Qed.

Lemma WP_u32A : WPA 0 (@dsl_u32 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj) (fun _ => True).
Proof. apply WP_JAtA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.u32_JA| lia]. Qed.

Lemma WP_boundedA : forall cap, WPA 0 (@dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj Lz cap) (fun n => (n <= cap)%N).
Proof. intros cap. apply WP_JAtA; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.bounded_JA cap)| lia]. Qed.

Lemma WP_takeA : forall cap, WPA 0 (@dsl_take OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj Lz cap)
  (fun bs => Forall (fun b => 0 <= b < 256) bs /\ (length bs <= N.to_nat cap)%nat).
Proof. intros cap. apply WP_JAtA; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.take_JA cap)| lia]. Qed.

Lemma WP_dupA : forall p extra, WPA 0 (dsl_dup (T:=zt) (H:=zobj) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) Lz p extra)
  (fun q => forall bs, q = Some bs -> bs = map byte_of p ++ repeatN extra 0).
Proof. intros p extra. apply WP_JAtA; [exact (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dup_JA RESV ) p extra)| lia]. Qed.

Lemma WP_cstrA : forall cap, WPA 0 (dsl_cstr (T:=zt) (H:=zobj) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) Lz cap) (fun _ => True).
Proof. intros cap. apply WP_JAtA; [exact (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.cstr_JA RESV ) cap)| lia]. Qed.

Lemma WP_zallocA : forall n, WPA 0 (dsl_zalloc (T:=zt) (H:=zobj) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) Lz n) (fun _ => True).
Proof. intros n. apply WP_JAtA; [exact (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.zalloc_JA RESV ) n)| lia]. Qed.

Lemma WP_tgetA : WPA 0 (@tget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj) (fun _ => True).
Proof. apply WP_JAtA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepAA.tget_JAA| lia]. Qed.

Lemma WP_tputA : forall t, WPA 0 (@tput OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj t) (fun _ => True).
Proof. intros t. apply WP_JAtA; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tput_JA t)| lia]. Qed.

Lemma WP_hgetA : forall kind, WPA 0 (dsl_hget (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz kind)
  (fun g => forall slot e, g = Some (slot, e) -> 0 <= h_n e < 2^64 /\ forall o, h_p e = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)).
Proof. intros kind. apply WP_JAtA; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.hget_JA kind)| lia]. Qed.

Lemma WP_stageA : forall cap kind, WPA 0 (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr cap kind) (fun bs => Forall (fun b => 0 <= b < 256) bs).
Proof. intros cap kind. apply WP_JAtA; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepAA.stage_JA cap kind)| lia]. Qed.


Lemma WP_hstoreA : forall slot kind p n, 1 <= kind <= 64 -> 0 <= n < 2^64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok {| h_kind := kind; h_p := Some p; h_n := n |} -> (forall g, p = ZO_gz g -> GzCloseRunS.gzclose_ok g) ->
  WPA 0 (@hstore OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr slot kind p n) (fun _ => True).
Proof.
  intros slot kind p n Hk Hn Hb Hg. apply WP_JAtA; [| lia].
  intros d0 D O. unfold hstore, DslPrimD.modify. apply dT_modify. intros d ->. split; [exact I|].
  split; [| split].
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.dinv_set_h; [exact D| rewrite length_set_nthN; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_h_len _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ D))| | |].
    + rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Forall_set_nth; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_h _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ D))| cbn; lia].
    + rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Forall_set_nth; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_h0 _ D)| cbn; intros; lia].
    + rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Forall_set_nth; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_bytes _ D)| exact Hb].
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.OKG_setA; [exact O|]. cbn. intros g E. injection E as E. exact (Hg g E).
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.mf_set_hA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA; [lia| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dinv_pcA d0 D)]| lia].
Qed.


Lemma WP_hd_getA : forall id, WPA 0 (@hd_get OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr id) (fun _ => True).
Proof. intros id. unfold hd_get, DslPrimD.ret. eapply WP_bind0A; [lia| exact WP_tgetA|]. intros t _. apply WP_retA. exact I. Qed.

Lemma WP_hd_newA : forall h, WPA 0 (@hd_new OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr h) (fun _ => True).
Proof.
  intros h. unfold hd_new, DslPrimD.ret. eapply WP_bind0A; [lia| exact WP_tgetA|]. intros t _.
  destruct (zt_new_head t h) as [id t']. eapply WP_bind0A; [lia| apply WP_tputA|]. intros _ _. apply WP_retA. exact I.
Qed.

Lemma WP_hd_putA : forall id h, WPA 0 (@hd_put OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr id h) (fun _ => True).
Proof. intros id h. unfold hd_put. eapply WP_bind0A; [lia| exact WP_tgetA|]. intros t _. apply WP_tputA. Qed.


Lemma WP_noteA : forall line, WPA 1 (dsl_note (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa Lz line) (fun _ => True).
Proof.
  intros line k d0 d1 W1 Hk. pose proof W1 as ((D1 & O1 & F1) & (_ & _ & Hob) & Hk0).
  eapply dT_conseq; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.note_JA; [exact D1| exact O1|]| intros d E; exact E|
    intros a d M; split; [exact I| destruct W1 as (M1 & R & _); split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJ_transA k 1 d0 d1 d M1 M Hk0 ltac:(lia))| split; [exact R| lia]]]].
  destruct F1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX in *. lia.
Qed.

Lemma WP_znoteA : forall line, WPA 1 (znote (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa line) (fun _ => True).
Proof. intros line. unfold znote. apply WP_noteA. Qed.

Lemma WP_reportA : forall what rc p, WPA 1 (zreport (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa what rc p) (fun _ => True).
Proof. intros what rc p. unfold zreport, dsl_report. apply WP_noteA. Qed.

Lemma WP_note_msgA : forall z, WPA 1 (@note_msg OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa z) (fun _ => True).
Proof. intros z. unfold note_msg, znote, zreport, dsl_report. destruct (_ =? _); apply WP_noteA. Qed.

Lemma WP_note_countersA : forall z, WPA 1 (@note_counters OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa z) (fun _ => True).
Proof. intros z. unfold note_counters, znote. apply WP_noteA. Qed.


Lemma WP_zliftA : forall {A} n req garb (m : zhooks zghost -> SM zghost A), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA n req garb m -> 0 <= n ->
  WPA n (ZHooksD.zliftD (T:=zt) (H:=zobj) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD req garb m) (fun _ => True).
Proof.
  intros A n req garb m LOG Hn k d0 d1 W1 Hk. pose proof W1 as ((D1 & O1 & F1) & (_ & Han & _) & Hk0).
  eapply dT_conseq; [apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.zliftD_JA RESV ); [exact Hn| exact LOG| exact D1| exact O1|]| intros d E; exact E|
    intros a d M; split; [exact I| destruct W1 as (M1 & R & _); split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJ_transA k n d0 d1 d M1 M Hk0 Hn)| split; [exact R| lia]]]].
  destruct F1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in *. lia.
Qed.

Lemma WP_zliftZCA : forall {A} n req garb (m : zhooks zghost -> SM zghost A), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA n req garb m -> 0 <= n ->
  WPA n (@ZHooksS.zliftZC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD A req garb m) (fun _ => True).
Proof.
  intros A n req garb m LOG Hn k d0 d1 W1 Hk. pose proof W1 as ((D1 & O1 & F1) & (_ & Han & _) & Hk0).
  eapply dT_conseq; [apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.zliftZC_JA RESV ); [exact Hn| exact LOG| exact D1| exact O1|]| intros d E; exact E|
    intros a d M; split; [exact I| destruct W1 as (M1 & R & _); split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJ_transA k n d0 d1 d M1 M Hk0 Hn)| split; [exact R| lia]]]].
  destruct F1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in *. lia.
Qed.


Lemma WP_hputA : forall kind p n, ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> 1 <= kind <= 64 -> 0 <= n < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok {| h_kind := kind; h_p := p; h_n := n |} ->
  (forall g', p = Some (ZO_gz g') -> GzCloseRunS.gzclose_ok g') ->
  WPA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S (dsl_hput (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz KILLPA kind p n) (fun _ => True).
Proof.
  intros kind p n KG Hkind Hn Hb Hg k d0 d1 W1 Hk. pose proof W1 as ((D1 & O1 & F1) & (_ & Han & _) & Hk0).
  assert (HG0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia).
  eapply dT_conseq; [apply ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.hput_JA RESV ); [exact KG| exact D1| exact O1| | exact Hkind| exact Hn| exact Hb| exact Hg]| intros d E; exact E|
    intros a d M; split; [exact I| destruct W1 as (M1 & R & _); split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJ_transA k _ d0 d1 d M1 M Hk0 HG0)| split; [exact R| lia]]]].
  destruct F1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX in *. lia.
Qed.

Lemma WP_keepA : forall kind p, ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> 1 <= kind <= 64 -> (kind = K_RAW \/ kind = K_ZBUF) ->
  WPA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD kind p) (fun _ => True).
Proof.
  intros kind p KG Hkind Hk2 k d0 d1 W1 Hk.
  eapply dT_conseq; [exact (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepAA.keepWA RESV ) kind p k d0 d1 KG W1 Hk Hkind Hk2)| intros d E; exact E| intros a d W2; split; [exact I| exact W2]].
Qed.


Lemma hb_defA : forall kind z ds n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok {| h_kind := kind; h_p := Some (ZO_def z ds); h_n := n |}.
Proof. intros kind z ds n bs [E|E]; cbn in E; discriminate E. Qed.

Lemma logD_dinitA : forall zc lvl method wb ml st, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA 5 req_fa G0 (fun hk => deflateInit2_m hk zc lvl method wb ml st).
Proof.
  intros zc lvl method wb ml st t sc cf a g' Ht Hr E. cbv beta in E.
  destruct (ZLogDefInit.deflateInit2_run req_fa t sc cf zc lvl method wb ml st ZLogDefInit.req_fa_ok) as (r & g1 & E1 & _ & _ & CASES).
  pose proof (eq_trans (eq_sym E1) E) as E2. injection E2 as Ea Eg. subst a g'.
  destruct CASES as [[_ LT]|(_ & F0 & F1 & F2 & F3 & F4 & _ & _ & ->)].
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftBridgeA.logT_bridgeA in LT. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.lt_tickA _ _ _ LT) as (k & Ek & Hk).
    replace (zg_tick (ZLogDefInit.ggh t sc cf 0 [])) with t in Ek by reflexivity.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq in Ek by lia. split; [lia| right; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.lt_balA _ _ _ LT)].
  - cbn [ZLogDefInit.ggh zg_tick zg_log]. unfold ZLogDefInit.gtk.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq by lia. split; [lia| left].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.chronoB_logIdsOK; [| exact Ht| | lia].
    + unfold ZLogDefInit.ginit_evs, ZLogDefInit.gev. rewrite F0, F1, F2, F3, F4. cbn [rev app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.chronoB].
      repeat first [exact I| split| reflexivity].
    + rewrite length_rev. reflexivity.
Qed.


Lemma logD_c2A : forall dl inb lvl, 0 <= dl -> Forall (fun b => 0 <= b < 256) inb ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA 5 req_zc G0 (fun hk => compress2_m hk dl inb lvl).
Proof.
  intros dl inb lvl Hd Hb. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepAA.logD_of_log_lemmaA; [lia|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.log_lemmaR_weakA.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftBridgeA.log_lemmaR_bridgeA. exact (proj2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.LOGC2 dl inb lvl Hd Hb).
Qed.

Lemma logD_cA : forall dl inb, 0 <= dl -> Forall (fun b => 0 <= b < 256) inb ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA 5 req_zc G0 (fun hk => compress_m hk dl inb).
Proof.
  intros dl inb Hd Hb. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepAA.logD_of_log_lemmaA; [lia|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.log_lemmaR_weakA.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftBridgeA.log_lemmaR_bridgeA. exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsFacts12.LOGC_of_C2
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.LOGC2) dl inb Hd Hb).
Qed.

Lemma logD_u2A : forall dl inb n, 0 <= dl -> Forall (fun b => 0 <= b < 256) inb ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.logDA 2 req_zc G0 (fun hk => uncompress2_hm ivar_16 hk dl inb n).
Proof.
  intros dl inb n Hd Hb. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepAA.logD_of_log_lemmaA; [lia|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.log_lemmaR_weakA.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftBridgeA.log_lemmaR_bridgeA. exact (proj2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogUncompress.LOGU2 dl inb n Hd Hb).
Qed.


Ltac rm := cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S] in *; lia.

Ltac st t := eapply stepPA; [t| eassumption| rm|].

Ltac lf := eapply leafPA; [| eassumption| rm].


Lemma WP_want_defA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> WPA 21 (@want_def OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.WDEF.
Proof.
  intros KG k d0 d1 W1 Hk. unfold want_def.
  st ltac:(apply WP_hgetA). intros g d2 Hg W2.
  destruct g as [[slot e]|].
  - destruct (h_p e) as [o|] eqn:Ep; [destruct o as [bs|bs|z ds|z st|gg|fd]|]; lf; try exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.WDEF_None.
    intros slot' hn z' ds' E. injection E as <- <- <- <-. exact (proj1 (Hg slot e eq_refl)).
  - st ltac:(apply WP_zallocA). intros ok d3 _ W3.
    destruct (negb ok); [lf; exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.WDEF_None|].
    st ltac:(apply WP_choiceA). intros lv d4 _ W4.
    st ltac:(apply WP_choiceA). intros bs d5 Hbs W5.
    st ltac:(apply WP_choiceA). intros wrap d6 _ W6.
    st ltac:(apply WP_choiceA). intros mlc d7 _ W7.
    st ltac:(apply WP_choiceA). intros stc d8 _ W8.
    st ltac:(apply WP_zliftA; [apply logD_dinitA| lia]). intros r d9 _ W9.
    destruct r as [os zr].
    st ltac:(apply WP_znoteA). intros [] d10 _ W10.
    destruct os as [ds|]; [| lf; exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.WDEF_None].
    destruct (zr_rc zr =? Z_OK); [| lf; exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.WDEF_None].
    st ltac:(apply WP_hputA; [exact KG| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_def| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.want_def_n; apply Hbs; discriminate| apply hb_defA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.gz_defS]).
    intros slot d11 _ W11.
    lf. intros slot' hn z' ds' E. injection E as _ <- _ _. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.want_def_n. apply Hbs. discriminate.
Qed.


Ltac stw KG := st ltac:(apply WP_want_defA; exact KG).


Lemma op1_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> WPA 22 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 1) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_compress.
  st ltac:(apply WP_tgetA). intros t d2 _ W2.
  destruct (negb _); [lf; exact I|].
  st ltac:(apply WP_stageA). intros inb d3 Hinb W3.
  st ltac:(apply WP_flagA). intros f1 d4 _ W4.
  eapply (stepPA _ _ 0 _ _ _ (fun dl => 0 <= dl)); [| eassumption| rm|].
  { destruct f1.
    - unfold DslPrimD.ret. apply WP_retA. destruct (_ <? _); [lia| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsFacts12.compressBound_nonneg].
    - eapply WP_bind0A; [lia| apply WP_boundedA|]. intros b _. unfold DslPrimD.ret. apply WP_retA. lia. }
  intros dlen d5 Hdl W5.
  st ltac:(apply WP_choiceA). intros lv d6 _ W6.
  st ltac:(apply WP_flagA). intros f2 d7 _ W7.
  st ltac:(apply WP_zliftZCA; [destruct f2; [exact (logD_c2A _ _ _ Hdl Hinb)| exact (logD_cA _ _ Hdl Hinb)]| lia]). intros r d8 _ W8.
  destruct r as [[rc out] dlen'].
  st ltac:(apply WP_znoteA). intros [] d9 _ W9.
  eapply (stepPA _ _ 16 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (_ && _)%bool.
    - eapply (WP_bindjA _ _ 1 15 16); [lia| lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| apply WP_reportA|].
      intros _ _. apply WP_keepA; [exact KG| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_zbuf| right; reflexivity].
    - eapply WP_monoA; [apply WP_znoteA| lia| lia| auto]. }
  intros _ d10 _ W10. unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op2_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> WPA 19 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 2) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_uncompress.
  st ltac:(apply WP_tgetA). intros t d2 _ W2.
  destruct (negb _); [lf; exact I|].
  st ltac:(apply WP_stageA). intros inb d3 Hinb W3.
  st ltac:(apply WP_boundedA). intros dl d4 _ W4.
  st ltac:(apply WP_flagA). intros two d5 _ W5.
  st ltac:(apply WP_zliftZCA; [apply logD_u2A; [lia| exact Hinb]| lia]). intros r d6 _ W6.
  destruct r as [[[rc out] dlen'] slen'].
  st ltac:(apply WP_znoteA). intros [] d7 _ W7.
  eapply (stepPA _ _ 16 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (_ && _)%bool.
    - eapply (WP_bindjA _ _ 1 15 16); [lia| lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| apply WP_reportA|].
      intros _ _. apply WP_keepA; [exact KG| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_raw| left; reflexivity].
    - unfold DslPrimD.ret. apply WP_retjA; [lia| exact I]. }
  intros _ d8 _ W8. unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op3_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> WPA 21 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 3) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_def_new.
  st ltac:(apply WP_choiceA). intros lv d2 _ W2.
  st ltac:(apply WP_choiceA). intros mlc d3 _ W3.
  st ltac:(apply WP_choiceA). intros stc d4 _ W4.
  st ltac:(apply WP_choiceA). intros bs d5 Hbs W5.
  st ltac:(apply WP_choiceA). intros wrap d6 _ W6.
  st ltac:(apply WP_flagA). intros plain d7 _ W7.
  st ltac:(apply WP_zallocA). intros ok d8 _ W8.
  destruct (negb ok); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_zliftA; [destruct plain; exact (logD_dinitA _ _ _ _ _ _)| lia]). intros r d9 _ W9.
  destruct r as [os zr].
  st ltac:(apply WP_znoteA). intros [] d10 _ W10.
  destruct os as [ds|].
  - destruct (zr_rc zr =? Z_OK).
    + st ltac:(apply WP_hputA; [exact KG| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_def| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.def_new_n; apply Hbs; discriminate| apply hb_defA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.gz_defS]).
      intros slot d11 _ W11. unfold DslPrimD.ret. lf. exact I.
    + st ltac:(apply WP_note_msgA). intros [] d11 _ W11. unfold DslPrimD.ret. lf. exact I.
  - st ltac:(apply WP_note_msgA). intros [] d11 _ W11. unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op4_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> WPA 24 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 4) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_def_params_r2.
  stw KG. intros w d2 Hw W2.
  st ltac:(apply WP_choiceA). intros lv d3 _ W3.
  st ltac:(apply WP_choiceA). intros stc d4 _ W4.
  st ltac:(apply WP_tgetA). intros t d5 _ W5.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  destruct (negb (zt_out_ok t)); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_def| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.lor_DEF_USED_u64 hn Hn)| apply hb_defA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.gz_def]). intros [] d6 _ W6.
  st ltac:(apply WP_boundedA). intros oc d7 _ W7.
  st ltac:(apply WP_hd_getA). intros gzh d8 _ W8.
  match goal with |- context [deflateParams_pm ?a ?b ?c ?e ?f] => destruct (deflateParams_pm a b c e f) as [ds' zr] end.
  match goal with |- context [deflatePending14_m ?a] => destruct (deflatePending14_m a) as [[x0 pending] bits] end.
  st ltac:(apply WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_def| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.lor_DEF_USED_u64 hn Hn)| apply hb_defA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.gz_def]). intros [] d9 _ W9.
  st ltac:(apply WP_znoteA). intros [] d10 _ W10.
  eapply (stepPA _ _ 1 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (zr_output zr); [unfold DslPrimD.ret; apply WP_retjA; [lia| exact I]| apply WP_reportA]. }
  intros [] d11 _ W11.
  st ltac:(apply WP_note_msgA). intros [] d12 _ W12.
  unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op5_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> WPA 22 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 5) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_def_tune.
  stw KG. intros w d2 Hw W2.
  st ltac:(apply WP_boundedA). intros g d3 _ W3.
  st ltac:(apply WP_boundedA). intros l d4 _ W4.
  st ltac:(apply WP_boundedA). intros n d5 _ W5.
  st ltac:(apply WP_choiceA). intros c d6 _ W6.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  match goal with |- context [deflateTune_m ?a ?b ?c ?e ?f] => destruct (deflateTune_m a b c e f) as [ds' rc] end.
  st ltac:(apply WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_def| exact Hn| apply hb_defA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.gz_def]). intros [] d7 _ W7.
  st ltac:(apply WP_znoteA). intros [] d8 _ W8.
  unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op6_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> WPA 22 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 6) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_def_setdict.
  stw KG. intros w d2 Hw W2.
  st ltac:(apply WP_tgetA). intros t d3 _ W3.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  destruct (negb (zt_dict_ok t)); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_stageA). intros dd d4 _ W4.
  match goal with |- context [Api14.deflateSetDictionary14_m ?a ?b ?c] => destruct (Api14.deflateSetDictionary14_m a b c) as [ds' zr] end.
  st ltac:(apply WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_def| exact Hn| apply hb_defA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.gz_def]). intros [] d5 _ W5.
  st ltac:(apply WP_znoteA). intros [] d6 _ W6.
  unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op7_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> WPA 38 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 7) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_def_getdict_r2.
  stw KG. intros w d2 Hw W2.
  st ltac:(apply WP_tgetA). intros t d3 _ W3.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  destruct (negb (zt_dict_ok t)); [unfold DslPrimD.ret; lf; exact I|].
  match goal with |- context [deflateGetDictionary_m ?a] => destruct (deflateGetDictionary_m a) as [rc dd] end.
  st ltac:(apply WP_znoteA). intros [] d4 _ W4.
  eapply (stepPA _ _ 16 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (_ && _)%bool.
    - eapply (WP_bindjA _ _ 1 15 16); [lia| lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| apply WP_reportA|].
      intros _ _. apply WP_keepA; [exact KG| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_raw| left; reflexivity].
    - unfold DslPrimD.ret. apply WP_retjA; [lia| exact I]. }
  intros _ d5 _ W5. unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op8_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> WPA 22 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 8) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_def_header.
  stw KG. intros w d2 Hw W2.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  eapply (stepPA _ _ 0 _ _ _ (fun pre => forall ds1 z1 hn1 rw, pre = Some (ds1, z1, hn1, rw) -> 0 <= hn1 < 2^64));
    [| eassumption| rm|].
  { unfold DslPrimD.ret. destruct (_ && _)%bool.
    - destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr]. cbv beta iota zeta.
      destruct (zr_rc zr =? Z_OK).
      + eapply WP_bind0A; [lia| apply WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_def| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.land_DEF_USED_u64 hn Hn)| apply hb_defA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.gz_def]|].
        intros _ _. apply WP_retA. intros ds1 z1 hn1 rw E. injection E as _ _ <- _. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.land_DEF_USED_u64 hn Hn).
      + eapply WP_bind0A; [lia| apply WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_def| exact Hn| apply hb_defA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.gz_def]|].
        intros _ _. apply WP_retA. intros ds1 z1 hn1 rw E. discriminate E.
    - apply WP_retA. intros ds1 z1 hn1 rw E. injection E as _ _ <- _. exact Hn. }
  intros pre d3 Hpre W3.
  destruct pre as [[[[ds1 z1] hn1] rw]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hpre ds1 z1 hn1 rw eq_refl) as Hn1.
  st ltac:(apply WP_zallocA). intros ok d4 _ W4.
  destruct (negb ok); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_flagA). intros text d5 _ W5.
  st ltac:(apply WP_u32A). intros time d6 _ W6.
  st ltac:(apply WP_choiceA). intros os d7 _ W7.
  st ltac:(apply WP_choiceA). intros xf d8 _ W8.
  st ltac:(apply WP_flagA). intros hcrc d9 _ W9.
  st ltac:(apply WP_flagA). intros fe d10 _ W10.
  eapply (stepPA _ _ 0 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct fe; [| unfold DslPrimD.ret; apply WP_retA; exact I].
    eapply WP_bind0A; [lia| apply WP_takeA|]. intros lit _. eapply WP_monoA; [apply WP_dupA| lia| lia| auto]. }
  intros ex d11 _ W11.
  st ltac:(apply WP_flagA). intros fn d12 _ W12.
  eapply (stepPA _ _ 0 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct fn; [apply WP_cstrA| unfold DslPrimD.ret; apply WP_retA; exact I]. }
  intros nm d13 _ W13.
  st ltac:(apply WP_flagA). intros fc d14 _ W14.
  eapply (stepPA _ _ 0 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct fc; [apply WP_cstrA| unfold DslPrimD.ret; apply WP_retA; exact I]. }
  intros cm d15 _ W15.
  st ltac:(apply WP_hd_newA). intros hid d16 _ W16.
  match goal with |- context [deflateSetHeader_m ?a ?b] => destruct (deflateSetHeader_m a b) as [ds2 rc] end.
  st ltac:(apply WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_def| exact Hn1| apply hb_defA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.gz_def]). intros [] d17 _ W17.
  st ltac:(apply WP_znoteA). intros [] d18 _ W18.
  unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op9_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> WPA 22 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 9) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_def_prime.
  stw KG. intros w d2 Hw W2.
  st ltac:(apply WP_choiceA). intros b d3 _ W3.
  st ltac:(apply WP_u16A). intros value d4 _ W4.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  match goal with |- context [deflatePending14_m ds] => destruct (deflatePending14_m ds) as [[x0 pending0] x1] end.
  cbv beta iota zeta.
  assert (H1 : exists hn1 ds1 z1 rrc, 0 <= hn1 < 2^64 /\
     (if (negb (Z.land hn DEF_USED =? 0) || negb (pending0 =? 0))%bool
      then let '(dsr, zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in (dsr, zr_strm zr, Z.land hn (Z.lnot DEF_USED), zr_rc zr)
      else (ds, z, hn, Z_OK)) = (ds1, z1, hn1, rrc)).
  { destruct (_ || _)%bool.
    - destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr].
      exists (Z.land hn (Z.lnot DEF_USED)), dsr, (zr_strm zr), (zr_rc zr). split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.land_DEF_USED_u64 hn Hn)| reflexivity].
    - exists hn, ds, z, Z_OK. split; [exact Hn| reflexivity]. }
  destruct H1 as (hn1 & ds1 & z1 & rrc & Hn1 & E1). rewrite E1. cbv beta iota zeta.
  destruct (negb (rrc =? Z_OK)).
  - st ltac:(apply WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_def| exact Hn| apply hb_defA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.gz_def]). intros [] d5 _ W5.
    unfold DslPrimD.ret. lf. exact I.
  - match goal with |- context [Api14.deflatePrime14_m ?a ?b ?c] => destruct (Api14.deflatePrime14_m a b c) as [ds2 rc] end.
    match goal with |- context [deflatePending14_m ds2] => destruct (deflatePending14_m ds2) as [[y0 pending] pbits] end.
    st ltac:(apply WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_def| exact Hn1| apply hb_defA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.gz_def]). intros [] d5 _ W5.
    st ltac:(apply WP_znoteA). intros [] d6 _ W6.
    unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op10_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> WPA 40 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 10) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_def_push_r2.
  stw KG. intros w d2 Hw W2.
  st ltac:(apply WP_tgetA). intros t d3 _ W3.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  destruct (negb _); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_stageA). intros inb d4 _ W4.
  st ltac:(apply WP_boundedA). intros oc d5 _ W5.
  st ltac:(apply WP_choiceA). intros fl d6 _ W6.
  st ltac:(apply WP_hd_getA). intros gzh d7 _ W7.
  match goal with |- context [deflate_gm ?a ?b ?c ?e] => destruct (deflate_gm a b c e) as [ds' zr] end.
  st ltac:(apply WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_def| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.lor_DEF_USED_u64 hn Hn)| apply hb_defA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.gz_def]). intros [] d8 _ W8.
  st ltac:(apply WP_znoteA). intros [] d9 _ W9.
  st ltac:(apply WP_reportA). intros [] d10 _ W10.
  st ltac:(apply WP_note_countersA). intros [] d11 _ W11.
  st ltac:(apply WP_note_msgA). intros [] d12 _ W12.
  st ltac:(apply WP_keepA; [exact KG| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_zbuf| right; reflexivity]). intros [] d13 _ W13.
  unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op11_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> WPA 22 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 11) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_def_query.
  stw KG. intros w d2 Hw W2.
  st ltac:(apply WP_u32A). intros sl d3 _ W3.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  match goal with |- context [deflatePending14_m ds] => destruct (deflatePending14_m ds) as [[rc pending] bits] end.
  st ltac:(apply WP_hd_getA). intros gzh d4 _ W4.
  st ltac:(apply WP_znoteA). intros [] d5 _ W5.
  unfold DslPrimD.ret. lf. exact I.
Qed.


Lemma op13_WPA : ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.KGZ_JA RESV ) -> WPA 22 (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 13) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all, z_stepD_all, op_def_reset_r2.
  stw KG. intros w d2 Hw W2.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  match goal with |- context [Api14.deflateReset14_m ?a ?b] => destruct (Api14.deflateReset14_m a b) as [ds' zr] end.
  st ltac:(apply WP_hstoreA; [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.kB_def| destruct (zr_rc zr =? Z_OK); [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.land_DEF_USED_u64 hn Hn)| exact Hn]| apply hb_defA| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepB.gz_def]).
  intros [] d3 _ W3.
  st ltac:(apply WP_znoteA). intros [] d4 _ W4.
  unfold DslPrimD.ret. lf. exact I.
Qed.


Ltac adB opW j := intros RUN d s (D & R & Hp);
  exact (WP_dinvA j _ _ d (opW (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGzA.KGZ_J_of_runA RESV ) RUN)) ltac:(cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX]; lia) D (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d Hp) R d s eq_refl).


Lemma ad_step_1A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 1).
Proof. adB op1_WPA 22. Qed.

Lemma ad_step_2A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 2).
Proof. adB op2_WPA 19. Qed.

Lemma ad_step_3A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 3).
Proof. adB op3_WPA 21. Qed.

Lemma ad_step_4A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 4).
Proof. adB op4_WPA 24. Qed.

Lemma ad_step_5A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 5).
Proof. adB op5_WPA 22. Qed.

Lemma ad_step_6A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 6).
Proof. adB op6_WPA 22. Qed.

Lemma ad_step_7A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 7).
Proof. adB op7_WPA 38. Qed.

Lemma ad_step_8A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 8).
Proof. adB op8_WPA 22. Qed.

Lemma ad_step_9A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 9).
Proof. adB op9_WPA 22. Qed.

Lemma ad_step_10A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 10).
Proof. adB op10_WPA 40. Qed.

Lemma ad_step_11A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 11).
Proof. adB op11_WPA 22. Qed.

Lemma ad_step_13A : GzCloseRunNoWf.gzclose_run_nowf_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa ) 13).
Proof. adB op13_WPA 22. Qed.

End DinvKeepBA_R.
