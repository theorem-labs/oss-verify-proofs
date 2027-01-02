(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
Import -(notations) DslState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).

Definition kind (bit:bool) := if bit then DslZlib.K_ZBUF else DslZlib.K_RAW.
Definition source (d:DS) :=
  let '(bit,d1) := FlagModel.flagD d in
  let '(mode,d2) := A_hsiteSA.choiceDA 3 d1 in
  let '(found,d3) := ArmKitM1SA.hgetDA (kind bit) d2 in
  (bit,mode,found,d3).
Definition inactive (found:option (N*handle zobj)) : Prop :=
  match found with
  | None => True
  | Some (_,e) => h_p e=None \/ h_n e=0
  end.

Local Lemma choice_frame n d : d_pc d<=d_fe d ->
  ArmKitPA.mfSA 0 d (snd (A_hsiteSA.choiceDA n d)).
Proof.
  intros range. unfold A_hsiteSA.choiceDA,A_hsiteS.u8DA.
  destruct (Z.leb_spec (d_fe d) (d_pc d));cbn [snd].
  - apply ArmKitPA.mf_reflA;lia.
  - constructor;cbn;try reflexivity;try (exists [];reflexivity);lia.
Qed.

Lemma source_frame d bit mode found dx : d_pc d<=d_fe d -> source d=(bit,mode,found,dx) ->
  ArmKitPA.mfSA 0 d dx.
Proof.
  intros range. unfold source. pose proof (FlagModel.flagD_mf d range) as flag.
  destruct (FlagModel.flagD d) as [b d1]. cbn [snd] in flag.
  pose proof (ArmKitPA.mf_pcA _ _ _ flag). pose proof (ArmKitPA.mf_feA _ _ _ flag).
  pose proof (choice_frame 3 d1 ltac:(lia)) as mode_frame.
  destruct (A_hsiteSA.choiceDA 3 d1) as [n d2]. cbn [snd] in mode_frame.
  pose proof (ArmKitPA.mf_pcA _ _ _ mode_frame). pose proof (ArmKitPA.mf_feA _ _ _ mode_frame).
  unfold ArmKitM1SA.hgetDA. pose proof (choice_frame (DSL_HANDLES DslZlib.Lz) d2 ltac:(lia)) as lookup.
  destruct (A_hsiteSA.choiceDA (DSL_HANDLES DslZlib.Lz) d2) as [idx d3]. cbn [snd] in lookup.
  intros selected. injection selected as _ _ _ <-.
  apply (ArmKitPA.mf_transA 0 0 d d1);[exact flag| |lia|lia].
  apply (ArmKitPA.mf_transA 0 0 d1 d2);assumption || lia.
Qed.

Section Model.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation mutate := (ZArmsGen.op_mutate (amallocD resv) afreeD psa_so set_so_psa).
Definition after_flag (bit:bool) : DS -> Monad.M PStateA (Z*DS) :=
  ltac:(let a := eval cbv beta zeta delta [ZArmsGen.op_mutate] in mutate in
        lazymatch a with bindD _ ?rest => exact (rest bit) end).
Lemma flag d s : mutate d s = after_flag (fst (FlagModel.flagD d)) (snd (FlagModel.flagD d)) s.
Proof.
  change (bindD DslPrimD.dsl_flag after_flag d s = after_flag (fst (FlagModel.flagD d)) (snd (FlagModel.flagD d)) s).
  unfold bindD,mbind. rewrite FlagModel.dsl_flag_run. destruct (FlagModel.flagD d);reflexivity.
Qed.

Lemma skipped d s bit mode found dx : source d=(bit,mode,found,dx) -> inactive found ->
  mutate d s = mret (DSL_SKIP,dx) s.
Proof.
  intros selected. rewrite flag. unfold source in selected.
  destruct (FlagModel.flagD d) as [b d1]. cbn [fst snd]. unfold after_flag,bindD at 1.
  unfold mbind at 1. rewrite ArmKitM1SA.dsl_choice_runAg.
  destruct (A_hsiteSA.choiceDA 3 d1) as [n d2]. cbn [mret ITree.ebind ITree.bind fst snd].
  unfold bindD at 1. unfold mbind at 1. rewrite ArmKitM1SA.dsl_hget_runA. fold (kind b).
  destruct (ArmKitM1SA.hgetDA (kind b) d2) as [result d3].
  injection selected as <- <- <- <-. cbn [mret ITree.ebind ITree.bind fst snd].
  destruct result as [[i e]|];[|reflexivity].
  intros [empty|zero];[rewrite empty;reflexivity|].
  destruct (h_p e);[rewrite zero;reflexivity|reflexivity].
Qed.
End Model.
