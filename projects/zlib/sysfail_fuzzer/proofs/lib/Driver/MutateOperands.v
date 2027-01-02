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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel MutateModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
Import -(notations) DslState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).

Local Lemma choice_valid n (d:DS) : dinv d -> dinv (snd (A_hsiteSA.choiceDA n d)).
Proof.
  intros valid. pose proof (A_hinsPfA.dinv_u8DA d valid) as next.
  unfold A_hsiteSA.choiceDA. destruct (A_hsiteS.u8DA d);exact next.
Qed.
Lemma source_valid d bit mode selected dx : dinv d -> MutateModel.source d=(bit,mode,selected,dx) -> dinv dx.
Proof.
  intros valid. pose proof (FlagModel.flagD_dinv d valid) as v1.
  unfold MutateModel.source. destruct (FlagModel.flagD d) as [b d1]. cbn [snd] in v1.
  pose proof (choice_valid 3 d1 v1) as v2. destruct (A_hsiteSA.choiceDA 3 d1) as [md d2]. cbn [snd] in v2.
  unfold ArmKitM1SA.hgetDA. pose proof (choice_valid (DSL_HANDLES DslZlib.Lz) d2 v2) as v3.
  destruct (A_hsiteSA.choiceDA (DSL_HANDLES DslZlib.Lz) d2) as [idx d3].
  intros eqn. injection eqn as _ _ _ <-. exact v3.
Qed.

Definition draws (d:DS) :=
  let '(off,d1):=ArmKitM1SA.u16DA d in
  let '(len,d2):=ArmKitM1SA.u16DA d1 in
  let '(mask,dx):=A_hsiteSA.choiceDA 255 d2 in
  (off,len,mask,dx).

Section Operands.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation mutate := (ZArmsGen.op_mutate (amallocD resv) afreeD psa_so set_so_psa).
Definition after_lookup (bit:bool) (mode:N) (e:handle zobj) : DS -> Monad.M PStateA (Z*DS) :=
  ltac:(let body:=eval cbv beta zeta delta [MutateModel.after_flag] in (MutateModel.after_flag resv bit) in
    lazymatch body with bindD _ ?km =>
      let lookup:=eval cbv beta zeta in (km mode) in
      lazymatch lookup with bindD _ ?k => exact (k (Some (0%N,e))) end end).
Definition after_draws (bit:bool) (mode:N) (src:list Z) (size offset length:Z) (mask:N) : DS -> Monad.M PStateA (Z*DS) :=
  ltac:(let e:=constr:({|h_kind:=0;h_p:=Some (ZO_raw src);h_n:=size|}) in
    let body:=eval cbv beta iota zeta delta [after_lookup h_p h_n zobj_bytes] in (after_lookup bit mode e) in
    lazymatch body with (if _ then _ else bindD _ ?koff) =>
      let len:=eval cbv beta zeta in (koff offset) in
      lazymatch len with bindD _ ?klen =>
        let choice:=eval cbv beta zeta in (klen length) in
        lazymatch choice with bindD _ ?kmask => exact (kmask mask) end end end).
Lemma selected d s bit mode i e dx : MutateModel.source d=(bit,mode,Some (i,e),dx) ->
  mutate d s = after_lookup bit mode e dx s.
Proof.
  intros hit. rewrite MutateModel.flag. unfold MutateModel.source in hit.
  destruct (FlagModel.flagD d) as [b d1]. cbn [fst snd]. unfold MutateModel.after_flag,bindD at 1.
  unfold mbind at 1. rewrite ArmKitM1SA.dsl_choice_runAg.
  destruct (A_hsiteSA.choiceDA 3 d1) as [n d2]. cbn [mret ITree.ebind ITree.bind fst snd].
  unfold bindD at 1. unfold mbind at 1. rewrite ArmKitM1SA.dsl_hget_runA. fold (MutateModel.kind b).
  destruct (ArmKitM1SA.hgetDA (MutateModel.kind b) d2) as [result d3]. injection hit as <- <- -> <-. reflexivity.
Qed.
Lemma positive d s bit mode i e dx o off len mask dy :
  MutateModel.source d=(bit,mode,Some (i,e),dx) -> h_p e=Some o -> 0<h_n e ->
  draws dx=(off,len,mask,dy) ->
  mutate d s = after_draws bit mode (zobj_bytes o) (h_n e) off len mask dy s.
Proof.
  intros hit obj pos. rewrite (selected d s bit mode i e dx hit).
  unfold after_lookup. rewrite obj. rewrite (proj2 (Z.eqb_neq (h_n e) 0) ltac:(lia)).
  unfold draws. unfold bindD at 1. unfold mbind at 1. rewrite ArmKitM1SA.dsl_u16_runA.
  destruct (ArmKitM1SA.u16DA dx) as [n1 d1]. cbn [mret ITree.ebind ITree.bind fst snd].
  unfold bindD at 1. unfold mbind at 1. rewrite ArmKitM1SA.dsl_u16_runA.
  destruct (ArmKitM1SA.u16DA d1) as [n2 d2]. cbn [mret ITree.ebind ITree.bind fst snd].
  unfold bindD at 1. unfold mbind at 1. rewrite ArmKitM1SA.dsl_choice_runAg.
  destruct (A_hsiteSA.choiceDA 255 d2) as [n3 d3]. intros same. injection same as <- <- <- <-. reflexivity.
Qed.
End Operands.
