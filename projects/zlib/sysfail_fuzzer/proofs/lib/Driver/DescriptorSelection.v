(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith Bool FunctionalExtensionality.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require DescriptorModel.
Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Definition missing (d:DS) :=
  let '(src, dx) := A_hsiteSA.choiceDA 4 d in
  (src =? 0)%N && match DescriptorModel.stored (fst (ArmKitM1SA.hgetDA K_FD dx)) with
                   | None => true | Some _ => false end.
Section Choice.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation operation := (@GzCfgArmsS.op_gz_dopen PStateA AsanCtrl.aptr (amallocD resv) afreeD psa_so set_so_psa).
Lemma absent d : missing d = true -> exists dx, forall s, operation d s=mret (DSL_SKIP,dx) s.
Proof.
  unfold missing. destruct (A_hsiteSA.choiceDA 4 d) as [src dy] eqn:source.
  destruct (ArmKitM1SA.hgetDA K_FD dy) as [w dx] eqn:look. cbn [fst].
  rewrite Bool.andb_true_iff. intros [zero none]. apply N.eqb_eq in zero;subst src.
  destruct (DescriptorModel.stored w) eqn:file;[discriminate|].
  exists dx. intro s. change (operation d) with (bindD (dsl_choice 4) (DescriptorModel.after_source resv) d).
  unfold bindD, mbind. rewrite ArmKitM1SA.dsl_choice_runAg,source. cbn [mret ebind bind fst snd].
  rewrite (DescriptorModel.handle resv dy w dx).
  - rewrite file. reflexivity.
  - apply functional_extensionality;intro sx. rewrite ArmKitM1SA.dsl_hget_runA,look. reflexivity.
Qed.
Local Lemma bind_return {St A B} (a:M St A) (f:A->M St B) s (x:B) sx :
  mbind a f s = mret x sx -> exists y sy, f y sy=mret x sx.
Proof.
  unfold mbind. destruct (a s) as [[|[y sy]]|n k];try discriminate.
  intro returns. exists y,sy;exact returns.
Qed.
Local Ltac take_result H value :=
  apply bind_return in H;
  let d:=fresh "next" in let s:=fresh "next_state" in
  destruct H as [[value d] [s H]];cbn [fst snd] in H.

Local Lemma selected_returns src fd (d:DS) s (dx:DS) sx :
  DescriptorModel.after_fd resv src (Some fd) d s <> mret (DSL_SKIP,dx) sx.
Proof.
  unfold DescriptorModel.after_fd. cbn beta iota. intro eqn.
  take_result eqn parameters. destruct parameters as [mode rw].
  take_result eqn opened_gz. take_result eqn noted.
  destruct opened_gz;[take_result eqn saved_slot|];discriminate.
Qed.

 
Lemma reaches_mode (d dx:DS) (s:PStateA) src fd :
  operation d=DescriptorModel.after_fd resv src (Some fd) dx -> missing d=false.
Proof.
  intro path. destruct (missing d) eqn:found;[|reflexivity].
  destruct (absent d found) as [next returns].
  specialize (returns s). rewrite path in returns.
  exfalso. exact (selected_returns src fd dx s next s returns).
Qed.
End Choice.
