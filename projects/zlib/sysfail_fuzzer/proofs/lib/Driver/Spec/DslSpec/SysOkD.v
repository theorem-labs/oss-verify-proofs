(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody SysAbsentOk.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP LB_Logic Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DriverDFacts SysWfKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Definition sys_ok (S : SysState.sysS) : Prop := SysState.sys_wf S /\ SysAbsentOk.sys_absent_ok S.

Lemma sys_ok_wf : forall S, sys_ok S -> SysState.sys_wf S.
Proof. intros S H. exact (proj1 H). Qed.

Lemma sys_ok_absent : forall S, sys_ok S -> SysAbsentOk.sys_absent_ok S.
Proof. intros S H. exact (proj2 H). Qed.

 
Definition keeps_sysok {A} (P : DS -> Prop) (m : MDP A) : Prop :=
  forall (d : DS) (s : PState), P d -> tall (fun p : (A * DS) * PState => sys_ok (zt_sys (d_t (snd (fst p))))) (m d s).

 
Lemma sysok_tall_and : forall {A} (P : DS -> Prop) (m : MDP A) (d : DS) (Pre : assn PState) (Q : A * DS -> assn PState),
  keeps_sysok P m -> P d -> mspecP Pre (m d) Q ->
  mspecP Pre (m d) (fun r s mo => Q r s mo /\ sys_ok (zt_sys (d_t (snd r)))).
Proof.
  intros A P m d Pre Q K Hd H.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.mspecP_tall Pre (m d) Q
           (fun p => sys_ok (zt_sys (d_t (snd (fst p))))) H (fun s => K d s Hd)).
Qed.

 
Lemma sysok_tall_andL : forall {A} B (P : DS -> Prop) (m : MDP A) (d : DS) (Pre : assn PState) (Q : A * DS -> assn PState),
  keeps_sysok P m -> P d -> mspecL B Pre (m d) Q ->
  mspecL B Pre (m d) (fun r s mo => Q r s mo /\ sys_ok (zt_sys (d_t (snd r)))).
Proof.
  intros A B P m d Pre Q K Hd H.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.mspecL_tall B Pre (m d) Q
           (fun p => sys_ok (zt_sys (d_t (snd (fst p))))) H (fun s => K d s Hd)).
Qed.

 
Lemma spine_sysok_init : forall e0, sys_ok (zt_sys (zt_init_e e0)).
Proof. intros e0. split; [exact SysStateBody.sys_wf_zero| exact SysAbsentOk.sys_absent_ok_zero]. Qed.

 
Lemma sysok_reset : forall S, sys_ok S -> sys_ok (SysState.sysm_reset S).
Proof. intros S [W A]. split; [exact (SysStateBody.sys_wf_reset S W)| exact (SysAbsentOk.sys_absent_ok_reset S)]. Qed.

 
Lemma spine_sysok_end : forall t, sys_ok (zt_sys t) -> sys_ok (zt_sys (zt_end t)).
Proof. intros t H. exact (sysok_reset (zt_sys t) H). Qed.

 
Lemma keeps_sysok_mono : forall {A} (P P' : DS -> Prop) (m : MDP A),
  keeps_sysok P m -> (forall d, P' d -> P d) -> keeps_sysok P' m.
Proof. intros A P P' m K HP d s Hd. exact (K d s (HP d Hd)). Qed.

 
Lemma keeps_sysok_frame : forall {A} (P : DS -> Prop) (m : MDP A),
  (forall d, P d -> sys_ok (zt_sys (d_t d))) ->
  (forall (d : DS) (s : PState), P d -> tall (fun p : (A * DS) * PState => zt_sys (d_t (snd (fst p))) = zt_sys (d_t d)) (m d s)) ->
  keeps_sysok P m.
Proof.
  intros A P m HW HF d s Hd.
  eapply tall_mono; [exact (HF d s Hd)|]. intros p E. rewrite E. exact (HW d Hd).
Qed.



Lemma keeps_sysok_of_KW : forall {A} (P : DS -> Prop) (m : MDP A),
  (forall d, P d -> sys_ok (zt_sys (d_t d)) /\ SysWfKeepD.okg d) -> SysWfKeepD.KW sys_ok m -> keeps_sysok P m.
Proof.
  intros A P m HP K d s Hd.
  eapply tall_mono; [exact (K d s (HP d Hd))|]. intros p [H _]. exact H.
Qed.
