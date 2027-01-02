(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP LB_Logic Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DriverDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Definition keeps_sysw {A} (P : DS -> Prop) (m : MDP A) : Prop :=
  forall (d : DS) (s : PState), P d -> tall (fun p : (A * DS) * PState => SysState.sys_wf (zt_sys (d_t (snd (fst p))))) (m d s).

 
Lemma sysw_tall_and : forall {A} (P : DS -> Prop) (m : MDP A) (d : DS) (Pre : assn PState) (Q : A * DS -> assn PState),
  keeps_sysw P m -> P d -> mspecP Pre (m d) Q ->
  mspecP Pre (m d) (fun r s mo => Q r s mo /\ SysState.sys_wf (zt_sys (d_t (snd r)))).
Proof.
  intros A P m d Pre Q K Hd H.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.mspecP_tall Pre (m d) Q
           (fun p => SysState.sys_wf (zt_sys (d_t (snd (fst p))))) H (fun s => K d s Hd)).
Qed.

 
Lemma sysw_tall_andL : forall {A} B (P : DS -> Prop) (m : MDP A) (d : DS) (Pre : assn PState) (Q : A * DS -> assn PState),
  keeps_sysw P m -> P d -> mspecL B Pre (m d) Q ->
  mspecL B Pre (m d) (fun r s mo => Q r s mo /\ SysState.sys_wf (zt_sys (d_t (snd r)))).
Proof.
  intros A B P m d Pre Q K Hd H.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.mspecL_tall B Pre (m d) Q
           (fun p => SysState.sys_wf (zt_sys (d_t (snd (fst p))))) H (fun s => K d s Hd)).
Qed.

 
Lemma spine_sysw_init : forall e0, SysState.sys_wf (zt_sys (zt_init_e e0)).
Proof. intros e0. exact SysStateBody.sys_wf_zero. Qed.

 
Lemma spine_sysw_end : forall t, SysState.sys_wf (zt_sys t) -> SysState.sys_wf (zt_sys (zt_end t)).
Proof. intros t H. exact (SysStateBody.sys_wf_reset (zt_sys t) H). Qed.

 
Lemma keeps_sysw_mono : forall {A} (P P' : DS -> Prop) (m : MDP A),
  keeps_sysw P m -> (forall d, P' d -> P d) -> keeps_sysw P' m.
Proof. intros A P P' m K HP d s Hd. exact (K d s (HP d Hd)). Qed.

 
Lemma keeps_sysw_frame : forall {A} (P : DS -> Prop) (m : MDP A),
  (forall d, P d -> SysState.sys_wf (zt_sys (d_t d))) ->
  (forall (d : DS) (s : PState), P d -> tall (fun p : (A * DS) * PState => zt_sys (d_t (snd (fst p))) = zt_sys (d_t d)) (m d s)) ->
  keeps_sysw P m.
Proof.
  intros A P m HW HF d s Hd.
  eapply tall_mono; [exact (HF d s Hd)|]. intros p E. rewrite E. exact (HW d Hd).
Qed.
