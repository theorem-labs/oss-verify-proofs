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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDA := (DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

 
Definition keeps_syswA {A} (P : DSA -> Prop) (m : MDA A) : Prop :=
  forall (d : DSA) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA), P d -> tall (fun p : (A * DSA) * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA => SysState.sys_wf (zt_sys (d_t (snd (fst p))))) (m d s).

 
Lemma keeps_syswA_mono : forall {A} (P P' : DSA -> Prop) (m : MDA A),
  keeps_syswA P m -> (forall d, P' d -> P d) -> keeps_syswA P' m.
Proof. intros A P P' m K HP d s Hd. exact (K d s (HP d Hd)). Qed.

 
Lemma keeps_syswA_frame : forall {A} (P : DSA -> Prop) (m : MDA A),
  (forall d, P d -> SysState.sys_wf (zt_sys (d_t d))) ->
  (forall (d : DSA) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA), P d -> tall (fun p : (A * DSA) * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA => zt_sys (d_t (snd (fst p))) = zt_sys (d_t d)) (m d s)) ->
  keeps_syswA P m.
Proof.
  intros A P m HW HF d s Hd.
  eapply tall_mono; [exact (HF d s Hd)|]. intros p E. rewrite E. exact (HW d Hd).
Qed.
