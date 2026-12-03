(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP LB_Logic Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DriverDFacts GzModeTie.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Definition keeps_tie {A} (P : DS -> Prop) (m : MDP A) : Prop :=
  forall (d : DS) (s : PState), P d -> tall (fun p : (A * DS) * PState => GzModeTie.gz_mode_tie (d_h (snd (fst p)))) (m d s).

 
Lemma tie_tall_and : forall {A} (P : DS -> Prop) (m : MDP A) (d : DS) (Pre : assn PState) (Q : A * DS -> assn PState),
  keeps_tie P m -> P d -> mspecP Pre (m d) Q ->
  mspecP Pre (m d) (fun r s mo => Q r s mo /\ GzModeTie.gz_mode_tie (d_h (snd r))).
Proof.
  intros A P m d Pre Q K Hd H.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.mspecP_tall Pre (m d) Q
           (fun p => GzModeTie.gz_mode_tie (d_h (snd (fst p)))) H (fun s => K d s Hd)).
Qed.

 
Lemma tie_tall_andL : forall {A} B (P : DS -> Prop) (m : MDP A) (d : DS) (Pre : assn PState) (Q : A * DS -> assn PState),
  keeps_tie P m -> P d -> mspecL B Pre (m d) Q ->
  mspecL B Pre (m d) (fun r s mo => Q r s mo /\ GzModeTie.gz_mode_tie (d_h (snd r))).
Proof.
  intros A B P m d Pre Q K Hd H.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DriverDFacts.mspecL_tall B Pre (m d) Q
           (fun p => GzModeTie.gz_mode_tie (d_h (snd (fst p)))) H (fun s => K d s Hd)).
Qed.

 
Lemma tie_no_gz : forall (hs : list (handle zobj)),
  (forall e g, In e hs -> h_p e <> Some (ZO_gz g)) -> GzModeTie.gz_mode_tie hs.
Proof. intros hs H e g He Hp. exfalso. exact (H e g He Hp). Qed.

 
Lemma tie_empty_slots : forall n, GzModeTie.gz_mode_tie (repeatN n (@h_empty zobj)).
Proof.
  intros n. apply tie_no_gz. intros e g He Hp.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.repeatN_repeat in He.
  apply repeat_spec in He. subst e. discriminate Hp.
Qed.

 
Lemma keeps_tie_mono : forall {A} (P P' : DS -> Prop) (m : MDP A),
  keeps_tie P m -> (forall d, P' d -> P d) -> keeps_tie P' m.
Proof. intros A P P' m K HP d s Hd. exact (K d s (HP d Hd)). Qed.

 
Lemma keeps_tie_frame : forall {A} (P : DS -> Prop) (m : MDP A),
  (forall d, P d -> GzModeTie.gz_mode_tie (d_h d)) ->
  (forall (d : DS) (s : PState), P d -> tall (fun p : (A * DS) * PState => d_h (snd (fst p)) = d_h d) (m d s)) ->
  keeps_tie P m.
Proof.
  intros A P m HT HF d s Hd.
  eapply tall_mono; [exact (HF d s Hd)|]. intros p E. rewrite E. exact (HT d Hd).
Qed.
