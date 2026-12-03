(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio PState ModelInv LB_Raw LB_Logic.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DriverDFacts.     From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation DA := (@dassn PState bptr zt zobj).
#[local] Abbreviation REFUSE A := (@refuseD PState bptr ps_so set_so_ps A).

 
Lemma tall_empty : forall {S} (P : Empty_set * S -> Prop) (t : itree node (exc (Empty_set * S))), tall P t.
Proof. intros S P t. induction t as [[|[e s]]|n k IH]; cbn; [exact I| destruct e| intros rsp; apply IH]. Qed.

Lemma refuseD_tall : forall {A} (Q : A * DS * PState -> Prop) (d : DS) (s : PState), tall Q (REFUSE A d s).
Proof.
  intros A Q d s. unfold refuseD, bindD, liftP, mbind. cbv beta.
  apply (tall_ebind (fun _ => False)); [| intros _ []].
  apply (tall_ebind (fun _ => False)); [apply tall_empty| intros _ []].
Qed.

Lemma refuseD_P : forall {A} (P : DA) (Q : A -> DA),
  (forall d s mo, P d s mo -> exists X, GI X s mo) -> dspecP P (REFUSE A) Q.
Proof.
  intros A P Q HP. unfold refuseD. eapply dspecP_bind with (Q1 := fun _ _ _ _ => False); [| intros []].
  eapply dspecP_liftP; [intros d; exact (exit_modelD_specP DSL_REFUSE)| exact HP| intros d [] s mo _].
Qed.

Lemma refuseD_L : forall {A} (P : DA) (Q : A -> DA),
  (forall d s mo, P d s mo -> exists X, QI X Pdsl s mo) -> dspecL P (REFUSE A) Q.
Proof.
  intros A P Q HP. unfold refuseD. eapply dspecL_bind with (Q1 := fun _ _ _ _ => False); [| intros []].
  eapply dspecL_liftP; [intros d; exact (exit_modelD_L DSL_REFUSE)| exact HP| intros d [] s mo _].
Qed.
