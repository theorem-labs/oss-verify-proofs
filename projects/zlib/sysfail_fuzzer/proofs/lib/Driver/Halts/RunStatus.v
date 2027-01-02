(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad MSafe Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DriverDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ITree.Exc.
Open Scope Z_scope.

Definition status_ok {A B : Type} (p : (Z * A) * B) : Prop := fst (fst p) = 0 \/ fst (fst p) = 3.

Section RunStatus.
  Context {St ptr T H : Type}.
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Variable tgt : DslTargetD St ptr T H.

  Lemma run_repeatsD_status : forall k rep config payload repeats terse step_max af d s,
    tall status_ok (run_repeatsD dfree get_so set_so tgt k rep config payload repeats terse step_max 0 af d s).
  Proof.
    induction k as [|k IH]; intros rep config payload repeats terse step_max af d s; cbn [run_repeatsD].
    - apply DriverDFacts.tall_mret. unfold status_ok. cbn. destruct af; [right|left]; reflexivity.
    - unfold bindD. apply DriverDFacts.tall_mbind_any. intros p1 s1. cbv beta.
      apply DriverDFacts.tall_mbind_any. intros [[failed saw] d2] s2. cbv beta iota. cbn [fst snd].
      apply IH.
  Qed.

  Lemma target_runD_status : forall bitmap config payload s,
    tall status_ok (target_runD dfree get_so set_so tgt bitmap config payload s).
  Proof.
    intros bitmap config payload s. unfold target_runD. cbv zeta.
    eapply DriverDFacts.tall_mbind; [apply run_repeatsD_status|].
    intros [z d] s' Hz. apply DriverDFacts.tall_mret. exact Hz.
  Qed.
End RunStatus.

 
Lemma runD_zlibSP_e_status : forall zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd e0 bitmap config payload s,
  tall status_ok (DslZlibDS.runD_zlibSP_e zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd e0 bitmap config payload s).
Proof.
  intros. unfold DslZlibDS.runD_zlibSP_e, DslZlibDS.runD_zlibS_e. apply target_runD_status.
Qed.

Lemma runD_zlibSP_status : forall zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd bitmap config payload s,
  tall status_ok (DslZlibDS.runD_zlibSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd bitmap config payload s).
Proof.
  intros. unfold DslZlibDS.runD_zlibSP, DslZlibDS.runD_zlibS, DslZlibDS.runD_zlibS_e. apply target_runD_status.
Qed.
