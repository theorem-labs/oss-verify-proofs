(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Lib.ITree Lib.Nodes Lib.Ceiling Lib.MState Lib.RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Spec.Prelim Spec.Monad Spec.MSafe Spec.STree Spec.Malloc Spec.Stdio Spec.Prog Spec.KInv Spec.KStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioNodesFO GzH.GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzM.MOkP GzM.MOkPP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzA.NodeObs GzA.ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzObsB GzBInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBDrv.D_modelG GzBDrv.NoOUR.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Lemma prog_free_of_twf_mf : forall {R} (t : itree node R) mo (P : R -> Model -> Prop),
  twf t mo P -> minv mo -> m_halted mo = None -> progf gnstepAW t mo -> ImplMA.prog_free node gnstepAW t mo.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P Ht Hm Hh Hp; cbn [twf progf] in Ht, Hp;
    cbn [ImplMA.prog_free].
  - exact I.
  - destruct Ht as [Hs Hk]. destruct Hp as [Hg Hpk]. split.
    + destruct (gnodeb_step n mo Hg Hm Hs) as (rsp & mo' & evs & Hst). exists rsp, mo', evs.
      exact (gnstepA_AW _ _ _ _ _ Hst).
    + intros rsp mo' evs Hst. pose proof Hst as (Hf & Hn & _).
      destruct (minv_preserved n mo rsp mo' evs Hm Hh Hs Hn) as [Hh' Hm'].
      exact (IH rsp mo' P (Hk rsp mo' evs Hn) Hm' Hh' (Hpk rsp mo' evs Hst)).
  - intros bs. exact (IH bs mo P (Ht bs) Hm Hh (Hp bs)).
Qed.
