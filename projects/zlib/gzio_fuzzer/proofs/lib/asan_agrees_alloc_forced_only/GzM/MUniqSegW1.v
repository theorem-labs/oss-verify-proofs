(* SPDX-License-Identifier: MIT *)
(** * GzM.MUniqSegW1 — MODEL_W's progress at the may-fail relation, from a may-fail safety fact and the warm rows'
    progress

    D_modelG's [prog_free_of_twf] at forced-only reads the model's progress ([ImplMA.prog_free] at [gnstepA]) off its
    forced-only safety ([twf_fo]) and the warm rows' guarded nodes ([progf gnstepA]).  [prog_free_of_twf_mf] is the
    same at lps's may-fail relation [gnstepAW] (GzADrv/NoOUR): MSafe's [twf] at [nstep] (GzM/MHarnessMF's
    [h_fuzz_one_p_mf] gives it for the patched call) and [progf gnstepAW].  A guarded node has a forced-only answer
    ([gnodeb_step]), which is a may-fail one. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Lib.ITree Lib.Nodes Lib.Ceiling Lib.MState Lib.RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Spec.Prelim Spec.Monad Spec.MSafe Spec.STree Spec.Malloc Spec.Stdio Spec.Prog Spec.KInv Spec.KStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioNodesFO GzH.GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzM.MOkP GzM.MOkPP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzA.NodeObs GzA.ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzAInst.GzObsA GzAInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzADrv.D_modelG GzADrv.NoOUR.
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
