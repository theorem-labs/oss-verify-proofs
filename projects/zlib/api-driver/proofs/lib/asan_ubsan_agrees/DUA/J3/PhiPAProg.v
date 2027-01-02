(*                 item 2 (          , NEW): progress of an NMmap node under PhiPA's safety there, which is now the
   ASan runtime's check NodesA.nsafeA0 (                           , with the MAP_FIXED rw arms). The twin of
   Spec/PTotal.nstep_progress_mmap, with Iface/NodesMem.mmap_safeA_no_unmodeled in place of Lib/Nodes'
   mmap_safe_no_unmodeled. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState ITree Nodes Decode Image.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MPaths STree Malloc MallocCtrl KInv KStep KLink KEv Relim Prog StepB RSim EKSim ModelInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import NodesEvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Iface Require Import NodesMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require NodesA.
Import ListNotations.
Open Scope Z_scope.

Lemma nstep_progress_mmapA : forall addr len prot flags mo,
  NodesA.nsafeA0 (NMmap addr len prot flags) mo -> mmap_noreserve_b (Z_to_bv 64 flags) = false ->
  exists rsp mo' evs, nstep (NMmap addr len prot flags) mo rsp mo' evs.
Proof.
  intros addr len prot flags mo Hsafe Hnr.
  set (i := pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags; Z_to_bv 64 (-1); Z_to_bv 64 0]).
  pose proof (receptive i mo) as Hr.
  destruct (syscall_spec_witness i mo) as [eff mo' evs|] eqn:E.
  - destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hr2 & Hns2).
    exists eff2, mo2, evs2. rewrite nstep_mmap_iff by exact Hnr. split; [| exact Hns2].
    rewrite <- (check_syscall_mmap i) by reflexivity.
    apply check_syscall_ok_iff. exact Hr2.
  - exfalso. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hr.
    rewrite (check_syscall_mmap i) in Hr by reflexivity. cbn [in_arg in_args nth pure_input i] in Hr.
    exact (mmap_safeA_no_unmodeled _ _ _ _ _ _ _ _ (proj2 Hsafe) (proj1 Hsafe) Hr).
Qed.
