(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import AcctCore ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require SpinAlgU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2s ImplFLift NodesALift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Section RunA.
  Variables (segs tail : list Segment) (NMAX : nat) (fstep : node -> resp -> footprint -> footprint -> Prop).
  Variable astep : node -> resp -> alw -> alw -> Prop.
  Hypothesis NX : Forall (fun s => seg_executable s = false) tail.
   
  Hypothesis ASTEP : forall n RNG rsp A A' ms mo mo_ mo' mo_' evs,
    at_nodeA (segs ++ tail) n RNG ms ->
    mrel A mo mo_ -> nstepA n mo rsp mo' evs ->
    sstep_cfg (segs ++ tail) alloc_forced_cfg (mkCfg ms mo_) evs (SNext (mkCfg (nret ms rsp) mo_')) ->
    mpost A mo' mo_' -> astep n rsp A A' -> mpost A' mo' mo_'.

   
  Theorem tree_atA2_run : forall {R : Type} (t : itree node R) RNG A Q ms mo mo_,
    ITreeAU2s.tree_atA2 node segs (at_nodeA segs) nstepA minvA (nsafeA NMAX) fstep NMAX astep
      RNG A t Q ms mo mo_ ->
    SpinAlgU2.srealizes (segs ++ tail) (mkCfg (TopLevel.set_rom (seg_rom (segs ++ tail)) ms) mo_)
      (ITreeAU2.ptraces nstepA nexitA t mo).
  Proof.
    intros R t RNG A Q ms mo mo_ (HI & HL & HH & HM & HS & HR).
    eapply (@ITreeAU2s.implF_srealizes2 node (segs ++ tail) (at_nodeA (segs ++ tail)) nstepA nexitA minvA
              (nsafeA NMAX) fstep NMAX astep (nodesA_sound (segs ++ tail) NMAX) ASTEP).
    unfold ITreeAU2s.tree_atA2.
    split; [exact (ImplFLift.implF_lift segs tail (seg_rom (segs ++ tail)) NX (at_nodeA segs)
                     (at_nodeA (segs ++ tail)) fstep t RNG Q ms (NodesALift.at_nodeA_lift segs tail) HI)|].
    split; [exact HL|]. split; [exact HH|]. split; [exact HM|]. split; [exact HS| exact HR].
  Qed.
End RunA.
