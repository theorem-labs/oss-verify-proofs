(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
Import ListNotations.

Section ReplayZF.
  Context {St ptr T H : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation MDX := (MD St ptr T H).

   
  Definition zliftS_replay_ZF_stmt : Prop :=
    forall (segs : list Segment) (b : N) (l : list zev) (B : Type) (k : unit -> MDX B) (d : dstate ptr T H)
           (p : ptr) (n : Z) (st : St) (Q : (B * dstate ptr T H) -> St -> machine_state -> Prop) (ms : machine_state),
      blk_lookup b (d_blocks d) = Some (p, n) ->
      implM segs
        (bindD (bindD (liftP (dfree p))
                  (fun _ => bindD (modifyD (fun d0 => sd_blocks d0 (blk_remove b (d_blocks d0))))
                              (fun _ => replayD dmalloc dfree l))) k d) st Q ms ->
      implM segs (bindD (replayD dmalloc dfree (ZF b :: l)) k d) st Q ms.

  Lemma zliftS_replay_ZF : zliftS_replay_ZF_stmt.
  Proof.
    intros segs b l B k d p n st Q ms L H0. cbn [replayD].
    apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_get_l.
    rewrite L. exact H0.
  Qed.
End ReplayZF.
