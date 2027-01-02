(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
Import ListNotations.

Section ReplayZA.
  Context {St ptr T H : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation MDX := (MD St ptr T H).

   
  Definition zliftS_replay_ZA_stmt : Prop :=
    forall (segs : list Segment) (b : N) (req : Z) (l : list zev) (B : Type) (k : unit -> MDX B) (d : dstate ptr T H)
           (st : St) (Q : (B * dstate ptr T H) -> St -> machine_state -> Prop) (ms : machine_state),
      implM segs
        (bindD (liftP (dmalloc req)) (fun r =>
           bindD (match r with
                  | None => unrD
                  | Some p => bindD (modifyD (fun d0 => sd_blocks d0 ((b, (p, req)) :: d_blocks d0)))
                                    (fun _ => replayD dmalloc dfree l)
                  end) k) d) st Q ms ->
      implM segs (bindD (replayD dmalloc dfree (ZA b req :: l)) k d) st Q ms.

  Lemma zliftS_replay_ZA : zliftS_replay_ZA_stmt.
  Proof using dmalloc dfree.
    intros segs b req l B k d st Q ms H0. cbn [replayD].
    apply ZcLift.implMD_assoc_l. exact H0.
  Qed.

   
  Definition zliftS_replay_ZA_grant_stmt : Prop :=
    forall (segs : list Segment) (b : N) (req : Z) (l : list zev) (B : Type) (k : unit -> MDX B) (d : dstate ptr T H)
           (p : ptr) (st : St) (Q : (B * dstate ptr T H) -> St -> machine_state -> Prop) (ms : machine_state),
      implM segs (bindD (replayD dmalloc dfree l) k (sd_blocks d ((b, (p, req)) :: d_blocks d))) st Q ms ->
      implM segs
        (bindD (match Some p with
                | None => unrD
                | Some p0 => bindD (modifyD (fun d0 => sd_blocks d0 ((b, (p0, req)) :: d_blocks d0)))
                                   (fun _ => replayD dmalloc dfree l)
                end) k d) st Q ms.

  Lemma zliftS_replay_ZA_grant : zliftS_replay_ZA_grant_stmt.
  Proof using dmalloc dfree.
    intros segs b req l B k d p st Q ms H0. cbv iota.
    apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_modify_l. exact H0.
  Qed.

   
  Definition zliftS_replay_ZD_stmt : Prop :=
    forall (segs : list Segment) x (l : list zev) (B : Type) (k : unit -> MDX B) (d : dstate ptr T H)
           (st : St) (Q : (B * dstate ptr T H) -> St -> machine_state -> Prop) (ms : machine_state),
      implM segs (bindD (replayD dmalloc dfree l) k d) st Q ms ->
      implM segs (bindD (replayD dmalloc dfree (ZD x :: l)) k d) st Q ms.

  Lemma zliftS_replay_ZD : zliftS_replay_ZD_stmt.
  Proof using dmalloc dfree.
    intros segs x l B k d st Q ms H0. exact H0.
  Qed.
End ReplayZA.
