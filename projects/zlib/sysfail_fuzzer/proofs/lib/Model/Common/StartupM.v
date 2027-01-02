(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate StartupM to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/Common/StartupM.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Section StartupM.
  Variable segs : list Segment.

   
  Lemma impl_enode_state : forall {A St : Type} (n : node) (pl : resp -> option A) (s : St)
      (P : A -> machine_state -> Prop) ms,
    impl segs (at_node segs) (enode n pl) (epost P) ms ->
    impl segs (at_node segs) (enode n (fun r => match pl r with Some a => Some (a, s) | None => None end))
         (epost (fun p ms' => P (fst p) ms' /\ snd p = s)) ms.
  Proof.
    intros A St n pl s P ms H. cbn in *.
    eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp. specialize (Hk rsp). destruct (pl rsp) as [a|]; cbn in *.
    - eapply evt_mono; [exact Hk|]. intros ms' HP. split; [exact HP | reflexivity].
    - exact Hk.
  Qed.

 
End StartupM.
