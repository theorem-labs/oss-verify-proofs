(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 2 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Exec ITree Nodes Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Exec ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section StartupM.
  Variable segs : list Segment.

  Lemma impl_enode_state : forall {A St : Type} (n : node) (pl : resp -> option A) (s : St)
      (P : A -> machine_state -> Prop) ms,
    impl segs (at_node segs) (enode n pl) (epost P) ms ->
    impl segs (at_node segs) (enode n (fun r => match pl r with Some a => Some (a, s) | None => None end))
         (epost (fun p ms' => P (fst p) ms' /\ snd p = s)) ms.
  Proof using segs. ltac2:(PinC.pin_clear [@segs]).
    intros A St n pl s P ms H. cbn in *.
    eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp. specialize (Hk rsp). destruct (pl rsp) as [a|]; cbn in *.
    - eapply evt_mono; [exact Hk|]. intros ms' HP. split; [exact HP | reflexivity].
    - exact Hk.
  Qed.

  Lemma startup_implM_of : forall {St B : Type} (s : St) (k : unit -> @M St B)
      (Q : B -> St -> machine_state -> Prop) (P : machine_state -> Prop) ms0,
    impl segs (at_node segs) (enode NSetTid dec_set_tid) (epost (fun _ => P)) ms0 ->
    (forall ms', P ms' -> implM segs (k tt) s Q ms') ->
    implM segs (mbind (mbind (msys NSetTid dec_set_tid) (fun _ => mret tt)) k) s Q ms0.
  Proof using segs. ltac2:(PinC.pin_clear [@segs]).
    intros St B s k Q P ms0 H K.
    eapply implM_bind with (Q1 := fun _ s' ms' => P ms' /\ s' = s).
    - eapply implM_bind with (Q1 := fun _ s' ms' => P ms' /\ s' = s).
      + unfold implM, msys. eapply impl_epost_mono; [eapply (impl_enode_state NSetTid dec_set_tid s (fun _ => P)); exact H|].
        intros [t s'] ms' [HP Hs]; cbn in *. split; assumption.
      + intros t s' ms' [HP ->]. apply implM_ret. apply evt_done. split; [exact HP | reflexivity].
    - intros [] s' ms' [HP ->]. apply K. exact HP.
  Qed.
End StartupM.
