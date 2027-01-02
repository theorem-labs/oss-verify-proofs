(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Lib.ITreeLeaf — a tree's reachable leaves, and the refinement's post at one of them (g-residue, A-premise)

    - [tleaf t r]: [r] is a leaf of [t] along some responses and picks;
    - [impl_reach] / [implM_reach]: a refinement's post can also say that its result is a leaf of the model
      (Malloc/MallocTree's [rimplT_reach] for the program's M monad). The A-premise's SLACK_ALLOC is stated on the
      leaves of the model's read_all, and the main walk gets its state there from [implM_reach]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.

Section Leaf.
Context {node : Type}.

Fixpoint tleaf {R} (t : itree node R) (r : R) : Prop :=
  match t with
  | Ret r' => r' = r
  | Vis _ k => exists rsp, tleaf (k rsp) r
  | Pick k => exists bs, tleaf (k bs) r
  end.

Variable segs : list Segment.
Variable at_node : node -> machine_state -> Prop.

Lemma impl_reach : forall {R} (t : itree node R) Q ms,
  impl segs at_node t Q ms -> impl segs at_node t (fun r ms' => Q r ms' /\ tleaf t r) ms.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros Q ms H; cbn in *.
  - eapply evt_mono; [exact H|]. intros ms' HQ. split; [exact HQ| reflexivity].
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp.
    eapply impl_mono; [apply IH; apply Hk|]. intros r ms' [HQ HL]. split; [exact HQ| exists rsp; exact HL].
  - destruct H as [bs H]. exists bs. eapply impl_mono; [apply IH; exact H|].
    intros r ms' [HQ HL]. split; [exact HQ| exists bs; exact HL].
Qed.
End Leaf.

Section LeafM.
Context {St : Type}.
Variable segs : list Segment.

Lemma implM_reach : forall {A} (c : @M St A) s Q ms,
  implM segs c s Q ms -> implM segs c s (fun a s' ms' => Q a s' ms' /\ tleaf (c s) (Ok (a, s'))) ms.
Proof.
  intros A c s Q ms H. unfold implM in *. eapply impl_mono; [apply impl_reach; exact H|].
  intros [|[a s']] ms' [HQ HL]; cbn in *; [exact I| split; [exact HQ| exact HL]].
Qed.
End LeafM.
