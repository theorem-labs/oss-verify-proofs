(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Channel Conditional Factor Resource Window.
Open Scope Z_scope.

Definition checked (segs : list Segment) (p n : Z) (member : Prop) : assertion.
Proof.
  refine {| support := fun x => Window.zone p n (bv_unsigned x);
            holds := fun m => 0 < n -> shz segs m p n /\ Window.writable segs m p n /\ member |}.
  intros m m' E H N. destruct (H N) as (R & W & C).
  destruct (Window.transport segs p n m m' p n E (Z.le_refl _) (Z.le_refl _) N (conj R W))
    as [R' W']. exact (conj R' (conj W' C)).
Defined.

Definition monitor (segs : list Segment) (p n : Z) (N : 0 < n) : assertion.
Proof.
  refine {| support := fun x => Window.zone p n (bv_unsigned x);
            holds := fun m => shz segs m p n /\ Window.writable segs m p n |}.
  intros m m' E H. exact (Window.transport segs p n m m' p n E (Z.le_refl _) (Z.le_refl _) N H).
Defined.

Definition shadow segs (member : Z -> Z -> Prop) :=
  Resource.Build_interpretation (seg_rom segs)
    (fun p bs => let n := Z.of_nat (length bs) in checked segs p n (member p n)).

(* The callback can point into the pending input. Separate the union
   of the two reads from the frame without separating them from each other. *)
Definition supply (I : Resource.interpretation) (w : assertion) (checked_window : assertion)
    p xs q ys (present : Prop) :=
  let src := Resource.points_to I p xs in
  let pending := Conditional.require present (Resource.points_to I q ys) in
  Resource.Build_resource
    (Resource.both w (Resource.both (Resource.payload src) (Resource.payload pending)))
    (Resource.both checked_window (Resource.both (Resource.watch src) (Resource.watch pending))).

Definition split {P W A B C D E T M N Q : Prop}
    (f : Factor.factor P (W /\ A /\ B /\ (Q -> C /\ D) /\ E /\ T /\ M /\ N)) :
    Factor.factor P ((W /\ (A /\ B) /\ (Q -> C /\ E)) /\ T /\ M /\ N).
Proof.
  refine {| Factor.rest := Factor.rest f /\ (Q -> D) /\ E |}.
  refine (iff_trans (Factor.split_iff f) _).
  split.
  - intros [R [w [a [b [H [e G]]]]]].
    exact (conj (conj R (conj (fun q => proj2 (H q)) e))
      (conj (conj w (conj (conj a b) (fun q => conj (proj1 (H q)) e))) G)).
  - intros [[R [H e]] [[w [[a b] F]] G]].
    exact (conj R (conj w (conj a (conj b (conj (fun q => conj (proj1 (F q)) (H q)) (conj e G)))))).
Defined.

Definition direct {P W A B C D E Q : Prop}
    (f : Factor.factor P (W /\ A /\ B /\ (Q -> C /\ D) /\ E)) :
    Factor.factor P ((W /\ (A /\ B) /\ (Q -> C /\ E)) /\ True /\ True /\ (Q -> True)).
Proof.
  refine (@split P W A B C D E True True (Q -> True) Q _).
  refine {| Factor.rest := Factor.rest f |}.
  refine (iff_trans (Factor.split_iff f) _).
  split.
  - intros [R [w [a [b [c e]]]]].
    exact (conj R (conj w (conj a (conj b (conj c (conj e (conj I (conj I (fun _ => I))))))))).
  - intros [R [w [a [b [c [e _]]]]]]. exact (conj R (conj w (conj a (conj b (conj c e))))).
Defined.
