(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Framework Require Permission Protected Resource.
Local Open Scope Z_scope.

Definition array (rom : heap) (segs : list Segment) (p n : Z) : assertion.
Proof.
  refine {| support := fun w => p <= bv_unsigned w < p + n;
            holds := fun m => exists bs : list byte, Z.of_nat (length bs) = n /\
              holds (Resource.both (Protected.contents rom p bs)
                (Permission.writable segs p (Z.of_nat (length bs)))) m |}.
  intros m m' E (bs & L & A). exists bs. split; [exact L|].
  eapply local; [|exact A]. intros w [H|H]; apply E; rewrite <- L; exact H.
Defined.

Section Read.
Context {F S : Type}.
(* A shadow call also returns the handle's allocation potential and errno cell. *)
Inductive effects :=
| Direct
| Tracked (keep : F -> F -> Prop) (cell : heap -> Prop).

Definition finish (e : effects) (f g : F) (m : heap) (P : Prop) :=
  match e with
  | Direct => P
  | Tracked keep cell => P /\ keep f g /\ cell m
  end.

Definition extra (e : effects) (f g : F) (m : heap) :=
  match e with
  | Direct => True
  | Tracked keep cell => keep f g /\ cell m
  end.

Lemma finish_out e f g m P : finish e f g m P -> P /\ extra e f g m.
Proof. destruct e; cbn; auto. Qed.

Variable api : F -> Z -> Z -> F * Z -> S -> heap -> word -> Prop.
Variable ready : F -> S -> Prop.
Variable e : effects.
Variable f : F.
Variables n file : Z.

Definition scalar (r : F * Z) s m a :=
  api f n file r s m a /\ finish e f (fst r) m (ready (fst r) s).

Lemma take r s m a :
  scalar r s m a ->
  api f n file r s m a /\ ready (fst r) s /\ extra e f (fst r) m.
Proof.
  intros [A T]. exact (conj A (finish_out _ _ _ _ _ T)).
Qed.

Variable rom : heap.
Variable segs : list Segment.
Variable p : Z.

Definition bulk (r : F * Z * list Z) s m a :=
  api f n file (fst r) s m a /\ ready (fst (fst r)) s /\
  holds (Protected.contents rom p (map (Z_to_bv 8) (snd r))) m /\
  finish e f (fst (fst r)) m (holds (array rom segs p n) m).

Definition line (bs : option (list Z)) m a :=
  match bs with
  | None => a = Z_to_bv 64 0
  | Some l => a = Z_to_bv 64 p /\
      holds (Protected.contents rom p (map (Z_to_bv 8) (l ++ 0 :: nil))) m
  end.
End Read.
