(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Protected.
Local Open Scope Z_scope.

Definition progress {C I A : Type} (input : C -> I) (out : C -> A)
    (cursor : C -> Z) (size : A -> Z) (get : A -> Z -> Z) (c next : C) :=
  input next = input c /\ size (out next) = size (out c) /\
  cursor c <= cursor next <= size (out c) /\
  (forall i, 0 <= i < cursor next -> 0 <= get (out next) i < 256).

(* Direct images include preservation in their restored state. The
   instrumented call also reports the runtime and its own write set. *)
Record interpretation (W : Type) := bind {
  install : W -> heap -> Prop;
  observe : heap -> Prop -> Prop;
  runtime : heap -> Prop;
  base : heap;
  kept : Z -> Prop;
  extract : forall w n P, install w n -> observe n P ->
    runtime n /\ Protected.rule kept base n /\ P
}.
Arguments install {_}.
Arguments observe {_}.
Arguments runtime {_}.
Arguments base {_}.
Arguments kept {_}.
Arguments extract {_}.

Section Images.
Context {W : Type} (restore : W -> heap -> Prop) (m : heap) (A : Z -> Prop).

Definition direct (stable : forall w n, restore w n -> Protected.keeps A m n) : interpretation W.
Proof.
  refine (bind W restore (fun _ P => P) (fun _ => True) m A _).
  intros w n P H HP. exact (conj I (conj (Protected.lift (stable w n H)) HP)).
Defined.

Definition shadow (live mono : heap -> Prop) : interpretation W.
Proof.
  refine (bind W restore
    (fun n P => live n /\ Protected.keeps A m n /\ mono n /\ P) live m A _).
  intros w n P _ (H & E & _ & HP). exact (conj H (conj (Protected.lift E) HP)).
Defined.
End Images.

Section Return.
Context {W C : Type} (I : interpretation W) (restore : W -> W) (view : W -> C)
  (advances : C -> C -> Prop) (c : C) (result : W) (n : heap).

Definition post := install I (restore result) n /\ observe I n (advances c (view result)).

Theorem receive : post ->
  install I (restore result) n /\ runtime I n /\
  Protected.rule (kept I) (base I) n /\ advances c (view result).
Proof. intros [H P]. exact (conj H (extract I _ _ _ H P)). Qed.
End Return.

Ltac take H :=
  lazymatch type of H with
  | post ?I ?load ?view ?ok ?before ?after ?m =>
    apply (receive I load view ok before after m) in H;
    cbn [install runtime kept base shadow direct progress] in H
  end.
