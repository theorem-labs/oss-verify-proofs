(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Protected.
Local Open Scope Z_scope.

Record interpretation := bind {
  before : heap;
  after : heap;
  protected : Z -> Prop;
  runtime : Prop;
  post : Prop -> Prop;
  decode : forall Q, post Q ->
    Protected.rule protected before after /\ runtime /\ Q
}.

(* A direct call preserves everything outside its write set. ASan only
   preserves the caller's live bytes there, and returns a runtime state. *)
Section Direct.
Context {W : Type} (outside : W -> Z -> Prop)
  (saved : W -> heap -> heap -> Prop)
  (read : forall w m n, saved w m n -> Protected.keeps (outside w) m n)
  (writes : W) (m n : heap) (grows valid : Prop).

Definition direct : interpretation.
Proof.
  refine (bind m n (outside writes) (grows /\ valid)
    (fun Q => saved writes m n /\ grows /\ valid /\ Q) _).
  intros Q (H & G & V & P).
  exact (conj (Protected.lift (read _ _ _ H)) (conj (conj G V) P)).
Defined.
End Direct.

Definition shadow (live A : Z -> Prop) (m n : heap) (restored saved : Prop)
    (read : saved -> forall x : word, live (bv_unsigned x) -> A (bv_unsigned x) -> n x = m x)
    : interpretation.
Proof.
  refine (bind m n (fun x => live x /\ A x) restored (fun Q => restored /\ saved /\ Q) _).
  intros Q (R & H & P). split; [|exact (conj R P)].
  apply Protected.lift. intros x [L O]. exact (read H x L O).
Defined.

Theorem keep I Q (F : assertion) :
  post I Q -> (forall x, support F x -> protected I (bv_unsigned x)) ->
  holds F (before I) -> holds F (after I) /\ runtime I /\ Q.
Proof. intros H S P. destruct (decode I Q H) as [E R]. exact (conj (E F S P) R). Qed.

Section Tables.
Context {S : Type} (state : S -> Prop) (value : word) (result : Z * S).

Definition table :=
  value = Z_to_bv 64 (fst result mod 2^64) /\ state (snd result).

Theorem lookup rc next :
  table -> result = (rc, next) -> value = Z_to_bv 64 (rc mod 2^64) /\ state next.
Proof. unfold table. intros H E. rewrite E in H. exact H. Qed.
End Tables.

(* The direct ABI returns the unchanged input explicitly. The runtime
   ABI recovers it through the frame on live caller bytes. *)
Definition window {S : Type} (state : S -> Prop) (input : option Prop) (next : S) :=
  match input with Some P => state next /\ P | None => state next end.

Definition block {S B : Type} (state out : S -> Prop) (input : option Prop) (result : S * B) :=
  state (fst result) /\
  match input with
  | Some P => P /\ out (fst result)
  | None => out (fst result)
  end.

Definition status {S B : Type} (code : B -> Z) (result : S * B) :=
  Z_to_bv 64 (code (snd result)).

Theorem next_block {S B : Type} (state out : S -> Prop) input (result : S * B) next code :
  block state out input result -> result = (next, code) -> state next /\ out next.
Proof.
  intros H E. rewrite E in H. destruct input; destruct H as [D R].
  - exact (conj D (proj2 R)).
  - exact (conj D R).
Qed.

Lemma address I Q :
  post I Q -> Protected.keeps (protected I) (before I) (after I) /\ runtime I /\ Q.
Proof.
  intro H. destruct (decode I Q H) as [E R]. exact (conj (Protected.lower E) R).
Qed.

Ltac direct_return H :=
  lazymatch type of H with
  | post (direct ?out ?saved ?read ?w ?m ?n ?grows ?valid) ?Q =>
    apply (address (direct out saved read w m n grows valid) Q) in H;
    change (saved w m n /\ (grows /\ valid) /\ Q) in H
  end.

Ltac shadow_return H :=
  lazymatch type of H with
  | post (shadow ?live ?out ?m ?n ?rt ?saved ?read) ?Q =>
    let F := fresh in let R := fresh in let P := fresh in
    pose proof (address (shadow live out m n rt saved read) Q H) as [F [R P]];
    clear H;
    let E := fresh in
    assert (E : saved) by exact (fun x L O => F x (conj L O));
    clear F; pose proof (conj R (conj E P)) as H; clear R E P
  end.

Ltac read_table H E :=
  lazymatch type of H with
  | table ?state ?v ?result =>
    let K := fresh in pose proof (lookup state v result _ _ H E) as K; clear H; rename K into H
  end.

Ltac read_block H :=
  lazymatch type of H with
  | block ?state ?out ?input ?result =>
    let K := fresh in
    pose proof (next_block state out input result _ _ H (surjective_pairing result)) as K;
    clear H; rename K into H
  end.
