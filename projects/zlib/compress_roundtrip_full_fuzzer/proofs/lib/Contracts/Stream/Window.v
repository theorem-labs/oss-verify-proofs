(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
Open Scope Z_scope.

Section Window.
Variables (low top dest capacity written produced : Z) (private : Z -> Prop).

Definition caller (a : Z) := top <= a.
Definition prefix (a : Z) := dest <= a < dest + written.
Definition at_word (P : Z -> Prop) : region := fun w => P (bv_unsigned w).
Definition writes (a : Z) :=
  low <= a < top \/ dest + written <= a < dest + written + produced \/ private a.

(* A stream step may touch its private blocks, the call frame and fresh
   output. The client keeps its stack and the prefix produced so far. *)
Definition saved (m : heap) :=
  star (snapshot (at_word caller) m) (snapshot (at_word prefix) m).

Lemma restore m n :
  low <= top -> dest + capacity <= low ->
  0 <= produced -> written + produced <= capacity ->
  (forall a, private a -> a < low /\ ~ (dest <= a < dest + capacity)) ->
  modifies (at_word writes) m n -> holds (saved m) n.
Proof.
  intros L D P B Private Step.
  eapply frame; [|exact Step|].
  - intros w Change Keep.
    change (writes (bv_unsigned w)) in Change.
    change (caller (bv_unsigned w) \/ prefix (bv_unsigned w)) in Keep.
    unfold writes in Change. unfold caller, prefix in Keep.
    destruct Change as [H|[H|H]]; [lia|lia|].
    specialize (Private _ H). lia.
  - split.
    + intros w. unfold at_word, caller, prefix. simpl. lia.
    + split; intros w _; reflexivity.
Qed.

Lemma read m n : holds (saved m) n ->
  agrees (at_word (fun a => caller a \/ prefix a)) m n.
Proof.
  intros (_ & Stack & Output) w [S|O]; [exact (Stack w S)|exact (Output w O)].
Qed.
End Window.

Section Bounds.
Context {B : Type}.
Variables (addr size : B -> Z) (blocks : list B).
Variables (low sp bytes dest capacity written produced : Z).

Definition owned a :=
  exists b, In b blocks /\ addr b <= a < addr b + size b.

(* The writable stack interval ends where the client's saved cells start. *)
Lemma handoff (m n : heap) :
  low <= sp -> 0 <= bytes -> dest + capacity <= low ->
  0 <= produced -> written + produced <= capacity ->
  (forall b, In b blocks -> addr b + size b <= low) ->
  (forall b, In b blocks -> addr b + size b <= dest \/ dest + capacity <= addr b) ->
  (forall x, let a := bv_unsigned x in
    ~ (low <= a < sp) -> ~ (sp <= a < sp + bytes) ->
    ~ (dest + written <= a < dest + written + produced) ->
    (forall b, In b blocks -> ~ (addr b <= a < addr b + size b)) -> n x = m x) ->
  agrees (at_word (fun a => sp + bytes <= a \/ dest <= a < dest + written)) m n.
Proof.
  intros L S D P Cap Below Apart Step.
  apply (read (sp + bytes) dest written).
  apply (restore low (sp + bytes) dest capacity written produced owned);
    [lia | exact D | exact P | exact Cap | |].
  - intros a (b & Hb & A). specialize (Below b Hb). specialize (Apart b Hb). lia.
  - intros x Avoid. unfold at_word, writes in Avoid. apply Step.
    + intro H. apply Avoid. left. lia.
    + intro H. apply Avoid. left. lia.
    + intro H. apply Avoid. right. left. exact H.
    + intros b Hb H. apply Avoid. right. right. exists b. auto.
Qed.
End Bounds.

Lemma view {Y : Type} (readable : heap -> word -> option Y) m n P :
  agrees (at_word P) m n ->
  (forall a, 0 <= a < 2^64 -> bv_unsigned (Z_to_bv 64 a) = a) ->
  (forall w, readable m w <> None -> readable n w <> None) ->
  forall a, 0 <= a < 2^64 -> P a ->
    n (Z_to_bv 64 a) = m (Z_to_bv 64 a) /\
    (readable m (Z_to_bv 64 a) <> None -> readable n (Z_to_bv 64 a) <> None).
Proof.
  intros Keep Addr Mono a Bounds Live. split; [|apply Mono].
  apply Keep. unfold at_word. rewrite Addr by exact Bounds. exact Live.
Qed.
Arguments view {_} _ {_ _ _} _ _ _.

Ltac keep hand reader unsigned mono step split_intervals split_blocks :=
  let w := fresh "w" in
  let Below := fresh "Below" in
  let Stack := fresh "Stack" in
  let Bytes := fresh "Bytes" in
  let Blocks := fresh "Blocks" in
  refine (view reader (hand _ _ _ _ _ _ _ _) unsigned mono);
    [ | | | | | | | intros w; cbv zeta; intros Below Stack Bytes Blocks;
      apply step; apply split_intervals; split;
      [ exact (conj Below (conj Stack (conj Bytes I))) | apply split_blocks; exact Blocks ] ].
