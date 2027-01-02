(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Framework Require ProtectedAnd6More.
Import ProtectedAnd6More.Spatial.

(* An ABI instance must exhibit its mutable destination, length cell and
   allocator resources. The immutable source belongs to [borrow]. *)
Section Interface.
Context {request result : Type}.
Record layout := {
  abi : machine request result;
  writable : state abi -> request -> assertion;
  updated : state abi -> request -> result -> assertion;
  covered : forall s q x, support (writable s q) x -> scratch abi s x;
  retained : forall s q r x, support (updated s q r) x -> support (writable s q) x
}.

Variable valid : request -> Prop.
Variable run : request -> result -> Prop.
Definition contract (L : layout) :=
  let M := abi L in
  forall s q, valid q -> ready M s q ->
    holds (writable L s q) (before M s) ->
    holds (borrow M s q) (before M s) ->
    apart (scratch M s) (support (borrow M s q)) ->
    exists r n, run q r /\ returns M s r n /\ holds (updated L s q r) n /\
      modifies (scratch M s) (before M s) n.

Record site (L : layout) (q : request) := {
  entry : state (abi L);
  live : assertion;
  input_frame := star (borrow (abi L) entry q) live;
  admissible : ready (abi L) entry q;
  separate : apart (scratch (abi L) entry) (support input_frame);
  owns : holds (star (writable L entry q) input_frame) (before (abi L) entry)
}.
Arguments entry {_ _} _.
Arguments input_frame {_ _} _.

Definition finishes {L q} (s : site L q) (r : result) :=
  exists n, returns (abi L) (entry s) r n /\
    holds (star (updated L (entry s) q r) (input_frame s)) n.

Theorem call L (proof : contract L) q (s : site L q) :
  valid q -> exists r, run q r /\ finishes s r.
Proof.
  destruct s as [e F P Ready D (A & W & B)]. intro V.
  destruct (proof e q V Ready W (proj1 (proj2 B))) as (r & n & Run & Exec & U & Mod).
  - intros x X Y. exact (D x X (or_introl Y)).
  - exists r. split; [exact Run|]. exists n. split; [exact Exec|].
    split.
    + intros x X. exact (A x (retained L e q r x X)).
    + exact (conj U (frame _ _ _ _ D Mod B)).
Qed.

Variable deterministic : forall q a b, run q a -> run q b -> a = b.
Theorem agree L R (left : contract L) (right : contract R)
    q (s : site L q) (t : site R q) :
  valid q -> exists r, run q r /\ finishes s r /\ finishes t r.
Proof.
  intro V.
  destruct (call L left q s V) as (a & A & X).
  destruct (call R right q t V) as (b & B & Y).
  rewrite <- (deterministic q a b A B) in Y.
  exists a. exact (conj A (conj X Y)).
Qed.

Lemma realize L (proof : contract L) q (s : site L q) r :
  valid q -> run q r -> finishes s r.
Proof.
  intros V R. destruct (call L proof q s V) as (a & E & X).
  now rewrite <- (deterministic q a r E R).
Qed.

(* Each site may have a different image, heap and caller frame. Determinism
   is required only for the logical result of the shared request. *)
Theorem family (behavior : request -> result -> Prop)
    (total : forall q, valid q -> exists r, run q r /\ behavior q r)
    {I : Type} (images : I -> layout) (proofs : forall i, contract (images i))
    q (sites : forall i, site (images i) q) :
  valid q -> exists r, run q r /\ behavior q r /\ forall i, finishes (sites i) r.
Proof.
  intro V. destruct (total q V) as (r & R & B).
  exists r. split; [exact R|]. split; [exact B|].
  intro i. exact (realize _ (proofs i) q (sites i) r V R).
Qed.
End Interface.
