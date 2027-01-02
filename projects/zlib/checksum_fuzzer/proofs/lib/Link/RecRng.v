(* Machine-generated data computed from the task's compiled program image. *)
(** For the build records (Link/Rec_<Build>.v): a fact field of a family record is filled by a computation on
    the build's numbers.  [rng x] is true when the address x and the 0x1000 bytes after it lie in
    0x10000 .. 0x5f7000.  [rng_ok] and [le_ok] turn a computed [true] into the fact; the [&] in their
    Arguments makes Rocq read the fact the record asks for first, so [rng_ok _ eq_refl] needs no number. *)
From Stdlib Require Import ZArith Bool.
Open Scope Z_scope.

Definition rng (x : Z) : bool := (0x10000 <=? x) && (x + 0x1000 <=? 0x5f7000).

Lemma rng_ok (x : Z) : rng x = true -> 0x10000 <= x /\ x + 0x1000 <= 0x5f7000.
Proof. unfold rng. intro H. apply andb_prop in H. destruct H as [H1 H2].
  apply Z.leb_le in H1, H2. split; assumption. Qed.
Arguments rng_ok x & H.

Lemma le_ok (x y : Z) : (x <=? y) = true -> x <= y.
Proof. apply Z.leb_le. Qed.
Arguments le_ok x y & H.
