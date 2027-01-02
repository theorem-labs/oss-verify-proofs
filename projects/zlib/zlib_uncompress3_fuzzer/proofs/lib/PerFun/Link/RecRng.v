(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Link/RecRng.v, SHA-256
   2a1cdfdac0c63dbd44d7387d884c85286d827416ed4ba7f1539b27139b0ffccf; the end of the image is a variable or a field, not
   a number; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Link/RecRng.v, SHA-256
   1dbbe25d1d6739828d84a3503e8d6630ba8f6863e73d175e5810b262bfbbe080; with the module paths of this target. *)
(** For the build records (Link/Rec_<Build>.v): a fact field of a family record is filled by a computation on
    the build's numbers.  [rng r x] is true when the address x and the r bytes after it (0x1000; for the last
    object of the image, [__pthread_tsd_main], 0x800) lie in 0x10000 .. img_top.  [rng_ok] and [le_ok] turn a computed
      [true] into the fact; the [&] in their
    Arguments makes Rocq read the fact the record asks for first, so [rng_ok _ eq_refl] needs no number. *)
From Stdlib Require Import ZArith Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
Open Scope Z_scope.

Definition rng {T : imgTopT} (r x : Z) : bool := (0x10000 <=? x) && (x + r <=? img_top).

Lemma rng_ok {T : imgTopT} (r x : Z) : rng r x = true -> 0x10000 <= x /\ x + r <= img_top.
Proof. unfold rng. intro H. apply andb_prop in H. destruct H as [H1 H2].
  apply Z.leb_le in H1, H2. split; assumption. Qed.
Arguments rng_ok {T r} x & H.

Lemma le_ok (x y : Z) : (x <=? y) = true -> x <= y.
Proof. apply Z.leb_le. Qed.
Arguments le_ok x y & H.
