(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees DeflateSpec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  HuffGenCodes HuffMaxBits ClStream SendItems SendGo.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import Kraft15 KraftTree.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Membership in [tree_lens] names its index

    Everything else is a corollary of this. Kept separate because it is the only
    step that touches [map]/[seq] and the arithmetic of [Z.of_nat]/[Z.to_nat]. *)
Lemma in_tree_lens_inv : forall t maxc len,
  In len (SendGo.tree_lens t maxc) ->
  exists i, 0 <= i <= maxc /\ len = Z.to_nat (t_len t i).
Proof.
  intros t maxc len Hin. unfold SendGo.tree_lens in Hin.
  apply in_map_iff in Hin as [n [Heq Hn]].
  apply in_seq in Hn as [_ Hn]. cbn in Hn.
  exists (Z.of_nat n). split; [|now symmetry].
  (* [n < Z.to_nat (maxc + 1)] gives [Z.of_nat n <= maxc]. A negative [maxc]
     needs no case split: [zify] knows [Z.to_nat] is 0 there, so [Hn] is
     already absurd and [lia] closes both situations at once. *)
  lia.
Qed.

(** ** 2. The range half, at the consumer's shape *)
Theorem tree_lens_range : forall t maxc,
  (forall i, 0 <= i <= maxc -> t_len t i <= 15) ->
  forall len, In len (SendGo.tree_lens t maxc) -> (len <= 15)%nat.
Proof.
  intros t maxc Hub len Hin.
  apply (in_tree_lens_inv t maxc len) in Hin as [i [Hi ->]].
  specialize (Hub i Hi). lia.
Qed.

(** The range-half bound on [tree_lens], in the [nat] spelling that
    consumers state it in. *)
Corollary tree_lens_range_half : forall t maxc,
  (forall i, 0 <= i <= maxc -> t_len t i <= 15) ->
  forall len, In len (SendGo.tree_lens t maxc) -> (len <= 15)%nat.
Proof. exact tree_lens_range. Qed.

Theorem tree_lens_valid_from_histogram : forall t maxc,
  (forall i, 0 <= i <= maxc -> t_len t i <= 15) ->
  (list_sum (map (fun j => bl_count (SendGo.tree_lens t maxc) j * 2 ^ (15 - j))
                 (seq 1 15)) <= 2 ^ 15)%nat ->
  ValidLengths (SendGo.tree_lens t maxc) 15%nat.
Proof.
  intros t maxc Hub Hsum.
  apply (kraft_from_histogram (SendGo.tree_lens t maxc) 15).
  - exact (tree_lens_range t maxc Hub).
  - exact Hsum.
Qed.

(** ** 3b. The SMALLEST form of [ValidLengths (tree_lens t maxc) 15], via [Kraft15.valid_lengths_iff_nc]

    Two terms instead of fifteen.  [nc] is RFC 1951's [next_code] recurrence, and
    [HuffGenCodes.gc_next_nc] already proves zlib's [gc_next] computes it from the
    [bl_count] array -- so this is the obligation stated in a vocabulary the
    operational side of [trees.c] already speaks.

    **This is the version I recommend the [build_tree] side aim at**: it says
    "the next_code value after the last level, plus the count at that level, fits
    in fifteen bits", which is zlib's own no-code-overflow invariant rather than a
    reformulation chosen for this proof's convenience. *)
Theorem tree_lens_valid_from_nc : forall t maxc,
  (forall i, 0 <= i <= maxc -> t_len t i <= 15) ->
  (nc (SendGo.tree_lens t maxc) 15
   + bl_count (SendGo.tree_lens t maxc) 15 <= 2 ^ 15)%nat ->
  ValidLengths (SendGo.tree_lens t maxc) 15%nat.
Proof.
  intros t maxc Hub Hnc.
  apply (valid_lengths_of_nc (SendGo.tree_lens t maxc) 15).
  - exact (tree_lens_range t maxc Hub).
  - exact Hnc.
Qed.

Theorem tree_lens_nc_of_valid : forall t maxc,
  (forall i, 0 <= i <= maxc -> t_len t i <= 15) ->
  ValidLengths (SendGo.tree_lens t maxc) 15%nat ->
  (nc (SendGo.tree_lens t maxc) 15
   + bl_count (SendGo.tree_lens t maxc) 15 <= 2 ^ 15)%nat.
Proof.
  intros t maxc Hub HV.
  apply (valid_lengths_iff_nc (SendGo.tree_lens t maxc) 15
           (tree_lens_range t maxc Hub)).
  exact HV.
Qed.

Definition NatHistBound (blc : zarr) : Prop :=
  (list_sum (map (fun j => Z.to_nat (blc (Z.of_nat j)) * 2 ^ (15 - j))
                 (seq 1 15)) <= 2 ^ 15)%nat.

Theorem tree_lens_valid_from_zarr : forall t maxc blc,
  (forall i, 0 <= i <= maxc -> t_len t i <= 15) ->
  HuffGenCodes.BlcOf blc (SendGo.tree_lens t maxc) ->
  NatHistBound blc ->
  ValidLengths (SendGo.tree_lens t maxc) 15%nat.
Proof.
  intros t maxc blc Hub Hblc Hz. unfold NatHistBound in Hz.
  apply (tree_lens_valid_from_histogram t maxc Hub).
  (* The two summands agree LEVEL BY LEVEL, so the lists are equal and no
     inequality reasoning is needed -- [BlcOf] is an equality, and spending it
     pointwise via [map_ext_in] keeps [2 ^ (15 - j)] untouched. *)
  (* [%nat] on both lambda bodies: this file is in [Z_scope], so an unannotated
     [*] / [^] / [-] here would build a Z term and the map would not typecheck
     against [Hz]. *)
  assert (Heq :
    map (fun j => (Z.to_nat (blc (Z.of_nat j)) * 2 ^ (15 - j))%nat) (seq 1 15)
    = map (fun j => (bl_count (SendGo.tree_lens t maxc) j * 2 ^ (15 - j))%nat)
          (seq 1 15)).
  { apply map_ext_in. intros j Hj. apply in_seq in Hj.
    assert (Hb : 0 <= Z.of_nat j <= MAX_BITS) by (unfold MAX_BITS; lia).
    rewrite (Hblc (Z.of_nat j) Hb), !Nat2Z.id. reflexivity. }
  rewrite <- Heq. exact Hz.
Qed.

(** ** 5. THE KRAFT-SUM HALF OF [ValidLengths] AS ONE NAMED OBLIGATION ABOUT THE TREE

    [KraftTree.v] reduces the sum half to two counting recurrences on per-depth
    internal-node and leaf counts.  Bundled here as a single Prop about the tree,
    so the obligation has ONE name and mentions no arithmetic at all:

      "there is an internal-node count per depth that completes the binary-tree
       recurrence against this tree's own length histogram"

    The existential is the right strength and not a dodge: it is exactly
    Kraft-completeness, and [KraftTree.over_full_has_no_binary_levels] proves an
    over-full histogram admits NO such sequence, so the predicate discriminates
    rather than being satisfiable by anything.  [KraftTree]'s two witnesses show it
    is satisfiable at real [build_tree] outputs on both sides of the [ov] split. *)
Definition DadBinaryShape (t : Tree) (maxc : Z) : Prop :=
  exists I : nat -> nat,
    KraftTree.BinaryLevels I (fun b => bl_count (SendGo.tree_lens t maxc) b).

(** So the whole of [ValidLengths (tree_lens t maxc) 15] is: the range hypothesis the consumer already carries,
    plus this one shape fact about the dad relation. *)
Theorem tree_lens_valid_from_dad_shape : forall t maxc,
  (forall i, 0 <= i <= maxc -> t_len t i <= 15) ->
  DadBinaryShape t maxc ->
  ValidLengths (SendGo.tree_lens t maxc) 15%nat.
Proof.
  intros t maxc Hub [I HBL].
  apply (KraftTree.valid_lengths_of_binary_levels
           I (fun b => bl_count (SendGo.tree_lens t maxc) b)
           (SendGo.tree_lens t maxc) 15 HBL).
  - intros b _ _. reflexivity.
  - exact (tree_lens_range t maxc Hub).
Qed.

Definition DadBinaryShapeExact (t : Tree) (maxc : Z) : Prop :=
  exists I : nat -> nat,
    KraftTree.BinaryLevelsExact I (fun b => bl_count (SendGo.tree_lens t maxc) b) 15.

Theorem item6_at_L_site : forall (s : TSt) (lcodes : Z),
  (forall i, 0 <= i <= lcodes - 1 -> 0 <= t_len (ts_trees s TK_L) i <= 15) ->
  DadBinaryShape (ts_trees s TK_L) (lcodes - 1) ->
  ValidLengths (SendGo.tree_lens (ts_trees s TK_L) (lcodes - 1)) 15%nat.
Proof.
  intros s lcodes HL15 Hshape.
  apply tree_lens_valid_from_dad_shape; [|exact Hshape].
  intros i Hi. specialize (HL15 i Hi). lia.
Qed.

Theorem item6_at_D_site : forall (s : TSt) (dcodes : Z),
  (forall i, 0 <= i <= dcodes - 1 -> 0 <= t_len (ts_trees s TK_D) i <= 15) ->
  DadBinaryShape (ts_trees s TK_D) (dcodes - 1) ->
  ValidLengths (SendGo.tree_lens (ts_trees s TK_D) (dcodes - 1)) 15%nat.
Proof.
  intros s dcodes HD15 Hshape.
  apply tree_lens_valid_from_dad_shape; [|exact Hshape].
  intros i Hi. specialize (HD15 i Hi). lia.
Qed.

(** And the EXACT form, which is what the measured runs satisfy: the Kraft sum is
    [2 ^ 15] on the nose, not merely under it.  Both conclusions at once, so a
    consumer that wants [ValidLengths] and a consumer that wants the tightness get the
    same theorem. *)
Theorem item6_at_L_site_exact : forall (s : TSt) (lcodes : Z),
  (forall i, 0 <= i <= lcodes - 1 -> 0 <= t_len (ts_trees s TK_L) i <= 15) ->
  DadBinaryShapeExact (ts_trees s TK_L) (lcodes - 1) ->
  kraft_sum (SendGo.tree_lens (ts_trees s TK_L) (lcodes - 1)) 15 = (2 ^ 15)%nat
  /\ ValidLengths (SendGo.tree_lens (ts_trees s TK_L) (lcodes - 1)) 15%nat.
Proof.
  intros s lcodes HL15 [I HBLE].
  assert (Hub : forall len,
            In len (SendGo.tree_lens (ts_trees s TK_L) (lcodes - 1)) ->
            (len <= 15)%nat).
  { apply tree_lens_range. intros i Hi. specialize (HL15 i Hi). lia. }
  assert (Hks : kraft_sum (SendGo.tree_lens (ts_trees s TK_L) (lcodes - 1)) 15
                = (2 ^ 15)%nat).
  { apply (KraftTree.kraft_sum_equality_of_binary_levels
             I (fun b => bl_count (SendGo.tree_lens (ts_trees s TK_L)
                                     (lcodes - 1)) b)
             _ 15 HBLE);
      [ intros b _ _; reflexivity
      | apply bl_count_0
      | exact Hub ]. }
  split; [exact Hks|].
  unfold ValidLengths. split; [exact Hub|]. rewrite Hks. lia.
Qed.

Print Assumptions in_tree_lens_inv.
Print Assumptions tree_lens_range.
Print Assumptions tree_lens_valid_from_histogram.
Print Assumptions tree_lens_valid_from_nc.
Print Assumptions tree_lens_nc_of_valid.
Print Assumptions tree_lens_valid_from_dad_shape.
Print Assumptions item6_at_L_site.
Print Assumptions item6_at_D_site.
Print Assumptions item6_at_L_site_exact.
Print Assumptions tree_lens_valid_from_zarr.

