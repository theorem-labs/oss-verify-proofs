(** * GzR.PAvailGL — list facts for gz_avail's read loop (HNE-3 R1;               , 2026-11-02)

    The [in] buffer during gz_load's loop is [lput d n acc]: [d] as gz_avail found it after moving the pending input,
    the bytes read so far ([acc]) at [n]. A read of [bs] into the slice at [n + |acc|] gives [lput d n (acc ++ bs)];
    the buffer splits into the part before the slice, the slice, and the rest. *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
Import ListNotations.
Open Scope Z_scope.

Lemma pgl_firstn_app_exact : forall {X} (l1 l2 : list X) k, k = length l1 -> firstn k (l1 ++ l2) = l1.
Proof. intros X l1 l2 k ->. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. apply app_nil_r. Qed.

Lemma pgl_skipn_app_ge : forall {X} (l1 l2 : list X) k, (length l1 <= k)%nat ->
  skipn k (l1 ++ l2) = skipn (k - length l1) l2.
Proof. intros X l1 l2 k H. rewrite skipn_app, skipn_all2 by lia. reflexivity. Qed.

Lemma lput_as : forall d n bs, 0 <= n ->
  lput d n bs = firstn (Z.to_nat n) d ++ bs ++ skipn (length bs) (skipn (Z.to_nat n) d).
Proof.
  intros d n bs Hn. unfold lput. rewrite skipn_skipn. do 3 f_equal. lia.
Qed.

(** A read appended to what came in before. *)
Lemma lput_app : forall d n acc bs, 0 <= n -> n + zlen acc + zlen bs <= zlen d ->
  lput (lput d n acc) (n + zlen acc) bs = lput d n (acc ++ bs).
Proof.
  intros d n acc bs Hn Hl. unfold zlen in *.
  rewrite (lput_as d n acc Hn). rewrite (lput_as d n (acc ++ bs) Hn).
  rewrite lput_as by lia.
  rewrite Z2Nat.inj_add by lia. rewrite Nat2Z.id.
  set (N := Z.to_nat n). set (P := firstn N d). set (Q := skipn N d).
  assert (LF : length P = N) by (subst P N; rewrite length_firstn; lia).
  assert (X1 : firstn (N + length acc) (P ++ acc ++ skipn (length acc) Q) = P ++ acc).
  { rewrite app_assoc. apply pgl_firstn_app_exact. rewrite length_app, LF. reflexivity. }
  assert (X2 : skipn (N + length acc) (P ++ acc ++ skipn (length acc) Q) = skipn (length acc) Q).
  { rewrite app_assoc, pgl_skipn_app_ge by (rewrite length_app, LF; lia).
    rewrite length_app, LF. replace (N + length acc - (N + length acc))%nat with 0%nat by lia. reflexivity. }
  rewrite X1, X2. rewrite skipn_skipn. rewrite length_app.
  replace (length bs + length acc)%nat with (length acc + length bs)%nat by lia.
  rewrite <- !app_assoc. reflexivity.
Qed.

(** The buffer as before / slice / after. *)
Lemma pgl_split3 : forall (X : list Z) a b, 0 <= a <= b -> b <= zlen X ->
  X = firstn (Z.to_nat a) X ++ lsub X a (b - a) ++ skipn (Z.to_nat b) X.
Proof.
  intros X a b Ha Hb. unfold lsub, zlen in *.
  transitivity (firstn (Z.to_nat a) X ++ skipn (Z.to_nat a) X); [symmetry; apply firstn_skipn|].
  f_equal.
  transitivity (firstn (Z.to_nat (b - a)) (skipn (Z.to_nat a) X) ++ skipn (Z.to_nat (b - a)) (skipn (Z.to_nat a) X));
    [symmetry; apply firstn_skipn|].
  f_equal. rewrite skipn_skipn. f_equal. lia.
Qed.

(** The slice of [lput d n acc] past [acc] is [d]'s. *)
Lemma pgl_lsub_lput : forall d n acc k, 0 <= n -> 0 <= k -> n + zlen acc + k <= zlen d ->
  lsub (lput d n acc) (n + zlen acc) k = lsub d (n + zlen acc) k.
Proof.
  intros d n acc k Hn Hk Hl. unfold lsub, lput, zlen in *.
  assert (LF : length (firstn (Z.to_nat n) d) = Z.to_nat n) by (rewrite length_firstn; lia).
  rewrite app_assoc. rewrite pgl_skipn_app_ge by (rewrite length_app, LF; lia).
  rewrite length_app, LF. rewrite Z2Nat.inj_add by lia. rewrite Nat2Z.id.
  replace (Z.to_nat n + length acc - (Z.to_nat n + length acc))%nat with 0%nat by lia. cbn [skipn].
  reflexivity.
Qed.

(** Reassembling after a write of [bs] at the front of the slice. *)
Lemma pgl_skipn_firstn_join : forall {T} (Y : list T) k j, (k <= j)%nat -> skipn k (firstn j Y) ++ skipn j Y = skipn k Y.
Proof.
  intros T Y k j H. rewrite skipn_firstn_comm.
  replace (skipn j Y) with (skipn (j - k) (skipn k Y)) by (rewrite skipn_skipn; f_equal; lia).
  apply firstn_skipn.
Qed.

Lemma pgl_join3 : forall (X bs : list Z) a b, 0 <= a <= b -> b <= zlen X -> zlen bs <= b - a ->
  firstn (Z.to_nat a) X ++ lput (lsub X a (b - a)) 0 bs ++ skipn (Z.to_nat b) X = lput X a bs.
Proof.
  intros X bs a b Ha Hb Hbs.
  rewrite (lput_as X a bs) by lia. rewrite (lput_as (lsub X a (b - a)) 0 bs) by lia.
  change (Z.to_nat 0) with 0%nat. cbn [firstn skipn app].
  rewrite <- !app_assoc. f_equal. f_equal.
  replace (skipn (Z.to_nat b) X) with (skipn (Z.to_nat (b - a)) (skipn (Z.to_nat a) X))
    by (rewrite skipn_skipn; f_equal; lia).
  unfold lsub. apply pgl_skipn_firstn_join. unfold zlen in *. lia.
Qed.
