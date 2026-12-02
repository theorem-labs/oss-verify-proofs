(* SPDX-License-Identifier: MIT *)
(** * GzC3.GzVLists — byte-list facts for gzvprintf's writes into [in] (c3)

    GzDefs' [lput] / [lsub] / [lset1] around the window [nx, nx + sz) of [in] that vsnprintf fills, and byte
    arrays ([Lib.Arr.u8arr]) split and joined at a point. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Mem Cells Step Arr Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
Import ListNotations.
Local Open Scope Z_scope.

Lemma zlen_app_c3 : forall {A} (l1 l2 : list A), zlen (l1 ++ l2) = zlen l1 + zlen l2.
Proof. intros. unfold zlen. rewrite length_app. lia. Qed.

Lemma zlen_firstn_c3 : forall {A} (l : list A) n, 0 <= n <= zlen l -> zlen (firstn (Z.to_nat n) l) = n.
Proof. intros A l n H. unfold zlen in *. rewrite length_firstn. lia. Qed.

Lemma zlen_skipn_c3 : forall {A} (l : list A) n, 0 <= n <= zlen l -> zlen (skipn (Z.to_nat n) l) = zlen l - n.
Proof. intros A l n H. unfold zlen in *. rewrite length_skipn. lia. Qed.

Lemma zlen_lsub_c3 : forall (l : list Z) off n, 0 <= off -> 0 <= n -> off + n <= zlen l -> zlen (lsub l off n) = n.
Proof. intros l off n H1 H2 H3. unfold lsub, zlen in *. rewrite length_firstn, length_skipn. lia. Qed.

Lemma zlen_lput_c3 : forall (l bs : list Z) off, 0 <= off -> off + zlen bs <= zlen l -> zlen (lput l off bs) = zlen l.
Proof.
  intros l bs off H1 H2. unfold lput, zlen in *. rewrite !length_app, length_firstn, length_skipn. lia.
Qed.

(** A list as the part before [nx], the window [nx, nx + sz), and the part after. *)
Lemma split3_c3 : forall (l : list Z) nx sz, 0 <= nx -> 0 <= sz -> nx + sz <= zlen l ->
  l = firstn (Z.to_nat nx) l ++ lsub l nx sz ++ skipn (Z.to_nat (nx + sz)) l.
Proof.
  intros l nx sz H1 H2 H3. unfold lsub. rewrite <- (firstn_skipn (Z.to_nat nx) l) at 1. f_equal.
  rewrite <- (firstn_skipn (Z.to_nat sz) (skipn (Z.to_nat nx) l)) at 1. f_equal.
  rewrite skipn_skipn. f_equal. lia.
Qed.

(** [lput] into the window is [lput] at 0 into the window. *)
Lemma lput_window_c3 : forall (l X : list Z) nx sz, 0 <= nx -> 0 <= sz -> nx + sz <= zlen l -> zlen X <= sz ->
  lput l nx X = firstn (Z.to_nat nx) l ++ lput (lsub l nx sz) 0 X ++ skipn (Z.to_nat (nx + sz)) l.
Proof.
  intros l X nx sz H1 H2 H3 H4. unfold lput, lsub. unfold zlen in *.
  cbn [Z.to_nat firstn]. rewrite app_nil_l, Nat.add_0_l.
  rewrite <- !app_assoc. f_equal. f_equal.
  set (L := skipn (Z.to_nat nx) l).
  assert (LL : length L = (length l - Z.to_nat nx)%nat) by (unfold L; apply length_skipn).
  assert (EL : skipn (Z.to_nat nx + length X) l = skipn (length X) L)
    by (unfold L; rewrite skipn_skipn; f_equal; lia).
  rewrite EL. rewrite <- (firstn_skipn (Z.to_nat sz) L) at 1.
  rewrite skipn_app, length_firstn.
  replace (length X - Init.Nat.min (Z.to_nat sz) (length L))%nat with 0%nat by lia.
  rewrite skipn_O. f_equal. unfold L. rewrite skipn_skipn. f_equal. lia.
Qed.

(** Setting a byte at [nx] does not matter to a [lput] at [nx] that covers it. *)
Lemma lput_lset1_c3 : forall (l X : list Z) nx b, 0 <= nx < zlen l -> 1 <= zlen X ->
  lput (lset1 l nx b) nx X = lput l nx X.
Proof.
  intros l X nx b H1 H2. unfold lset1, lput, zlen in *. cbn [length].
  assert (Lf : length (firstn (Z.to_nat nx) l) = Z.to_nat nx) by (rewrite length_firstn; lia).
  f_equal.
  - rewrite firstn_app, Lf, Nat.sub_diag, firstn_O, app_nil_r, firstn_firstn. f_equal. lia.
  - f_equal. rewrite skipn_app, Lf. rewrite skipn_all2 by lia. rewrite app_nil_l.
    rewrite skipn_app. cbn [length]. rewrite skipn_all2 by (cbn [length]; lia). rewrite app_nil_l.
    rewrite skipn_skipn. f_equal. lia.
Qed.

(** One byte set, as the list around it. *)
Lemma lset1_split_c3 : forall (l : list Z) k b, 0 <= k < zlen l ->
  lset1 l k b = firstn (Z.to_nat k) l ++ [b] ++ skipn (Z.to_nat (k + 1)) l.
Proof.
  intros l k b H. unfold lset1, lput. cbn [length]. f_equal. f_equal. f_equal. lia.
Qed.

(** The window as its first [sz - 1] bytes and its last. *)
Lemma lsub_last_c3 : forall (l : list Z) nx sz, 0 <= nx -> 1 <= sz -> nx + sz <= zlen l ->
  lsub l nx sz = lsub l nx (sz - 1) ++ lsub l (nx + sz - 1) 1.
Proof.
  intros l nx sz H1 H2 H3. unfold lsub, zlen in *.
  replace (Z.to_nat sz) with (Z.to_nat (sz - 1) + 1)%nat by lia.
  rewrite <- (firstn_skipn (Z.to_nat (sz - 1)) (skipn (Z.to_nat nx) l)) at 1.
  rewrite firstn_app, firstn_firstn, length_firstn, length_skipn.
  replace (Init.Nat.min (Z.to_nat (sz - 1) + 1) (Z.to_nat (sz - 1))) with (Z.to_nat (sz - 1)) by lia.
  replace (Z.to_nat (sz - 1) + 1 - Init.Nat.min (Z.to_nat (sz - 1)) (length l - Z.to_nat nx))%nat with 1%nat by lia.
  f_equal. rewrite skipn_skipn. f_equal. f_equal. lia.
Qed.

(** A list in four: before the window, the window but its last byte, that byte, after the window. *)
Lemma split4_c3 : forall (l : list Z) nx sz, 0 <= nx -> 1 <= sz -> nx + sz <= zlen l ->
  l = firstn (Z.to_nat nx) l ++ lsub l nx (sz - 1) ++ lsub l (nx + sz - 1) 1 ++ skipn (Z.to_nat (nx + sz)) l.
Proof.
  intros l nx sz H1 H2 H3. rewrite (split3_c3 l nx sz) at 1 by lia. rewrite (lsub_last_c3 l nx sz) by lia.
  rewrite <- !app_assoc. reflexivity.
Qed.

Lemma zlen_lset1_c3 : forall (l : list Z) k b, 0 <= k < zlen l -> zlen (lset1 l k b) = zlen l.
Proof. intros l k b H. unfold lset1. apply zlen_lput_c3; [lia | unfold zlen in *; cbn [length]; lia]. Qed.

(** A byte set at [k] leaves what lies before [k] and after it. *)
Lemma firstn_lset1_far_c3 : forall (l : list Z) k b n, 0 <= k < zlen l -> (n <= Z.to_nat k)%nat ->
  firstn n (lset1 l k b) = firstn n l.
Proof.
  intros l k b n H1 H2. rewrite lset1_split_c3 by lia. unfold zlen in H1.
  rewrite firstn_app, length_firstn. replace (n - Init.Nat.min (Z.to_nat k) (length l))%nat with 0%nat by lia.
  rewrite firstn_O, app_nil_r, firstn_firstn. f_equal. lia.
Qed.

Lemma skipn_lset1_far_c3 : forall (l : list Z) k b n, 0 <= k < zlen l -> (Z.to_nat k < n)%nat ->
  skipn n (lset1 l k b) = skipn n l.
Proof.
  intros l k b n H1 H2. rewrite lset1_split_c3 by lia. unfold zlen in H1.
  rewrite skipn_app, length_firstn. rewrite skipn_all2 by (rewrite length_firstn; lia). rewrite app_nil_l.
  rewrite skipn_app. cbn [length]. rewrite skipn_all2 by (cbn [length]; lia). rewrite app_nil_l.
  rewrite skipn_skipn. f_equal. lia.
Qed.

(** The window after its last byte is set. *)
Lemma lsub_lset1_last_c3 : forall (l : list Z) nx sz b, 0 <= nx -> 1 <= sz -> nx + sz <= zlen l ->
  lsub (lset1 l (nx + sz - 1) b) nx sz = lsub l nx (sz - 1) ++ [b].
Proof.
  intros l nx sz b H1 H2 H3.
  rewrite (lsub_last_c3 (lset1 l (nx + sz - 1) b) nx sz) by (try rewrite zlen_lset1_c3; lia).
  f_equal.
  - unfold lsub. rewrite lset1_split_c3 by lia. unfold zlen in H3.
    rewrite skipn_app, length_firstn.
    replace (Z.to_nat nx - Init.Nat.min (Z.to_nat (nx + sz - 1)) (length l))%nat with 0%nat by lia.
    rewrite skipn_O. rewrite firstn_app, length_skipn, length_firstn.
    replace (Z.to_nat (sz - 1) - (Init.Nat.min (Z.to_nat (nx + sz - 1)) (length l) - Z.to_nat nx))%nat with 0%nat by lia.
    rewrite firstn_O, app_nil_r. rewrite skipn_firstn_comm. rewrite firstn_firstn. f_equal. lia.
  - unfold lsub. rewrite lset1_split_c3 by lia. unfold zlen in H3.
    rewrite skipn_app, length_firstn. rewrite skipn_all2 by (rewrite length_firstn; lia). rewrite app_nil_l.
    replace (Z.to_nat (nx + sz - 1) - Init.Nat.min (Z.to_nat (nx + sz - 1)) (length l))%nat with 0%nat by lia.
    rewrite skipn_O. reflexivity.
Qed.

(** The model's [in] after vsnprintf: before the window, the window [lput] at 0, after the window. *)
Lemma inb2_split_c3 : forall (data X : list Z) nx sz, 0 <= nx -> 1 <= sz -> nx + sz <= zlen data -> 1 <= zlen X <= sz ->
  lput (lset1 (lset1 data (nx + sz - 1) 0) nx 0) nx X
  = firstn (Z.to_nat nx) data ++ lput (lsub data nx (sz - 1) ++ [0]) 0 X ++ skipn (Z.to_nat (nx + sz)) data.
Proof.
  intros data X nx sz H1 H2 H3 H4.
  assert (Z1 : zlen (lset1 data (nx + sz - 1) 0) = zlen data) by (apply zlen_lset1_c3; lia).
  rewrite lput_lset1_c3 by lia.
  rewrite (lput_window_c3 (lset1 data (nx + sz - 1) 0) X nx sz) by lia.
  rewrite firstn_lset1_far_c3 by lia. rewrite skipn_lset1_far_c3 by lia.
  rewrite lsub_lset1_last_c3 by lia. reflexivity.
Qed.

Lemma skipn_cons_nth_c3 : forall (l : list Z) n, (n < length l)%nat -> skipn n l = nth n l 0 :: skipn (S n) l.
Proof. induction l as [|a l IH]; intros n H; cbn in H; [lia|]. destruct n as [|n]; [reflexivity|]. cbn. apply IH. lia. Qed.

Lemma lsub1_c3 : forall (l : list Z) k, 0 <= k < zlen l -> lsub l k 1 = [lget l k].
Proof. intros l k H. unfold lsub, lget, zlen in *. rewrite skipn_cons_nth_c3 by lia. reflexivity. Qed.

Lemma lget_app_l_c3 : forall (l1 l2 : list Z) i, 0 <= i < zlen l1 -> lget (l1 ++ l2) i = lget l1 i.
Proof. intros l1 l2 i H. unfold lget, zlen in *. apply app_nth1. lia. Qed.

Lemma lget_app_r_c3 : forall (l1 l2 : list Z) i, zlen l1 <= i -> lget (l1 ++ l2) i = lget l2 (i - zlen l1).
Proof. intros l1 l2 i H. unfold lget, zlen in *. rewrite app_nth2 by lia. f_equal. lia. Qed.

Lemma lget_skipn_c3 : forall (l : list Z) k i, 0 <= k -> 0 <= i -> lget (skipn (Z.to_nat k) l) i = lget l (k + i).
Proof. intros l k i H1 H2. unfold lget. rewrite nth_skipn. f_equal. lia. Qed.

Lemma lget_last_c3 : forall (l : list Z) b, lget (l ++ [b]) (zlen l) = b.
Proof. intros l b. unfold lget, zlen. rewrite Nat2Z.id, app_nth2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.

(** The last byte of a window [lput] at 0: the text's, if it fills the window, else the window's own. *)
Lemma win_last_c3 : forall (B X : list Z) n, zlen B = n -> 1 <= n -> lget B (n - 1) = 0 -> zlen X <= n ->
  (zlen X = n -> lget X (n - 1) = 0) -> lget (lput B 0 X) (n - 1) = 0.
Proof.
  intros B X n LB Hn HB LX HX. unfold lput. change (Z.to_nat 0) with 0%nat. rewrite firstn_O, Nat.add_0_l. cbn [app].
  destruct (Z.eq_dec (zlen X) n) as [E|E].
  - rewrite lget_app_l_c3 by lia. apply HX. exact E.
  - rewrite lget_app_r_c3 by lia. replace (length X) with (Z.to_nat (zlen X)) by (unfold zlen; lia).
    rewrite lget_skipn_c3 by (unfold zlen in *; lia). replace (zlen X + (n - 1 - zlen X)) with (n - 1) by lia.
    exact HB.
Qed.

Lemma gz_bytes_app_c3 : forall l1 l2, gz_bytes (l1 ++ l2) = gz_bytes l1 ++ gz_bytes l2.
Proof. intros. unfold gz_bytes. apply map_app. Qed.

Lemma gz_bytes_length_c3 : forall l, length (gz_bytes l) = length l.
Proof. intros. unfold gz_bytes. apply length_map. Qed.

Section U8.
Variable segs : list Segment.

(** A byte array split at a point, and joined. *)
Lemma u8arr_app_c3 : forall m A l1 l2,
  u8arr segs m A (l1 ++ l2) <-> u8arr segs m A l1 /\ u8arr segs m (A + Z.of_nat (length l1)) l2.
Proof.
  intros m A l1 l2. unfold u8arr. rewrite bytes_at_app, length_app. unfold wr_at. split.
  - intros [[B1 B2] (W1 & W2 & W3)]. split; split; try assumption.
    + split; [lia|]. split; [lia|]. intros i Hi. apply W3. lia.
    + split; [lia|]. split; [lia|]. intros i Hi. rewrite <- Z.add_assoc. apply W3. lia.
  - intros [[B1 (W1 & W2 & W3)] [B2 (W4 & W5 & W6)]]. split; [split; assumption|].
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_le_dec i (Z.of_nat (length l1))) as [Hl|Hr]; [apply W3; lia|].
    replace (A + i) with (A + Z.of_nat (length l1) + (i - Z.of_nat (length l1))) by lia. apply W6. lia.
Qed.
End U8.
