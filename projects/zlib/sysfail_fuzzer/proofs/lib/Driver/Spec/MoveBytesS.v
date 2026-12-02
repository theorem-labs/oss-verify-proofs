(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem MState Arr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope nat_scope.

Lemma mvb_firstn_add : forall {A} (l : list A) n m, firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof.
  intros A l n; revert l; induction n as [|n IH]; intros l m; [reflexivity|].
  destruct l as [|x l]; cbn; [rewrite firstn_nil; reflexivity | f_equal; apply IH].
Qed.

 
Definition mvf (bs : list byte) (d s k : nat) : list byte :=
  firstn d bs ++ firstn k (skipn s bs) ++ skipn (d + k) bs.
 
Definition mvb (bs : list byte) (d s n k : nat) : list byte :=
  firstn (d + (n - k)) bs ++ firstn k (skipn (s + (n - k)) bs) ++ skipn (d + n) bs.
Definition move_bytes (bs : list byte) (d s n : nat) : list byte := mvf bs d s n.

Lemma mvf_0 : forall bs d s, d <= length bs -> mvf bs d s 0 = bs.
Proof. intros bs d s H. unfold mvf. cbn [firstn app]. rewrite Nat.add_0_r. apply firstn_skipn. Qed.

Lemma mvf_length : forall bs d s k, d + k <= length bs -> s + k <= length bs -> length (mvf bs d s k) = length bs.
Proof. intros bs d s k H1 H2. unfold mvf. rewrite !length_app, !length_firstn, !length_skipn. lia. Qed.

Lemma mvb_length : forall bs d s n k, k <= n -> d + n <= length bs -> s + n <= length bs ->
  length (mvb bs d s n k) = length bs.
Proof. intros bs d s n k H0 H1 H2. unfold mvb. rewrite !length_app, !length_firstn, !length_skipn. lia. Qed.

Lemma mvb_0 : forall bs d s n, d + n <= length bs -> mvb bs d s n 0 = bs.
Proof. intros bs d s n H. unfold mvb. cbn [firstn app]. rewrite Nat.sub_0_r. apply firstn_skipn. Qed.

Lemma mvb_n : forall bs d s n, mvb bs d s n n = mvf bs d s n.
Proof. intros bs d s n. unfold mvb, mvf. rewrite Nat.sub_diag, !Nat.add_0_r. reflexivity. Qed.

 
Lemma mvf_step : forall bs d s k j, d + k + j <= length bs -> s + k + j <= length bs ->
  upd_bytes (mvf bs d s k) (d + k) (firstn j (skipn (s + k) bs)) = mvf bs d s (k + j).
Proof.
  intros bs d s k j H1 H2. unfold mvf.
  assert (E1 : skipn (d + k) bs = firstn j (skipn (d + k) bs) ++ skipn (d + k + j) bs).
  { rewrite <- (firstn_skipn j (skipn (d + k) bs)) at 1. rewrite skipn_skipn.
    replace (j + (d + k)) with (d + k + j) by lia. reflexivity. }
  rewrite E1, app_assoc.
  assert (LB : length (firstn j (skipn (s + k) bs)) = length (firstn j (skipn (d + k) bs)))
    by (rewrite !length_firstn, !length_skipn; lia).
  assert (LA : length (firstn d bs ++ firstn k (skipn s bs)) = d + k)
    by (rewrite length_app, !length_firstn, length_skipn; lia).
  pose proof (upd_bytes_mid (firstn d bs ++ firstn k (skipn s bs)) (firstn j (skipn (d + k) bs))
                (skipn (d + k + j) bs) (firstn j (skipn (s + k) bs)) LB) as E2.
  rewrite LA in E2. rewrite E2.
  rewrite (mvb_firstn_add (skipn s bs) k j), skipn_skipn.
  replace (k + s) with (s + k) by lia. replace (d + (k + j)) with (d + k + j) by lia.
  rewrite <- !app_assoc. reflexivity.
Qed.

 
Lemma mvb_step : forall bs d s n k j, k + j <= n -> d + n <= length bs -> s + n <= length bs ->
  upd_bytes (mvb bs d s n k) (d + (n - k - j)) (firstn j (skipn (s + (n - k - j)) bs)) = mvb bs d s n (k + j).
Proof.
  intros bs d s n k j Hk H1 H2. unfold mvb.
  assert (E1 : firstn (d + (n - k)) bs = firstn (d + (n - k - j)) bs ++ firstn j (skipn (d + (n - k - j)) bs))
    by (rewrite <- mvb_firstn_add; f_equal; lia).
  rewrite E1, <- app_assoc.
  assert (LB : length (firstn j (skipn (s + (n - k - j)) bs)) = length (firstn j (skipn (d + (n - k - j)) bs)))
    by (rewrite !length_firstn, !length_skipn; lia).
  assert (LA : length (firstn (d + (n - k - j)) bs) = d + (n - k - j)) by (rewrite length_firstn; lia).
  pose proof (upd_bytes_mid (firstn (d + (n - k - j)) bs) (firstn j (skipn (d + (n - k - j)) bs))
                (firstn k (skipn (s + (n - k)) bs) ++ skipn (d + n) bs) (firstn j (skipn (s + (n - k - j)) bs)) LB) as E2.
  rewrite LA in E2. rewrite E2.
  replace (n - (k + j)) with (n - k - j) by lia.
  rewrite (Nat.add_comm k j), (mvb_firstn_add (skipn (s + (n - k - j)) bs) j k), skipn_skipn.
  replace (j + (s + (n - k - j))) with (s + (n - k)) by lia.
  rewrite <- !app_assoc. reflexivity.
Qed.

 
Lemma mvf_skipn_src : forall bs d s k, d <= s -> d + k <= length bs -> s + k <= length bs ->
  skipn (s + k) (mvf bs d s k) = skipn (s + k) bs.
Proof.
  intros bs d s k H0 H1 H2. unfold mvf. rewrite app_assoc, skipn_app.
  rewrite (skipn_all2 (firstn d bs ++ firstn k (skipn s bs))) by (rewrite length_app, !length_firstn, length_skipn; lia).
  rewrite length_app, !length_firstn, length_skipn, skipn_skipn. cbn [app].
  f_equal. lia.
Qed.

Lemma mvb_firstn_skipn_app : forall {A} (X Y : list A) p j, p + j <= length X ->
  firstn j (skipn p (X ++ Y)) = firstn j (skipn p X).
Proof.
  intros A X Y p j H. rewrite skipn_app, firstn_app, length_skipn.
  replace (j - (length X - p)) with 0 by lia. cbn [firstn]. apply app_nil_r.
Qed.

Lemma mvb_firstn_skipn_firstn : forall {A} (l : list A) L p j, p + j <= L ->
  firstn j (skipn p (firstn L l)) = firstn j (skipn p l).
Proof.
  intros A l L p j H. rewrite skipn_firstn_comm, firstn_firstn.
  replace (Init.Nat.min j (L - p)) with j by lia. reflexivity.
Qed.

 
Lemma mvb_firstn_src : forall bs d s n k p j, s <= d -> k <= n -> p + j <= s + (n - k) ->
  d + n <= length bs -> s + n <= length bs ->
  firstn j (skipn p (mvb bs d s n k)) = firstn j (skipn p bs).
Proof.
  intros bs d s n k p j H0 Hk Hp H1 H2. unfold mvb.
  rewrite mvb_firstn_skipn_app by (rewrite length_firstn; lia).
  apply mvb_firstn_skipn_firstn. lia.
Qed.

 
Lemma mvb_firstn1 : forall (bs : list byte) p, p < length bs -> firstn 1 (skipn p bs) = [nth p bs (Z_to_bv 8 0)].
Proof.
  intros bs p H. revert bs H. induction p as [|p IH]; intros [|b bs] H; cbn in H |- *; try lia; [reflexivity|].
  apply IH. lia.
Qed.

 
Lemma mvb_lor_byte : forall (a R : Z), (0 <= a < 256)%Z -> Z.lor a (Z.shiftl R 8) = (a + 256 * R)%Z.
Proof.
  intros a R Ha.
  assert (D : Z.land a (Z.shiftl R 8) = 0%Z).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases i 8) as [Hi8|Hi8].
    - rewrite Z.shiftl_spec_low by lia. apply andb_false_r.
    - destruct (Z.eq_dec a 0) as [E|E]; [subst a; rewrite Z.bits_0; reflexivity|].
      rewrite (Z.bits_above_log2 a i); [reflexivity | lia |].
      assert (Z.log2 a < 8)%Z by (apply Z.log2_lt_pow2; lia). lia. }
  rewrite <- (Z.lxor_lor _ _ D), <- (Z.add_nocarry_lxor _ _ D), Z.shiftl_mul_pow2 by lia. lia.
Qed.

Lemma mvb_Z_to_le_bytes_of_bytes : forall bs, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b rest IH]; [reflexivity|].
  cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range _ b) as Hb. change (bv_modulus 8) with 256%Z in Hb.
  rewrite (mvb_lor_byte _ _ Hb). f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256%Z.
    rewrite (Z.mul_comm 256), Z.mod_add by lia. apply Z.mod_small. lia.
  - rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8)%Z with 256%Z.
    rewrite (Z.mul_comm 256), Z.div_add by lia. rewrite Z.div_small by lia. exact IH.
Qed.

Lemma mvb_le8_word : forall w, length w = 8 -> le8 (le_bytes_to_word w) = w.
Proof.
  intros w L. unfold le8, word_to_le_bytes, le_bytes_to_word.
  assert (Hn : (0 <= bytes_le_to_Z w)%Z).
  { clear L. induction w as [|c r IH]; cbn [bytes_le_to_Z]; [lia|].
    apply Z.lor_nonneg. split; [apply bv_unsigned_in_range|]. apply Z.shiftl_nonneg. exact IH. }
  assert (E : bytes_le_to_Z w = (bytes_le_to_Z w mod 2 ^ 64)%Z).
  { rewrite <- (mvb_Z_to_le_bytes_of_bytes w) at 1. rewrite L, bytes_le_to_Z_of_le_bytes by exact Hn. reflexivity. }
  assert (B : (0 <= bytes_le_to_Z w < 2 ^ 64)%Z) by (rewrite E; apply Z.mod_pos_bound; lia).
  rewrite unsigned_lit by exact B. rewrite <- L at 1. apply mvb_Z_to_le_bytes_of_bytes.
Qed.
