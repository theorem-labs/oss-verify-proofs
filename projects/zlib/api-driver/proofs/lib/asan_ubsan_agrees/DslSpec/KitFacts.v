(* [comment removed for export]


 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslLemmas.
Import -(notations) DslBytes DslState DslLemmas.
From Stdlib Require Import ZArith NArith List Lia Bool.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma lengthN_length {A} (l : list A) : lengthN l = N.of_nat (length l).
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [lengthN length]. rewrite IH. lia. Qed.

Lemma lsplitN_firstn_skipn {A} : forall (n : N) (l : list A),
  lsplitN n l = (firstn (N.to_nat n) l, skipn (N.to_nat n) l).
Proof.
  intros n l. revert n. induction l as [|x l IH]; intros n.
  - cbn. destruct (N.to_nat n); reflexivity.
  - cbn [lsplitN]. destruct (N.eqb_spec n 0) as [->|Hn].
    + reflexivity.
    + rewrite IH. replace (N.to_nat n) with (S (N.to_nat (N.pred n))) by lia. reflexivity.
Qed.

Lemma ltakeN_firstn {A} (n : N) (l : list A) : ltakeN n l = firstn (N.to_nat n) l.
Proof. unfold ltakeN. rewrite lsplitN_firstn_skipn. reflexivity. Qed.

Lemma ldropN_skipn {A} (n : N) (l : list A) : ldropN n l = skipn (N.to_nat n) l.
Proof. unfold ldropN. rewrite lsplitN_firstn_skipn. reflexivity. Qed.

Lemma nthN_nth {A} : forall (n : N) (l : list A) (d : A), nthN n l d = nth (N.to_nat n) l d.
Proof.
  intros n l. revert n. induction l as [|x l IH]; intros n d.
  - cbn. destruct (N.to_nat n); reflexivity.
  - cbn [nthN]. destruct (N.eqb_spec n 0) as [->|Hn]; [reflexivity|].
    rewrite IH. replace (N.to_nat n) with (S (N.to_nat (N.pred n))) by lia. reflexivity.
Qed.

Fixpoint set_nth {A} (i : nat) (l : list A) (v : A) : list A :=
  match l, i with
  | [], _ => []
  | _ :: t, O => v :: t
  | x :: t, S i' => x :: set_nth i' t v
  end.

Lemma set_nthN_set_nth {A} : forall (n : N) (l : list A) (v : A), set_nthN n l v = set_nth (N.to_nat n) l v.
Proof.
  intros n l. revert n. induction l as [|x l IH]; intros n v; [cbn; destruct (N.to_nat n); reflexivity|].
  cbn [set_nthN]. destruct (N.eqb_spec n 0) as [->|Hn]; [reflexivity|].
  rewrite IH. replace (N.to_nat n) with (S (N.to_nat (N.pred n))) by lia. reflexivity.
Qed.

Lemma length_set_nth {A} : forall (l : list A) i v, length (set_nth i l v) = length l.
Proof. induction l as [|x l IH]; intros [|i] v; cbn; auto. Qed.

Lemma length_set_nthN {A} (n : N) (l : list A) v : length (set_nthN n l v) = length l.
Proof. rewrite set_nthN_set_nth. apply length_set_nth. Qed.

Lemma nth_set_nth_same {A} : forall (l : list A) i v d, (i < length l)%nat -> nth i (set_nth i l v) d = v.
Proof. induction l as [|x l IH]; intros [|i] v d H; cbn in *; try lia; auto. apply IH. lia. Qed.

Lemma nth_set_nth_other {A} : forall (l : list A) i j v d, j <> i -> nth j (set_nth i l v) d = nth j l d.
Proof. induction l as [|x l IH]; intros [|i] [|j] v d H; cbn; auto; try congruence. Qed.

Lemma repeatN_aux_eq {A} : forall k (v : A) acc, repeatN_aux k v acc = repeat v k ++ acc.
Proof.
  induction k as [|k IH]; intros v acc; [reflexivity|]. cbn [repeatN_aux]. rewrite IH.
  change (v :: acc) with ([v] ++ acc). rewrite app_assoc. f_equal.
  clear. induction k as [|k IH]; [reflexivity|]. cbn. rewrite IH. reflexivity.
Qed.

Lemma repeatN_repeat {A} (n : N) (v : A) : repeatN n v = repeat v (N.to_nat n).
Proof. unfold repeatN. rewrite repeatN_aux_eq, app_nil_r. reflexivity. Qed.

Lemma length_ltakeN_le {A} (n : N) (l : list A) : (length (ltakeN n l) <= N.to_nat n)%nat.
Proof. rewrite ltakeN_firstn. apply firstn_le_length. Qed.

Lemma length_ltakeN_le' {A} (n : N) (l : list A) : (length (ltakeN n l) <= length l)%nat.
Proof. rewrite ltakeN_firstn, length_firstn. lia. Qed.

(* ------------------------------------------------------------------------- *)
(** ** Byte ranges of the kit's renderers (every VM line is a list of bytes in [0,256)); the digest stays below 2^64   *)
(* ------------------------------------------------------------------------- *)
From Stdlib Require Import Strings.String Strings.Ascii.

Definition bytes_ok (l : list Z) : Prop := Forall (fun b => 0 <= b < 256) l.

Lemma bytes_ok_nil : bytes_ok [].  Proof. constructor. Qed.
Lemma bytes_ok_cons b l : 0 <= b < 256 -> bytes_ok l -> bytes_ok (b :: l).  Proof. intros; constructor; auto. Qed.
Lemma bytes_ok_app a b : bytes_ok a -> bytes_ok b -> bytes_ok (a ++ b).  Proof. intros; apply Forall_app; auto. Qed.
Lemma bytes_ok_firstn n l : bytes_ok l -> bytes_ok (firstn n l).
Proof.
  intros Hl. revert n. induction Hl as [|x l Hx Hl IH]; intros [|n]; cbn; try constructor; auto. apply IH.
Qed.
Lemma bytes_ok_ltakeN n l : bytes_ok l -> bytes_ok (ltakeN n l).
Proof. rewrite ltakeN_firstn. apply bytes_ok_firstn. Qed.

Lemma bytes_ok_s : forall str, bytes_ok (s str).
Proof.
  induction str as [|c str IH]; cbn [s]; [constructor|]. constructor; [| exact IH].
  pose proof (N_ascii_bounded c). lia.
Qed.

Lemma bytes_ok_udigits_aux : forall fuel v, bytes_ok (udigits_aux v fuel).
Proof.
  induction fuel as [|f IH]; intros v; cbn [udigits_aux]; [constructor|]. destruct (v =? 0); [constructor|].
  apply bytes_ok_app; [apply IH|]. constructor; [| constructor].
  pose proof (Z.mod_pos_bound v 10). lia.
Qed.
Lemma bytes_ok_udecZ : forall v, bytes_ok (udecZ v).
Proof. intros v. unfold udecZ. destruct (v =? 0); [constructor; [lia| constructor]| apply bytes_ok_udigits_aux]. Qed.
Lemma bytes_ok_sdecZ : forall v, bytes_ok (sdecZ v).
Proof. intros v. unfold sdecZ. destruct (Z.ltb_spec v 0); [| apply bytes_ok_udecZ]. constructor; [lia| apply bytes_ok_udecZ]. Qed.
Lemma bytes_ok_udecN : forall n, bytes_ok (udecN n).
Proof. intros n. unfold udecN. apply bytes_ok_udecZ. Qed.

Create HintDb bytes.
#[export] Hint Resolve bytes_ok_nil bytes_ok_cons bytes_ok_app bytes_ok_s bytes_ok_udecZ bytes_ok_sdecZ bytes_ok_udecN bytes_ok_ltakeN bytes_ok_firstn : bytes.

Lemma hexdigit_range : forall d, 0 <= d < 16 -> 0 <= hexdigit d < 256.
Proof. intros d Hd. unfold hexdigit. destruct (Z.ltb_spec d 10); lia. Qed.
Lemma land15_range : forall v, 0 <= Z.land v 15 < 16.
Proof. intros v. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma bytes_ok_hex_aux : forall k v acc, bytes_ok acc -> bytes_ok (hex_aux k v acc).
Proof.
  induction k as [|k IH]; intros v acc Hacc; cbn [hex_aux]; [exact Hacc|]. apply IH. constructor; [| exact Hacc].
  apply hexdigit_range. apply land15_range.
Qed.
Lemma bytes_ok_hex16 : forall v, bytes_ok (hex16 v).
Proof. intros v. unfold hex16. apply bytes_ok_hex_aux. constructor. Qed.
#[export] Hint Resolve bytes_ok_hex16 : bytes.

Lemma m64_range : forall x, 0 <= m64 x < 2^64.
Proof. intros x. unfold m64, ones64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma m32_range : forall x, 0 <= m32 x < 2^32.
Proof. intros x. unfold m32, ones32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma fnv_step_range : forall h b, 0 <= fnv_step h b < 2^64.
Proof. intros h b. unfold fnv_step. apply m64_range. Qed.
Lemma fnv_fold_range : forall l h, 0 <= h < 2^64 -> 0 <= fnv_fold h l < 2^64.
Proof. induction l as [|b l IH]; intros h Hh; cbn; [exact Hh|]. apply IH. apply fnv_step_range. Qed.

(** the rng state stays a 64-bit word *)
Lemma lxor_u64 : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> 0 <= Z.lxor a b < 2^64.
Proof.
  intros a b Ha Hb. split; [apply Z.lxor_nonneg; lia|].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [E|NE]; [lia|].
  assert (Hl : Z.log2 (Z.lxor a b) <= Z.max (Z.log2 a) (Z.log2 b)) by (apply Z.log2_lxor; lia).
  assert (Z.log2 a < 64) by (destruct (Z.eq_dec a 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
  assert (Z.log2 b < 64) by (destruct (Z.eq_dec b 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
  apply Z.log2_lt_pow2; [pose proof (Z.lxor_nonneg a b); lia| lia].
Qed.
Lemma shr64_range : forall x k, 0 <= x < 2^64 -> 0 <= k -> 0 <= shr64 x k < 2^64.
Proof.
  intros x k Hx Hk. unfold shr64. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk).
  split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; [lia| nia]].
Qed.
Lemma xorshift_next_range : forall x, 0 <= x < 2^64 -> 0 <= xorshift_next x < 2^64.
Proof.
  intros x Hx. unfold xorshift_next.
  apply lxor_u64; [apply lxor_u64; [apply lxor_u64; [exact Hx| apply shr64_range; lia]| unfold shl64; apply m64_range]|].
  apply shr64_range; [| lia]. apply lxor_u64; [apply lxor_u64; [exact Hx| apply shr64_range; lia]| unfold shl64; apply m64_range].
Qed.
Lemma fill_bytes_rng : forall k x acc, 0 <= x < 2^64 -> 0 <= snd (fill_bytes k x acc) < 2^64.
Proof.
  induction k as [|k IH]; intros x acc Hx; cbn [fill_bytes snd]; [exact Hx|]. apply IH. apply xorshift_next_range. exact Hx.
Qed.

