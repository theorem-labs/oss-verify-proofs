(* [comment removed for export]

 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** byte facts for the byte-object invariant (ArmSpec.di_bytes) *)
Lemma bytes_ok_skipn n l : bytes_ok l -> bytes_ok (skipn n l).
Proof. revert l. induction n as [|n IH]; intros [|x l] H; cbn; auto. inversion H; subst. apply IH. assumption. Qed.
Lemma bytes_ok_repeat n v : 0 <= v < 256 -> bytes_ok (repeat v n).
Proof. intros Hv. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst x. exact Hv. Qed.
Lemma bytes_ok_nthN (n : N) l d : bytes_ok l -> 0 <= d < 256 -> 0 <= nthN n l d < 256.
Proof. intros Hl Hd. rewrite nthN_nth. destruct (nth_in_or_default (N.to_nat n) l d) as [Hin| ->]; [exact (proj1 (Forall_forall _ _) Hl _ Hin)| exact Hd]. Qed.
Lemma bytes_ok_set_nthN (n : N) l v : bytes_ok l -> 0 <= v < 256 -> bytes_ok (set_nthN n l v).
Proof.
  intros Hl Hv. rewrite set_nthN_set_nth. revert Hl. generalize (N.to_nat n) as i. intros i. revert i.
  induction l as [|x l IH]; intros [|i] Hl; cbn; [constructor| constructor| |]; inversion Hl; subst; constructor; auto.
  apply IH. assumption.
Qed.
Lemma lxor_byte a b : 0 <= a < 256 -> 0 <= b < 256 -> 0 <= Z.lxor a b < 256.
Proof.
  intros Ha Hb. split; [apply Z.lxor_nonneg; lia|].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [E|NE]; [lia|].
  assert (Hl : Z.log2 (Z.lxor a b) <= Z.max (Z.log2 a) (Z.log2 b)) by (apply Z.log2_lxor; lia).
  assert (Z.log2 a < 8) by (destruct (Z.eq_dec a 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
  assert (Z.log2 b < 8) by (destruct (Z.eq_dec b 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
  change 256 with (2^8). apply Z.log2_lt_pow2; [pose proof (Z.lxor_nonneg a b); lia| lia].
Qed.
Lemma fill_byte_range x : 0 <= fill_byte x < 256.
Proof. rewrite fill_byte_spec. apply Z.mod_pos_bound. lia. Qed.
Lemma fill_bytes_ok : forall k x acc, bytes_ok acc -> bytes_ok (fst (fill_bytes k x acc)).
Proof.
  induction k as [|k IH]; intros x acc Hacc; cbn [fill_bytes fst].
  - unfold rev'. rewrite <- rev_alt. unfold bytes_ok. apply Forall_rev. exact Hacc.
  - apply IH. constructor; [apply fill_byte_range| exact Hacc].
Qed.

Lemma fill_bytes_len : forall k x acc, length (fst (fill_bytes k x acc)) = (k + length acc)%nat.
Proof.
  induction k as [|k IH]; intros x acc; cbn [fill_bytes fst].
  - unfold rev'. rewrite <- rev_alt, length_rev. reflexivity.
  - rewrite IH. cbn [length]. lia.
Qed.
