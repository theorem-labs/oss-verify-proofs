(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZArmsC — MATCH's byte copy, step by step (pc-inflate,           ; Z1's S2)

    [match_copy] copies [copy] bytes one at a time, from the window or from the output already written.
    - [mc_nat]: the same copy as a structural recursion on the count.
    - [match_copy_mc]: [match_copy] with a count [1 <= n < 2^32] is [mc_nat n] (the count ends at 0).
    - [mc_nat_add]: [a] bytes then [b] bytes is [a + b] bytes.
    - [mc_nat_agree]: two outputs that agree everywhere still agree after the same copy, and the copy ends at the same
      place with the same source pointer. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsA.
Import ListNotations.
Local Open Scope Z_scope.

Definition mc_read (win ob : arr) (f : fromptr) : Z :=
  match f with FWin i => arr_get win i | FOut i => arr_get ob i end.

Fixpoint mc_nat (n : nat) (win ob : arr) (p : Z) (f : fromptr) : arr * Z * fromptr :=
  match n with
  | O => (ob, p, f)
  | S k => mc_nat k win (arr_set ob p (mc_read win ob f)) (p + 1) (from_succ f)
  end.

Lemma match_copy_step : forall win ob p f c, 0 < c < 2 ^ 32 ->
  match_copy win (ob, p, f, c) =
  if c - 1 =? 0 then (arr_set ob p (mc_read win ob f), p + 1, from_succ f, 0)
  else match_copy win (arr_set ob p (mc_read win ob f), p + 1, from_succ f, c - 1).
Proof.
  intros win ob p f c H. unfold match_copy at 1. rewrite loopZ_step by (cbn [snd]; lia). cbn [snd]. cbv zeta.
  rewrite ?wrap32_id by lia.
  destruct (Z.eqb_spec (c - 1) 0) as [E|E]; cbn [negb].
  - rewrite E. reflexivity.
  - reflexivity.
Qed.

Lemma match_copy_mc : forall k win ob p f, Z.of_nat (S k) < 2 ^ 32 ->
  match_copy win (ob, p, f, Z.of_nat (S k)) = (let '(ob', p', f') := mc_nat (S k) win ob p f in (ob', p', f', 0)).
Proof.
  induction k as [|k IH]; intros win ob p f Hk.
  - rewrite match_copy_step by lia. change (Z.of_nat 1 - 1 =? 0) with true. reflexivity.
  - rewrite match_copy_step by lia.
    replace (Z.of_nat (S (S k)) - 1) with (Z.of_nat (S k)) by lia.
    destruct (Z.eqb_spec (Z.of_nat (S k)) 0) as [E|E]; [lia|].
    rewrite IH by lia. reflexivity.
Qed.

Lemma mc_nat_add : forall a b win ob p f,
  mc_nat (a + b) win ob p f = let '(ob1, p1, f1) := mc_nat a win ob p f in mc_nat b win ob1 p1 f1.
Proof.
  induction a as [|a IH]; intros b win ob p f; [reflexivity|].
  cbn [Nat.add mc_nat]. rewrite IH. reflexivity.
Qed.

Lemma mc_nat_pos : forall n win ob p f, snd (fst (mc_nat n win ob p f)) = p + Z.of_nat n.
Proof.
  induction n as [|n IH]; intros win ob p f; cbn [mc_nat]; [cbn; lia|]. rewrite IH. lia.
Qed.

Fixpoint from_add (f : fromptr) (n : nat) : fromptr :=
  match n with O => f | S k => from_add (from_succ f) k end.

Lemma mc_nat_from : forall n win ob p f, snd (mc_nat n win ob p f) = from_add f n.
Proof. induction n as [|n IH]; intros win ob p f; cbn [mc_nat from_add]; [reflexivity | apply IH]. Qed.

Lemma mc_nat_len : forall n win ob p f, arr_len (fst (fst (mc_nat n win ob p f))) = arr_len ob.
Proof.
  induction n as [|n IH]; intros win ob p f; cbn [mc_nat]; [reflexivity|]. rewrite IH. apply arr_len_set.
Qed.

(** The same copy on two outputs that agree everywhere; every write is inside both arrays. *)
Lemma mc_nat_agree : forall n win ob1 ob2 p f,
  (forall i, arr_get ob1 i = arr_get ob2 i) -> 0 <= p ->
  p + Z.of_nat n <= arr_len ob1 -> p + Z.of_nat n <= arr_len ob2 ->
  (forall i, arr_get (fst (fst (mc_nat n win ob1 p f))) i = arr_get (fst (fst (mc_nat n win ob2 p f))) i).
Proof.
  induction n as [|n IH]; intros win ob1 ob2 p f Ha Hp L1 L2 i; cbn [mc_nat fst]; [apply Ha|].
  apply IH; [| lia | rewrite arr_len_set; lia | rewrite arr_len_set; lia].
  intros j. rewrite !arr_get_set_in by lia.
  destruct (Z.eqb p j); [|apply Ha].
  unfold mc_read. destruct f; [reflexivity | apply Ha].
Qed.
