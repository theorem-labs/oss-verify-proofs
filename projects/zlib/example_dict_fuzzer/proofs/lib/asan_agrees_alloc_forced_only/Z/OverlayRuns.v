(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayHuff1.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayBlock.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint zr (L : Z -> Z) (i : Z) (n : nat) (cur : Z) : list Z :=
  match n with
  | O => if cur =? 0 then [] else [cur]
  | S k => if L i =? 0 then zr L (i + 1) k (cur + 1)
           else (if cur =? 0 then [] else [cur]) ++ zr L (i + 1) k 0
  end.

Lemma zruns_go_lsum : forall f L n i cur acc, lsum f (zruns_go L i n cur acc) = lsum f acc + lsum f (zr L i n cur).
Proof.
  intros f L. induction n as [|n IH]; intros i cur acc; cbn [zruns_go zr].
  - destruct (cur =? 0); cbn; lia.
  - destruct (L i =? 0); [apply IH|]. rewrite IH, lsum_app. destruct (cur =? 0); cbn; lia.
Qed.

Lemma zruns_lsum : forall f L lo n, lsum f (zruns L lo n) = lsum f (zr L lo n 0).
Proof. intros. unfold zruns. rewrite zruns_go_lsum. cbn. lia. Qed.

Lemma zr_nonzero : forall L m i cur, L i <> 0 -> zr L i (S m) cur = (if cur =? 0 then [] else [cur]) ++ zr L (i + 1) m 0.
Proof. intros L m i cur H. cbn [zr]. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

Lemma zr_end : forall L i cur, zr L i 0 cur = (if cur =? 0 then [] else [cur]).
Proof. reflexivity. Qed.

Lemma zr_sum : forall L n i cur, 0 <= cur ->
  lsum (fun r => r) (zr L i n cur) = cur + zsum (fun j => zind (L j =? 0)) i n.
Proof.
  intros L. induction n as [|n IH]; intros i cur Hc; cbn [zr].
  - cbn [zsum]. destruct (Z.eqb_spec cur 0); cbn; lia.
  - rewrite zsum_shift. cbv beta. destruct (Z.eqb_spec (L i) 0); cbn [zind].
    + rewrite IH by lia. lia.
    + rewrite lsum_app, IH by lia. destruct (Z.eqb_spec cur 0); cbn; lia.
Qed.

Lemma zr_length : forall L n i cur, 0 <= cur ->
  Z.of_nat (length (zr L i n cur)) <= zsum (fun j => zind (negb (L j =? 0))) i n + 1.
Proof.
  intros L. induction n as [|n IH]; intros i cur Hc; cbn [zr].
  - cbn [zsum]. destruct (cur =? 0); cbn; lia.
  - rewrite zsum_shift. cbv beta. destruct (Z.eqb_spec (L i) 0); cbn [negb zind].
    + pose proof (IH (i + 1) (cur + 1) ltac:(lia)). lia.
    + rewrite length_app, Nat2Z.inj_add. pose proof (IH (i + 1) 0 ltac:(lia)).
      destruct (cur =? 0); cbn [length Z.of_nat Pos.of_succ_nat]; lia.
Qed.

Lemma zr_split : forall f L a b i cur, L (i + Z.of_nat a) <> 0 ->
  lsum f (zr L i (a + S b) cur) = lsum f (zr L i a cur) + lsum f (zr L (i + Z.of_nat a + 1) b 0).
Proof.
  intros f L. induction a as [|a IH]; intros b i cur Hnz.
  - cbn [Nat.add]. rewrite Z.add_0_r in Hnz |- *. rewrite zr_nonzero, lsum_app, zr_end by exact Hnz. reflexivity.
  - cbn [Nat.add zr]. destruct (L i =? 0).
    + rewrite (IH b (i + 1) (cur + 1)) by (replace (i + 1 + Z.of_nat a) with (i + Z.of_nat (S a)) by lia; exact Hnz).
      f_equal. f_equal. f_equal. lia.
    + rewrite !lsum_app, (IH b (i + 1) 0) by (replace (i + 1 + Z.of_nat a) with (i + Z.of_nat (S a)) by lia; exact Hnz).
      replace (i + 1 + Z.of_nat a + 1) with (i + Z.of_nat (S a) + 1) by lia. lia.
Qed.

Lemma zruns_sum : forall L lo n, lsum (fun r => r) (zruns L lo n) = zsum (fun j => zind (L j =? 0)) lo n.
Proof. intros. rewrite zruns_lsum, zr_sum by lia. lia. Qed.

Lemma zruns_pos : forall L lo n r, In r (zruns L lo n) -> 1 <= r <= Z.of_nat n.
Proof.
  intros L lo n r Hr. unfold zruns in Hr.
  assert (G : forall m i cur acc B, 0 <= cur -> cur + Z.of_nat m <= B -> (forall x, In x acc -> 1 <= x <= B) ->
             forall x, In x (zruns_go L i m cur acc) -> 1 <= x <= B).
  { induction m as [|m IH]; intros i cur acc B Hc HB Hacc x Hx; cbn [zruns_go] in Hx.
    - destruct (Z.eqb_spec cur 0); [exact (Hacc x Hx)|]. destruct Hx as [<-|Hx]; [lia | exact (Hacc x Hx)].
    - destruct (L i =? 0).
      + exact (IH (i + 1) (cur + 1) acc B ltac:(lia) ltac:(lia) Hacc x Hx).
      + apply (IH (i + 1) 0 (if cur =? 0 then acc else cur :: acc) B ltac:(lia) ltac:(lia)); [| exact Hx].
        intros y Hy. destruct (Z.eqb_spec cur 0); [exact (Hacc y Hy)|]. destruct Hy as [<-|Hy]; [lia | exact (Hacc y Hy)]. }
  exact (G n lo 0 [] (Z.of_nat n) ltac:(lia) ltac:(lia) ltac:(intros x Hx; destruct Hx) r Hr).
Qed.

Lemma zruns_length : forall L lo n, Z.of_nat (length (zruns L lo n)) <= zsum (fun j => zind (negb (L j =? 0))) lo n + 1.
Proof.
  intros. pose proof (zr_length L n lo 0 ltac:(lia)).
  assert (E : forall l, Z.of_nat (length l) = lsum (fun _ => 1) l) by (induction l; cbn [length lsum]; lia).
  rewrite E, zruns_lsum, <- E. exact H.
Qed.

Lemma zruns_split : forall f L lo a b, L (lo + Z.of_nat a) <> 0 ->
  lsum f (zruns L lo (a + S b)) = lsum f (zruns L lo a) + lsum f (zruns L (lo + Z.of_nat a + 1) b).
Proof. intros. rewrite !zruns_lsum. apply zr_split. exact H. Qed.

