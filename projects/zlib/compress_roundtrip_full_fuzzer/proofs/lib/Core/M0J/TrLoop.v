(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               copy of              md5                                 , module paths moved (                      ) *)
(* unit-d           , M0 inflate / route (A): the two models' generic loops (ZIface.iterZ / loopZ, Z/ against
   spec/zmodel) commute with any translation that commutes with the step and the default. *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr.
Open Scope Z_scope.

Definition trSum {A A' B B'} (f : A -> A') (g : B -> B') (x : A + B) : A' + B' :=
  match x with inl a => inl (f a) | inr b => inr (g b) end.

Lemma tr_iterK_pos : forall {A A' B B'} (f : A -> A') (g : B -> B') (step : A -> A + B) (step' : A' -> A' + B'),
  (forall a, trSum f g (step a) = step' (f a)) ->
  forall p a, trSum f g (ubsan_halts.Z.ZIface.iterK_pos p step a) = ubsan_halts.ZlibSpec.zmodel.ZIface.iterK_pos p step'
    (f a).
Proof.
  intros A A' B B' f g step step' HS. induction p as [p IH|p IH|]; intros a; cbn [ubsan_halts.Z.ZIface.iterK_pos
    ubsan_halts.ZlibSpec.zmodel.ZIface.iterK_pos].
  - rewrite <- HS. destruct (step a) as [a1|b]; cbn [trSum]; [|reflexivity].
    rewrite <- IH. destruct (ubsan_halts.Z.ZIface.iterK_pos p step a1) as [a2|b]; cbn [trSum]; [apply IH| reflexivity].
  - rewrite <- IH. destruct (ubsan_halts.Z.ZIface.iterK_pos p step a) as [a1|b]; cbn [trSum]; [apply IH| reflexivity].
  - apply HS.
Qed.

Lemma tr_iterZ : forall {A A' B B'} (f : A -> A') (g : B -> B') (step : A -> A + B) (step' : A' -> A' + B')
    (dflt : A -> B) (dflt' : A' -> B'),
  (forall a, trSum f g (step a) = step' (f a)) -> (forall a, g (dflt a) = dflt' (f a)) ->
  forall n a, g (ubsan_halts.Z.ZIface.iterZ n step dflt a) = ubsan_halts.ZlibSpec.zmodel.ZIface.iterZ n step' dflt' (f
    a).
Proof.
  intros A A' B B' f g step step' dflt dflt' HS HD n a. unfold ubsan_halts.Z.ZIface.iterZ,
    ubsan_halts.ZlibSpec.zmodel.ZIface.iterZ.
  destruct n as [|p|p]; [apply HD| |apply HD].
  rewrite <- (tr_iterK_pos f g step step' HS p a). destruct (ubsan_halts.Z.ZIface.iterK_pos p step a) as [a1|b]; cbn
    [trSum]; [apply HD| reflexivity].
Qed.

Lemma tr_loopZ : forall {A A'} (f : A -> A') (step : A -> bool * A) (step' : A' -> bool * A'),
  (forall a, fst (step' (f a)) = fst (step a) /\ snd (step' (f a)) = f (snd (step a))) ->
  forall n a, f (ubsan_halts.Z.ZIface.loopZ n step a) = ubsan_halts.ZlibSpec.zmodel.ZIface.loopZ n step' (f a).
Proof.
  intros A A' f step step' HS n a. unfold ubsan_halts.Z.ZIface.loopZ, ubsan_halts.ZlibSpec.zmodel.ZIface.loopZ.
  apply (tr_iterZ f f); [| reflexivity].
  intros a0. destruct (HS a0) as [E1 E2]. destruct (step a0) as [c a1] eqn:E. destruct (step' (f a0)) as [c' a1'].
  cbn [fst snd] in *. subst c' a1'. destruct c; reflexivity.
Qed.
