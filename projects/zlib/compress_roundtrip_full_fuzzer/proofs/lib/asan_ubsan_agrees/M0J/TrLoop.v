(*               copy of              md5                                 , module paths moved (                      ) *)
(* unit-d           , M0 inflate / route (A): the two models' generic loops (ZIface.iterZ / loopZ, Z/ against
   spec/zmodel) commute with any translation that commutes with the step and the default. *)

From Stdlib Require Import ZArith List Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr.
Open Scope Z_scope.

Definition trSum {A A' B B'} (f : A -> A') (g : B -> B') (x : A + B) : A' + B' :=
  match x with inl a => inl (f a) | inr b => inr (g b) end.

Lemma tr_iterK_pos : forall {A A' B B'} (f : A -> A') (g : B -> B') (step : A -> A + B) (step' : A' -> A' + B'),
  (forall a, trSum f g (step a) = step' (f a)) ->
  forall p a, trSum f g (ZI.iterK_pos p step a) = SI.iterK_pos p step' (f a).
Proof.
  intros A A' B B' f g step step' HS. induction p as [p IH|p IH|]; intros a; cbn [ZI.iterK_pos SI.iterK_pos].
  - rewrite <- HS. destruct (step a) as [a1|b]; cbn [trSum]; [|reflexivity].
    rewrite <- IH. destruct (ZI.iterK_pos p step a1) as [a2|b]; cbn [trSum]; [apply IH| reflexivity].
  - rewrite <- IH. destruct (ZI.iterK_pos p step a) as [a1|b]; cbn [trSum]; [apply IH| reflexivity].
  - apply HS.
Qed.

Lemma tr_iterZ : forall {A A' B B'} (f : A -> A') (g : B -> B') (step : A -> A + B) (step' : A' -> A' + B')
    (dflt : A -> B) (dflt' : A' -> B'),
  (forall a, trSum f g (step a) = step' (f a)) -> (forall a, g (dflt a) = dflt' (f a)) ->
  forall n a, g (ZI.iterZ n step dflt a) = SI.iterZ n step' dflt' (f a).
Proof.
  intros A A' B B' f g step step' dflt dflt' HS HD n a. unfold ZI.iterZ, SI.iterZ.
  destruct n as [|p|p]; [apply HD| |apply HD].
  rewrite <- (tr_iterK_pos f g step step' HS p a). destruct (ZI.iterK_pos p step a) as [a1|b]; cbn [trSum]; [apply HD| reflexivity].
Qed.

Lemma tr_loopZ : forall {A A'} (f : A -> A') (step : A -> bool * A) (step' : A' -> bool * A'),
  (forall a, fst (step' (f a)) = fst (step a) /\ snd (step' (f a)) = f (snd (step a))) ->
  forall n a, f (ZI.loopZ n step a) = SI.loopZ n step' (f a).
Proof.
  intros A A' f step step' HS n a. unfold ZI.loopZ, SI.loopZ.
  apply (tr_iterZ f f); [| reflexivity].
  intros a0. destruct (HS a0) as [E1 E2]. destruct (step a0) as [c a1] eqn:E. destruct (step' (f a0)) as [c' a1'].
  cbn [fst snd] in *. subst c' a1'. destruct c; reflexivity.
Qed.
