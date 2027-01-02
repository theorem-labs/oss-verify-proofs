(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*             copy of            md5                                 , module paths moved (                      ) *)
(* unit-d           , M0 inflate / route (A) phase (a): the relation between the two models' inflate-arm monads
   (Z/'s and spec/zmodel's AM A = iw -> ares A): AMR f m m' says that from every Z/ state w, m' run on the translated
   state answers the translation of m's answer (the value through f). Its combinator lemmas let an arm's commutation
   be proved by walking the two arm texts in lockstep. The value translation is found by the class TrC. *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr.
Open Scope Z_scope.

Class TrC (A A' : Type) := tr : A -> A'.
#[global] Instance TrC_Z : TrC Z Z := fun x => x.
#[global] Instance TrC_unit : TrC unit unit := fun x => x.
#[global] Instance TrC_bool : TrC bool bool := fun x => x.
#[global] Instance TrC_IS : TrC ubsan_halts.Z.InflateState.inflate_state
  ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state := trIS.
#[global] Instance TrC_IC : TrC ubsan_halts.Z.InflateState.icall ubsan_halts.ZlibSpec.zmodel.InflateState.icall := trIC.
#[global] Instance TrC_IR : TrC ubsan_halts.Z.InflateState.iregs ubsan_halts.ZlibSpec.zmodel.InflateState.iregs := trIR.
#[global] Instance TrC_W : TrC ubsan_halts.Z.InflateState.iw ubsan_halts.ZlibSpec.zmodel.InflateState.iw := trW.
#[global] Instance TrC_CP : TrC ubsan_halts.Z.InflateState.codeptr ubsan_halts.ZlibSpec.zmodel.InflateState.codeptr :=
  trCP.

Definition trAR {A A'} (f : A -> A') (r : ubsan_halts.Z.InflateState.ares A) :
  ubsan_halts.ZlibSpec.zmodel.InflateState.ares A' :=
  match r with
  | ubsan_halts.Z.InflateState.ARun a w => ubsan_halts.ZlibSpec.zmodel.InflateState.ARun (f a) (trW w)
  | ubsan_halts.Z.InflateState.ALeave w => ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave (trW w)
  | ubsan_halts.Z.InflateState.ARet rc w => ubsan_halts.ZlibSpec.zmodel.InflateState.ARet rc (trW w)
  end.

Definition AMR {A A'} (f : A -> A') (m : ubsan_halts.Z.InflateState.AM A) (m' :
  ubsan_halts.ZlibSpec.zmodel.InflateState.AM A') : Prop :=
  forall w, trAR f (m w) = m' (trW w).

Lemma AMR_ret : forall {A A'} (f : A -> A') a a', f a = a' -> AMR f (ubsan_halts.Z.InflateState.aret a)
  (ubsan_halts.ZlibSpec.zmodel.InflateState.aret a').
Proof. intros A A' f a a' E w. unfold ubsan_halts.Z.InflateState.aret, ubsan_halts.ZlibSpec.zmodel.InflateState.aret.
  cbn. rewrite E. reflexivity. Qed.

Lemma AMR_bind : forall {A A' B B'} (f : A -> A') (g : B -> B') (m : ubsan_halts.Z.InflateState.AM A) (m' :
  ubsan_halts.ZlibSpec.zmodel.InflateState.AM A')
    (k : A -> ubsan_halts.Z.InflateState.AM B) (k' : A' -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B'),
  AMR f m m' -> (forall a, AMR g (k a) (k' (f a))) -> AMR g (ubsan_halts.Z.InflateState.abind m k)
    (ubsan_halts.ZlibSpec.zmodel.InflateState.abind m' k').
Proof.
  intros A A' B B' f g m m' k k' H K w. unfold ubsan_halts.Z.InflateState.abind,
    ubsan_halts.ZlibSpec.zmodel.InflateState.abind. rewrite <- (H w).
  destruct (m w) as [a w1|w1|rc w1]; cbn; [apply K| reflexivity| reflexivity].
Qed.

Lemma AMR_if : forall {A A'} (f : A -> A') (b b' : bool) x y x' y',
  b = b' -> AMR f x x' -> AMR f y y' -> AMR f (if b then x else y) (if b' then x' else y').
Proof. intros A A' f b b' x y x' y' E X Y. subst b'. destruct b; assumption. Qed.

Lemma AMR_leave : forall {A A'} (f : A -> A'), AMR f (@ubsan_halts.Z.InflateState.aleave A)
  (@ubsan_halts.ZlibSpec.zmodel.InflateState.aleave A').
Proof. intros A A' f w. reflexivity. Qed.

Lemma AMR_return : forall {A A'} (f : A -> A') rc rc', rc = rc' -> AMR f (@ubsan_halts.Z.InflateState.areturn A rc)
  (@ubsan_halts.ZlibSpec.zmodel.InflateState.areturn A' rc').
Proof. intros A A' f rc rc' E w. subst rc'. reflexivity. Qed.

Lemma AMR_get : AMR trW ubsan_halts.Z.InflateState.aget ubsan_halts.ZlibSpec.zmodel.InflateState.aget.
Proof. intros w. reflexivity. Qed.

Lemma AMR_gets : forall {A A'} (f : A -> A') g g', (forall w, f (g w) = g' (trW w)) -> AMR f
  (ubsan_halts.Z.InflateState.agets g) (ubsan_halts.ZlibSpec.zmodel.InflateState.agets g').
Proof. intros A A' f g g' E w. unfold ubsan_halts.Z.InflateState.agets, ubsan_halts.ZlibSpec.zmodel.InflateState.agets.
  cbn. rewrite E. reflexivity. Qed.

Lemma AMR_put : forall w w', trW w = w' -> AMR (fun x : unit => x) (ubsan_halts.Z.InflateState.aput w)
  (ubsan_halts.ZlibSpec.zmodel.InflateState.aput w').
Proof. intros w w' E w0. subst w'. reflexivity. Qed.

Lemma AMR_modify : forall u u', (forall w, trW (u w) = u' (trW w)) -> AMR (fun x : unit => x)
  (ubsan_halts.Z.InflateState.amodify u) (ubsan_halts.ZlibSpec.zmodel.InflateState.amodify u').
Proof. intros u u' E w. unfold ubsan_halts.Z.InflateState.amodify, ubsan_halts.ZlibSpec.zmodel.InflateState.amodify.
  cbn. rewrite E. reflexivity. Qed.

Lemma AMR_gs : forall {A A'} (f : A -> A') g g', (forall s, f (g s) = g' (trIS s)) -> AMR f
  (ubsan_halts.Z.InflateState.gs g) (ubsan_halts.ZlibSpec.zmodel.InflateState.gs g').
Proof. intros A A' f g g' E w. unfold ubsan_halts.Z.InflateState.gs, ubsan_halts.ZlibSpec.zmodel.InflateState.gs. cbn.
  rewrite E. destruct w; reflexivity. Qed.

Lemma AMR_gc : forall {A A'} (f : A -> A') g g', (forall c, f (g c) = g' (trIC c)) -> AMR f
  (ubsan_halts.Z.InflateState.gc g) (ubsan_halts.ZlibSpec.zmodel.InflateState.gc g').
Proof. intros A A' f g g' E w. unfold ubsan_halts.Z.InflateState.gc, ubsan_halts.ZlibSpec.zmodel.InflateState.gc. cbn.
  rewrite E. destruct w; reflexivity. Qed.

Lemma AMR_gr : forall {A A'} (f : A -> A') g g', (forall r, f (g r) = g' (trIR r)) -> AMR f
  (ubsan_halts.Z.InflateState.gr g) (ubsan_halts.ZlibSpec.zmodel.InflateState.gr g').
Proof. intros A A' f g g' E w. unfold ubsan_halts.Z.InflateState.gr, ubsan_halts.ZlibSpec.zmodel.InflateState.gr. cbn.
  rewrite E. destruct w; reflexivity. Qed.

Lemma AMR_us : forall u u', (forall s, trIS (u s) = u' (trIS s)) -> AMR (fun x : unit => x)
  (ubsan_halts.Z.InflateState.us u) (ubsan_halts.ZlibSpec.zmodel.InflateState.us u').
Proof. intros u u' E w. unfold ubsan_halts.Z.InflateState.us, ubsan_halts.ZlibSpec.zmodel.InflateState.us. cbn. destruct
  w as [s c r]. cbn. rewrite <- E. reflexivity. Qed.

Lemma AMR_uc : forall u u', (forall c, trIC (u c) = u' (trIC c)) -> AMR (fun x : unit => x)
  (ubsan_halts.Z.InflateState.uc u) (ubsan_halts.ZlibSpec.zmodel.InflateState.uc u').
Proof. intros u u' E w. unfold ubsan_halts.Z.InflateState.uc, ubsan_halts.ZlibSpec.zmodel.InflateState.uc. cbn. destruct
  w as [s c r]. cbn. rewrite <- E. reflexivity. Qed.

Lemma AMR_ur : forall u u', (forall r, trIR (u r) = u' (trIR r)) -> AMR (fun x : unit => x)
  (ubsan_halts.Z.InflateState.ur u) (ubsan_halts.ZlibSpec.zmodel.InflateState.ur u').
Proof. intros u u' E w. unfold ubsan_halts.Z.InflateState.ur, ubsan_halts.ZlibSpec.zmodel.InflateState.ur. cbn. destruct
  w as [s c r]. cbn. rewrite <- E. reflexivity. Qed.

(* a raw arm (fun w => ...) against a raw arm, state for state *)
Lemma AMR_raw : forall {A A'} (f : A -> A') (m : ubsan_halts.Z.InflateState.AM A) (m' :
  ubsan_halts.ZlibSpec.zmodel.InflateState.AM A'),
  (forall w, trAR f (m w) = m' (trW w)) -> AMR f m m'.
Proof. intros A A' f m m' H. exact H. Qed.
