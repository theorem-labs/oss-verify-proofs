(*             copy of            md5                                 , module paths moved (                      ) *)
(* unit-d           , M0 inflate / route (A) phase (a): the relation between the two models' inflate-arm monads
   (Z/'s and spec/zmodel's AM A = iw -> ares A): AMR f m m' says that from every Z/ state w, m' run on the translated
   state answers the translation of m's answer (the value through f). Its combinator lemmas let an arm's commutation
   be proved by walking the two arm texts in lockstep. The value translation is found by the class TrC. *)

From Stdlib Require Import ZArith List Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr.
Open Scope Z_scope.

Class TrC (A A' : Type) := tr : A -> A'.
#[global] Instance TrC_Z : TrC Z Z := fun x => x.
#[global] Instance TrC_unit : TrC unit unit := fun x => x.
#[global] Instance TrC_bool : TrC bool bool := fun x => x.
#[global] Instance TrC_IS : TrC ZS.inflate_state SS.inflate_state := trIS.
#[global] Instance TrC_IC : TrC ZS.icall SS.icall := trIC.
#[global] Instance TrC_IR : TrC ZS.iregs SS.iregs := trIR.
#[global] Instance TrC_W : TrC ZS.iw SS.iw := trW.
#[global] Instance TrC_CP : TrC ZS.codeptr SS.codeptr := trCP.

Definition trAR {A A'} (f : A -> A') (r : ZS.ares A) : SS.ares A' :=
  match r with
  | ZS.ARun a w => SS.ARun (f a) (trW w)
  | ZS.ALeave w => SS.ALeave (trW w)
  | ZS.ARet rc w => SS.ARet rc (trW w)
  end.

Definition AMR {A A'} (f : A -> A') (m : ZS.AM A) (m' : SS.AM A') : Prop :=
  forall w, trAR f (m w) = m' (trW w).

Lemma AMR_ret : forall {A A'} (f : A -> A') a a', f a = a' -> AMR f (ZS.aret a) (SS.aret a').
Proof. intros A A' f a a' E w. unfold ZS.aret, SS.aret. cbn. rewrite E. reflexivity. Qed.

Lemma AMR_bind : forall {A A' B B'} (f : A -> A') (g : B -> B') (m : ZS.AM A) (m' : SS.AM A')
    (k : A -> ZS.AM B) (k' : A' -> SS.AM B'),
  AMR f m m' -> (forall a, AMR g (k a) (k' (f a))) -> AMR g (ZS.abind m k) (SS.abind m' k').
Proof.
  intros A A' B B' f g m m' k k' H K w. unfold ZS.abind, SS.abind. rewrite <- (H w).
  destruct (m w) as [a w1|w1|rc w1]; cbn; [apply K| reflexivity| reflexivity].
Qed.

Lemma AMR_if : forall {A A'} (f : A -> A') (b b' : bool) x y x' y',
  b = b' -> AMR f x x' -> AMR f y y' -> AMR f (if b then x else y) (if b' then x' else y').
Proof. intros A A' f b b' x y x' y' E X Y. subst b'. destruct b; assumption. Qed.

Lemma AMR_leave : forall {A A'} (f : A -> A'), AMR f (@ZS.aleave A) (@SS.aleave A').
Proof. intros A A' f w. reflexivity. Qed.

Lemma AMR_return : forall {A A'} (f : A -> A') rc rc', rc = rc' -> AMR f (@ZS.areturn A rc) (@SS.areturn A' rc').
Proof. intros A A' f rc rc' E w. subst rc'. reflexivity. Qed.

Lemma AMR_get : AMR trW ZS.aget SS.aget.
Proof. intros w. reflexivity. Qed.

Lemma AMR_gets : forall {A A'} (f : A -> A') g g', (forall w, f (g w) = g' (trW w)) -> AMR f (ZS.agets g) (SS.agets g').
Proof. intros A A' f g g' E w. unfold ZS.agets, SS.agets. cbn. rewrite E. reflexivity. Qed.

Lemma AMR_put : forall w w', trW w = w' -> AMR (fun x : unit => x) (ZS.aput w) (SS.aput w').
Proof. intros w w' E w0. subst w'. reflexivity. Qed.

Lemma AMR_modify : forall u u', (forall w, trW (u w) = u' (trW w)) -> AMR (fun x : unit => x) (ZS.amodify u) (SS.amodify u').
Proof. intros u u' E w. unfold ZS.amodify, SS.amodify. cbn. rewrite E. reflexivity. Qed.

Lemma AMR_gs : forall {A A'} (f : A -> A') g g', (forall s, f (g s) = g' (trIS s)) -> AMR f (ZS.gs g) (SS.gs g').
Proof. intros A A' f g g' E w. unfold ZS.gs, SS.gs. cbn. rewrite E. destruct w; reflexivity. Qed.

Lemma AMR_gc : forall {A A'} (f : A -> A') g g', (forall c, f (g c) = g' (trIC c)) -> AMR f (ZS.gc g) (SS.gc g').
Proof. intros A A' f g g' E w. unfold ZS.gc, SS.gc. cbn. rewrite E. destruct w; reflexivity. Qed.

Lemma AMR_gr : forall {A A'} (f : A -> A') g g', (forall r, f (g r) = g' (trIR r)) -> AMR f (ZS.gr g) (SS.gr g').
Proof. intros A A' f g g' E w. unfold ZS.gr, SS.gr. cbn. rewrite E. destruct w; reflexivity. Qed.

Lemma AMR_us : forall u u', (forall s, trIS (u s) = u' (trIS s)) -> AMR (fun x : unit => x) (ZS.us u) (SS.us u').
Proof. intros u u' E w. unfold ZS.us, SS.us. cbn. destruct w as [s c r]. cbn. rewrite <- E. reflexivity. Qed.

Lemma AMR_uc : forall u u', (forall c, trIC (u c) = u' (trIC c)) -> AMR (fun x : unit => x) (ZS.uc u) (SS.uc u').
Proof. intros u u' E w. unfold ZS.uc, SS.uc. cbn. destruct w as [s c r]. cbn. rewrite <- E. reflexivity. Qed.

Lemma AMR_ur : forall u u', (forall r, trIR (u r) = u' (trIR r)) -> AMR (fun x : unit => x) (ZS.ur u) (SS.ur u').
Proof. intros u u' E w. unfold ZS.ur, SS.ur. cbn. destruct w as [s c r]. cbn. rewrite <- E. reflexivity. Qed.

(* a raw arm (fun w => ...) against a raw arm, state for state *)
Lemma AMR_raw : forall {A A'} (f : A -> A') (m : ZS.AM A) (m' : SS.AM A'),
  (forall w, trAR f (m w) = m' (trW w)) -> AMR f m m'.
Proof. intros A A' f m m' H. exact H. Qed.
