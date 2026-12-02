(* unit-d           , M0 inflate / route (A) phase (b): dodist / dolen / fast_trip of the two models commute with the
   translation. Their bodies are let-chains whose values the later code reads many times, so they are walked in
   LOCKSTEP without zeta (a zeta-expanded body is exponential): each let on the spec side is related to the Z/ let at
   the same place (let_tr), each test to the same test (if_tr), and every leaf is normalized (spec terms on
   translations become translations of Z/ terms) and closed by reflexivity or the induction hypothesis. *)

From Stdlib Require Import ZArith List Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrFastA.
Open Scope Z_scope.

Lemma let_tr : forall {A A' B B'} (t : A -> A') (u : B -> B') (e : A) (e' : A') (K : A -> B) (K' : A' -> B'),
  e' = t e -> (forall y, K' (t y) = u (K y)) -> (let x := e' in K' x) = u (let x := e in K x).
Proof. intros A A' B B' t u e e' K K' E H. subst e'. cbv zeta. apply H. Qed.

Lemma if_tr : forall {B B'} (u : B -> B') (c c' : bool) (a b : B) (a' b' : B'),
  c' = c -> a' = u a -> b' = u b -> (if c' then a' else b') = u (if c then a else b).
Proof. intros B B' u c c' a b a' b' -> -> ->. destruct c; reflexivity. Qed.

Ltac tr_of e :=
  let T := type of e in
  lazymatch T with
  | Z => constr:(fun z : Z => z)
  | bool => constr:(fun z : bool => z)
  | ZF.ffs => constr:(trF)
  | ZF.fromptr => constr:(trFP)
  end.

Ltac fnz := cbv beta; cbn [trFS option_map]; autorewrite with trfast trh.

(* the lockstep walk of a goal  spec = u (Z/) ; [leaf] closes what is left *)
Ltac fls leaf :=
  lazymatch goal with
  | |- (let x := ?e' in @?K' x) = ?u (let y := ?e in @?K y) =>
      let t := tr_of e in
      refine (let_tr t u e e' K K' _ _);
        [ fls leaf | let y := fresh "y" in intro y; cbv beta; fls leaf ]
  | |- (if ?c' then _ else _) = ?u (if ?c then _ else _) =>
      refine (if_tr u c c' _ _ _ _ _ _ _); [ fnz; reflexivity | fls leaf | fls leaf ]
  | |- _ => fnz; leaf
  end.

Lemma s_dodist : forall k x s here f,
  SF.dodist k (trFX x) (trIS s) here (trF f) = trFS (ZF.dodist k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; [reflexivity|].
  cbv beta iota delta [SF.dodist ZF.dodist]. fold SF.dodist ZF.dodist.
  fls ltac:(first [ reflexivity | rewrite IH; reflexivity | f_equal; fnz; reflexivity ]).
Qed.

Lemma s_dolen : forall k x s here f,
  SF.dolen k (trFX x) (trIS s) here (trF f) = trFS (ZF.dolen k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; [reflexivity|].
  cbv beta iota delta [SF.dolen ZF.dolen]. fold SF.dolen ZF.dolen.
  fls ltac:(first [ reflexivity | rewrite s_dodist; reflexivity | rewrite IH; reflexivity | f_equal; fnz; reflexivity ]).
Qed.

Lemma s_fast_trip : forall x s f, SF.fast_trip (trFX x) (trIS s) (trF f) = trFS (ZF.fast_trip x s f).
Proof.
  intros x s f. cbv beta delta [SF.fast_trip ZF.fast_trip].
  fls ltac:(first [ reflexivity | rewrite s_dolen; reflexivity ]).
Qed.
