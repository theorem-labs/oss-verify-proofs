(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LetStep — proofs over a long tower of lets, one let at a time.

    A model function of the deflate side is a tower of lets.  A proof that expands the whole tower repeats each value
    at every use, and the check at [Qed] then compares very large terms.  The lemmas below take the head let away and
    leave a variable in its place, so each value is looked at once.

    - [let_any], [let_with]: a property [Q] of a tower; the value is forgotten, or only a fact [P] about it is kept.
    - [let_map], [let_same], [if_map]: a tower on states [f s] against [F] of the same tower on states [s].
    - [keep_lets fact side]: walks a tower under [Q]; [fact v] is the property to keep for the value [v], or [True] to
      forget it; [side] closes what is left, the kept facts [K..] being at hand.
    - [open_let E]: opens one let at the head of the hypothesis [E], or of its left side if [E] is an equation.
    - [drop_let], [meet_let t]: the same for the goal's left side; [meet_let t] puts a variable for the value [t].
    - [lock_step f fz side]: walks both towers of the second kind together.  [f] is the map on states, [fz] the map
      on the stream record inside a state; [side] closes the equations between the values. *)

Lemma let_any : forall {A B : Type} (Q : B -> Prop) (v : A) (b : A -> B),
  (forall x, Q (b x)) -> Q (let x := v in b x).
Proof. intros A B Q v b H. exact (H v). Qed.

Lemma let_with : forall {A B : Type} (P : A -> Prop) (Q : B -> Prop) (v : A) (b : A -> B),
  P v -> (forall x, P x -> Q (b x)) -> Q (let x := v in b x).
Proof. intros A B P Q v b Hv H. exact (H v Hv). Qed.

Lemma let_map : forall {A B C : Type} (v v' : A) (f : A -> A) (F : C -> B) (b : A -> B) (b' : A -> C),
  v = f v' -> (forall x, b (f x) = F (b' x)) -> (let x := v in b x) = F (let x := v' in b' x).
Proof. intros A B C v v' f F b b' E H. rewrite E. exact (H v'). Qed.

Lemma let_same : forall {A B C : Type} (v v' : A) (F : C -> B) (b : A -> B) (b' : A -> C),
  v = v' -> (forall x, b x = F (b' x)) -> (let x := v in b x) = F (let x := v' in b' x).
Proof. intros A B C v v' F b b' E H. rewrite E. exact (H v'). Qed.

Lemma if_map : forall {B C : Type} (F : C -> B) (c c' : bool) (x y : B) (x' y' : C),
  c = c' -> x = F x' -> y = F y' -> (if c then x else y) = F (if c' then x' else y').
Proof. intros B C F c c' x y x' y' Ec Ex Ey. rewrite Ec. destruct c'; assumption. Qed.

Ltac keep_lets fact side :=
  lazymatch goal with
  | |- ?Q (let x := ?v in @?b x) =>
      let x := fresh "x" in let P := fact v in
      lazymatch P with
      | True => refine (let_any Q v b _); intros x; cbv beta; keep_lets fact side
      | _ => let K := fresh "K" in
             refine (let_with P Q v b _ _);
             [ cbv beta; keep_lets fact side | intros x K; cbv beta in K |- *; keep_lets fact side ]
      end
  | |- ?Q (if ?c then ?l else ?r) => let C := fresh "C" in destruct c eqn:C; keep_lets fact side
  | |- _ => side
  end.

(** puts the value of the first let of [E] (or of [E]'s left side) in its place; the lets below it stand *)
Ltac open_let E :=
  lazymatch type of E with
  | (let x := ?v in @?b x) = ?r => let t := eval cbv beta in (b v) in change (t = r) in E
  | let x := ?v in @?b x => let t := eval cbv beta in (b v) in change t in E
  end.

(** the same for the first let of the goal's left side *)
Ltac drop_let :=
  lazymatch goal with |- (let x := ?v in @?b x) = ?r => let t := eval cbv beta in (b v) in change (t = r) end.

(** the first let of the goal's left side has the value [t], which the right side holds too: one variable stands for
    both *)
Ltac meet_let t :=
  lazymatch goal with
  | |- (let x := ?v in @?b x) = ?r =>
      change ((let x := t in b x) = r); let y := fresh "y" in generalize t; intros y; drop_let
  end.

(** a map on one half of a pair *)
Definition on_snd {A B : Type} (g : B -> B) (p : A * B) : A * B := (fst p, g (snd p)).
Definition on_fst {A B : Type} (g : A -> A) (p : A * B) : A * B := (g (fst p), snd p).

(** the map on a value of type [T]: [f] or [fz] on a state or a stream, and on that half of a pair which holds one *)
Ltac map_on T f fz :=
  let Tf := type of f in let Tz := type of fz in
  match T with
  | _ => let _ := match constr:(Set) with _ => constr_eq Tf (T -> T) end in f
  | _ => let _ := match constr:(Set) with _ => constr_eq Tz (T -> T) end in fz
  | (?A * ?B)%type => let g := map_on B f fz in constr:(@on_snd A B g)
  | (?A * ?B)%type => let g := map_on A f fz in constr:(@on_fst A B g)
  end.

Ltac pair_vars := repeat match goal with p : (_ * _)%type |- _ => destruct p end.

(** the halves of the pairs that the last step put in; the outer map [F] stays folded *)
Ltac tidy :=
  lazymatch goal with
  | |- ?L = ?F ?r =>
      let L1 := eval cbv beta delta [on_snd on_fst] in L in
      let L2 := eval cbn beta iota delta [fst snd] in L1 in
      let r2 := eval cbn beta iota delta [fst snd] in r in
      change (L2 = F r2)
  | |- _ => idtac
  end.

Ltac lock_step f fz side :=
  lazymatch goal with
  | |- (let x := ?v in @?b x) = ?F (let y := ?v' in @?b' y) =>
      let T := type of v in let x := fresh "x" in
      tryif (let g := map_on T f fz in idtac)
      then (let g := map_on T f fz in
            refine (let_map v v' g F b b' _ _);
            [ lock_step f fz side | intros x; pair_vars; tidy; lock_step f fz side ])
      else (refine (let_same v v' F b b' _ _); [ side | intros x; pair_vars; tidy; lock_step f fz side ])
  | |- (if ?c then ?l else ?r) = ?F (if ?c' then ?l' else ?r') =>
      refine (if_map F c c' l r l' r' _ _ _); [ side | lock_step f fz side | lock_step f fz side ]
  | |- (match ?v with _ => _ end) = ?F ?r =>
      tryif is_var v then destruct v
      else
        lazymatch r with
        | match ?v' with _ => _ end =>
            let T := type of v in let E := fresh "E" in
            tryif constr_eq v v' then idtac
            else tryif (let g := map_on T f fz in idtac)
            then (let g := map_on T f fz in assert (E : v = g v') by lock_step f fz side; rewrite E; clear E)
            else (assert (E : v = v') by side; rewrite E; clear E);
            destruct v'
        end;
      pair_vars; tidy; lock_step f fz side
  | |- _ => cbv beta delta [on_snd on_fst]; side
  end.
