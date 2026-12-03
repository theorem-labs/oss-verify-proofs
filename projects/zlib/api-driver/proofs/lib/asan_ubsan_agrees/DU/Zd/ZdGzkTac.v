(*         (Part D, FG (C),           ): a congruence tactic for gzhead transfers of predicates, `P (set_gzhead s g)
   <-> P s`. It walks both sides together: through /\, ->, forall, a `let x := v` (v pushed to `set_gzhead v' g`, x
   then generalized, so the let is never zeta-expanded: a full cbv zeta multiplies the shared states of bt_safe /
   fb_safe and stalls autorewrite) and a pair match (the pair pushed to `gzP g p'`, p' destructed); a leaf is closed by
               's gzsw rewrite base. NEW. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateBlk DeflateGzSw0.
Local Open Scope Z_scope.

Lemma gzk_and : forall A A' B B' : Prop, (A <-> A') -> (B <-> B') -> (A /\ B <-> A' /\ B').
Proof. tauto. Qed.
Lemma gzk_or : forall A A' B B' : Prop, (A <-> A') -> (B <-> B') -> (A \/ B <-> A' \/ B').
Proof. tauto. Qed.
Lemma gzk_imp : forall A A' B B' : Prop, (A <-> A') -> (B <-> B') -> ((A -> B) <-> (A' -> B')).
Proof. tauto. Qed.
Lemma gzk_all : forall (T : Type) (P P' : T -> Prop), (forall x, P x <-> P' x) -> ((forall x, P x) <-> (forall x, P' x)).
Proof. intros T P P' H. split; intros K x; apply H; apply K. Qed.
Lemma gzk_ex : forall (T : Type) (P P' : T -> Prop), (forall x, P x <-> P' x) -> ((exists x, P x) <-> (exists x, P' x)).
Proof. intros T P P' H. split; intros (x & K); exists x; apply H; exact K. Qed.

(** the transfers proved so far (iff lemmas), for the leaves; a rewrite base exists only once a rule is in it, so
    one rule that never fires opens it *)
Create HintDb gzk.
Definition gzk_marker : unit := tt.
Lemma gzk_marker_eq : gzk_marker = tt. Proof. reflexivity. Qed.
#[export] Hint Rewrite gzk_marker_eq : gzk.

(** a pushed pair's projections *)
Lemma gzk_fst_gzP : forall {T} g (p : deflate_state * T), fst (gzP g p) = set_gzhead (fst p) g.
Proof. reflexivity. Qed.
Lemma gzk_snd_gzP : forall {T} g (p : deflate_state * T), snd (gzP g p) = snd p.
Proof. reflexivity. Qed.
#[export] Hint Rewrite @gzk_fst_gzP @gzk_snd_gzP : gzk.
(**             's if pull-outs, so a predicate applied to an if of two pushed states meets its transfer rule *)
#[export] Hint Rewrite gzsw_if @gzsw_ifp : gzk.

(** head reductions only: a full `cbv beta iota` / `destruct` also zeta-expands the inner lets *)
Ltac gzk_beta := cbv beta.

(** a pushed value against its record-free twin: the gzsw base, then             's if / pair pull-outs *)
(** closers that never run a conversion on two different terms: a false equation of model states makes the
    conversion check unfold the model's functions without end. Len / Dad and Freq / Code read the same arrays, so
    the base may spell one side with the other: unfold those four (cbv delta, no zeta) before comparing *)
Ltac gzk_synrefl := lazymatch goal with |- ?a = ?a => reflexivity | |- ?a <-> ?a => reflexivity end.
Ltac gzk_eq0 := first [ (autorewrite with gzsw gzk; gzk_synrefl) | (gzpush0; gzk_synrefl)
                      | (cbv beta delta [Len Dad Freq Code]; autorewrite with gzsw gzk; gzk_synrefl) ].
(** a value with ifs on boolean variables (fb_safe's X7): split them first, so the base sees each branch alone *)
Ltac gzk_eq := first [ gzk_eq0
                     | (cbv zeta; repeat match goal with |- context [if ?b then _ else _] => is_var b; destruct b end;
                        gzk_eq0) ].
Ltac gzk_iota :=
  repeat match goal with
  | |- (match (?a, ?b) with (x, y) => @?B x y end) <-> ?R => change (B a b <-> R); gzk_beta
  | |- ?L <-> (match (?a, ?b) with (x, y) => @?B x y end) => change (L <-> B a b); gzk_beta
  | |- (if true then ?X else _) <-> ?R => change (X <-> R)
  | |- (if false then _ else ?Y) <-> ?R => change (Y <-> R)
  | |- ?L <-> (if true then ?X else _) => change (L <-> X)
  | |- ?L <-> (if false then _ else ?Y) => change (L <-> Y)
  end.

(** congruence through a let, a pair match and an if, as lemmas: no `rewrite` (it zeta-expands every let of the
    goal), no generalize, and the bodies are compared under their binders instead of substituted *)
Lemma gzk_let : forall (T : Type) (v v' : T) (h : T -> T) (B B' : T -> Prop),
  v = h v' -> (forall w, B (h w) <-> B' w) -> ((let x := v in B x) <-> (let y := v' in B' y)).
Proof. intros T v v' h B B' E K. cbv zeta. rewrite E. apply K. Qed.
Lemma gzk_pair_eq : forall (T U : Type) (p p' : T * U) (K K' : T -> U -> Prop),
  p = p' -> (forall a b, K a b <-> K' a b) ->
  ((match p with (x, y) => K x y end) <-> (match p' with (x, y) => K' x y end)).
Proof. intros T U p p' K K' E H. rewrite E. destruct p' as [a b]. apply H. Qed.
Lemma gzk_pair_gz : forall (U : Type) (g : Z) (p p' : deflate_state * U) (K K' : deflate_state -> U -> Prop),
  p = gzP g p' -> (forall a b, K (set_gzhead a g) b <-> K' a b) ->
  ((match p with (x, y) => K x y end) <-> (match p' with (x, y) => K' x y end)).
Proof. intros U g p p' K K' E H. rewrite E. destruct p' as [a b]. apply H. Qed.
Lemma gzk_if : forall (c c' : bool) (X X' Y Y' : Prop),
  c = c' -> (X <-> X') -> (Y <-> Y') -> ((if c then X else Y) <-> (if c' then X' else Y')).
Proof. intros c c' X X' Y Y' E H1 H2. rewrite E. destruct c'; assumption. Qed.

(** one step, on syntactic shapes only: `apply` on a let would zeta-expand it (and on `<=` unfold it into ->), so
    lets, pairs and ifs come first and the connectives are matched, not unified *)
Ltac gzk_step g :=
  match goal with
  | |- ?A <-> ?A => reflexivity
  | |- (let x := ?v in @?B x) <-> (let y := ?v' in @?B' y) =>
      let E := fresh "E" in
      (* the pushed form first: proving the unpushed equation of a state that does hold a pushed state is false,
         and its conversion check unfolds the model's functions without end *)
      first [ assert (E : v = (fun w => set_gzhead w g) v') by (cbv beta; gzk_eq);
              apply (gzk_let _ v v' (fun w => set_gzhead w g) B B' E)
            | assert (E : v = (fun w => w) v') by (cbv beta; gzk_eq);
              apply (gzk_let _ v v' (fun w => w) B B' E) ];
      clear E; intro; gzk_beta
  | |- (match ?p with (x, y) => @?B x y end) <-> (match ?p' with (x', y') => @?B' x' y' end) =>
      let E := fresh "E" in
      first [ assert (E : p = gzP g p') by gzk_eq; apply (gzk_pair_gz _ g p p' B B' E)
            | assert (E : p = p') by gzk_eq; apply (gzk_pair_eq _ _ p p' B B' E) ];
      clear E; intros; gzk_beta
  | |- (if ?c then _ else _) <-> (if ?c' then _ else _) =>
      let E := fresh "E" in
      assert (E : c = c') by gzk_eq; apply (gzk_if c c' _ _ _ _ E); clear E
  | |- (match ?o with Some _ => _ | None => _ end) <-> _ => is_var o; destruct o
  | |- (match ?o with Some _ => _ | None => _ end) <-> (match ?o with Some _ => _ | None => _ end) => destruct o
  | |- (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)
       <-> (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) => destruct o
  | |- (_ /\ _) <-> (_ /\ _) => apply gzk_and
  | |- (_ \/ _) <-> (_ \/ _) => apply gzk_or
  | |- (exists _, _) <-> (exists _, _) => apply gzk_ex; intro; gzk_beta
  | |- (forall _ : _, _) <-> (forall _ : _, _) => first [apply gzk_imp | apply gzk_all; intro; gzk_beta]
  | |- _ <-> _ => progress (autorewrite with gzsw gzk); try gzk_synrefl
  end.

(** a leaf the base left in a convertible but different spelling (Len / Dad, Freq / Code read the same arrays) *)
Ltac gzk_close :=
  try (lazymatch goal with
       | |- context [set_gzhead _ _] => fail
       | |- _ => solve [gzk_synrefl | (cbv beta delta [Len Dad Freq Code]; gzk_synrefl)]
       end).

Ltac gzk g := repeat (gzk_step g); gzk_close.

(** the same with an induction hypothesis (a Fixpoint predicate's transfer at the smaller fuel) *)
Ltac gzk_ih g IH := repeat (first [gzk_step g | progress (rewrite IH)]); gzk_close.

(*                           (               ,            speed fix): FAST variants under NEW names; the tactics above are
   unchanged, so every importer (G08 / G09 texts) keeps their behaviour. A leaf first tries ONE top-down pass of the rewrite
   bases (rewrite_strat), then the original closer: the full autorewrite cost 3.5 - 4.5 s u on single let-values / iff leaves
   of bt_safe / fb_safe. gzk_stepf is gzk_step's text with gzk_eq -> gzk_eqf and that first try in the iff case. *)
Ltac gzk_eq0f := first [ ((rewrite_strat (topdown (hints gzsw))); gzk_synrefl) | gzk_eq0 ].
Ltac gzk_eqf := first [ gzk_eq0f
                      | (cbv zeta; repeat match goal with |- context [if ?b then _ else _] => is_var b; destruct b end;
                         gzk_eq0f) ].
Ltac gzk_stepf g :=
  match goal with
  | |- ?A <-> ?A => reflexivity
  | |- (let x := ?v in @?B x) <-> (let y := ?v' in @?B' y) =>
      let E := fresh "E" in
      (* the pushed form first: proving the unpushed equation of a state that does hold a pushed state is false,
         and its conversion check unfolds the model's functions without end *)
      first [ assert (E : v = (fun w => set_gzhead w g) v') by (cbv beta; gzk_eqf);
              apply (gzk_let _ v v' (fun w => set_gzhead w g) B B' E)
            | assert (E : v = (fun w => w) v') by (cbv beta; gzk_eqf);
              apply (gzk_let _ v v' (fun w => w) B B' E) ];
      clear E; intro; gzk_beta
  | |- (match ?p with (x, y) => @?B x y end) <-> (match ?p' with (x', y') => @?B' x' y' end) =>
      let E := fresh "E" in
      first [ assert (E : p = gzP g p') by gzk_eqf; apply (gzk_pair_gz _ g p p' B B' E)
            | assert (E : p = p') by gzk_eqf; apply (gzk_pair_eq _ _ p p' B B' E) ];
      clear E; intros; gzk_beta
  | |- (if ?c then _ else _) <-> (if ?c' then _ else _) =>
      let E := fresh "E" in
      assert (E : c = c') by gzk_eqf; apply (gzk_if c c' _ _ _ _ E); clear E
  | |- (match ?o with Some _ => _ | None => _ end) <-> _ => is_var o; destruct o
  | |- (match ?o with Some _ => _ | None => _ end) <-> (match ?o with Some _ => _ | None => _ end) => destruct o
  | |- (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)
       <-> (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) => destruct o
  | |- (_ /\ _) <-> (_ /\ _) => apply gzk_and
  | |- (_ \/ _) <-> (_ \/ _) => apply gzk_or
  | |- (exists _, _) <-> (exists _, _) => apply gzk_ex; intro; gzk_beta
  | |- (forall _ : _, _) <-> (forall _ : _, _) => first [apply gzk_imp | apply gzk_all; intro; gzk_beta]
  | |- _ <-> _ =>
      first [ progress ((rewrite_strat (topdown (choice (hints gzsw) (hints gzk))))); try gzk_synrefl
            | progress (autorewrite with gzsw gzk); try gzk_synrefl ]
  end.

Ltac gzkf g := repeat (gzk_stepf g); gzk_close.
Ltac gzkf_ih g IH := repeat (first [gzk_stepf g | progress (rewrite IH)]); gzk_close.
