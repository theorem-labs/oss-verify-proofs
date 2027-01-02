(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/asan_agrees/Lib/StoreFast.v, SHA-256
   4f424bcb6d07c384006eaa8b3c860bac373c69c452544bcdc1006e280b3dcbe7 and
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/asan_agrees/Lib/LiaTuning.v, SHA-256
   096b90e2ccf329099da06e39dbf6245cc5368c183966c11a7c12f922db34a3bb: the helpers that read a formula and clear
   hypotheses follow these two files; the kinds of hypotheses, the facts about quotients and remainders and the order
   of the steps are new. *)
(* Modified by Theorem Labs, 2027-01: the text at its head says all that lia_fast drops. *)
(* Modified by Theorem Labs, 2027-01: made from
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/Core/WalkLia.v, SHA-256
   fe9efe3e439894e10f40912054dcbf1d122bbf56a5d095f4558e6d3bac1d9cdd: the text at its head has one more sentence, about
   statements that begin with if, match or let. *)
(** * WalkLia: a faster [lia] for the walks through machine code.

    A walk carries a hundred and more hypotheses, and most of its time goes into preparing them for [lia].
    [lia_fast] stands in for the library's [lia] and prepares less.  It tries, in this order:
    1. the plain comparisons and equations of the context;
    2. if a quotient, a remainder or a divisibility occurs, also their defining facts, each added once ([wf_add_dm]);
    3. if the context has disjunctions, negations or implications, also those that share an unknown with the goal,
       with the facts of 2;
    4. all of them: each is a case distinction, and a dozen that have nothing to do with the goal cost seconds.
    A step that would only repeat the one before is left out, so a [lia] that must fail fails early.

    A file that imports this one gets two tactics in the new form; a file that only loads it keeps its own:
    - [lia] is [lia_fast];
    - [Z.div_mod_to_equations] adds the defining facts and leaves [x / y] and [x mod y] as they stand;
      [Z.to_euclidean_division_equations] takes the same step, so it changes too.

    [lia_fast] proves less than the library's [lia].  It knows nothing about [Z.quot], [Z.rem] and [mod] on [N], and
    in each step it drops a hypothesis that is not one of these:
    - [=]; [<=], [<], [>=] and [>] on [Z] and [nat]; [<=] and [<] on [N]; [Z.divide]; [True]; [False];
    - what [\/], [~] and [<->] make of any statements, and [/\] of two unless it drops both;
    - an implication between statements that ends in one of these.
    So it drops comparisons that the library's [lia] can use: [>=] and [>] on [N], and all between two [positive]
    numbers.  It also drops [is_true b], a statement [P] or [P x] of any other kind, a [forall x] whose [x] occurs in
    what follows, and an implication whose premise is no statement.  Of [p : P] and [H : P -> x <= y] it keeps [H] and
    drops [p].  Section variables and hypotheses with a body stay.  A statement that begins with [if], [match] or [let]
    stays. *)

From Stdlib Require Import ZArith Lia Zify PreOmega.
From Ltac2 Require Import Ltac2.
Set Default Proof Mode "Classic".

(** The facts about [x / y] and [x mod y]: for a positive divisor, and for any divisor. *)
Lemma wf_dm_pos : forall x y : Z, (0 < y)%Z -> (x = y * (x / y) + x mod y /\ 0 <= x mod y < y)%Z.
Proof.
  intros x y H. split; [apply Z.div_mod; intros ->; exact (Z.lt_irrefl _ H) | apply Z.mod_pos_bound; exact H].
Qed.
Lemma wf_pos_lt : forall c y : Z, (0 <=? c)%Z = true -> (c < y)%Z -> (0 < y)%Z.
Proof. intros c y Hc. apply Z.le_lt_trans. apply Z.leb_le. exact Hc. Qed.
Lemma wf_pos_le : forall c y : Z, (0 <? c)%Z = true -> (c <= y)%Z -> (0 < y)%Z.
Proof. intros c y Hc. apply Z.lt_le_trans. apply Z.ltb_lt. exact Hc. Qed.
Lemma wf_dm_any : forall x y : Z,
  (x = y * (x / y) + x mod y /\ (0 < y -> 0 <= x mod y < y) /\ (y < 0 -> y < x mod y <= 0) /\
   (y = 0 -> x / y = 0 /\ x mod y = x))%Z.
Proof.
  intros x y. split; [|split; [apply Z.mod_pos_bound|split; [apply Z.mod_neg_bound|]]].
  - destruct (Z.eq_dec y 0) as [->|N]; [rewrite Z.div_0_r, Z.mod_0_r; reflexivity | apply Z.div_mod; exact N].
  - intros ->. split; [apply Z.div_0_r | apply Z.mod_0_r].
Qed.

(** What a hypothesis is for [lia]: [Plain] a comparison, an equation or a conjunction of these; [Logic] another formula
    made from such; [Other] a statement that [lia] cannot read; [Data] no statement. *)
Ltac2 Type wf_kind := [ Plain | Logic | Other | Data ].

Ltac2 wf_isk (r : Std.reference) (k : constant) : bool :=
  match r with Std.ConstRef k' => Constant.equal k k' | _ => false end.
Ltac2 wf_isi (r : Std.reference) (i : inductive) : bool :=
  match r with Std.IndRef i' => Ind.equal i i' | _ => false end.
Ltac2 wf_plain_const (k : constant) : bool :=
  if wf_isk reference:(Z.le) k then true else if wf_isk reference:(Z.lt) k then true
  else if wf_isk reference:(Z.ge) k then true else if wf_isk reference:(Z.gt) k then true
  else if wf_isk reference:(Nat.lt) k then true else if wf_isk reference:(lt) k then true
  else if wf_isk reference:(ge) k then true else if wf_isk reference:(gt) k then true
  else if wf_isk reference:(N.le) k then true else if wf_isk reference:(N.lt) k then true
  else wf_isk reference:(Z.divide) k.
Ltac2 rec wf_codomain (t : constr) : constr :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Prod _ b => wf_codomain b
  | Constr.Unsafe.LetIn _ _ b => wf_codomain b
  | Constr.Unsafe.Cast c _ _ => wf_codomain c
  | _ => t
  end.
Ltac2 wf_prop_head (h : constr) : wf_kind :=
  match Constr.Unsafe.kind (wf_codomain (Constr.type h)) with
  | Constr.Unsafe.Sort s => if Constr.equal (Constr.Unsafe.make (Constr.Unsafe.Sort s)) 'Prop then Other else Data
  | _ => Data
  end.
(** [wf_plain_const] compares names, so it does not know the copy of [Z.le] that [Uint63] uses; [al] has the comparisons
    as terms, which are compared up to such copies. *)
Ltac2 wf_other (al : constr list) (h : constr) : wf_kind :=
  match wf_prop_head h with
  | Other => if List.exist (Constr.equal h) al then Plain else Other
  | k => k
  end.
Ltac2 rec wf_kind_of (al : constr list) (t : constr) : wf_kind :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h args =>
      match Constr.Unsafe.kind h with
      | Constr.Unsafe.Constant k _ =>
          if wf_plain_const k then Plain
          else if wf_isk reference:(not) k then Logic
          else if wf_isk reference:(iff) k then Logic
          else wf_other al h
      | Constr.Unsafe.Ind i _ =>
          if wf_isi reference:(eq) i then Plain
          else if wf_isi reference:(le) i then Plain
          else if wf_isi reference:(or) i then Logic
          else if wf_isi reference:(and) i then
            match wf_kind_of al (Array.get args 0) with
            | Plain => match wf_kind_of al (Array.get args 1) with Plain => Plain | _ => Logic end
            | Other => match wf_kind_of al (Array.get args 1) with Other => Other | _ => Logic end
            | _ => Logic
            end
          else wf_prop_head h
      | Constr.Unsafe.Var _ => wf_prop_head h
      | _ => Data
      end
  | Constr.Unsafe.Constant _ _ => wf_prop_head t
  | Constr.Unsafe.Ind i _ =>
      if wf_isi reference:(True) i then Plain else if wf_isi reference:(False) i then Plain else wf_prop_head t
  | Constr.Unsafe.Var _ => wf_prop_head t
  | Constr.Unsafe.Prod b body =>
      match wf_kind_of al body with
      | Data => Data
      | Other => Other
      | _ => if Constr.Unsafe.noccurn 1 body then
               match wf_kind_of al (Constr.Binder.type b) with Data => Other | _ => Logic end
             else Other
      end
  | Constr.Unsafe.Cast c _ _ => wf_kind_of al c
  | _ => Data
  end.

Ltac2 wf_is_local (id : ident) : bool := match Env.get [id] with None => true | Some _ => false end.
(** Clear the hypotheses of the kinds for which [drop] holds; section variables stay. *)
Ltac2 wf_clear (drop : wf_kind -> bool) : unit :=
  let al := ['Z.le; 'Z.lt; 'Z.ge; 'Z.gt; 'N.le; 'N.lt] in
  let ids := List.map_filter (fun h => let (id, body, ty) := h in
               match body with
               | Some _ => None
               | None => if drop (wf_kind_of al ty) then (if wf_is_local id then Some id else None) else None
               end) (Control.hyps ()) in
  match ids with [] => () | _ :: _ => Std.clear ids end.
Ltac2 wf_keep_plain () : unit := wf_clear (fun k => match k with Logic => true | Other => true | _ => false end).
Ltac2 wf_keep_logic () : unit :=
  if List.exist (fun h => let (id, body, ty) := h in
       match body with
       | Some _ => false
       | None => match wf_kind_of [] ty with Logic => wf_is_local id | _ => false end
       end) (Control.hyps ())
  then wf_clear (fun k => match k with Other => true | _ => false end)
  else Control.zero (Tactic_failure None).

(** Does [f] hold for one of the terms that [lia] takes as unknowns in [t]?  [wf_arith]: operations it looks into. *)
Ltac2 wf_arith (k : constant) : bool :=
  if wf_isk reference:(Z.add) k then true else if wf_isk reference:(Z.le) k then true
  else if wf_isk reference:(Z.lt) k then true else if wf_isk reference:(Z.sub) k then true
  else if wf_isk reference:(Z.mul) k then true else if wf_isk reference:(Z.pow) k then true
  else if wf_isk reference:(Z.of_nat) k then true else if wf_isk reference:(Z.modulo) k then true
  else if wf_isk reference:(Z.div) k then true else if wf_isk reference:(Z.opp) k then true
  else if wf_isk reference:(not) k then true else if wf_isk reference:(iff) k then true
  else if wf_isk reference:(Z.gt) k then true else wf_isk reference:(Z.ge) k.
Ltac2 rec wf_unknown (f : constr -> bool) (t : constr) : bool :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h args =>
      match Constr.Unsafe.kind h with
      | Constr.Unsafe.Constant k _ => if wf_arith k then Array.exist (wf_unknown f) args else f t
      | Constr.Unsafe.Ind i _ =>
          if wf_isi reference:(eq) i then
            (if wf_unknown f (Array.get args 1) then true else wf_unknown f (Array.get args 2))
          else if wf_isi reference:(or) i then Array.exist (wf_unknown f) args
          else if wf_isi reference:(and) i then Array.exist (wf_unknown f) args
          else f t
      | Constr.Unsafe.Constructor _ _ => false
      | _ => f t
      end
  | Constr.Unsafe.Constructor _ _ => false
  | Constr.Unsafe.Prod b u => if wf_unknown f (Constr.Binder.type b) then true else wf_unknown f u
  | Constr.Unsafe.Cast c _ _ => wf_unknown f c
  | _ => f t
  end.
(** Clear the logical facts that share no unknown with the goal; fail if this leaves none or all of them. *)
Ltac2 wf_keep_near () : unit :=
  let us := { contents := [] } in
  let _ := wf_unknown (fun t => us.(contents) := t :: us.(contents); false) (Control.goal ()) in
  let us := us.(contents) in
  let near := { contents := false } in
  let ids := List.map_filter (fun h => let (id, body, ty) := h in
               match body with
               | Some _ => None
               | None =>
                   match wf_kind_of [] ty with
                   | Logic =>
                       if wf_unknown (fun t => List.exist (Constr.equal t) us) ty
                       then (near.(contents) := true; None)
                       else if wf_is_local id then Some id else None
                   | _ => None
                   end
               end) (Control.hyps ()) in
  match ids with
  | [] => Control.zero (Tactic_failure None)
  | _ :: _ => if near.(contents) then Std.clear ids else Control.zero (Tactic_failure None)
  end.

(** Clear the sign facts of [zify_saturate] that say nothing new: about [x / y] and [x mod y] for a number [y], whose
    defining facts say more, and about a power of numbers.  Each is an implication, so a case distinction for [lia]. *)
Ltac2 rec wf_number (t : constr) : bool :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h args =>
      match Constr.Unsafe.kind h with
      | Constr.Unsafe.Constructor _ _ => true
      | Constr.Unsafe.Constant k _ =>
          if wf_isk reference:(Z.pow) k then
            (if wf_number (Array.get args 0) then wf_number (Array.get args 1) else false)
          else false
      | _ => false
      end
  | Constr.Unsafe.Constructor _ _ => true
  | _ => false
  end.
Ltac2 wf_is_le_lt (r : constr) : bool :=
  match Constr.Unsafe.kind r with
  | Constr.Unsafe.Constant k _ => if wf_isk reference:(Z.le) k then true else wf_isk reference:(Z.lt) k
  | _ => false
  end.
Ltac2 wf_sign_old (t : constr) : bool :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Prod _ u =>
      match Constr.Unsafe.kind u with
      | Constr.Unsafe.Prod _ c =>
          match Constr.Unsafe.kind c with
          | Constr.Unsafe.App r cs =>
              if wf_is_le_lt r then
                match Constr.Unsafe.kind (Array.get cs 1) with
                | Constr.Unsafe.App h xs =>
                    match Constr.Unsafe.kind h with
                    | Constr.Unsafe.Constant k _ =>
                        if wf_isk reference:(Z.div) k then wf_number (Array.get xs 1)
                        else if wf_isk reference:(Z.modulo) k then wf_number (Array.get xs 1)
                        else wf_number (Array.get cs 1)
                    | _ => false
                    end
                | _ => false
                end
              else false
          | _ => false
          end
      | _ => false
      end
  | _ => false
  end.
Ltac2 wf_clear_signs () : unit :=
  let ids := List.map_filter (fun h => let (id, body, ty) := h in
               match body with
               | Some _ => None
               | None => if wf_sign_old ty then (if wf_is_local id then Some id else None) else None
               end) (Control.hyps ()) in
  match ids with [] => () | _ :: _ => Std.clear ids end.

(** Every pair [(x, y)] with [x / y] or [x mod y] in the goal or a hypothesis, once. *)
Ltac2 wf_pairs () : (constr * constr) list :=
  let acc := { contents := [] } in
  let add (x : constr) (y : constr) : unit :=
    let l := acc.(contents) in
    (if List.exist (fun p => let (a, b) := p in if Constr.equal a x then Constr.equal b y else false) l then ()
     else acc.(contents) := (x, y) :: l);
    Control.zero Match_failure in
  match! goal with
  | [ |- context [ Z.div ?x ?y ] ] => add x y
  | [ |- context [ Z.modulo ?x ?y ] ] => add x y
  | [ _ : context [ Z.div ?x ?y ] |- _ ] => add x y
  | [ _ : context [ Z.modulo ?x ?y ] |- _ ] => add x y
  | [ |- _ ] => ()
  end;
  acc.(contents).
Ltac2 wf_try (f : unit -> constr) : constr option := match Control.case f with Val (p, _) => Some p | Err _ => None end.
(** A proof of [0 < y] from [p : t], a comparison of [y] with a number or a conjunction that has one. *)
Ltac2 rec wf_pos_in (y : constr) (p : unit -> constr) (t : constr) : constr option :=
  lazy_match! t with
  | ?a /\ ?b =>
      match wf_pos_in y (fun () => let q := p () in '(proj1 $q)) a with
      | Some q => Some q
      | None => wf_pos_in y (fun () => let q := p () in '(proj2 $q)) b
      end
  | (?c < ?z)%Z =>
      if Constr.equal z y then wf_try (fun () => let q := p () in '(wf_pos_lt $c $z (@eq_refl bool true) $q)) else None
  | (?c <= ?z)%Z =>
      if Constr.equal z y then wf_try (fun () => let q := p () in '(wf_pos_le $c $z (@eq_refl bool true) $q)) else None
  | _ => None
  end.
Ltac2 rec wf_pos_hyp (y : constr) (hs : (ident * constr option * constr) list) : constr option :=
  match hs with
  | [] => None
  | h :: r =>
      let (id, body, ty) := h in
      let o := match body with Some _ => None | None => wf_pos_in y (fun () => Control.hyp id) ty end in
      match o with Some q => Some q | None => wf_pos_hyp y r end
  end.
Ltac2 wf_fact (x : constr) (y : constr) : constr :=
  match wf_try (fun () => '(wf_dm_pos $x $y (@eq_refl comparison Lt))) with
  | Some p => p
  | None =>
      match wf_pos_hyp y (Control.hyps ()) with
      | Some h => '(wf_dm_pos $x $y $h)
      | None => '(wf_dm_any $x $y)
      end
  end.
(** The pairs whose facts the last hypothesis does not have: a hook of [zify] may have added them already. *)
Ltac2 rec wf_leaves (t : constr) (acc : constr list) : constr list :=
  lazy_match! t with ?a /\ ?b => wf_leaves a (wf_leaves b acc) | _ => t :: acc end.
Ltac2 wf_new_pairs () : (constr * constr) list :=
  match wf_pairs () with
  | [] => []
  | ps =>
      match List.rev (Control.hyps ()) with
      | (_, None, t) :: _ =>
          let l := lazy_match! t with _ /\ _ => wf_leaves t [] | _ => [] end in
          match l with
          | [] => ps
          | _ => List.filter (fun p => let (x, y) := p in let e := '($x = $y * ($x / $y) + $x mod $y)%Z in
                   Bool.neg (List.exist (fun u => Constr.equal u e) l)) ps
          end
      | _ => ps
      end
  end.
(** Add the facts of all new pairs as one hypothesis; fail if there is none. *)
Ltac2 wf_add_dm0 () : unit :=
  match wf_new_pairs () with
  | [] => Control.zero (Tactic_failure None)
  | p :: ps =>
      let (x, y) := p in
      let add acc q := let (x, y) := q in let g := wf_fact x y in '(conj $g $acc) in
      let f := List.fold_left add (wf_fact x y) ps in
      let h := Fresh.in_goal @dm in
      Std.pose (Some h) f; Std.clearbody [h]
  end.

Ltac wf_keep_plain := ltac2:(Control.enter wf_keep_plain).
Ltac wf_keep_logic := ltac2:(Control.enter wf_keep_logic).
Ltac wf_keep_near := ltac2:(Control.enter wf_keep_near).
Ltac wf_add_dm :=
  lazymatch Zify.zify_convert_to_euclidean_division_equations_flag with true => idtac end;
  first [ progress Z.divide_to_equations'; try ltac2:(Control.enter wf_add_dm0) | ltac2:(Control.enter wf_add_dm0) ].
Ltac wf_prep := intros; Zify.zify_pre_hook; zify_elim_let; zify_op; Zify.zify_iter_specs.
(** The sign facts are cleared only where the defining facts come in their place: from step 2, or from a hook. *)
Ltac wf_signs :=
  Zify.zify_saturate;
  lazymatch Zify.zify_convert_to_euclidean_division_equations_flag with
  | true => ltac2:(Control.enter wf_clear_signs); Zify.zify_post_hook
  | _ => Zify.zify_post_hook;
         ltac2:(Control.enter (fun () => match wf_new_pairs () with [] => wf_clear_signs () | _ => () end))
  end.

Ltac lia_fast :=
  first [ wf_keep_plain; wf_prep; wf_signs; first [ xlia Lia.zchecker | wf_add_dm; xlia Lia.zchecker ]
        | wf_keep_logic;
          first [ wf_keep_near; wf_prep; wf_signs; try wf_add_dm; xlia Lia.zchecker
                | wf_prep; wf_signs; try wf_add_dm; xlia Lia.zchecker ] ].

#[export] Ltac Lia.lia ::= lia_fast.
#[export] Ltac Z.div_mod_to_equations' ::= try ltac2:(Control.enter wf_add_dm0).
