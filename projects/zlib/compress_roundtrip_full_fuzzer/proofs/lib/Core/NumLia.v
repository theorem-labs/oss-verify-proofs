(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * NumLia — [lia] in a proof with a very large context.

    [lia] reads the type of every hypothesis.  With a hundred facts about machine states at hand, one call takes
    seconds.  [drop_facts] looks at each hypothesis once and clears each statement that is not one of these:
    - [<=], [<], [>=] and [>] on [Z]; [<=] and [<] on [nat]; [=] on [Z] and on [nat];
    - [/\], [\/] and [~] of anything.
    So it also clears statements that [lia] can use: [>=] and [>] on [nat], comparisons and equations on [N] and
    [positive], [Z.divide], [<->], implications and [False].  A hypothesis with a body stays, and one on which another
    one depends.  [num_lia] calls it and then [lia]: it closes the goal or fails, so nothing is lost. *)

From Stdlib Require Import ZArith Lia.
From Ltac2 Require Import Ltac2.
#[local] Set Default Proof Mode "Classic".
Import Constr.Unsafe.

Ltac2 is_comparison (t : constr) : bool :=
  let is_ind r i := match r with Std.IndRef j => Ind.equal i j | _ => false end in
  let is_const r c := match r with Std.ConstRef d => Constant.equal c d | _ => false end in
  match kind t with
  | App h args =>
      match kind h with
      | Constant c _ => List.exist (fun r => is_const r c)
          [reference:(Z.le); reference:(Z.lt); reference:(Z.ge); reference:(Z.gt); reference:(lt); reference:(not)]
      | Ind i _ =>
          if is_ind reference:(eq) i then
            match kind (Array.get args 0) with
            | Ind j _ => Bool.or (is_ind reference:(Z) j) (is_ind reference:(nat) j)
            | _ => false
            end
          else List.exist (fun r => is_ind r i) [reference:(and); reference:(or); reference:(le)]
      | _ => false
      end
  | _ => false
  end.

(** The head of what a type ends in: [P] for [P x], for [A -> P x] and for [forall x, P x] *)
Ltac2 rec head (t : constr) : constr :=
  match kind t with
  | App h _ => head h
  | Prod _ c => head c
  | _ => t
  end.
Ltac2 is_prop (t : constr) : bool :=
  let h := head t in
  let ends_in_prop () := Constr.equal (head (Constr.type h)) 'Prop in
  match kind h with
  | Constant _ _ => ends_in_prop ()
  | Ind _ _ => ends_in_prop ()
  | Var _ => ends_in_prop ()
  | _ => false
  end.

Ltac2 drop_facts () : unit :=
  List.iter (fun (h, body, t) =>
    match body with
    | Some _ => ()
    | None => if is_comparison t then () else if is_prop t then try (Std.clear [h]) else ()
    end) (Control.hyps ()).
Ltac drop_facts := ltac2:(Control.enter drop_facts).

Ltac num_lia := drop_facts; lia.
