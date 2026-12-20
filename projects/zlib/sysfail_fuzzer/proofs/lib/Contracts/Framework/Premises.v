(* SPDX-License-Identifier: MIT *)

(* Native statements quantify over data, then take the validity facts in
   order. Only split the outer spine, since a premise may itself be a pair. *)
Ltac apply_premises provider facts :=
  let rec specialize_data t :=
    lazymatch type of t with
    | forall _ : ?A, _ =>
        let sort := type of A in
        lazymatch sort with
        | Prop => t
        | _ => let next := open_constr:(t _) in specialize_data next
        end
    | _ => t
    end in
  let rec feed t h ty :=
    lazymatch ty with
    | _ -> (?B -> ?C) =>
        let head := fresh "premise" in
        destruct h as [head h];
        let next := uconstr:(t head) in let rest := constr:(B -> C) in feed next h rest
    | _ -> _ => exact (t h)
    end in
  let t := specialize_data provider in let ty := type of t in feed t facts ty.

Ltac pack_premises_using last k :=
  let rec collect finish :=
    let h := fresh "premise" in intro h;
    lazymatch goal with
    | |- _ -> _ =>
        let next tail := let pair := uconstr:(conj h tail) in finish pair in collect next
    | _ => let end_fact := last h in finish end_fact
    end in collect k.

Ltac pack_premises k := pack_premises_using ltac:(fun h => h) k.
Ltac pack_premises_with_true k :=
  pack_premises_using ltac:(fun h => uconstr:(conj h I)) k.
