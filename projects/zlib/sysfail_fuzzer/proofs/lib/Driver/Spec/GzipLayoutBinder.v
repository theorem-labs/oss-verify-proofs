(* SPDX-License-Identifier: MIT *)
Ltac after_layout statement layout_type fake_type allowed :=
  let rec find_arg statement target found :=
    let shape := eval hnf in statement in
    lazymatch shape with
    | forall x : ?T, @?body x =>
      refine (forall x : T, ltac:(
        let tail := constr:(body x) in
        tryif unify T target then found x tail else find_arg tail target found))
    end in
  let layout L rest :=
    let fake fk tail :=
      let next := eval hnf in tail in
      lazymatch next with
      | forall m : ?T, @?body m =>
        exact (forall m:T, allowed L fk -> body m)
      end in
    find_arg rest fake_type fake in
  find_arg statement layout_type layout.
