(* Copy one transparent Gallina body. Preserve every binder and recursive call.
   Substitute previously checked sibling constants. Each saturated boolean operator is replaced
   by its match. All original lets and unrelated beta redexes survive.
   Each client checks the result against its original with eq_refl. *)
From Ltac2 Require Import Ltac2.
From Stdlib Require List.

Ltac2 as_constant c :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constant k _ => k
  | _ => Control.throw_invalid_argument "expected a constant"
  end.

Ltac2 rec lookup k pairs :=
  match pairs with
  | [] => None
  | p :: rest =>
      let (old, replacement) := p in
      if Constant.equal k (as_constant old) then Some replacement else lookup k rest
  end.

Ltac2 rec substitute pairs c :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constant k _ =>
      match lookup k pairs with Some v => v | None => c end
  | _ => Constr.Unsafe.map (substitute pairs) c
  end.

Ltac2 body_of source := Std.eval_cbv
  { Std.rStrength := Std.Norm; Std.rBeta := false; Std.rMatch := false; Std.rFix := false;
    Std.rCofix := false; Std.rZeta := false; Std.rDelta := false;
    Std.rConst := [Std.ConstRef (as_constant source)] } source.

Ltac2 unlambda c :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Lambda _ body => body
  | _ => Control.throw_invalid_argument "expected a lambda"
  end.

Ltac2 rec short_circuit conj disj c :=
  let c := Constr.Unsafe.map (short_circuit conj disj) c in
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App head args =>
      if Int.equal (Array.length args) 2 then
        let expand body := Constr.Unsafe.substnl [Array.get args 1; Array.get args 0] 0 body in
        if Constr.equal head '(andb) then expand conj else
        if Constr.equal head '(orb) then expand disj else c
      else c
  | _ => c
  end.

Ltac2 sibling source pairs :=
  let template op := unlambda (unlambda (body_of op)) in
  let result := short_circuit (template '(andb)) (template '(orb)) (substitute pairs (body_of source)) in
  exact $result.

Definition forallbL := ltac2:(sibling '(@List.forallb) []).
Definition existsbL := ltac2:(sibling '(@List.existsb) []).
Lemma forallbL_eq : @forallbL = @List.forallb. Proof. reflexivity. Qed.
Lemma existsbL_eq : @existsbL = @List.existsb. Proof. reflexivity. Qed.
