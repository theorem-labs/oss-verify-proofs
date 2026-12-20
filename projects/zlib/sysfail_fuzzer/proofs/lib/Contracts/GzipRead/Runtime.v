(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.

(* Insert the caller's memory and thread condition after the native data
   arguments, before the first precondition. *)
Ltac with_runtime runtime stmt :=
  let rec registers m tp term :=
    let head:=eval hnf in term in
    lazymatch head with
    | forall lo B:Z, @?rest lo B => exact (forall lo B:Z, runtime m tp -> rest lo B)
    | forall x:?ty, @?rest x =>
        let arg:=fresh "arg" in refine (forall arg:ty, _);registers m tp constr:(rest arg)
    end in
  let rec arguments term :=
    let head:=eval hnf in term in
    lazymatch head with
    | forall m : word -> option byte, @?body m =>
        refine (forall m : word -> option byte, _);
        let regs:=eval hnf in (body m) in
        lazymatch regs with
        | forall ra sp gp tp:word, @?rest ra sp gp tp =>
            refine (forall ra sp gp tp:word, _);registers m tp constr:(rest ra sp gp tp)
        end
    | forall x:?ty, @?rest x =>
        let arg:=fresh "arg" in refine (forall arg:ty, _);arguments constr:(rest arg)
    end in arguments stmt.
