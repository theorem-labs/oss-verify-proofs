(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf.

(* Specialize the statement itself, without importing a provider. A register
   file stands for x1 through x31, then the floating registers and fcsr. *)
Ltac at_arguments statement args :=
  let bind_one ty x :=
    lazymatch ty with
    | forall a : _, @?body a => eval cbv beta in (body x)
    end in
  let bind ty x :=
    lazymatch type of x with
    | registers =>
        let xs := constr:((x1 x,x2 x,x3 x,x4 x,x5 x,x6 x,x7 x,x8 x,x9 x,x10 x,x11 x,
          x12 x,x13 x,x14 x,x15 x,x16 x,x17 x,x18 x,x19 x,x20 x,x21 x,
          x22 x,x23 x,x24 x,x25 x,x26 x,x27 x,x28 x,x29 x,x30 x,x31 x,fr x,fc x)) in
        let rec feed args :=
          lazymatch args with
          | (?prefix, ?v) => let rest := feed prefix in bind_one rest v
          | ?v => bind_one ty v
          end in feed xs
    | _ => bind_one ty x
    end in
  let rec walk xs :=
    lazymatch xs with
    | (?prefix, ?x) => let ty := walk prefix in bind ty x
    | ?x => let ty := eval hnf in statement in bind ty x
    end in walk args.

Ltac split_statement ty consume :=
  let rec walk t build :=
    lazymatch t with
    | ?H -> (?A -> ?B) =>
        let next tail last := let pair := constr:(H /\ tail) in build pair last in
        let rest := constr:(A -> B) in walk rest next
    | ?H -> ?last => build H last
    end in walk ty consume.

Ltac read_pre ty :=
  split_statement ty ltac:(fun pre last => exact pre).
