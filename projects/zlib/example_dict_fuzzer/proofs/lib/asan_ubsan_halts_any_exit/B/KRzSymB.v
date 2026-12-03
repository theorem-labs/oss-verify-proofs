(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2 Constr.
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KRzRange.

Ltac2 zint (c : constr) : int :=
  let bad () := Control.throw (Invalid_argument (Some (Message.of_string "KRzSymB.zint: not a closed Z"))) in
  let v := Std.eval_vm None c in
  lazy_match! v with
  | Z0 => 0
  | Zpos ?p => match KRzRange.pos_to_int p with Some n => n | None => bad () end
  | Zneg ?p => match KRzRange.pos_to_int p with Some n => Int.neg n | None => bad () end
  | _ => bad ()
  end.

Ltac2 rr (lo : constr) (hi : constr) (d : constr) : int * int * int := (zint lo, zint hi, zint d).

Ltac2 pr (o : constr) (n : constr) : (constr * constr) list :=
  let po := KRzRange.int_to_pos (zint o) in
  let pn := KRzRange.int_to_pos (zint n) in
  [(constr:(Zpos $po), constr:(Zpos $pn)); (po, pn); (constr:(Npos $po), constr:(Npos $pn))].
