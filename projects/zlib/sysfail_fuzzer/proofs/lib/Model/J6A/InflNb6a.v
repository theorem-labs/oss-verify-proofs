(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.

Ltac a7nb_in H :=
  cbn [w_r ir_next irset_bits irset_hold irset_next irset_in irset_ret];
  clear - H;
  repeat match goal with
         | X : ?T |- _ =>
             match type of T with
             | Prop => lazymatch eval hnf in T with _ /\ _ => destruct X as [? ?] end
             end
         end;
  cbn [w_r ir_next irset_bits irset_hold irset_next irset_in irset_ret] in *;
  first [assumption | lia].
