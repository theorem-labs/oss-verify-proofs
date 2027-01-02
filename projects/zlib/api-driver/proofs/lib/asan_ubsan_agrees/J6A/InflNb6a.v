(*                    driver-world (dsl-ASan,                   tree) edition of my        InflNb6a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*              (HNE-2 A7,           ): the bound `4 <= ir_next r1` at a call after a decode / header loop, from the
   loop's end invariant H alone (it carries RGA of r1, whose first conjunct is the bound): the context is cut to H
   first, so the conjunction digging and lia stay small (InflArmN6a.a7nb digs the whole context, which is fine at a
   call that has the bound as a hypothesis, and ran out of memory after a loop in GzExlA9, wave a7k11). *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.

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
