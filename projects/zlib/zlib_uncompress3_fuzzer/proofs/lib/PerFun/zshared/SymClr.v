(* SymClr.v (shared walk): [clear - H1 H2] before a lia, in a shared walk. Where a walk of one build has a literal
   address, the shared walk has a section variable with a range fact ZRG_<x> : (0x10000 <= x /\ x + 0x1000 <= img_top,
   or 0x800 in place of 0x1000); [clear - H1 H2] clears the fact, and the lia after it fails (large_cells_frame in
   zshared/AlrgPShared.v). [zrg_clear tac] runs [tac] (the clear) with the range facts reverted into the goal, so that
   they and their variables stay, then removes each range fact whose variable no other hypothesis and not the goal
   names: the lia sees the facts of the variables it reasons about and no others. Only the facts of exactly this form
   are moved, so a hypothesis that the clear names is never one. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.

(* revert each range fact, run tac, and intro them again under their names (one at a time: lazymatch, so a failing
   tac is not run again for another order) *)
Ltac zrg_clear_go tac :=
  lazymatch goal with
  | H : (65536 <= _ /\ _ + 4096 <= img_top)%Z |- _ => revert H; zrg_clear_go tac; intro H
  | H : (65536 <= _ /\ _ + 2048 <= img_top)%Z |- _ => revert H; zrg_clear_go tac; intro H
  | _ => tac
  end.

Ltac zrg_prune :=
  repeat match goal with
  | H : (65536 <= ?X /\ ?X + ?R <= img_top)%Z |- _ =>
      first [constr_eq R 4096%Z | constr_eq R 2048%Z];
      assert_fails (match goal with
                    | |- context [X] => idtac
                    | H' : context [X] |- _ => assert_fails (constr_eq H' H)
                    end);
      clear H
  end.

Ltac zrg_clear tac := zrg_clear_go tac; zrg_prune.

(* An alignment goal at a variable cell, (X + k) mod n = 0, from the walk's fact X mod m = 0 (at a literal address
   reflexivity is enough). *)
Ltac zmod_al :=
  lazymatch goal with
  | |- ((?X + _) mod _ = 0)%Z =>
      match goal with H : (X mod _ = 0)%Z |- _ => clear - H; Z.div_mod_to_equations; Stdlib.micromega.Lia.lia end
  end.
