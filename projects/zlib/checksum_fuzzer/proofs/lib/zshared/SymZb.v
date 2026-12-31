(* SymZb.v (shared walk): one hypothesis for the facts a caller's shared walk holds only for a callee.
   A caller's shared walk applies each callee's shared lemma to the callee's facts: the code facts of
   the callee's own callees, the range facts of variables only the callee has, its order facts.  As separate
   section hypotheses they would be in the context of every proof of the walk, and every lia and zify would
   scan them (IrdPShared, the walk of read's interceptor: 22 such facts).  [zbundle P] holds their conjunction
   under a name that lia does not open; the callee's lemma takes them by projections, and a link proves the bundle
   with [zb_solve]. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import CodeAt.

Definition zbundle (P : Prop) : Prop := P.
Arguments zbundle : simpl never.

(** In a link (closed values): a code fact by its boolean check, an image fact by computation, else lia. *)
Ltac zb_one :=
  lazymatch goal with
  | |- code_at ?sg ?x (fill ?x ?l) => exact (proj1 (code_okb_sound sg x l ltac:(vm_compute; reflexivity)))
  | |- _ = true => vm_compute; reflexivity
  | |- _ => Stdlib.micromega.Lia.lia
  end.

Ltac zb_solve := unfold zbundle; repeat match goal with |- _ /\ _ => split end; zb_one.
