(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require OperationRegistry.
Import ListNotations.
Local Open Scope N_scope.

Definition opcodes : list N := [4;8;10;20;27;39;40;41;42;43;55].

Definition asan_opcodes := opcodes.

Definition unregistered (registered:list N) :=
  filter (fun k => negb (existsb (N.eqb k) registered)) (map N.of_nat (seq 0 59)).

Lemma remaining_for (opcodes:list N) (operation:N -> Prop) entries :
  unregistered (OperationRegistry.indices operation entries)=opcodes ->
  (forall k, In k opcodes -> operation k) ->
  OperationRegistry.remaining operation entries.
Proof.
  intros rows run k bound missing. apply run. rewrite <-rows. apply filter_In;split.
  - apply in_map_iff. exists (N.to_nat k);split;[apply N2Nat.id|apply in_seq;lia].
  - apply Bool.negb_true_iff. destruct (existsb (N.eqb k) _) eqn:found;[|reflexivity].
    apply existsb_exists in found as (j & inside & equals). apply N.eqb_eq in equals.
    subst j;contradiction.
Qed.

Definition remaining := remaining_for opcodes.
Definition asan_remaining := remaining_for asan_opcodes.
