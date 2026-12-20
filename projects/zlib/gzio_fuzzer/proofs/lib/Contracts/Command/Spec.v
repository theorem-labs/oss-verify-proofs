(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Framework Require Import Spatial Resource.
Import ListNotations.
Local Open Scope Z_scope.

Definition slot (b : Z) := b mod 26.
Definition table (run : Z -> Prop) := forall i, 0 <= i < 26 -> run i.

Definition split_access I := forall m p b rest,
  holds (access I p (b :: rest)) m ->
  holds (access I p [b]) m /\ holds (access I (p + 1) rest) m.

(* The load consumes only the command byte. The rest of the input and the
   command can have a shadow byte in common. *)
Lemma focus I (split_watch : split_access I) p b rest m :
  holds (footprint (points_to I p (b :: rest))) m ->
  holds (footprint (sep (points_to I p [b]) (points_to I (p + 1) rest))) m.
Proof.
  intros [[[Lo [Hi Read]] Chars] Watch].
  destruct (split_watch m p b rest Watch) as [Here Later].
  apply combine. split.
  - intros x B R. change (p <= bv_unsigned x < p + 1) in B.
    change (p + 1 <= bv_unsigned x < p + 1 + Z.of_nat (length rest)) in R. lia.
  - cbn [map length] in Read, Hi.
    split; split; [|exact Here| |exact Later]; split.
    + split; [exact Lo|]. split; [cbn; lia|].
      intros [|i] Lt; [exact (Read O ltac:(lia))|cbn in Lt; lia].
    + constructor; [exact (Forall_inv Chars)|constructor].
    + split; [lia|]. split; [lia|].
      intros i Lt. specialize (Read (S i) ltac:(lia)). cbn [nth_error] in Read.
      replace (p + 1 + Z.of_nat i) with (p + Z.of_nat (S i)) by lia. exact Read.
    + exact (Forall_inv_tail Chars).
Qed.

Theorem dispatch I (split_watch : split_access I) {run} (calls : table run) p b rest m :
  holds (footprint (points_to I p (b :: rest))) m ->
  run (slot b) /\ holds (footprint (points_to I p [b])) m /\
  holds (footprint (points_to I (p + 1) rest)) m.
Proof.
  intro H. destruct (proj1 (combine _ _ _) (focus I split_watch p b rest m H)) as [_ Parts].
  split; [apply calls; unfold slot; apply Z.mod_pos_bound; lia|exact Parts].
Qed.
