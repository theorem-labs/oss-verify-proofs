(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Framework Require Mutable.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Memory Require Import Spec.
Open Scope Z_scope.

Record input := fill { value : byte; count : nat }.
Definition output q := repeat (value q) (count q).
Definition fits q := Z.of_nat (count q) < 2^64.

Record layout := {
  segments : list Segment;
  call : Type;
  mem : call -> heap;
  target : call -> word;
  length : call -> nat;
  extra : call -> region;
  prepare : call -> input -> Prop;
  returned : call -> list byte -> heap -> Prop
}.

Section Fill.
Variable L : layout.
Definition size s := Z.of_nat (length L s).
Definition writes s : region := fun x => span (target L s) (size s) x \/ extra L s x.
Definition setup s q := length L s = count q /\ prepare L s q.
Definition abi : machine input (list byte) :=
  {| state := call L; before := mem L; scratch := writes; ready := setup;
     borrow := fun _ _ => emp; returns := returned L |}.
Definition resources := buffer (segments L) abi (target L) size (fun _ _ W => or_introl W).
Definition contract := Mutable.contract fits (fun q r => output q = r) resources.

Lemma provide :
  (forall s q, setup s q -> fits q ->
    exists n, returned L s (output q) n /\
              holds (contents (segments L) (target L s) (output q)) n /\
              modifies (writes s) (mem L s) n) ->
  contract.
Proof.
  intros H s q B P _ _ _. destruct (H s q P B) as (n & R & O & M).
  exists (output q), n. split; [reflexivity|]. split; [exact R|].
  split; [split; [|exact O]|exact M].
  change (size s = Z.of_nat (List.length (output q))).
  unfold size, output. rewrite repeat_length, (proj1 P). reflexivity.
Qed.

Lemma invoke : contract -> forall s q, setup s q -> fits q ->
  exists n, returned L s (output q) n /\ holds (contents (segments L) (target L s) (output q)) n.
Proof.
  intros C s q P B.
  destruct (C s q B P (fun _ _ => eq_refl) I) as (r & n & <- & R & [_ O] & _).
  - intros x _ X. contradiction.
  - exists n. exact (conj R O).
Qed.
End Fill.
