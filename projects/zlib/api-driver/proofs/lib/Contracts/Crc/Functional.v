(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks Require CkMathCrc.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require Import Spec.

Definition value (q : input) := CkMathCrc.crc32_spec (seed q) (contents q).
Definition functional (M : machine input Z) := implements M value.

(* The native loop selects a prefix using the address. Its mathematical
   result depends only on the seed and the byte sequence. *)
Lemma refine_crc (M : machine input Z) :
  (forall s q, holds (borrow M s q) (before M s) -> CkMathCrc.bytes (contents q)) ->
  (contract M <-> functional M).
Proof.
  intros valid. split; intros run s q F H D Own;
    pose proof (CkMathCrc.crc32_z_model_spec (pointer q) (seed q) (contents q) (valid s q (proj1 (proj2 Own)))) as E;
    change (digest q = value q) in E.
  - rewrite <- E. exact (run _ _ _ H D Own).
  - rewrite E. exact (run _ _ _ H D Own).
Qed.

Definition computes (M : machine input Z) q result :=
  forall s F,
    ready M s q ->
    apart (scratch M s) (support (star (borrow M s q) F)) ->
    holds (star (borrow M s q) F) (before M s) ->
    exists n, returns M s result n /\ holds (star (borrow M s q) F) n.

Theorem agree L R (left : functional L) (right : functional R) a b xs c :
  exists v, computes L (Build_input c a xs) v /\ computes R (Build_input c b xs) v.
Proof.
  exists (CkMathCrc.crc32_spec c xs). split.
  - intros s. exact (left s (Build_input c a xs)).
  - intros s. exact (right s (Build_input c b xs)).
Qed.
