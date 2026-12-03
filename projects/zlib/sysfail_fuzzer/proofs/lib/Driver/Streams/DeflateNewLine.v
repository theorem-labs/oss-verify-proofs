(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
Import -(notations) DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import ListNotations.
Open Scope Z_scope.
Lemma length_bound : forall a b c e f g, 1 <= zlength (DeflateNewModel.line a b c e f g) <= 239.
Proof.
  intros a b c e f g. unfold DeflateNewModel.line, zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length a) as L1. pose proof (PA_model.sdecZ_length b) as L2. pose proof (PA_model.sdecZ_length c) as L3.
  pose proof (PA_model.sdecZ_length e) as L4. pose proof (PA_model.sdecZ_length f) as L5. pose proof (PA_model.sdecZ_length g) as L6.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
  generalize dependent (sdecZ a). generalize dependent (sdecZ b). generalize dependent (sdecZ c).
  generalize dependent (sdecZ e). generalize dependent (sdecZ f). generalize dependent (sdecZ g). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma bytes : forall a b c e f g, Forall (fun ch => 0 <= ch < 256) (DeflateNewModel.line a b c e f g).
Proof.
  intros a b c e f g. unfold DeflateNewModel.line, DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
