(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState InflateArms.

Record tables := installed {
  lengths : codeptr;
  distances : codeptr;
  length_bits : Z;
  distance_bits : Z
}.

Definition model := installed CLenfix CDistfix 9 5.
Definition view s := installed (is_lencode s) (is_distcode s) (is_lenbits s) (is_distbits s).

Theorem fixed s : view (fixedtables s) = model.
Proof. reflexivity. Qed.
