(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
Import ListNotations.
Open Scope Z_scope.

 
Definition ASTR_FILL : Z := 65.
 
Definition ASTR_LEN : nat := 40000.

 
Definition astr_ok (sa : list (bv 8)) : Prop :=
  length sa = S ASTR_LEN /\
  ((exists b rest, sa = b :: rest /\ bv_unsigned b <> ASTR_FILL)
   \/ sa = repeat (Z_to_bv 8 ASTR_FILL) ASTR_LEN ++ [Z_to_bv 8 0]).

 
Lemma astr_ok_fill : astr_ok (repeat (Z_to_bv 8 ASTR_FILL) ASTR_LEN ++ [Z_to_bv 8 0]).
Proof. split; [rewrite length_app, repeat_length; reflexivity| right; reflexivity]. Qed.
