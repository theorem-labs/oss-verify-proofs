(* Copyright Theorem Labs. All rights reserved: see projects/toy/NOTICE. *)
(* SPDX-License-Identifier: LicenseRef-Proprietary *)

(* The toy's one top lemma (top-lemmas.txt lists it): closed by Qed, it assumes nothing. *)
Lemma oss980_closed : forall n : nat, n + 0 = n.
Proof.
  induction n as [|n IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.
