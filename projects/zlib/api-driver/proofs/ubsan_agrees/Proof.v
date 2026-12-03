(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_agrees], from the proof library: [Thm_ubsan_agrees.ubsan_agrees_holds] (lib/ubsan_agrees/Top).
    The library proves the row over the r2 world images of the plain and UBSan builds; the alias texts in its World
    folder make each of them the repository's image of the same build, and [ImageJoin] (lib/ubsan_agrees/Join) checks
    the two equalities by computation. *)
From OSSVerify.zlib.api_driver Require Statements.
Require OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Top.Thm_ubsan_agrees.

Theorem ubsan_agrees_holds : Statements.ubsan_agrees.
Proof.
  exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Top.Thm_ubsan_agrees.ubsan_agrees_holds.
Qed.
