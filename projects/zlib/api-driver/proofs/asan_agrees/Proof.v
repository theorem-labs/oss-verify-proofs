(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_agrees], from the proof library: [Thm_asan_agrees.asan_agrees_holds] (lib/asan_agrees/Top).
    The library proves the row over the world images of the plain and ASan builds; the alias texts in its World
    folder make each of them the repository's image of the same build, and [ImageJoin] (lib/asan_agrees/Join) checks
    the equalities by computation. *)
From OSSVerify.zlib.api_driver Require Statements.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Top.Thm_asan_agrees.

Theorem asan_agrees_holds : Statements.asan_agrees.
Proof.
  exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Top.Thm_asan_agrees.asan_agrees_holds.
Qed.
