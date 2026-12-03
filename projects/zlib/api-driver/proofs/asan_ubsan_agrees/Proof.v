(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_agrees], from the proof library: [Thm_asan_ubsan_agrees.asan_ubsan_agrees_holds]
    (lib/asan_ubsan_agrees/Top).
    The library proves the row over the world images of the plain and ASan+UBSan builds; the alias texts in its World
    folder make each of them the repository's image of the same build, and [ImageJoin] (lib/asan_ubsan_agrees/Join) checks
    the equalities by computation. *)
From OSSVerify.zlib.api_driver Require Statements.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Top.Thm_asan_ubsan_agrees.

Theorem asan_ubsan_agrees_holds : Statements.asan_ubsan_agrees.
Proof.
  exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Top.Thm_asan_ubsan_agrees.asan_ubsan_agrees_holds.
Qed.
