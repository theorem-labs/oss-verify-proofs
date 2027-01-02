(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_halts], from the proof library: [AsanUbsanHaltsRow.asan_ubsan_halts_row] (lib/asan_ubsan_halts/HaltsBridge). *)
From OSSVerify.zlib.api_driver Require Statements.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.HaltsBridge.AsanUbsanHaltsRow.

Theorem asan_ubsan_halts_holds : Statements.asan_ubsan_halts.
Proof.
  exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.HaltsBridge.AsanUbsanHaltsRow.asan_ubsan_halts_row.
Qed.
