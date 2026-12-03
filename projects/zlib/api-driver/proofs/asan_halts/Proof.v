(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_halts], from the proof library: [AsanHaltsRow.asan_halts_row] (lib/asan_halts/HaltsBridge). *)
From OSSVerify.zlib.api_driver Require Statements.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_halts.HaltsBridge.AsanHaltsRow.

Theorem asan_halts_holds : Statements.asan_halts.
Proof.
  exact OSSVerify.Proofs.zlib.api_driver.lib.asan_halts.HaltsBridge.AsanHaltsRow.asan_halts_row.
Qed.
