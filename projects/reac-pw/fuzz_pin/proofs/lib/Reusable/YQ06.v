(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YQ06.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_knock/lib/Reusable/YQ06.v (fuzz_knock's released ASan tree); module paths changed to reac-pw/fuzz_pin. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the place_declined_b premise of the model's mmap decline; the vvar/vDSO pair in the initial model and its reservations; Linux's mmap placement for the NULL hint; the mprotect gate over the reservations); internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: its comments call the build cluster by its name. *)
From OSSVerify.Common.Reusable Require Export YQ06.
