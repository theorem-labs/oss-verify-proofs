(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YQ06.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_knock/lib/Reusable/YQ06.v (fuzz_knock's released ASan tree); module paths changed to reac-pw/fuzz_qdisc. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the place_declined_b premise of the model's mmap decline; the MAP_FIXED overflow helper; the model's Linux placement rule for anonymous mmaps (the hint and the page-aligned length); the vvar/vDSO pair in the reserved ledger; the model's mremap placement; the write and set_robust_list arms of the model's syscall table (LPS 08b1429)); internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: its comments call the build cluster by its name. *)
From OSSVerify.Common.Reusable Require Export YQ06.
