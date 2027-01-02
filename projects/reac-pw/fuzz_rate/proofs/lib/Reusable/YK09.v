(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK09.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_knock/lib/Reusable/YK09.v (fuzz_knock's released ASan tree); module paths changed to reac-pw/fuzz_rate, and the two start-up tables ASAN and BOTH (with ASAN_TEXT_LO/N, BOTH_TEXT_LO/N, asan_init, both_init) removed: they describe the images of another program (img_hi 0x671000), and no file of reac-pw/fuzz_rate's lib reads them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the auxiliary vector sized by the run's CONFIG_RSEQ flag; the start-up nodes' CONFIG_RSEQ argument; the stack window at stack_window_depth; binary addresses); internal commit ids in comments replaced by public commits or removed. *)
From OSSVerify.Common.Reusable Require Export YK09.
