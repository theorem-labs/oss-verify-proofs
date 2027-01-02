(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YM08.v, with its module paths changed; each realizes premise takes a cut_free premise beside it, because fuzz_decode's realizes (YK15.v) has a cut at a budget refusal. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the vvar/vDSO pair in the initial model and its reservations; the launch's ProcInput, mmap base and entry draw; the run_segments robustness facts of the syscall nodes; the run's segment list with the vDSO pair). *)
From OSSVerify.Common.Reusable Require Export YM08.
