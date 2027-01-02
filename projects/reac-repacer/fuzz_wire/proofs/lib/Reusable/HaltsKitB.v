(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/HaltsKitB.v, with its module paths changed; the walk lemma and the halting corollary take srealizes (YK18.v) where cgif's take realizes, because fuzz_decode's realizes (YK15.v) has a cut at a budget refusal. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the launch's ProcInput, mmap base and entry draw; the run_segments robustness facts of the syscall nodes; the run's segment list with the vDSO pair). *)
From OSSVerify.Common.Reusable Require Export HaltsKitB.
