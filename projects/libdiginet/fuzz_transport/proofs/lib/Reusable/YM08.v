(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YM08.v, with its module paths changed; each realizes premise takes a cut_free premise beside it, because fuzz_grant's realizes (YK15.v) has a cut at a budget refusal. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the run_segments lift and the system-call ROM robustness; the relimit simulation over the new model fields). *)
From OSSVerify.Common.Reusable Require Export YM08.
