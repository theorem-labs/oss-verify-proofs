(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK0y.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: rz_cases is proved by YK15's constructor rz_silent, because fuzz_pcap's YK15 has no realizes_nonempty (the proof of a Theorem Labs lane). *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the run_segments robustness facts of the syscall nodes); internal commit ids in comments replaced by public commits or removed. *)
From OSSVerify.Common.Reusable Require Export YK0y.
