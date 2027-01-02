(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK0p.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the vvar/vDSO pair the launch adds to the reserved ledger; the channel-reader premise; the CONFIG_RSEQ auxv layout; the launch's kernel record, exec file name and SIGPIPE disposition; the run's segment list (run_segments); write's buffer access check; the kernel maps left out of segments_reserved; the launch's channel-reader flag fdchan reads, carried as cs_ok's co_rdr (reac-repacer/fuzz_uci's form)). *)
From OSSVerify.Common.Reusable Require Export YK0p.
