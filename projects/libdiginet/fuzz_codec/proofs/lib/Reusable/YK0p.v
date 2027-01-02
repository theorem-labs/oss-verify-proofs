(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK0p.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the launch's ProcInput and its premises; the top-anchored stack strings; the CONFIG_RSEQ auxv layout; the vvar/vDSO pages; the channel-reader premise of fdchan; the run's segment list; the model's step and syscall-input changes). *)
From OSSVerify.Common.Reusable Require Export YK0p.
