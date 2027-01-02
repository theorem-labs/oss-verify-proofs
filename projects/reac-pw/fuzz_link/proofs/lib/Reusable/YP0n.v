(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YP0n.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the place_declined_b premise of the model's mmap decline; the vvar/vDSO pair in the initial model and its reservations; Linux's mmap placement for the NULL hint; the run_segments robustness facts of the syscall nodes; fdchan's third conjunct, the channel-reader flag, carried in cs_ok (co_rdr) and threaded to the fd sites; the model's mmap grant test; the allocator ledger's new fields; the mprotect gate over the reservations; the reserved tail past the image's segments and the maps kept clear of it; binary addresses). *)
From OSSVerify.Common.Reusable Require Export YP0n.
