(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK0v.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the place_declined_b premise on mmap_succ_ok, mmap_no_unmodeled, mmap_refusal_refusable, sstep_mmap_inv, the tmw_mmap constructor and tmw_mmap_rec, and place_declined_b_null for a NULL hint; the hint argument of mmap_grant_refusable and the placement conjunct of grant_ok; munmap's failure outcomes and its destructive-unmap constructor). *)
From OSSVerify.Common.Reusable Require Export YK0v.
