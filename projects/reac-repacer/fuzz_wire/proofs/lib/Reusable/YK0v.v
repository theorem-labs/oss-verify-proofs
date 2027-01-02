(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK0v.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the place_declined_b premise of the model's mmap decline; munmap's ENOMEM refusal arm; Linux's mmap placement for the NULL hint; the model's mmap grant test; the mmap base kept by every step; the mprotect gate over the reservations). *)
From OSSVerify.Common.Reusable Require Export YK0v.
