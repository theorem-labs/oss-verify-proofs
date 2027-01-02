(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YM05.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the run ceiling carries the run's allocation limit (rc_lim)). *)
(* Modified by Theorem Labs, 2026-12: three tactics are added, with a comment: lf_lia_nodiv and lf_lia_fast, which try
   lia without the equations of quotients and remainders, and lf_lia_div, this library's own lia under a name. *)
(* Modified by Theorem Labs, 2026-12: lf_lia_fast and lf_lia_div are taken from common/Reusable/YM05_fast.v; this file's
   own text of them, lf_lia_nodiv and their comment are removed. *)
From OSSVerify.Common.Reusable Require Export YM05.
From OSSVerify.Common.Reusable Require YM05_fast.
(* The faster lia stands in common/Reusable/YM05_fast.v; its comment says what the two tactics do.  They have a name
   here too, so that the files of this library write YM05.lf_lia_fast and YM05.lf_lia_div. *)
Ltac lf_lia_fast := YM05_fast.lf_lia_fast.
Ltac lf_lia_div := YM05_fast.lf_lia_div.
