(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the alloc-mark and injected-arm proofs over the revision's table; mkVmState's two new fields and sstep's three vDSO arms; ProcState's four new fields and instr_unmodeled's vDSO premise). *)
From OSSVerify.Common.Lib Require Export Acfg.
