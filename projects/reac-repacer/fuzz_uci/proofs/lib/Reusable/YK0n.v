(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK0n.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (sstep_instr_inv's three vDSO step arms; the argc-overlay lemmas (init_first8, enum_state, init_eq_enum_state) over entry_stack_image of the launch input ProcInput and mmap base; the exit run lemmas over run_segments and the run's vDSO initial model; re-indented). *)
From OSSVerify.Common.Reusable Require Export YK0n.
