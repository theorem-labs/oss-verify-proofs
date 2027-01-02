(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (munmap's ENOMEM answer (refusal_b_215, acfg_family_off_215) and its place among the allocation-marked syscalls; the model's three vDSO step cases in the sstep_cfg inversions; sstep_cfg_sys_inv). *)
From OSSVerify.Common.Reusable.R Require Export Cfg.
