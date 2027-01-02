(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK12.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the launch's [entry_launch_ok_va] fact; the launch's twenty-field ProcInput; the auxv of 27 or 29 pairs by the CONFIG_RSEQ flag; the top-anchored entry stack of the revision; the entry stack image over the launch's ProcInput); launch_auxv / vdso_text_base at the entry's stack pointer (LPS b84e73ef); internal commit ids in comments replaced by public commits or removed. *)
From OSSVerify.Common.Reusable Require Export YK12.
