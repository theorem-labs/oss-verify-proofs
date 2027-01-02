(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK0h.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (launch_auxv / vdso_text_base at the entry's stack pointer (LPS b84e73ef); the launch's ProcInput and its entry-launch facts; the CONFIG_RSEQ-symbolic auxiliary vector; the stack strings at the top of the stack VMA (with the exec file name); the model's access check of a syscall buffer). *)
From OSSVerify.Common.Reusable Require Export YK0h.
