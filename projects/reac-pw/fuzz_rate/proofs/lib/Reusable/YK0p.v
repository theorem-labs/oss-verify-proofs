(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK0p.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (fdchan's third conjunct, the launch's channel-reader flag, carried in cs_ok (co_rdr) and threaded to the fd sites; the auxiliary vector sized by the run's CONFIG_RSEQ flag; the vvar/vDSO pair in the initial model and its reservations; the launch's ProcInput, mmap base and entry draw; the run's segment list with the vDSO pair and the system-call nodes' robustness facts; a system call's buffer access check; the launch's string area with the exec file name). *)
From OSSVerify.Common.Reusable Require Export YK0p.
