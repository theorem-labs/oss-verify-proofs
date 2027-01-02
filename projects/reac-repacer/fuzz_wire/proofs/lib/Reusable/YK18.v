(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK18.v, with its module paths changed; srealizes_of_realizes is removed, because it is false over fuzz_grant's realizes (lib/Reusable/YK15.v, whose rz_cut realizes every T at a config the budget refuses), and srz_exit is proved directly from srz_emit1 and srz_halt. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_grant/lib/Reusable/YK18.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (munmap's ENOMEM refusal arm; the run_segments robustness facts of the syscall nodes); internal commit ids in comments replaced by public commits or removed. *)
From OSSVerify.Common.Reusable Require Export YK18.
