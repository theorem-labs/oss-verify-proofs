(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YQ06.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the place_declined_b premise of the revision's mmap; grant_ok's Linux placement test; the revision's munmap (errno arm, cut, allocation mark); the vDSO pair and its reserved region; the page-rounded brk; mremap's new answers; mprotect's vDSO gate; the node obligation sys_rob and the new system calls); with libreac/fuzz_boxreg's repair of its copy of this file (its proofs/lib/Reusable/YQ06.v). *)
From OSSVerify.Common.Reusable Require Export YQ06.
