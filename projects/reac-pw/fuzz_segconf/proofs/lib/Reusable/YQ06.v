(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YQ06.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_grant/lib/Reusable/YQ06.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the place_declined_b premise of the mmap decline; the vDSO pair and vDSO steps; munmap's refusal; the placement rule of mmap grants; brk growth's alignment premises; read_cstr's address bound). *)
(* Modified by Theorem Labs, 2026-11: its comments call the build cluster by its name. *)
From OSSVerify.Common.Reusable Require Export YQ06.
