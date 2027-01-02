(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK09.v, with its module paths changed and the two start-up tables ASAN and BOTH (with ASAN_TEXT_LO/N, BOTH_TEXT_LO/N, asan_init, both_init) removed: they describe the images of another program (img_hi 0x671000), and no file of libreac/fuzz_grant's lib reads them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_grant/lib/Reusable/YK09.v (donor image sha256 c2c7559b29bd), with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the CONFIG_RSEQ-sized auxiliary vector; the start-up nodes' CONFIG_RSEQ argument; binary addresses); internal commit ids in comments replaced by public commits or removed. *)
From OSSVerify.Common.Reusable Require Export YK09.
