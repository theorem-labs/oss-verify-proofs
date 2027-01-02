(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK09.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: the unused image records ASAN and BOTH (an ancestor unit's binaries) and the definitions that existed only for them (ASAN_TEXT_LO, ASAN_TEXT_N, asan_init, BOTH_TEXT_LO, BOTH_TEXT_N, both_init) are removed; the rest of the file is cgif_file_fuzzer's text with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the CONFIG_RSEQ-sized auxiliary vector; the start-up nodes' CONFIG_RSEQ argument; the reserved tail past the image's segments and the maps kept clear of it; binary addresses). *)
From OSSVerify.Common.Reusable Require Export YK09.
