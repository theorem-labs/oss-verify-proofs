(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from projects/cgif/cgif_file_fuzzer/proofs/lib/YA0c.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_knock/lib/Reusable/YA0c.v (fuzz_knock's released ASan tree); module paths changed to libdiginet/fuzz_codec. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the CONFIG_RSEQ auxv layout); check_coll added (the check run once over a plan, handing each state it reaches at a hand-off to the collector in Reusable/PlanRegen.v); internal commit ids in comments replaced by public commits or removed. *)
From OSSVerify.Common.Reusable Require Export YA0c.
