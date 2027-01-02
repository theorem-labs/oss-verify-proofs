(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the heap interface's stack-bottom premise hiA_bot <= lo: the parse_i64_A_stmt proofs name it; the OBL_STACK_MALLOC_FULL calls discharge it). *)
(* Modified by Theorem Labs, 2026-12: its proofs moved to QLHv_m0.v and QLHv_r.v; this file keeps their names. *)

From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require QLHv_m0 QLHv_r.
Export QLHv_r.
Module Mq0 := QLHv_m0.Mq0.
Notation json_parse_uint64_A := QLHv_r.json_parse_uint64_A (only parsing).
