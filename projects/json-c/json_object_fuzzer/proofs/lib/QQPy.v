(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the heap interface's stack-bottom premise hiA_bot <= lo: seg_entry_A0 and seg_entry_B0_stmt take it after alloc_ceiling <= lo; the hiA_stack_malloc, DUP, NEWL and FREEL calls discharge it; the PE_STATIC_A instances prove it). *)
(* Modified by Theorem Labs, 2026-12: its proofs moved to QQPy_m0.v and QQPy_r.v; this file keeps their names. *)

From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require QQPy_m0 QQPy_r.
Export QQPy_r.
Module Mq0 := QQPy_m0.Mq0.
