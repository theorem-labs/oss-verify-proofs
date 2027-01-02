(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the heap interface's stack-bottom premise hiA_bot <= lo: the serializer sections take it as HBTlo; the calls of memappend_A_cps_nf, the child spec, stack_malloc_full and hiA_free discharge it; the jo_get_double_A_stmt proofs name jo_preA's conjunct; PE_STATIC_A's conjunct HBTs). *)
(* Modified by Theorem Labs, 2026-12: its proofs moved to QL3k_m0.v and QL3k_r.v; this file keeps their names. *)

From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require QL3k_m0 QL3k_r.
Export QL3k_r.
Module Mq0 := QL3k_m0.Mq0.
Module Mq1 := QL3k_m0.Mq1.
Module Mq2 := QL3k_m0.Mq2.
Module Mq3 := QL3k_r.Mq3.
Module Mq4 := QL3k_r.Mq4.
