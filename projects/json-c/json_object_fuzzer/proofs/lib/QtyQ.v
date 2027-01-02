(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the heap interface's stack-bottom premise hiA_bot <= lo: seed_settle_A_stmt_fr takes it after alloc_ceiling <= lo; the escape and seed sections take it as HBTlo and pass it to esc_appendA, esc_iter_specialA and esc_iter_ctrlA; the pe_epilogue_AG and grs_kit_cps calls discharge it; PE_STATIC_A's conjunct HBTs or skipped). *)
(* Modified by Theorem Labs, 2026-12: its proofs moved to QtyQ_m0.v and QtyQ_r.v; this file keeps their names. *)

From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require QtyQ_m0 QtyQ_r.
Export QtyQ_r.
Module Mq0 := QtyQ_m0.Mq0.
Module Mq1 := QtyQ_r.Mq1.
Module Mq2 := QtyQ_m0.Mq2.
Module Mq3 := QtyQ_m0.Mq3.
Module Mq4 := QtyQ_m0.Mq4.
Module Mq5 := QtyQ_m0.Mq5.
Module Mq6 := QtyQ_m0.Mq6.
Module Mq7 := QtyQ_m0.Mq7.
Module Mq8 := QtyQ_r.Mq8.
Module Mq9 := QtyQ_r.Mq9.
Module Mqa := QtyQ_r.Mqa.
Module Mqb := QtyQ_m0.Mqb.
Module Mqc := QtyQ_r.Mqc.
Module Mqd := QtyQ_r.Mqd.
