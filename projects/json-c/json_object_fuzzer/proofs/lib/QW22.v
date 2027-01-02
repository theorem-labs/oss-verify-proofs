(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the heap interface's stack-bottom premise hiA_bot <= lo: mf_genA, mf_scalarA, new_double_s_A_stmt and printbuf_new32_A_cps take it after alloc_ceiling <= lo, and the printbuf_new_A_cps and mf_genA calls pass it). *)
(* Modified by Theorem Labs, 2026-12: its proofs moved to QW22_m0.v and QW22_r.v; this file keeps their names. *)

From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require QW22_m0 QW22_r.
Export QW22_r.
Module Mq0 := QW22_m0.Mq0.
Module Mq1 := QW22_m0.Mq1.
Module Mq2 := QW22_m0.Mq2.
Module Mq3 := QW22_m0.Mq3.
Module Mq4 := QW22_r.Mq4.
Module Mq5 := QW22_m0.Mq5.
Module Mq6 := QW22_m0.Mq6.
Module Mq7 := QW22_r.Mq7.
Module Mq8 := QW22_m0.Mq8.
