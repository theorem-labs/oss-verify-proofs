(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the heap interface's stack-bottom premise hiA_bot <= lo: json_object_new_boolean_A_cps, json_object_new_int64_A_cps, json_object_new_uint64_A_cps, printbuf_new_A_cps and printbuf_free_A_cps take it after alloc_ceiling <= lo). *)
(* Modified by Theorem Labs, 2026-12: its proofs moved to QJZd_r.v and QJZd_m1.v; this file keeps their names. *)

From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require QJZd_r QJZd_m1.
Export QJZd_r.
Module Mq0 := QJZd_r.Mq0.
Module Mq1 := QJZd_m1.Mq1.
Module Mq2 := QJZd_m1.Mq2.
Module Mq3 := QJZd_m1.Mq3.
Module Mq4 := QJZd_m1.Mq4.
Module Mq5 := QJZd_m1.Mq5.
Module Mq6 := QJZd_m1.Mq6.
Module Mq7 := QJZd_m1.Mq7.
Module Mq8 := QJZd_m1.Mq8.
Module Mq9 := QJZd_r.Mq9.
Module Mqa := QJZd_r.Mqa.
Module Mqb := QJZd_r.Mqb.
Module Mqc := QJZd_r.Mqc.
Module Mqd := QJZd_r.Mqd.
Module Mqe := QJZd_r.Mqe.
Module Mqf := QJZd_r.Mqf.
Module Mqg := QJZd_r.Mqg.
