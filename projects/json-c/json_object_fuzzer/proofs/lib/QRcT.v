(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the heap interface's stack-bottom premise hiA_bot <= lo: the tokparse proof names jo_preA's conjunct and keeps it in the clear before json_tokener_free_A_cps; the deep-copy sections take it as HBTlo; the calls of json_tokener_parse_ex_A_cps, json_tokener_free_A_cps, PUT, array_list_add_A_cps and IH discharge it). *)
(* Modified by Theorem Labs, 2026-12: its proofs moved to QRcT_m0.v and QRcT_r.v; this file keeps their names. *)

From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require QRcT_m0 QRcT_r.
Export QRcT_r.
Module Mq0 := QRcT_m0.Mq0.
Module Mq1 := QRcT_m0.Mq1.
Module Mq2 := QRcT_m0.Mq2.
Module Mq3 := QRcT_r.Mq3.
Notation servalA := QRcT_r.servalA (only parsing).
