(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the heap interface's stack-bottom premise hiA_bot <= lo: the serializer sections take it as HBTlo and pass it to ser_litA and ser_childA; PE_STATIC_A's conjunct HBTs). *)
(* Modified by Theorem Labs, 2026-12: its proofs moved to QfHY_m0.v and QfHY_r.v; this file keeps their names. *)

From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require QfHY_m0 QfHY_r.
Export QfHY_r.
Module Mq0 := QfHY_m0.Mq0.
Module Mq1 := QfHY_m0.Mq1.
Module Mq2 := QfHY_m0.Mq2.
Module Mq3 := QfHY_m0.Mq3.
Module Mq4 := QfHY_m0.Mq4.
Module Mq5 := QfHY_r.Mq5.
Module Mq6 := QfHY_r.Mq6.
Module Mq7 := QfHY_r.Mq7.
Module Mq8 := QfHY_r.Mq8.
