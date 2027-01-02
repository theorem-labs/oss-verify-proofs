(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the heap interface's stack-bottom premise hiA_bot <= lo: json_tokener_free_A_cps, tokfree_segB, tokfree_loopA, memappend_A_rebase, maybe_free_x_A, mf_xstrA and mfx_entryA take it after alloc_ceiling <= lo; its sections take it as HBTlo; the calls of mf_genA, tokfree_bodyA, hiA_malloc, hiA_free, mfx_entryA, mf_xstrA and tf_loopB discharge it). *)
(* Modified by Theorem Labs, 2026-12: its proofs moved to Qiiq_m0.v and Qiiq_r.v; this file keeps their names. *)

From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require Qiiq_m0 Qiiq_r.
Export Qiiq_r.
Module Mq0 := Qiiq_m0.Mq0.
Module Mq1 := Qiiq_m0.Mq1.
Module Mq2 := Qiiq_m0.Mq2.
Module Mq3 := Qiiq_m0.Mq3.
Module Mq4 := Qiiq_m0.Mq4.
Module Mq5 := Qiiq_m0.Mq5.
Module Mq6 := Qiiq_m0.Mq6.
Module Mq7 := Qiiq_m0.Mq7.
Module Mq8 := Qiiq_r.Mq8.
Module Mq9 := Qiiq_r.Mq9.
Module Mqa := Qiiq_r.Mqa.
Module Mqb := Qiiq_r.Mqb.
Module Mqc := Qiiq_m0.Mqc.
Module Mqd := Qiiq_r.Mqd.
Module Mqe := Qiiq_r.Mqe.
Notation obj_capA := Qiiq_r.obj_capA (only parsing).
