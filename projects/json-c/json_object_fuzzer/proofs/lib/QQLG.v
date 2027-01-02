(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: its proofs moved to QQLG_m0.v and QQLG_r.v; this file keeps their names. *)

From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require QQLG_m0 QQLG_r.
Export QQLG_r.
Module Mq0 := QQLG_m0.Mq0.
Module Mq1 := QQLG_m0.Mq1.
Module Mq2 := QQLG_r.Mq2.
Module Mq3 := QQLG_r.Mq3.
Module Mq4 := QQLG_m0.Mq4.
Module Mq5 := QQLG_r.Mq5.
Module Mq6 := QQLG_m0.Mq6.
Module Mq7 := QQLG_r.Mq7.
Module Mq8 := QQLG_r.Mq8.
Module Mq9 := QQLG_m0.Mq9.
Module Mqa := QQLG_m0.Mqa.
Module Mqb := QQLG_m0.Mqb.
Module Mqc := QQLG_r.Mqc.
Notation mulhu_shl32 := QQLG_r.mulhu_shl32 (only parsing).
Notation multf3_code := QQLG_r.multf3_code (only parsing).
Notation multf3_core1 := QQLG_r.multf3_core1 (only parsing).
Notation multf3_core_pc := QQLG_r.multf3_core_pc (only parsing).
Notation multf3_entry := QQLG_r.multf3_entry (only parsing).
Notation multf3_mid := QQLG_r.multf3_mid (only parsing).
Notation multf3_mid_pc := QQLG_r.multf3_mid_pc (only parsing).
