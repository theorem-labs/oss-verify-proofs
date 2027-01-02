(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the closed start-up certificate stated for either CONFIG_RSEQ flag and checked at both, the flag passed to check and init_acs_of_g, over the hand-off states and band join state computed from the run in YB00r.v with the recorded plan renumbered; tra_startup_closed stated over the run's ProcInput and mmap base in place of its separate fields, with the launch premises valid_launch and entry_launch_ok_va in place of entry_stack_fits and the recorded-kernel premise on the run's kernel, SINV0, argH0 and E0 over the input, and the certificate taken at the run's own flag; valid_input's channel-reader conjunct Hrdr passed to tra_startup for cs_ok's new co_rdr field). *)
(* Modified by Theorem Labs, 2026-12: cut from lib/YB0q.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: the part of its certificate startup_cert at CONFIG_RSEQ 0 after the PVia join with EVar 6 at most 10, from the state band_le of YB00rd.v, in the form of projects/curl/fuzz_bufq/proofs/lib/R/A/AB1m1.v. *)
From OSSVerify.Proofs.cgif.cgif_rgb_fuzzer.lib Require Import YK0a YA01 YA0c YA02 YA0h YB06 YB0l YB0p YB00r YB0qd.
Import APG.
Lemma startup_cert_part :
check TSEGS IT0 TRA NX0G YA02.LIMIT (APC.rseq_z false) (XNG TSEGS tra_XN1) XE0 XB0 (HS_tra_r (APC.rseq_z false)) hole_le_tra KC0 BFUEL FUEL None
(band_le (JS_tra_r (APC.rseq_z false))) YB00rd.cont = COk startup_shape_le.
Proof. vm_cast_no_check (@eq_refl cres (COk startup_shape_le)). Qed.
