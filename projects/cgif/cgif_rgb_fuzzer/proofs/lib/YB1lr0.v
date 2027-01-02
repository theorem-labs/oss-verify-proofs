(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the closed start-up certificate stated for either CONFIG_RSEQ flag and checked at both, the flag passed to check and init_acs_of_g, over the hand-off states and band join state computed from the run in YB01r.v with the recorded plan renumbered; trb_startup_closed stated over the run's ProcInput and mmap base in place of its separate fields, with the launch premises valid_launch and entry_launch_ok_va in place of entry_stack_fits and the recorded-kernel premise on the run's kernel, SINV0, argH0 and E0 over the input, and the certificate taken at the run's own flag; valid_input's channel-reader conjunct Hrdr passed to trb_startup for cs_ok's new co_rdr field). *)
(* Modified by Theorem Labs, 2026-12: cut from lib/YB1l.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: the part of its certificate startup_cert at CONFIG_RSEQ 0 up to the PVia join, where it hands off to YB1l0l.v and YB1l0g.v, in the form of projects/curl/fuzz_bufq/proofs/lib/R/A/AB1m0.v. *)
From Stdlib Require Import PeanoNat.
From OSSVerify.Proofs.cgif.cgif_rgb_fuzzer.lib Require Import YK0a YA01 YA0c YA02 YA0h YB11 YB1g YB1k YB1ld.
Import APG.
Lemma startup_cert_root :
check TSEGS IT0 TRB NX0G YA02.LIMIT (APC.rseq_z false) (XNG TSEGS trb_XN1) XE0 XB0 (HS_root (APC.rseq_z false)) Nat.eqb KC0 BFUEL FUEL None
(init_acs_of_g (APC.rseq_z false) TRB) (root_plan (APC.rseq_z false)) = COk root_shape.
Proof. vm_cast_no_check (@eq_refl cres (COk root_shape)). Qed.
