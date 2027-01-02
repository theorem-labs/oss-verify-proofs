(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the closed start-up certificate stated for either CONFIG_RSEQ flag and checked at both, the flag passed to check and init_acs_of_g, over the hand-off states and band join state computed from the run in YB00r.v with the recorded plan renumbered; tra_startup_closed stated over the run's ProcInput and mmap base in place of its separate fields, with the launch premises valid_launch and entry_launch_ok_va in place of entry_stack_fits and the recorded-kernel premise on the run's kernel, SINV0, argH0 and E0 over the input, and the certificate taken at the run's own flag; valid_input's channel-reader conjunct Hrdr passed to tra_startup for cs_ok's new co_rdr field). *)
(* Modified by Theorem Labs, 2026-12: cut from lib/YB0q.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: its definitions, with the root plan and its shape added, and with startup_shape_le, startup_shape_gt and the table HS_root from projects/curl/fuzz_bufq/proofs/lib/R/A/AB1md.v, here over the states band_le and band_gt of YB00rd.v. *)
From Stdlib Require Import PeanoNat ZArith List.
From OSSVerify.Proofs.cgif.cgif_rgb_fuzzer.lib Require Import YK0d YK0a YA0c YA0e YB0l YB04 YB00r StartupSplit.
Local Set Warnings "-abstract-large-number".
Import AX2. Import APG. Import APSG.
Open Scope Z_scope.
Definition BFUEL : nat := 400000%nat.
Definition KC0 : nat := 0%nat.
Definition FUEL : nat := 3000%nat.
Definition IT0 : itab := mk_itab_ranges TSEGS startup_plan_tra_ranges.
Lemma IT0_ok : itab_sound TSEGS IT0.
Proof. apply mk_itab_ranges_sound. Qed.
Definition hole_le_tra (h1 h2 : nat) : bool := true.
Definition startup_shape : shape :=
SCase (EVar 6) 10 (SAlt2 (SAlt2 (SAlt2 (SHole 14) (SHole 15)) (SAlt2 (SAlt2 (SHole 12) (SHole 13)) (SAlt2 (SAlt2 (SHole 10) (SHole 11)) (SAlt2 (SHole 8) (SHole 9))))) (SAlt2 (SAlt2 (SAlt2 (SHole 6) (SHole 7)) (SAlt2 (SHole 4) (SHole 5))) (SAlt2 (SAlt2 (SAlt2 (SHole 2) (SHole 3)) (SAlt2 (SHole 0) (SHole 1))) (SAlt2 (SAlt2 (SHole 42) (SHole 43)) (SAlt2 (SHole 40) (SHole 41))))))
(SCase (EVar 6) 1802 (SAlt2 (SAlt2 (SAlt2 (SHole 30) (SHole 31)) (SAlt2 (SAlt2 (SHole 28) (SHole 29)) (SAlt2 (SAlt2 (SHole 26) (SHole 27)) (SAlt2 (SHole 24) (SHole 25))))) (SAlt2 (SAlt2 (SAlt2 (SHole 22) (SHole 23)) (SAlt2 (SHole 20) (SHole 21))) (SAlt2 (SAlt2 (SAlt2 (SHole 18) (SHole 19)) (SAlt2 (SHole 16) (SHole 17))) (SAlt2 (SAlt2 (SHole 46) (SHole 47)) (SAlt2 (SHole 44) (SHole 45))))))
(SAlt2 (SAlt2 (SHole 39) (SAlt2 (SHole 38) (SAlt2 (SHole 37) (SHole 36)))) (SAlt2 (SAlt2 (SHole 35) (SHole 34)) (SAlt2 (SAlt2 (SHole 33) (SHole 32)) (SAlt2 (SHole 49) (SHole 48)))))).

(* The root plan's two hand-offs are 50 and 51: the plan's own are 0 to 49. *)
Definition HS_root (r : Z) (h : nat) : option acs :=
if Nat.eqb h 50 then Some (band_le (JS_tra_r r)) else if Nat.eqb h 51 then Some (band_gt (JS_tra_r r)) else None.
Definition root_shape : shape := SCase (EVar 6) 10 (SHole 50) (SHole 51).
Definition root_plan (r : Z) : plan :=
pvia_cont_set (PSplit (EVar 6) 10 (PHandoff 50) (PHandoff 51)) (startup_plan_tra_r r).
Definition startup_shape_le : shape := match startup_shape with SCase _ _ s _ => s | s => s end.
Definition startup_shape_gt : shape := match startup_shape with SCase _ _ _ s => s | s => s end.
