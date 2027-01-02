(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: generated for libdiginet/fuzz_transport's asan image from the start-up collector of record (both-arms ColA d198e5a14160) run in the donor workspace with fuzz_transport's image, relocated plan (itabranges whole .text; probe-measured tail 50 x [XMemset*41]) and table; the pass-2 collector log, sha256 d96720c54ad7 *)
(* Modified by Theorem Labs, 2026-11: made from A/AB01r.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w): in place of the recorded hand-off states of AB01_w.v and the recorded join state of AB03_w.v, both computed in the build from the start-up run by check, per CONFIG_RSEQ flag; the hand-off states collected in one run of the check. *)
(* Modified by Theorem Labs, 2026-12: cut from lib/BudgetWit/AW/AB01r_w.v at theorem-labs/oss-verify-proofs commit
   1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: its values at the CONFIG_RSEQ flag 1, unchanged, in a file of their
   own, so that the two flags compile side by side. *)
(* Modified by Theorem Labs, 2026-12: the states are those of A/AB01r1.v, not of a run of this file; [CS_VIA_1] and
   the imports that are not needed any more are taken out. *)
(* The band join state and the hand-off states of the start-up run at CONFIG_RSEQ flag 1: those of
   A/AB01r1.v, because the run is the same at both limits. *)
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YK09.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.A Require AB01r1.
Import APC.
Definition JS_1 : acs := AB01r1.JS_1.
Definition HSL_1 : list (nat * acs) := AB01r1.HSL_1.
