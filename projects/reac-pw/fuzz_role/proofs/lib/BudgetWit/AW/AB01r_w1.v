(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs: the 50 hand-off states (and the pass-1 join state) are fuzz_role.asan's own, collected by the start-up collector (coq/ColA.v d198e5a14160, hsform.py eb5d13059ca8) running the donor checker of proofs/cgif/cgif_file_fuzzer on this image with the plan probed for it (tail XMemset*50); header and Requires from proofs/cgif/cgif_file_fuzzer/lib/A with module paths changed *)
(* Modified by Theorem Labs, 2026-11: made from A/AB01.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w); then made for LPS 727298f3 in place of the recorded hand-off states of AB01_w.v and the recorded join state of AB03_w.v: both computed in the build from the start-up run at the 16 GiB limit by check, per CONFIG_RSEQ flag (split as plugin-hostd/fuzz_command's A/AB01rb.v, AB01r0.v and AB01r1.v), with BudgetWit/AW/PlanRegen_w.v (as A/AB01r.v; the hand-off states collected in one run of the check), the plan's fresh variables renumbered by values read from probes of fuzz_role.asan's run at the 16 GiB limit. *)
(* Modified by Theorem Labs, 2026-12: the states are those of A/AB01r1.v, not of a run of this file; [CS_VIA_1] and the
   imports that are not needed any more are taken out. *)
(* The band join state and the hand-off states of the start-up run at CONFIG_RSEQ flag 1: those of
   A/AB01r1.v, because the run is the same at both limits. *)
From OSSVerify.Proofs.reac_pw.fuzz_role.lib.Reusable Require Import YK09.
From OSSVerify.Proofs.reac_pw.fuzz_role.lib.A Require AB01r1.
Import APC.
Definition JS_1 : acs := AB01r1.JS_1.
Definition HSL_1 : list (nat * acs) := AB01r1.HSL_1.
