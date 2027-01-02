(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs: the 50 hand-off states are fuzz_pin.asan's own, collected by the start-up collector of tools/startup (the start-up tool set at tools, hsform.py eb5d13059ca8) running the donor checker of proofs/cgif/cgif_file_fuzzer on this image with the plan probed for it (lib/A/AB05.v: tail XMemset*23, PMmap, XMemset*2); 0 filled holes; header and Requires from proofs/cgif/cgif_file_fuzzer/lib/A/AB01.v, module paths changed to this unit's lib/Reusable *)
(* Modified by Theorem Labs, 2026-11: made from A/AB01.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w); then made for LPS 727298f3 in place of the recorded hand-off states of AB01_w.v and the recorded join state of AB03_w.v: both computed in the build from the start-up run at the 16 GiB limit by check, per CONFIG_RSEQ flag, with BudgetWit/AW/PlanRegen_w.v, split per flag (AB01r_wb.v definitions, AB01r_w0.v and AB01r_w1.v, joined in AB01r_w.v) as A/AB01r*.v; the hand-off states collected in one run of the check; the plan's variables renumbered by values read from probes of that run; internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: the states are those of A/AB01r1.v, not of a run of this file; [CS_VIA_1] and the
   imports that are not needed any more are taken out. *)
(* The band join state and the hand-off states of the start-up run at CONFIG_RSEQ flag 1: those of
   A/AB01r1.v, because the run is the same at both limits. *)
From OSSVerify.Proofs.reac_pw.fuzz_pin.lib.Reusable Require Import YK09.
From OSSVerify.Proofs.reac_pw.fuzz_pin.lib.A Require AB01r1.
Import APC.
Definition JS_1 : acs := AB01r1.JS_1.
Definition HSL_1 : list (nat * acs) := AB01r1.HSL_1.
