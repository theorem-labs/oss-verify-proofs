(* Machine-generated data computed from the task's compiled program image (the start-up checker's hand-off states, collected by running the checker over the image); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: the 50 hand-off states are fuzz_segconf.asan's own, collected by the start-up collector of tools/startup (the start-up tool set of record, hsform.py 9747a6731b7e) running the donor checker of proofs/cgif/cgif_file_fuzzer on this image with the plan of A/AB05.v probed for it; module paths changed; the comment line above is fuzz_command's (A/AB01.v). *)
(* Modified by Theorem Labs, 2026-11: made from A/AB01.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w); then made for LPS 727298f3 in place of the recorded hand-off states of AB01_w.v and the recorded join state of AB03_w.v: both computed in the build from the start-up run at the 16 GiB limit by check, per CONFIG_RSEQ flag, with BudgetWit/AW/PlanRegen_w.v (as A/AB01r.v), the plan's variables renumbered as in A/AB01r.v; split per CONFIG_RSEQ flag as plugin-hostd/fuzz_command's BudgetWit/AW/AB01r_wb.v, AB01r_w0.v and AB01r_w1.v (the hand-off states collected arm by arm of the continuation's first case split); the shape of reac-pw/fuzz_role's copy. *)
(* Modified by Theorem Labs, 2026-12: CS_VIA_0, JS_0 and the first case split's arms moved to AB01r_w0s.v, and each arm's hand-off states to AB01r_w0a0.v to AB01r_w0a2.v; HSL_0 joins them in arm order, the value of HSL_arms 0 JS_0. *)
(* Modified by Theorem Labs, 2026-12: the states are those of A/AB01r0s.v and A/AB01r0.v, not of a run at this limit;
   AB01r_w0s.v and AB01r_w0a0.v to AB01r_w0a2.v, [CS_VIA_0] and the imports that are not needed any more are out. *)
(* The band join state and the hand-off states of the start-up run at CONFIG_RSEQ flag 0: those of
   A/AB01r0s.v and A/AB01r0.v, because the run is the same at both limits. *)
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YK09.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A Require AB01r0s AB01r0.
Import APC.
Definition JS_0 : acs := AB01r0s.JS_0.
Definition HSL_0 : list (nat * acs) := AB01r0.HSL_0.
