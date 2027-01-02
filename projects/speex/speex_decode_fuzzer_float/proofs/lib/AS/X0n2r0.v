(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the recorded hand-off states are replaced by the join and hand-off states computed in the build per CONFIG_RSEQ flag by PlanRegen's collectors over the start-up check, the hand-off states collected in one run of the check, with the plan's fresh variables renumbered by maps read from probe runs). *)
(* Modified by Theorem Labs, 2026-12: cut from lib/AS/X0n2.v: the join states and the hand-off states at the CONFIG_RSEQ value 0. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.speex.speex_decode_fuzzer_float.lib.AS Require Import X0m4 X0li X0lh X0ly X0lj X0kj X0lv X0n6 X0n4 PlanRegen X0n2d.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

(** The join states of the plan's two [PVia]s (ids 0 and 3), collected from the seeds. *)
Definition JS_0 : list (nat * acs) := Eval vm_compute in
  collect_js ASAN_A 12 (fun J => su_check 0 (HJ J) (pjs_arms J su_P)) su_seed [].
(** The plan with these join states: X0n2.v's [su_plan 0]. *)
Definition su_plan_0 : plan := pjs (hlookup JS_0) su_P.
Definition RUN_0 : cres * (nat * list (nat * acs)) := Eval vm_compute in su_coll 0 su_plan_0 (12%nat, []).
Definition HL_0 : list (nat * acs) := Eval vm_compute in coll_map RUN_0.
