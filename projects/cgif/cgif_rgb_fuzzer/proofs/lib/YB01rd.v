(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made for LPS 727298f3 in place of the recorded hand-off states of YB01.v and the recorded band join state of YB03.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with PlanRegen.v (the hand-off states collected in one run of the check), and the recorded plan's variables renumbered by a map read from the run; the AsanUbsan twin of YB00r.v. *)
(* The definitions that compute the trb (AsanUbsan) start-up run's hand-off states and its band
   join state from the run, per value [r] of the run's CONFIG_RSEQ flag (0 or 1); [YB01r0.v] and
   [YB01r1.v] compute them, as [YB00r0.v] and [YB00r1.v] do for the Asan build. The recorded plan
   [YB05.startup_plan_trb] is checked with its variables renumbered ([vsh]) and its one [PVia]
   join state and floor replaced ([PlanRegen.pvia_set]); the recorded [YB01.HS_trb] and
   [YB03.JS_trb_band] were written against the released model's launch. *)
(* Modified by Theorem Labs, 2026-12: cut from lib/YB01r.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: its definitions, with the join state's two ranges band_le and band_gt from projects/curl/fuzz_bufq/proofs/lib/R/A/AB1md.v added; YB01r0.v and YB01r1.v compute the join states with them, and YB01r0l.v, YB01r0g.v, YB01r1l.v and YB01r1g.v the hand-off states. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.cgif.cgif_rgb_fuzzer.lib Require Import YK0d YK0a YA01 YA0c YA02 YA0h PlanRegen YB11 YB1g YB1k YB05.
Import ListNotations.
Import AX2. Import APG.
Open Scope Z_scope.

(* the certificate's own check, at flag [r], from state [cs] under loop context [lc] *)
Definition chk_from (r : Z) (HS : nat -> option acs) (lc : option loopctx) (cs : acs) (p : plan) : cres :=
check TSEGS (mk_itab_ranges TSEGS startup_plan_trb_ranges) TRB NX0G YA02.LIMIT r (XNG TSEGS trb_XN1) XE0 XB0 HS
(fun _ _ => true) 0%nat 400000%nat 3000%nat lc cs p.
(* the same check run once by [check_coll] (YA0c.v), giving each hand-off it reaches to
   PlanRegen's [hvisit], from [bm] (the collector's fuel left and its hand-off map) *)
Definition coll_from (r : Z) (lc : option loopctx) (cs : acs) (p : plan) (bm : nat * list (nat * acs)) : cres * (nat * list (nat * acs)) :=
check_coll TSEGS (mk_itab_ranges TSEGS startup_plan_trb_ranges) TRB NX0G YA02.LIMIT r (XNG TSEGS trb_XN1) XE0 XB0
(fun _ _ => true) 0%nat 400000%nat _ hvisit 3000%nat lc cs p bm.
Definition chk (r : Z) (HS : nat -> option acs) (p : plan) : cres :=
chk_from r HS None (init_acs_of_g r TRB) p.

(* 0. The plan's variables, renumbered to the new run (the probe record of this unit,
   notes/probe-cgif__cgif_rgb_fuzzer.md, rounds P4 and P5).  The launch has two more plan
   variables ([V_G] at 9, [V_GID] at 11, so the released [V_HW] 9 is 10 now, NX0G 10 -> 12),
   and the run reads two auxv values no variable denotes, so its fresh variables are four
   higher: a probe build of this unit (markers ZZVIAB_ARMS0/1) stops the unrenumbered run at
   the band arms' [PCaseDisj (ELit 2147446784) (escale 4096 (EVar 275))] with register 10
   holding [4096 * EVar 279], at both flags.  Two more fresh variables come between the band
   join and the plan's [PBump 391]: with the four-shift alone, the next probe build
   (markers ZZCONTB_END0/1) stops the run from the computed join state at [PBump 395] with the
   counter at 397, at both flags.  Read, not chosen. *)
Definition vsh (v : nat) : nat :=
if Nat.ltb v 9 then v else if Nat.eqb v 9 then 10%nat
else if Nat.ltb v 391 then (v + 4)%nat else (v + 6)%nat.
Definition plan_sh : plan := psh vsh startup_plan_trb.
(* 1. The plan with its join state refused: the run up to the [PVia] and the state there.
   No hand-off lies before the [PVia]; if one did, this would stop at it and the certificate
   would be red. *)
Definition plan_stop : plan := pvia_set JS_STOP 0 plan_sh.
Definition cs_via (r : Z) : acs :=
match chk r (fun _ => None) plan_stop with CErr _ (PVia _ _ _ _ _) cs => cs | _ => JS_STOP end.
(* 2. The join state: the join of the two arms' end states; its floor is its own counter. *)
Definition js_of (r : Z) (cs : acs) : acs :=
match via_arms plan_sh with
| Some karms =>
match via_join (fun lc c p => chk_from r (fun _ => None) lc c p) node_casedisj_g 1 cs karms with
| Some js => js
| None => JS_STOP
end
| None => JS_STOP
end.
(* 3. The plan with that join state, and every hand-off state of the run, collected by
   checking the [PVia]'s continuation from the join state, which is what [check] does
   there: in one run ([collect_handoffs1]), the map [collect_handoffs] makes in one run per
   state it adds. *)
Definition plan_r (js : acs) : plan := pvia_set js (nxt js) plan_sh.
Definition cont : plan := match via_cont plan_sh with Some k => k | None => PContra end.
Definition HSL (r : Z) (js : acs) : list (nat * acs) :=
collect_handoffs1 120 (coll_from r None js cont) [].
(* 4. The join state in the two ranges of [EVar 6] that the continuation's first split makes, as that
   split makes them: the check from either one takes that side of the split and hands off at its hand-offs
   only, and the two sides have no hand-off in common. *)
Definition band_le (j : acs) : acs := match erange (kn j) (EVar 6) with
| Some (lo, _) => set_kn j (KRange (EVar 6) lo 10 :: kn j) | None => j end.
Definition band_gt (j : acs) : acs := match erange (kn j) (EVar 6) with
| Some (_, hi) => set_kn j (KRange (EVar 6) (10 + 1) hi :: kn j) | None => j end.
