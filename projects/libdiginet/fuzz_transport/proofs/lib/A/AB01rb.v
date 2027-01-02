(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: generated for libdiginet/fuzz_transport's asan image from the start-up collector of record (both-arms ColA d198e5a14160) run in the donor workspace with fuzz_transport's image, relocated plan (itabranges whole .text; probe-measured tail 50 x [XMemset*41]) and table; the pass-2 collector log, sha256 d96720c54ad7 *)
(* Modified by Theorem Labs, 2026-11: made from libreac/fuzz_decode's A/AB01r.v (itself made from libreac/fuzz_boxreg's) for libdiginet/fuzz_transport, in place of the recorded hand-off states of AB01.v and the recorded join state of AB03.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with Reusable/PlanRegen.v, the plan's variables renumbered by a map read from this unit's probes; the hand-off states collected in one run of the check. *)
(* Modified by Theorem Labs, 2026-12: cut from lib/A/AB01r.v at theorem-labs/oss-verify-proofs commit
   1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: the definitions that its two computed runs use, unchanged. *)
(* Modified by Theorem Labs, 2026-12: the start-up run is computed by the fast checker of common/Reusable/PlanEq.v,
   over the table of the instructions that the run visits ([startup_visited] in AB01rv.v) in place of the ranges of
   the text. *)
(* The definitions of the start-up run's hand-off states and its band join state, per value [r]
   of the run's CONFIG_RSEQ flag (0 or 1), which AB01r0.v and AB01r1.v compute from the run
   rather than take from a record.  The recorded
   plan [AB05.startup_plan_tfib] is checked with its fresh variables renumbered ([vsh]) and
   its one [PVia] join state and floor replaced ([PlanRegen.pvia_set]); the recorded
   [AB01.HS_tfib] and [AB03.JS_tfib_band] were written against the released model's launch. *)
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.libdiginet.fuzz_transport.images Require Import Asan.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import
YK11 YK0c YK09 YA01 YA0c YA02 YA0h PlanRegen.
From OSSVerify.Common.Reusable Require PlanEq.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.A Require Import AB12 AB1h AB1l AB05 AB01rv.
Import ListNotations.
Import AX2. Import APG.
Open Scope Z_scope.

(* The table of the instructions that [startup_visited] (AB01rv.v) lists.  It is a constant because the
   virtual machine computes a constant once for all uses. *)
Definition ITS : itab := mk_itab_ranges TSEGS startup_visited.
(* the certificate's own check in its fast form (PlanEq.v of common/Reusable), at flag [r], from
   state [cs] under loop context [lc] *)
Definition chk_from (r : Z) (HS : nat -> option acs) (lc : option loopctx) (cs : acs) (p : plan) : cres :=
PlanEq.checkF TSEGS ITS TFIB NX0G YA02.LIMIT r (XNG TSEGS tfib_XN1) XE0 XB0 HS
(fun _ _ => true) 0%nat 400000%nat 3000%nat lc cs p.
(* the same check run once by [check_collF] (PlanEq.v), giving each hand-off it reaches
   to PlanRegen's [hvisit], from [bm] (the collector's fuel left and its hand-off map) *)
Definition coll_from (r : Z) (lc : option loopctx) (cs : acs) (p : plan) (bm : nat * list (nat * acs)) : cres * (nat * list (nat * acs)) :=
PlanEq.check_collF TSEGS ITS TFIB NX0G YA02.LIMIT r (XNG TSEGS tfib_XN1) XE0 XB0
(fun _ _ => true) 0%nat 400000%nat _ hvisit 3000%nat lc cs p bm.
Definition chk (r : Z) (HS : nat -> option acs) (p : plan) : cres :=
chk_from r HS None (init_acs_of_g r TFIB) p.

(* 0. The plan's variables, renumbered to the new run.  The launch has two more plan
   variables ([V_G] at 9, [V_GID] at 11, so the released [V_HW] 9 is 10 now, NX0G 10 -> 12:
   Reusable/YA01.v), and the run reads two auxv values no variable denotes, so its fresh
   variables are four higher: the probe A/ZZ_tstart.v (its output ZZTRA_U0/U1/S0/S1) stops at
   the plan's [PVia 1], whose arms open with [PCaseDisj (ELit 2147446784) (escale 4096
   (EVar 275))], with register 10 holding [4096 * EVar 279], at both flags.  The step at the
   plan's [PBump 391], above the band join, is read by the same probe from the computed join
   state with the four-shift alone (output ZZTRA_V4_0/1): at both flags it stops at the plan's
   [PBump 395] with the run's counter at 397, two above it, so from the plan's 391 up the
   shift is six.  Under this map the whole certificate is COk at both flags with A/AB1m.v's
   [startup_shape] (output ZZTRA_C0/C1). *)
Definition vsh (v : nat) : nat :=
if Nat.ltb v 9 then v else if Nat.eqb v 9 then 10%nat
else if Nat.ltb v 391 then (v + 4)%nat else (v + 6)%nat.
Definition plan_sh : plan := psh vsh startup_plan_tfib.
(* 1. The plan with its join state refused: the run up to the [PVia] and the state there. *)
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
collect_handoffs1 60 (coll_from r None js cont) [].
