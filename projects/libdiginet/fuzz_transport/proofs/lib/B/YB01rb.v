(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: generated for libdiginet/fuzz_transport image B (asan-ubsan) from its own collector run (pass 2, pass2.B.log (sha256 32c44072a43b; internal record): 220 leaves = 50 hand-offs at main 0x80e00 + 168 spins + 2 merges, 0 failure leaves) on the pinned fuzz_transport.asan-ubsan (sha256 41113a03c82fde8282db830ab5f4fbe376e392a38d22670b8cb8c9f02969ece4); the donor file's form, this image's states. *)
(* Modified by Theorem Labs, 2026-11: made from libreac/fuzz_decode's B/YB01r.v (itself made from libreac/fuzz_boxreg's B/AB01r.v) for libdiginet/fuzz_transport's image-B library (lib/B, YB names), in place of the recorded hand-off states of YB01.v and the recorded join state of YB03.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with Reusable/PlanRegen.v, the plan's variables renumbered by a map read from this unit's probes; the hand-off states collected in one run of the check. *)
(* Modified by Theorem Labs, 2026-12: cut from lib/B/YB01r.v at theorem-labs/oss-verify-proofs commit
   1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: the definitions that its two computed runs use, unchanged. *)
(* Modified by Theorem Labs, 2026-12: the start-up run is computed by the fast checker of common/Reusable/PlanEq.v,
   over the table of the instructions that the run visits ([startup_visited] in YB01rv.v) in place of the ranges of
   the text. *)
(* The definitions of the start-up run's hand-off states and its band join state, per value [r]
   of the run's CONFIG_RSEQ flag (0 or 1), which YB01r0.v and YB01r1.v compute from the run
   rather than take from a record.  The recorded
   plan [YB05.startup_plan_tfib] is checked with its fresh variables renumbered ([vsh]) and
   its one [PVia] join state and floor replaced ([PlanRegen.pvia_set]); the recorded
   [YB01.HS_tfib] and [YB03.JS_tfib_band] were written against the released model's launch. *)
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.libdiginet.fuzz_transport.images Require Import AsanUbsan.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import
YK11 YK0c YK09 YA01 YA0c YA02 YA0h PlanRegen.
From OSSVerify.Common.Reusable Require PlanEq.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.B Require Import YB12 YB1h YB1l YB05 YB01rv.
Import ListNotations.
Import AX2. Import APG.
Open Scope Z_scope.

(* The table of the instructions that [startup_visited] (YB01rv.v) lists.  It is a constant because the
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
   variables are four higher: the probe B/ZZ_tstartB.v (its output ZZTRB_U0/U1/S0/S1) stops at
   the plan's [PVia 1], whose arms open with [PCaseDisj (ELit 2147446784) (escale 4096
   (EVar 275))], with register 10 holding [4096 * EVar 279], at both flags.  The step at the
   plan's [PBump 391], above the band join, is read by the same probe from the computed join
   state with the four-shift alone (output ZZTRB_V4_0/1): at both flags it stops at the plan's
   [PBump 395] with the run's counter at 397, two above it, so from the plan's 391 up the
   shift is six.  Under this map the whole certificate is COk at both flags with B/YB1m.v's
   [startup_shape] (output ZZTRB_C0/C1). *)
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
