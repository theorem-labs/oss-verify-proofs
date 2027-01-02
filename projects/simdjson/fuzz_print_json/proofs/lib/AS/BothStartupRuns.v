(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the recorded start-up plan is renumbered by a map read from a probe run, and its join and hand-off states are computed in the build by the check itself, once per CONFIG_RSEQ value, instead of the recorded ones; taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/AS/BothStartupCert.v, lines 6-12, 26-30, 44-89. *)
(* Modified by Theorem Labs, 2026-12: the fuels, the instruction table, the variable map and the check of the start-up certificate, cut from lib/AS/BothStartupCert.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147; [walk_B] is new, and [chk_B] has an empty hand-off table. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.simdjson.fuzz_print_json.lib.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesB AsanPlanImagesB AsanInit AsanStartup StartupPlanBoth PlanRegen PlanWalk.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition BFUEL : nat := 400000.
Definition KC0 : nat := 0.
Definition FUEL : nat := 3000.
Definition IT0 : itab := mk_itab_ranges ASEGS startup_plan_ranges.
Lemma IT0_ok : itab_sound ASEGS IT0.
Proof. apply APS.mk_itab_ranges_sound. Qed.

(* THE RECORDED PLAN, RENUMBERED AND RECHECKED AT 727298f3.
   [startup_plan] was written against the released model's launch, whose fresh variables
   started at [NX0] = 10; the revision's launch adds [V_G] (10) and [V_GID] (11), and its
   longer auxv walk adds fresh variables before the plan's first renaming.  [F_B] is the
   plan's variable map per compaction depth ([PlanRegen.mapd]), each step read from a probe
   run of this check at the revision on this unit's binaries, in both images and at both
   CONFIG_RSEQ values, which printed the same numbers in all four runs:
   depth 0 (up to the first [PRename]): 2 higher from 10, 4 higher from 43, 6 higher from
   357 (the state just before that [PRename], counter 397, holds exactly the sixteen
   variables the rename renames -- 43 + 4, 44 + 4, 77 + 4, .., 292 + 4, 357 + 6, .., 390 + 6,
   no source of the rename missing from it and no variable of it left out of the rename, each
   carrying the facts and the mapping the recorded join state gives the old one -- and
   matching the sixteen sources in order against the state's sixteen variables gives these
   same three steps);
   depth 1: 2 higher from 10 and from 26 (just after the depth-0 [PRename] the counter is 28
   and the state's variables are 12 .. 27, and the first fresh variable after it, the
   [PFresh] page the depth-1 [PCase2] tests, is 28 = 26 + 2);
   depth 2: 2 higher from 10 and from 42 (the counter just after the depth-1 [PRename] is
   44 = 42 + 2, and that rename's sources under the depth-1 step are all in the state).
   The plan holds three [PRename] nodes, one at depth 0 and two at depth 1, so nothing is
   checked deeper than depth 2 and no deeper step is listed.  The join states of the plan's
   [PVia] nodes and the hand-off states are computed by [walk_B], from one
   run per CONFIG_RSEQ value.  Nothing here is a recorded state: the certificate
   checks each again.

   TWO CLOSED CERTIFICATES, ONE PER CONFIG_RSEQ VALUE (BothStartupCert_0.v and BothStartupCert_1.v): with the flag
   unknown [check] does not reduce to an answer, so the VM can check the plan only at a given value; [startup_cert] of
   BothStartupCert.v joins the two for every flag, and neither value is pinned. *)
Definition F_B : list (list (nat * nat)) := [[(10, 2); (43, 4); (357, 6)]; [(10, 2); (26, 2)]; [(10, 2); (42, 2)]]%nat.

Definition chk_B (r : Z) (lc : option loopctx) (cs : acs) (p : plan) : cres :=
  check ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT r XN0 XE0 XB0 (fun _ => None) KC0 BFUEL FUEL lc cs p.

(* One run of the plan by that check, with a [PVia]'s arms checked more than once: the join states of its [PVia]s, the
   hand-off states it reaches, and its shape.  [pshd] puts a state [check] refuses in every [PVia]; [walk] never reads
   it. *)
Definition walk_B (r : Z) : tabs * cres :=
  walk (chk_B r None) crange (fun _ => None) hole_of
    (fun j lo cs arms => fst (merge 40 lo (fun js => chk_B r (Some (JC j js SNil (nxt cs) lo)) cs arms) None))
    (fun p => match p with
       | PHavocCell b n k => Some (k, PHavocCell b n)
       | PCaseDisjJ b1 b2 j l k => Some (k, PCaseDisjJ b1 b2 j l)
       | PFreshAnd r k => Some (k, PFreshAnd r)
       | PVisSlice b n k => Some (k, PVisSlice b n)
       | PKWrJoin b1 o1 n1 b2 o2 n2 k => Some (k, PKWrJoin b1 o1 n1 b2 o2 n2)
       | PIntroW w l k => Some (k, PIntroW w l)
       | _ => None
       end)
    walk_depth ([], []) (asan_b_init r) (pshd F_B (fun _ => None) 0 startup_plan).
