(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made for LPS 727298f3 in place of the recorded hand-off states of YB01.v and the recorded band join state of YB03.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with PlanRegen.v (the hand-off states collected in one run of the check), and the recorded plan's variables renumbered by a map read from the run; the AsanUbsan twin of YB00r.v. *)
(* The trb (AsanUbsan) start-up run's hand-off states and its band join state, per value [r] of
   the run's CONFIG_RSEQ flag (0 or 1), computed from the run rather than recorded, exactly as
   [YB00r.v] does for the Asan build.  The recorded plan [YB05.startup_plan_trb] is checked with
   its variables renumbered ([vsh]) and its one [PVia] join state and floor replaced
   ([PlanRegen.pvia_set]); the recorded [YB01.HS_trb] and [YB03.JS_trb_band] were written against
   the released model's launch. *)
(* Modified by Theorem Labs, 2026-12: the definitions moved to YB01rd.v, the computed join states to YB01r0.v and YB01r1.v, one file per value of CONFIG_RSEQ, and the computed hand-off states to YB01r0l.v, YB01r0g.v, YB01r1l.v and YB01r1g.v, one file per value and range of EVar 6; all are exported here. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.cgif.cgif_rgb_fuzzer.images Require Import AsanUbsan.
From OSSVerify.Proofs.cgif.cgif_rgb_fuzzer.lib Require Import
YK11 YK0d YK0a YA01 YA0c YA02 YA0h PlanRegen.
From OSSVerify.Proofs.cgif.cgif_rgb_fuzzer.lib Require Import YB11 YB1g YB1k YB05.
Import ListNotations.
Import AX2. Import APG.
Open Scope Z_scope.

From OSSVerify.Proofs.cgif.cgif_rgb_fuzzer.lib Require Export YB01rd YB01r0 YB01r1 YB01r0l YB01r0g YB01r1l YB01r1g.

(* Each flag's hand-off states: the two ranges of [EVar 6] have no hand-off in common, so a look-up finds the one
   state its hand-off has. *)
Definition HSL_0 : list (nat * acs) := HSL_0g ++ HSL_0l.
Definition HSL_1 : list (nat * acs) := HSL_1g ++ HSL_1l.
Definition JS_trb_r (r : Z) : acs := if Z.eqb r 1 then JS_1 else JS_0.
Definition startup_plan_trb_r (r : Z) : plan := plan_r (JS_trb_r r).
Definition HSL_r (r : Z) : list (nat * acs) := if Z.eqb r 1 then HSL_1 else HSL_0.
(* The hand-offs the run reaches, and only those: a hand-off the check never reaches has no
   state. *)
Definition HS_trb_r (r : Z) (h : nat) : option acs := hlookup (HSL_r r) h.
Definition HS_trb_list_r (r : Z) : list acs := map snd (HSL_r r).
(* Both flags' hand-off states in one list, which the driver's computed checks run over. *)
Definition HS_trb_list_all : list acs := HS_trb_list_r 0 ++ HS_trb_list_r 1.
Lemma HS_trb_r_In : forall r h ch, HS_trb_r r h = Some ch -> In ch HS_trb_list_all.
Proof.
intros r h ch H. unfold HS_trb_r, hlookup in H.
destruct (find (fun q => Nat.eqb (fst q) h) (HSL_r r)) as [q|] eqn:F; [|discriminate H].
injection H as <-. apply find_some in F as [F _].
unfold HS_trb_list_all, HS_trb_list_r. apply in_or_app. unfold HSL_r in F |- *.
destruct (Z.eqb r 1); [right | left]; exact (in_map snd _ _ F).
Qed.
