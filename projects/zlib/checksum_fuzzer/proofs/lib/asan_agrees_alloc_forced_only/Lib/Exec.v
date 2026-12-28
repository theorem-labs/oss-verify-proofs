(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 9 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section WithSegs.
Variable segs : list Segment.

Definition mstep (ms ms' : machine_state) : Prop :=
  ms_svc_pending ms = None /\ RiscvSemantics.step segs ms = MachineOk ms'.

Inductive msteps : machine_state -> machine_state -> Prop :=
| msteps_refl : forall ms, msteps ms ms
| msteps_cons : forall ms ms1 ms2, mstep ms ms1 -> msteps ms1 ms2 -> msteps ms ms2.

Lemma msteps_one : forall ms ms', mstep ms ms' -> msteps ms ms'.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros. eapply msteps_cons; [eassumption|apply msteps_refl]. Qed.

Lemma msteps_trans : forall a b c, msteps a b -> msteps b c -> msteps a c.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros a b c H; induction H; intros; [assumption|]. eapply
  msteps_cons; eauto. Qed.

Lemma mstep_det : forall ms a b, mstep ms a -> mstep ms b -> a = b.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros ms a b [_ Ha] [_ Hb]. congruence. Qed.

Lemma mstep_not_svc : forall ms ms', mstep ms ms' -> ms_svc_pending ms = None.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros ms ms' [H _]; exact H. Qed.


Definition evt (Q : machine_state -> Prop) (ms : machine_state) : Prop :=
  exists ms', msteps ms ms' /\ Q ms'.

Lemma evt_done : forall (Q : machine_state -> Prop) ms, Q ms -> evt Q ms.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros Q ms H. exists ms. split; [apply msteps_refl|exact H]. Qed.

Lemma evt_step : forall Q ms ms1, mstep ms ms1 -> evt Q ms1 -> evt Q ms.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros Q ms ms1 H (ms' & Hs & HQ). exists ms'. split; [eapply
  msteps_cons; eauto|exact HQ]. Qed.

Lemma evt_cut : forall (P Q : machine_state -> Prop) ms,
  evt P ms -> (forall ms', P ms' -> evt Q ms') -> evt Q ms.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros P Q ms (ms1 & H1 & HP) K. destruct (K ms1 HP) as (ms2 & H2 & HQ).
  exists ms2. split; [eapply msteps_trans; eauto| exact HQ].
Qed.

Lemma evt_mono : forall (P Q : machine_state -> Prop) ms,
  evt P ms -> (forall ms', P ms' -> Q ms') -> evt Q ms.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros P Q ms H K. eapply evt_cut; [exact H|]. intros ms' HP. apply
  evt_done, K, HP. Qed.

Lemma evt_eq : forall Q ms ms', ms = ms' -> evt Q ms' -> evt Q ms.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros; subst; assumption. Qed.

End WithSegs.

Arguments mstep segs ms ms' /.
