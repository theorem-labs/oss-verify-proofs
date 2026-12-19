(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.pupnp.FuzzHttp.lib.Lib Require Import Tac Arr Bytes ZBridge Frame Ceiling.
From OSSVerify.Proofs.pupnp.FuzzHttp.lib.Http Require Import HttpRep HttpTac.
From OSSVerify.Proofs.pupnp.FuzzHttp.lib.Top Require Import AllocIF.
From OSSVerify.Proofs.pupnp.FuzzHttp.lib.B0.ZAW Require Import Segs Shadow Contracts AllocA0.
From OSSVerify.Proofs.pupnp.FuzzHttp.lib Require Import B0.ZAA.AEnv B0.ZAA.ADepot B0.ZAA.ALayout B0.ZAA.APrim B0.ZAA.PEnv B0.ZAA.ASec B0.ZAA.AQuar B0.ZAA.AHeap B0.ZAA.ALedger B0.ZAA.AHeap2 A0.ZAA.ALinkPg B0.ZAA.ALinkVm B0.ZAA.ALink B0.ZAA.AVaOf B0.ZAA.AHeapLaws B0.ZAA.AHeapInst B0.ZAA.AFsEnv B0.ZAA.ABudgetL8.
Import ListNotations.
Open Scope Z_scope.

Section BI.
Context {HC : HasCeiling}.
Variables (AL : alayout) (E : penv) (FI : fs_if) (Bs : vmbase).
Hypothesis AO : alayout_ok AL.
Hypothesis FSBE : FSB FI = al_fsb AL.
Hypothesis SP0S : alloc_ceiling + 2^23 + 184 <= 2^47.
Hypothesis FSEI : forall m, thread_env (al_thread AL) m -> fs_tls_env (at_thr (al_thread AL)) A0_DTV A0_TLSB (al_dtls AL) (al_fsb AL) m -> FSENV FI m.

#[using="Type"] Lemma am_budget_AI_B : forall s LB n, am_budget FI (AI_B AL E FI Bs AO FSBE SP0S FSEI) s LB n = budgetZ s LB n.
Proof. reflexivity. Qed.
End BI.
