(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.pupnp.FuzzHttp.lib.Lib Require Import Tac Arr Bytes ZBridge Frame ITree Ceiling.
From OSSVerify.Proofs.pupnp.FuzzHttp.lib.Http Require Import HttpRep HttpTac.
From OSSVerify.Proofs.pupnp.FuzzHttp.lib.Top Require Import AllocIF.
From OSSVerify.Proofs.pupnp.FuzzHttp.lib.B0.ZAW Require Import Segs Shadow Contracts AllocA0.
From OSSVerify.Proofs.pupnp.FuzzHttp.lib Require Import B0.ZAA.AEnv B0.ZAA.ADepot B0.ZAA.ALayout B0.ZAA.APrim B0.ZAA.PEnv B0.ZAA.ASec B0.ZAA.AQuar B0.ZAA.AHeap B0.ZAA.ALedger B0.ZAA.AHeap2 A0.ZAA.ALinkPg B0.ZAA.ALinkVm B0.ZAA.ALink B0.ZAA.ALinkPrim B0.ZAA.ALinkFree B0.ZAA.AFreeL8 B0.ZAA.ALinkFreeIn B0.ZAA.AVaOf.
Import ListNotations.
Open Scope Z_scope.

Definition set_pages (s : astB) (P' : list word) : astB :=
  mkASB (bs_H s) P' (bs_prim s) (bs_sec s) (bs_quar s) (bs_depot s) (bs_dtotal s) (bs_nsec s) (bs_live s) (bs_depot0 s).

Lemma set_pages_ghost : forall s P', bs_ghost (set_pages s P') = (bs_H s, P'). Proof. reflexivity. Qed.
Lemma set_pages_nsec : forall s P', bs_nsec (set_pages s P') = bs_nsec s. Proof. reflexivity. Qed.
Lemma set_pages_va : forall s P', va_of (set_pages s P') = va_of s. Proof. reflexivity. Qed.

Section PG.
Context {HC : HasCeiling}.
Variables (AL : alayout) (E : penv).
#[using="Type"] Lemma RHEAP_B_set_pages : forall s P' LB (m : mem), RHEAP_B AL E s LB m -> RHEAP_B AL E (set_pages s P') LB m.
Proof. intros [h pg pr se qu de dt ns lv d0] P' LB m HR. exact HR. Qed.
End PG.
