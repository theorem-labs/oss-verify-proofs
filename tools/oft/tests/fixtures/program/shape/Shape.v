(* Copyright Theorem Labs. All rights reserved: see projects/toy/NOTICE. *)
(* SPDX-License-Identifier: LicenseRef-Proprietary *)

(* A stand-in of the until-stopped kind's shape, as a unit's shape/Shape.v holds it: until_stopped and four conjuncts
   an until-stopped statement's also may name, with the signatures of OSSV-976's kind doc, section 3(a), and small
   bodies (tools/oft/tests/fixtures/program/README.md). *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From GatewayModel Require Trace.
Require Events.

(* One part of the trust base: what it allows of the model's events. *)
Definition assumption : Type := list GatewayModel.Trace.event -> Prop.

(* Each trace the event reading admits, read as the model's events, meets P when the assumptions hold of it. *)
Definition until_stopped (lim : Z) (hs : list assumption) (P : list GatewayModel.Trace.event -> Prop)
    (img : Image) : Prop :=
  forall t, Events.inputs t -> Forall (fun a => a (Events.abs t)) hs -> P (Events.abs t).

Definition no_crash (lim : Z) (hs : list assumption) (img : Image) : Prop := True.

Definition own_objects (lim : Z) (hs : list assumption) (img : Image) : Prop := True.

Definition within_budget (lim : Z) (hs : list assumption) (img : Image) : Prop := True.

Definition closes_each_connection (lim : Z) (hs : list assumption) (img : Image) : Prop := True.
