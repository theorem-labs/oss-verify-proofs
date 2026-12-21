(* Copyright Theorem Labs. All rights reserved: see projects/toy/NOTICE. *)
(* SPDX-License-Identifier: LicenseRef-Proprietary *)

(* Two properties of a trace, as the toy's statements name them (GatewayModel.TraceProps.P_toy and P_deadline). *)
From Stdlib Require Import List.
From GatewayModel Require Import Trace.

(* Every trace has it. *)
Definition P_toy (t : list Trace.event) : Prop := True.

(* Each connection a trace closes, it accepted first. *)
Definition P_deadline (t : list Trace.event) : Prop :=
  forall c, In (Trace.Close c) t -> In (Trace.Accept c) t.
