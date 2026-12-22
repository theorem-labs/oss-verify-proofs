(* Copyright Theorem Labs. All rights reserved: see projects/toy/NOTICE. *)
(* SPDX-License-Identifier: LicenseRef-Proprietary *)

(* A stand-in of a unit's event map, as an until-stopped statement's shape/Events.v holds it: how a run's events read
   as the model's events, and which inputs the unit's event reading admits (tools/oft/tests/fixtures/program/README.md).
   It requires a module of the model, so that a compile of the shape builds one. *)
From GatewayModel Require Trace.

Definition abs (t : list GatewayModel.Trace.event) : list GatewayModel.Trace.event := t.

Definition inputs (t : list GatewayModel.Trace.event) : Prop := True.
