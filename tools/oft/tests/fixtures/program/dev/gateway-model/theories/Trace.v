(* Copyright Theorem Labs. All rights reserved: see projects/toy/NOTICE. *)
(* SPDX-License-Identifier: LicenseRef-Proprietary *)

(* A stand-in of the model gateway's formal model (dev/gateway-model/, the theory GatewayModel): the events of a
   trace, as the toy's dependency names them (tools/oft/tests/fixtures/program/README.md). *)
Inductive event : Type :=
| Accept (conn : nat)
| Close (conn : nat)
| Tick.
