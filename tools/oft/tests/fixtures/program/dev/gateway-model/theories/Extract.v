(* Copyright Theorem Labs. All rights reserved: see projects/toy/NOTICE. *)
(* SPDX-License-Identifier: LicenseRef-Proprietary *)

(* As the model's own Extract.v does, a module that writes a file, trace.ml: the dependency's exclude names it, so no
   check builds it (tools/oft/dependencies.py). *)
From Stdlib Require Extraction.
From GatewayModel Require Import Trace.

Extraction "trace.ml" Trace.event.
