(* Copyright Theorem Labs. All rights reserved: see projects/toy/NOTICE. *)
(* SPDX-License-Identifier: LicenseRef-Proprietary *)

(* A stand-in of a unit's trust base, as an until-stopped statement's shape/TrustBase.v holds it: the parts its assumes
   may name, each a Shape.assumption (tools/oft/tests/fixtures/program/README.md). *)
Require Shape.

(* The OpenSSL contract: a stand-in that allows every trace. *)
Definition openssl_contract : Shape.assumption := fun _ => True.

(* The clock advances: a stand-in that allows every trace. *)
Definition clock_advances : Shape.assumption := fun _ => True.
