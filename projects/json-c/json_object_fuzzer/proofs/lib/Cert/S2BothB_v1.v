(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from QptC.v and QJQc.v: the ASan+UBSan stage-2B collecting runs per CONFIG_RSEQ value, from the computed stage-1 hand-off state at 6 (Cert/S1BothH.v), of the renumbered recorded plan (Q0qZ.v). *)
(* Modified by Theorem Labs, 2026-12: made from Cert/S2BothB.v: its collecting run at CONFIG_RSEQ value 1 in a file of its own, so the two values build in parallel. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require Qt8n.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache. Import Qt8n.
From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require QDlz.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache. Import QDlz.
From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require QOTP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache. Import QOTP.
From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require Q7Cy.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache. Import Q7Cy.
From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require QyaF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache. Import QyaF.
From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require QXVi.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache. Import QXVi.
From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require QFMt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache. Import QFMt.
From OSSVerify.Proofs.json_c.json_object_fuzzer.lib Require QVWI Q0qZ.
From OSSVerify.Proofs.json_c.json_object_fuzzer.lib.Cert Require Import PlanRegen.
From OSSVerify.Proofs.json_c.json_object_fuzzer.lib.Cert Require Import S1BothH.
From OSSVerify.Proofs.json_c.json_object_fuzzer.lib.Cert Require Import S2BothB.
Import ListNotations. Import AX2. Import APC. Import AP.
Open Scope Z_scope.

(* the meets of the states the run reaches at its two hand-offs, and its shape, at CONFIG_RSEQ value 1 *)
Definition job6_s2b_coll_1 : option acs * option acs * shape := Eval vm_compute in coll2 (job6_s2b_col 1) 3 4.
