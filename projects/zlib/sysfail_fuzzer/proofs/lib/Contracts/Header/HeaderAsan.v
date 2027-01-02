(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_ighA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Header Require Spec Asan.

Section Header.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.

Theorem verified : Spec.contract (Asan.image AI).
Proof. exact (Asan.lift AI (A_ighA.igh_okA AI)). Qed.

Definition header := Asan.lower AI verified.
End Header.
