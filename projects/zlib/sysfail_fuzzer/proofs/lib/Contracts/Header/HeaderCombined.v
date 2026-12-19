(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ighA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Header Require Spec Combined.

Section Header.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.

Theorem verified : Spec.contract (Combined.image AI).
Proof. exact (Combined.lift AI (A_ighA.igh_okA AI)). Qed.

Definition header := Combined.lower AI verified.
End Header.
