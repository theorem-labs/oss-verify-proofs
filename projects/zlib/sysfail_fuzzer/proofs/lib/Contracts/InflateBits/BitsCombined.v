(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_pureA A_iprwA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateBits Require Spec Combined.

Section Link.
Context {rc : runConstT}.

Theorem mark_contract : Spec.mark (Combined.mark_image).
Proof. exact (Combined.mark_lift A_pureA.mark_okA). Qed.
Definition mark := Combined.mark_lower mark_contract.

Theorem prime_contract : Spec.prime (Combined.prime_image).
Proof. exact (Combined.prime_lift A_iprwA.prime_okA). Qed.
Definition prime := Combined.prime_lower prime_contract.
End Link.
