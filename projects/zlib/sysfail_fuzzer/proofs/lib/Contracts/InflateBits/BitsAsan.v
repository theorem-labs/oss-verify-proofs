(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_pureA A_iprwA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateBits Require Spec Asan.

Section Link.
Context {rc : runConstT}.

Theorem mark_contract : Spec.mark (Asan.mark_image).
Proof. exact (Asan.mark_lift A_pureA.mark_okA). Qed.
Definition mark := Asan.mark_lower mark_contract.

Theorem prime_contract : Spec.prime (Asan.prime_image).
Proof. exact (Asan.prime_lift A_iprwA.prime_okA). Qed.
Definition prime := Asan.prime_lower prime_contract.
End Link.
