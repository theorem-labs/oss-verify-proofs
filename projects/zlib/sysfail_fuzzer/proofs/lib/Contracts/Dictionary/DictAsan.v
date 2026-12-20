(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_igdwA A_igdwStmtGD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Dictionary Require Spec Asan.

Section Dictionary.
Context {rc : runConstT}.
Variable copy : CalleeR6a.asan_memcpy_run6aR.

Theorem verified : Spec.contract Asan.image.
Proof. exact (Asan.lift (A_igdwA.igdw_okA2 copy)). Qed.

Definition dictionary2 := Asan.lower verified.
Definition dictionary := A_igdwStmtGD.inflateGetDictionary_stmtA2_to dictionary2.
End Dictionary.
