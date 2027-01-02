(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_igdwA A_igdwStmtGD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Dictionary Require Spec Combined.

Section Dictionary.
Context {rc : runConstT}.
Variable copy : CalleeR6a.asan_memcpy_run6aR.

Theorem verified : Spec.contract Combined.image.
Proof. exact (Combined.lift (A_igdwA.igdw_okA2 copy)). Qed.

Definition dictionary2 := Combined.lower verified.
Definition dictionary := A_igdwStmtGD.inflateGetDictionary_stmtA2_to dictionary2.
End Dictionary.
