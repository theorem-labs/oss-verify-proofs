(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRocDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzOpenTopP GzDopenConcP GzDopenTopP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Spec Plain.

Section Link.
Context {rc : runConstT}.
Definition limit (byfd : bool) :=
  if byfd then GzDopenConcP.GZDOPEN_STACK_P else GzRocDS.GZOPEN_DEPTH_P.
Theorem verified F LA k : GzipOpen.Spec.contract (Plain.image F LA (limit k) k).
Proof.
  apply Plain.lift. destruct k.
  - exact (@GzDopenTopP.gzdopen_spec_s_Ptop rc F LA).
  - exact (@GzOpenTopP.gzopen_spec_s_Ptop rc F LA).
Qed.
Definition pathname F LA := Plain.lower F LA (limit false) false (verified F LA false).
Definition descriptor F LA := Plain.lower F LA (limit true) true (verified F LA true).
End Link.
