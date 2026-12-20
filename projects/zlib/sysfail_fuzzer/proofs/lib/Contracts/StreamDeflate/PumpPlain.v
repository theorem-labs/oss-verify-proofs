(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamDeflate Require Spec Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdDeflTopP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.

Section Link.
Context {rc : runConstT}.

Definition image := StreamDeflate.Plain.image ZdRepP.srep_def ZtRepP.trep.
Definition verified safe run facts invariant lookup : StreamDeflate.Spec.contract image :=
  StreamDeflate.Plain.lift ZdRepP.srep_def ZtRepP.trep
    (ZdDeflTopP.deflate_stmtP_of safe run facts invariant lookup).
Definition lower safe run facts invariant lookup :=
  StreamDeflate.Plain.lower ZdRepP.srep_def ZtRepP.trep (verified safe run facts invariant lookup).
End Link.
