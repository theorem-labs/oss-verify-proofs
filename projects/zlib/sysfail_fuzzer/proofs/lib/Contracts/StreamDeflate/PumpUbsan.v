(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamDeflate Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdDeflTopU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.

Section Link.
Context {rc : runConstT}.

Definition image := StreamDeflate.Ubsan.image ZdRepU.srep_def ZtRepU.trep.
Definition verified safe run facts invariant lookup : StreamDeflate.Spec.contract image :=
  StreamDeflate.Ubsan.lift ZdRepU.srep_def ZtRepU.trep
    (ZdDeflTopU.deflate_stmtU_of safe run facts invariant lookup).
Definition lower safe run facts invariant lookup :=
  StreamDeflate.Ubsan.lower ZdRepU.srep_def ZtRepU.trep (verified safe run facts invariant lookup).
End Link.
