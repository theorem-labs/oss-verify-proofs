(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Pending Require ReadPendingPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBound Require ReadBoundPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateInit Require StartDeflatePlain.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP.

Section LibDP.
Context {rc : runConstT}.
Hypothesis INIT2 : @ZdStmtDP.deflateInit2_stmtP rc ZdRepP.srep_def.

Theorem zd_libDP_of : @ZdStmtDP.zd_libDP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
  constructor.
  - exact INIT2.
  - exact ReadPendingPlain.lower.
  - exact ReadBoundPlain.lower.
Qed.
End LibDP.

Theorem zd_libDP_ok : forall rc : runConstT, @ZdStmtDP.zd_libDP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
  intros rc.
  exact (@zd_libDP_of rc (@StartDeflatePlain.lower rc)).
Qed.
