(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require OperationBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A29_proof FileBindingsA FileNoteA FileTakeA FileHandleA FileFillSiteA FileBoundA.
Theorem file_set {rc:runConstT} resv : OperationBindA.operation resv 29%N.
Proof.
  unfold OperationBindA.operation. apply SA_A29_proof.sa29A_core;
    first [reflexivity|operation_frame|exact FileBindingsA.set_call|exact FileBindingsA.digest_call|
      exact FileNoteA.note_call|exact FileTakeA.take_call|exact FileHandleA.source_call|
      exact FileBoundA.read_count|exact FileBindingsA.static_source|exact FileFillSiteA.filled].
Qed.
