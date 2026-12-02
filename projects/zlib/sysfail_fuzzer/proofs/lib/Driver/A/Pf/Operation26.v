(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require OperationBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A26_proof CoreCallsA StageCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AU21e.CkA Require AdlA_closed.
Theorem operation_26 {rc : runConstT} resv : OperationBindA.operation resv 26%N.
Proof.
  unfold OperationBindA.operation. apply SA_A26_proof.SA_A26_proof;
    first [operation_frame |exact note_call |exact stage_call |exact AdlA_closed.adler32_z_A
          |exact AdlA_closed.adler32_z_null_A |reflexivity].
Qed.
