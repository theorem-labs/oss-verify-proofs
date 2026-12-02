(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkStmtDP CkCallDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import CkCallDP_r2.    
Open Scope Z_scope.

Section CkCallProof.
   
  Hypothesis CK0 : forall fx, @CkStmtDP.ck_libDP fx.

  Theorem CkCallDP_r2_proof : ck_callDP_r2.
  Proof.
    constructor; intros F fc.
    - exact (CkCallDP.adler32_z_evt F fc (CK0 _)).
    - exact (CkCallDP.adler32_evt F fc (CK0 _)).
    - exact (CkCallDP.crc32_z_evt F fc (CK0 _)).
    - exact (CkCallDP.crc32_evt F fc (CK0 _)).
    - exact (CkCallDP.adler32_z_null_evt F fc (CK0 _)).
    - exact (CkCallDP.adler32_null_evt F fc (CK0 _)).
    - exact (CkCallDP.crc32_z_null_evt F fc (CK0 _)).
    - exact (CkCallDP.crc32_null_evt F fc (CK0 _)).
    - exact (CkCallDP.crc32_combine_evt F fc (CK0 _)).
    - exact (CkCallDP.crc32_combine_gen_evt F fc (CK0 _)).
    - exact (CkCallDP.crc32_combine_op_evt F fc (CK0 _)).
    - exact (CkCallDP.adler32_combine_evt F fc (CK0 _)).
  Qed.
End CkCallProof.
