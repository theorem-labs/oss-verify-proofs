(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require Import CkStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkCallDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import CkCallDP_r2.    
Open Scope Z_scope.

Section CkCallDUProof.
  

  Hypothesis CK : forall fx, @ck_libDU fx.

  Theorem CkCallDP_r2_proof : ck_callDP_r2.
  Proof.
    constructor.
    - intros F fc. intros. eapply (CkCallDU.adler32_z_evt F fc (CK _)); eassumption.
    - intros F fc. intros. eapply (CkCallDU.adler32_evt F fc (CK _)); eassumption.
    - intros F fc. intros. eapply (CkCallDU.crc32_z_evt F fc (CK _)); eassumption.
    - intros F fc. intros. eapply (CkCallDU.crc32_evt F fc (CK _)); eassumption.
    - intros F fc. intros. eapply (CkCallDU.adler32_z_null_evt F fc (CK _)); eassumption.
    - intros F fc. intros. eapply (CkCallDU.adler32_null_evt F fc (CK _)); eassumption.
    - intros F fc. intros. eapply (CkCallDU.crc32_z_null_evt F fc (CK _)); eassumption.
    - intros F fc. intros. eapply (CkCallDU.crc32_null_evt F fc (CK _)); eassumption.
    - intros F fc. intros. eapply (CkCallDU.crc32_combine_evt F fc (CK _)); eassumption.
    - intros F fc. intros. eapply (CkCallDU.crc32_combine_gen_evt F fc (CK _)); eassumption.
    - intros F fc. intros. eapply (CkCallDU.crc32_combine_op_evt F fc (CK _)); eassumption.
    - intros F fc. intros. eapply (CkCallDU.adler32_combine_evt F fc (CK _)); eassumption.
  Qed.
End CkCallDUProof.
