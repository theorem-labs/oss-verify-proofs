(*                       PROOF of the UBSan site                                (md5         , mine;         R3,    ,    ,    
   step 1). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.CkCallDP_r2_proof. Each of the twelve statements is the 11-15
   UBSan call lemma of D17b/DU/Ck/CkCallDU.v (adler32_z_evt, adler32_evt, crc32_z_evt, crc32_evt, the four null cases,
   crc32_combine_evt, crc32_combine_gen_evt, crc32_combine_op_evt, adler32_combine_evt), compiled UNCHANGED against the r2 UBSan
   image in       (D17b/DU/Ck/CkCallDU.vo, CkStmtDU.vo), applied to the zlib-contract record CkStmtDU.ck_libDU, which stays a
   Section hypothesis (           b: a zlib contract is a hypothesis of its call sites until its 11-15 proof is placed). The
   r2 UBSan checksum code equals the 11-15 build's up to addresses (                                     ; the frames crc32_z 112,
   adler32_z 128 checked by                         ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require PropExec Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Ck Require Import CkStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Ck Require CkCallDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import CkCallDP_r2.   (* LAST *)
Open Scope Z_scope.

Section CkCallDUProof.
  (** the 11-15 zlib-contract record of the twelve checksum entry points on UBSan (D17b/DU/Ck/CkStmtDU.v l.205; the 11-15 arm-26
      hypothesis CK, D17b/DP/Sp/P_cksumO.v:147, on UBSan) *)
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
